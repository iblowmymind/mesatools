//! Final: the final passes over a body's code list (jump elimination, the
//! peephole passes, then binding and coding of the jumps).

use super::*;
use super::opparams::*;
use super::optable::fop;
use super::peepholeu::cjump;
use super::varbasics::FRAMELINK;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// P5F.DidSomething
    pub did_something: bool,
    /// P5F.StartIndex, EndIndex
    pub start_index: CCIndex,
    pub end_index: CCIndex,
    pub seen_switch: bool,
    pub jump_cell_count: u32,
}

impl Compiler {
    pub fn p5_cc_info_meaning(&self) -> u32 { self.p5.cc_info }

    /// Fixup: a final pass over the code to fix up jumps.
    pub fn p5_fixup(&mut self, start: CCIndex, _own_entry: u32) {
        let cross_jump = self.data.switch('j');
        self.p5.cc_info = cci::GENERATING;
        self.p5.fin.did_something = true;
        self.p5.fin.seen_switch = true;
        self.p5.fin.start_index = start;

        self.p5_set_real_inst(false);
        let ok = cross_jump && self.p5.tail_jump_ok;
        self.p5fi_tail_jump(ok);
        self.p5.body_recur_label = LABEL_CC_NULL; // avoid dangling ref if deleted
        loop {
            // pass 0: distinguish forward and backward jumps
            self.p5fi_cpass0();
            if !self.p5.fin.did_something { break }
            self.p5.fin.did_something = false;
            self.p5.fin.seen_switch = !self.p5.fin.seen_switch;
            // pass 1: eliminate multiple labels
            self.p5fi_cpass1();
            // pass 2: eliminate jump to jumps
            self.p5fi_cpass2();
            // pass 3: eliminate unreachable code
            self.p5fi_cpass3();
            // pass 4: replace cj-j seq. with ccj
            self.p5fi_cpass4();
            // pass 5: cross jumping
            if cross_jump { self.p5_cpass5() }
        }

        // pass 6: do some peephole optimization: load-store, EXCH-commutative op.
        let si = self.p5.fin.start_index;
        self.p5_peep_hole(si);
        // jump threads are now pc's, debug output take note
        self.p5.cc_info = cci::BINDING;
        // pass 7: set length and alignment, count jumps
        let total_jumps = self.p5fi_cpass7();
        let mut jumps_after = total_jumps;
        let mut jumps_before = jumps_after + 1;
        // pass 8: resolve (most) jump instructions
        for _ in 1..=3 {
            if !(jumps_after != 0 && jumps_after < jumps_before) { break }
            jumps_before = jumps_after;
            jumps_after = self.p5fi_cpass8();
        }
        // pass 9: resolve (remaining) jump instructions
        if jumps_after != 0 { self.p5fi_cpass9() }
        // pass 10: code jumps
        self.p5.cc_info = cci::CODING;
        if total_jumps != 0 { self.p5fi_cpass10() }
        // pass 11: Remove extra source chunks
        self.p5fi_cpass11();
    }

    /// TailJump: remove simple tail recursion.
    fn p5fi_tail_jump(&mut self, jump_ok: bool) {
        let mut jump_ok = jump_ok;
        let mut enable_level: u32 = 0;
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            let next = self.cc_flink(c);
            match self.cc_tag(c) {
                cct::CODE => if !self.cc_realinst(c) && self.cc_inst(c) == fop::qSELFC {
                    self.p5.codeptr = self.cc_blink(c);
                    if jump_ok && enable_level == 0 && self.p5fi_uc_return(next) {
                        let l = self.p5.body_recur_label;
                        self.p5_out_jump(jt::JUMP, l);
                        self.p5_delete_cell(c);
                    } else {
                        let bti = self.data.body_index;
                        if self.own.bb_kind(bti) != body::CALLABLE { panic!("TailJump") }
                        match self.own.bb_nesting(bti) {
                            body::OUTER => {
                                let l = self.p5.initial_label[self.own.bb_entry_index(bti) as usize];
                                self.p5_out_local_call(l);
                                self.p5_delete_cell(c);
                            }
                            body::INNER => {
                                let fo = self.own.bb_frame_offset(bti);
                                self.p5_c1(fop::qLL, FRAMELINK);
                                self.p5_c1(fop::qLI, fo);
                                self.p5_c0(fop::qADD);
                                self.p5_c1(fop::qLI, 0);
                                self.p5_c0(fop::qSFC);
                                self.p5_delete_cell(c);
                            }
                            _ => panic!("TailJump"),
                        }
                    }
                },
                cct::OTHER => match self.cc_otag(c) {
                    ot::MARKBODY => {
                        let index = self.cc_oindex(c);
                        // hereafter in catch code.
                        if self.own.bb_kind(index) == body::CALLABLE { jump_ok = false }
                    }
                    ot::MARK_ENABLE => {
                        if self.cc_start(c) { enable_level += 1 } else { enable_level = enable_level.wrapping_sub(1) }
                    }
                    _ => {}
                },
                _ => {}
            }
            c = next;
        }
    }

    /// UCreturn: find (unconditional) path to RET.
    fn p5fi_uc_return(&self, start: CCIndex) -> bool {
        let mut c = start;
        while c != CC_NULL {
            match self.cc_tag(c) {
                cct::CODE => return !self.cc_realinst(c) && self.cc_inst(c) == fop::qRET,
                cct::LABEL => c = self.cc_flink(c),
                cct::JUMP => {
                    if !self.p5_uc_jump(c) { break }
                    c = self.cc_destlabel(c);
                }
                _ => match self.cc_otag(c) {
                    ot::TABLE | ot::LOCAL_CALL | ot::MARK_ENABLE => break,
                    _ => c = self.cc_flink(c),
                },
            }
        }
        false
    }

    /// CPass0: distinguish forward and backward jumps.
    fn p5fi_cpass0(&mut self) {
        self.p5.fin.jump_cell_count = 0;
        let seen = self.p5.fin.seen_switch;
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            self.p5.fin.end_index = c;
            match self.cc_tag(c) {
                cct::LABEL => self.set_cc_labelseen(c, seen),
                cct::JUMP => {
                    let d = self.cc_destlabel(c);
                    let fwd = if d == LABEL_CC_NULL { true } else { self.cc_labelseen(d) != seen };
                    self.set_cc_forward(c, fwd);
                    self.p5.fin.jump_cell_count += 1;
                }
                _ => {}
            }
            c = self.cc_flink(c);
        }
    }

    /// CPass1: eliminate multiple labels, unreferenced labels, and jumps to .+1.
    fn p5fi_cpass1(&mut self) {
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            let nextc = self.p5_next_interesting(c);
            match self.cc_tag(c) {
                cct::JUMP => {
                    if self.p5fi_dot_plus_one_jump(c)
                        && (self.p5_uc_jump(c) || (jt::JUMP_E..=jt::UJUMP_LE).contains(&self.cc_jtype(c))) {
                        self.p5fi_delete_jump(c);
                    }
                }
                cct::LABEL => {
                    if self.cc_jumplist(c) == JUMP_CC_NULL && !self.cc_catch(c) && !self.cc_offset_loaded(c) {
                        self.p5.fin.did_something = true;
                        self.p5_delete_cell(c);
                    } else {
                        let duplabel = c;
                        if nextc == CC_NULL { return }
                        if self.cc_tag(nextc) == cct::LABEL && !self.cc_proc_entry(duplabel) {
                            self.p5fi_delete_label(duplabel, nextc);
                            self.p5.fin.did_something = true;
                        }
                    }
                }
                _ => {}
            }
            c = nextc;
        }
    }

    fn p5fi_dot_plus_one_jump(&self, jc: JumpCCIndex) -> bool {
        let target = self.cc_destlabel(jc);
        let c = self.p5_next_interesting(jc);
        if c == CC_NULL { return false } // RRA fix
        self.cc_tag(c) == cct::LABEL && c == target
    }

    fn p5fi_delete_jump(&mut self, jc: JumpCCIndex) {
        if (jt::JUMP_E..=jt::UJUMP_LE).contains(&self.cc_jtype(jc)) {
            for _ in 0..2 {
                self.p5.codeptr = self.cc_blink(jc);
                self.p5_c0(fop::qDIS);
                let cp = self.p5.codeptr;
                self.p5_remove_this_pop(cp);
            }
        }
        self.p5_unthread_jump(jc);
        self.p5.fin.did_something = true;
        self.p5_delete_cell(jc);
    }

    /// CPass2: eliminate jump to jumps.
    fn p5fi_cpass2(&mut self) {
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::JUMP && self.cc_destlabel(c) != LABEL_CC_NULL {
                let mut jtojexists = false;
                let mut jccount = 0u32;
                let mut jc = c;
                let mut jclabel;
                loop {
                    jclabel = self.cc_destlabel(jc);
                    let cc = self.p5_next_interesting(jclabel);
                    if cc == CC_NULL { break }
                    if !self.p5_uc_jump(cc) { break }
                    jc = cc;
                    if jc == c { jtojexists = false; break }
                    jccount += 1;
                    if jccount > self.p5.fin.jump_cell_count { jtojexists = false; break }
                    jtojexists = true;
                }
                if jtojexists {
                    self.p5.fin.did_something = true;
                    self.p5_unthread_jump(c);
                    let jl = self.cc_jumplist(jclabel);
                    self.set_cc_thread(c, jl);
                    self.set_cc_jumplist(jclabel, c);
                    self.set_cc_destlabel(c, jclabel);
                    let t = self.cc_jtype(c);
                    if t == jt::JUMP_LIO || t == jt::JUMP_DESC { self.set_cc_offset_loaded(jclabel, true) }
                }
            }
            c = self.cc_flink(c);
        }
    }

    /// CPass3: eliminate unreachable code.
    fn p5fi_cpass3(&mut self) {
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::JUMP {
                let t = self.cc_jtype(c);
                if self.p5_uc_jump(c) || t == jt::JUMP_RET || t == jt::JUMP_CA {
                    let mut cc = self.cc_flink(c);
                    loop {
                        let oldc = cc;
                        if oldc == CC_NULL { return }
                        cc = self.cc_flink(cc);
                        match self.cc_tag(oldc) {
                            cct::LABEL => if self.cc_jumplist(oldc) != JUMP_CC_NULL || self.cc_catch(oldc) { break },
                            cct::JUMP => self.p5_unthread_jump(oldc),
                            cct::OTHER => match self.cc_otag(oldc) {
                                ot::TABLE | ot::LOCAL_CALL => {}
                                _ => continue, // body start/stop, source
                            },
                            _ => {}
                        }
                        self.p5_delete_cell(oldc);
                        self.p5.fin.did_something = true;
                    }
                }
            }
            c = self.cc_flink(c);
        }
    }

    /// CPass4: replace cj-j seq. with ccj.
    fn p5fi_cpass4(&mut self) {
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            let mut nextc;
            if self.cc_tag(c) == cct::JUMP {
                nextc = if self.data.switch('j') { self.p5_next_interesting(c) } else { self.cc_flink(c) }; // don't ignore source chunks here
                let ot_ = self.cc_jtype(c);
                if (jt::JUMP_E..=jt::ZJUMP_N).contains(&ot_) {
                    if nextc == CC_NULL { return }
                    if self.cc_tag(nextc) == cct::JUMP && self.p5_uc_jump(nextc) {
                        let (cd, nd) = (self.cc_destlabel(c), self.cc_destlabel(nextc));
                        if cd == nd && (self.p5_uc_jump(c) || (jt::JUMP_E..=jt::UJUMP_LE).contains(&ot_)) {
                            self.p5fi_delete_jump(c);
                        } else if self.p5_prev_interesting(cd) == nextc {
                            let new_lbl = nd;
                            self.p5_unthread_jump(nextc);
                            self.p5_unthread_jump(c);
                            self.set_cc_destlabel(c, new_lbl);
                            let jl = self.cc_jumplist(new_lbl);
                            self.set_cc_thread(c, jl);
                            self.set_cc_jumplist(new_lbl, c);
                            self.set_cc_jtype(c, cjump(ot_));
                            let f = self.cc_forward(nextc);
                            self.set_cc_forward(c, f);
                            let nxt = self.cc_flink(nextc);
                            self.p5_delete_cell(nextc);
                            nextc = nxt;
                        }
                    }
                }
            } else {
                nextc = self.cc_flink(c);
            }
            c = nextc;
        }
    }

    /// CPass7: set length, count jumps.
    fn p5fi_cpass7(&mut self) -> u32 {
        // look for body starting with a loop
        if !self.data.switch('j') {
            let c = self.p5_next_interesting(self.cc_flink(self.p5.fin.start_index));
            if c != CC_NULL && self.cc_tag(c) == cct::LABEL && self.cc_jumplist(c) != JUMP_CC_NULL {
                self.p5.codeptr = self.cc_blink(c);
                self.p5_out_jump(jt::JUMP, c);
                let cp = self.p5.codeptr;
                self.set_cc_forward(cp, true);
            }
        }
        let mut unbound_jumps = 0;
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            let next = self.cc_flink(c);
            match self.cc_tag(c) {
                cct::CODE => if self.cc_isize(c) == 0 { let n = p5_inst_length(self.cc_inst(c)); self.set_cc_isize(c, n) },
                cct::JUMP => if self.cc_jtype(c) == jt::JUMP_RET { self.p5_delete_cell(c) } else { unbound_jumps += 1 },
                _ => {}
            }
            c = next;
        }
        unbound_jumps
    }

    /// CPass8: resolve easy jumps.
    fn p5fi_cpass8(&mut self) -> u32 {
        let mut unbound_jumps = 0;
        self.p5_fill_in_pc_estimates_dstar();
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::JUMP && !self.cc_fixedup(c) {
                let target = self.cc_destlabel(c);
                let (min, max) = if self.cc_forward(c) {
                    (self.cc_lmin_pc(target).wrapping_sub(self.cc_jmin_pc(c)), self.cc_lmax_pc(target).wrapping_sub(self.cc_jmax_pc(c)))
                } else {
                    (self.cc_jmin_pc(c).wrapping_sub(self.cc_lmin_pc(target)), self.cc_jmax_pc(c).wrapping_sub(self.cc_lmax_pc(target)))
                };
                // min, max: CARDINAL passed as INTEGER
                if !self.p5_bind_jump_dstar(int16(min), int16(max), c) { unbound_jumps += 1 }
            }
            c = self.cc_flink(c);
        }
        unbound_jumps
    }

    /// CPass9: resolve (remaining) jump instructions.
    fn p5fi_cpass9(&mut self) {
        self.p5_fill_in_pc_estimates_dstar();
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::JUMP && !self.cc_fixedup(c) {
                let d = self.cc_destlabel(c);
                let nbytes = if self.cc_forward(c) { self.cc_lmax_pc(d).wrapping_sub(self.cc_jmax_pc(c)) }
                    else { self.cc_jmax_pc(c).wrapping_sub(self.cc_lmax_pc(d)) };
                let n = int16(nbytes);
                self.p5_bind_jump_dstar(n, n, c);
            }
            c = self.cc_flink(c);
        }
    }

    /// CPass10: code jumps.
    fn p5fi_cpass10(&mut self) {
        self.p5fi_fill_in_pc();
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::JUMP {
                if !self.cc_fixedup(c) { self.p5_code_pass_inconsistency() }
                let d = self.cc_destlabel(c);
                let dist = if self.cc_forward(c) { self.cc_lpc(d).wrapping_sub(self.cc_jpc(c)) } else { self.cc_jpc(c).wrapping_sub(self.cc_lpc(d)) };
                self.p5_code_jump_dstar(int16(dist), c);
            }
            c = self.cc_flink(c);
        }
    }

    /// DeleteLabel: removes extra label from code stream.
    fn p5fi_delete_label(&mut self, oldc: LabelCCIndex, c: LabelCCIndex) {
        if self.cc_jumplist(c) == JUMP_CC_NULL {
            let jl = self.cc_jumplist(oldc);
            self.set_cc_jumplist(c, jl);
        } else {
            let mut q = self.cc_jumplist(c);
            let mut lq = q;
            while q != JUMP_CC_NULL { lq = q; q = self.cc_thread(q) }
            let jl = self.cc_jumplist(oldc);
            self.set_cc_thread(lq, jl);
        }
        let mut q = self.cc_jumplist(oldc);
        while q != JUMP_CC_NULL { self.set_cc_destlabel(q, c); q = self.cc_thread(q) }
        if self.cc_offset_loaded(oldc) { self.set_cc_offset_loaded(c, true) }
        self.p5_delete_cell(oldc);
    }

    /// UnthreadJump: pull jump cell out of thread from label.
    pub fn p5_unthread_jump(&mut self, c: JumpCCIndex) {
        let l = self.cc_destlabel(c);
        if l == LABEL_CC_NULL { return }
        let mut jc = self.cc_jumplist(l);
        if jc == c {
            let t = self.cc_thread(jc);
            self.set_cc_jumplist(l, t);
        } else {
            while self.cc_thread(jc) != c { jc = self.cc_thread(jc) }
            let t = self.cc_thread(c);
            self.set_cc_thread(jc, t);
        }
    }

    /// UCjump: predicate testing if c is an unconditional jump.
    pub fn p5_uc_jump(&self, c: CCIndex) -> bool {
        self.cc_tag(c) == cct::JUMP && self.cc_jtype(c) == jt::JUMP
    }

    /// FillInPC: fills in relative PC of all labels and jumps. All jump
    /// lengths have been resolved and pad values set; the PC of a forward
    /// jump is the end of the instruction, of a backward jump the start of
    /// the pad (if any).
    fn p5fi_fill_in_pc(&mut self) {
        let mut rpc: u32 = 0;
        let mut k = self.p5.fin.start_index;
        while k != CC_NULL {
            let nbytes = match self.cc_tag(k) {
                cct::CODE => self.cc_isize(k),
                cct::JUMP => if self.cc_completed(k) { 0 } else { self.cc_jsize(k) },
                cct::OTHER => match self.cc_otag(k) { ot::TABLE => TABLE_CODE_BYTES, ot::LOCAL_CALL => 3, _ => 0 },
                _ => 0,
            };
            match self.cc_tag(k) {
                cct::JUMP => {
                    if self.cc_forward(k) {
                        rpc = (rpc + nbytes) & 0xFFFF;
                        self.set_cc_jpc(k, rpc);
                        k = self.cc_flink(k);
                        continue;
                    } else {
                        self.set_cc_jpc(k, rpc);
                    }
                }
                cct::LABEL => self.set_cc_lpc(k, rpc),
                _ => {}
            }
            rpc = (rpc + nbytes) & 0xFFFF;
            k = self.cc_flink(k);
        }
    }

    /// CPass11: Remove extra source chunks.
    fn p5fi_cpass11(&mut self) {
        let mut prev = CC_NULL;
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            match self.cc_tag(c) {
                cct::CODE => prev = CC_NULL,
                cct::JUMP => if matches!(self.cc_jtype(c), jt::JUMP_LIO | jt::JUMP_DESC) { prev = CC_NULL },
                cct::OTHER => match self.cc_otag(c) {
                    ot::TABLE | ot::LOCAL_CALL => prev = CC_NULL,
                    ot::SOURCE => {
                        if prev != CC_NULL { self.p5_delete_cell(prev) }
                        prev = c;
                    }
                    _ => {}
                },
                _ => {}
            }
            c = self.cc_flink(c);
        }
    }
}

/// A CARDINAL difference read as an INTEGER.
fn int16(w: u32) -> i32 { w as u16 as i16 as i32 }
