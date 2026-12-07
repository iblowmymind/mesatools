//! PeepholeQ: the peephole driver and passes 0, 3, 4, 5, 5a, 8, 9, 11, 13.

use super::*;
use super::opparams::*;
use super::optable::fop::*;
use super::peepholeu::*;

/// 16-bit CARDINAL arithmetic.
fn add16(a: u32, b: u32) -> u32 { a.wrapping_add(b) & 0xFFFF }
fn sub16(a: u32, b: u32) -> u32 { a.wrapping_sub(b) & 0xFFFF }
/// LOOPHOLE[w, INTEGER].
fn int(w: u32) -> i32 { w as u16 as i16 as i32 }
/// INTEGER[x]*INTEGER[y] > 0, with the 16-bit truncating multiply.
fn same_sign(x: u32, y: u32) -> bool { (int(x) as i16).wrapping_mul(int(y) as i16) > 0 }
fn in_byte(v: u32) -> bool { v <= 255 }

/// Log2: (TRUE, log) when i is a power of 2.
fn log2(i: u32) -> (bool, u32) {
    let mut i = i & 0xFFFF;
    if i == 0 { return (false, 0) }
    if i & (i - 1) != 0 { return (false, 0) }
    for shift in 0..16 {
        if i & 1 == 1 { return (true, shift) }
        i >>= 1;
    }
    unreachable!()
}

impl Compiler {
    fn p5pq_load_state(&mut self, state: &mut PeepState, can_slide: bool, ci: CCIndex) {
        if can_slide { self.p5_slide_peep_state2(state, ci) } else { *state = self.p5_init_parameters(ci, StateExtent::Abc) }
    }

    fn p5pq_is_code(&self, c: CCIndex) -> bool { self.cc_tag(c) == cct::CODE }

    /// PeepHole: run the peephole passes over the code list starting at s.
    pub fn p5_peep_hole(&mut self, s: CCIndex) {
        self.p5.peep.start = s;
        self.p5_set_real_inst(false);
        self.p5_peep0(); // remove POPs by modifying previous instruction
        self.p5_peep1(); // expand families
        self.p5_peep2(); // discover short magic
        self.p5_peep5(); // discover long magic
        self.p5_peep3(); // discover doubles (shouldn't uncover any long magic)
        self.p5_peep4(); // long arithmetic: INC and DEC, MUL to SHIFT etc
        self.p5_peep5a(); // constructor stuff
        self.p5_peep3(); // discover doubles again (5a may have uncovered some)
        self.p5_peep6(); // sprinkle single DUPs
        self.p5_peep7(); // sprinkle double DUPs
        self.p5_peep8(); // PUTs and PUSHs, RF and WF to RSTR and WSTR
        self.p5_peep9(); // long PUTs and PUSHs
        self.p5_peep10(); // expand unimplemented magic
        self.p5_peep11(); // short arithmetic: INC and DEC, MUL to SHIFT etc
        self.p5_peep13(); // find special jumps
        self.p5_set_real_inst(true);
        let start = self.p5.peep.start;
        self.p5_peep_z(start);
    }

    /// BackupCP: back up codeptr n stack positions.
    fn p5pq_backup_cp(&mut self, n: i32) -> i32 {
        let mut n = n;
        let mut cc = self.p5.codeptr;
        loop {
            cc = self.cc_blink(cc);
            if cc == CC_NULL || n == 0 { break }
            match self.cc_tag(cc) {
                cct::CODE => {
                    if self.cc_realinst(cc) { break }
                    let inst = self.cc_inst(cc);
                    if matches!(inst, qEFC | qLFC | qSFC | qKFCB | qRET | qPO | qPI | qXE | qXF | qDSK) { break }
                    let net_effect = p5_push_effect(inst) as i32 - p5_pop_effect(inst) as i32;
                    if n < net_effect { break }
                    n -= net_effect;
                }
                cct::OTHER => if matches!(self.cc_otag(cc), ot::TABLE | ot::LOCAL_CALL) { break },
                _ => break,
            }
        }
        self.p5.codeptr = cc;
        n
    }

    /// InsertPOP: insert (or simulate) a POP of the word at tos-n.
    fn p5pq_insert_pop(&mut self, n: i32) {
        let save_code_ptr = self.p5.codeptr;
        let n = self.p5pq_backup_cp(n);
        match n {
            0 => self.p5_c0(qDIS),
            1 => { self.p5_c0(qEXCH); self.p5_c0(qDIS) }
            2 => { self.p5_c0(qDIS); self.p5_c0(qEXCH); self.p5_c0(qREC); self.p5_c0(qEXCH); self.p5_c0(qDIS) }
            3 => {
                self.p5_c0(qDIS); self.p5_c0(qDIS); self.p5_c0(qEXCH); self.p5_c0(qREC); self.p5_c0(qEXCH);
                self.p5_c0(qREC); self.p5_c0(qEXCH); self.p5_c0(qDIS);
            }
            _ => self.p5_code_pass_inconsistency(),
        }
        self.p5.codeptr = save_code_ptr;
    }

    /// Peep0: remove POPs by modifying previous instruction.
    pub fn p5_peep0(&mut self) {
        let mut changed = true;
        while changed {
            let mut next = self.p5.peep.start;
            changed = false;
            while next != CC_NULL {
                let ci = next;
                next = self.p5_next_interesting(ci);
                if self.p5pq_is_code(ci) && !self.cc_realinst(ci) {
                    match self.cc_inst(ci) {
                        qDIS => changed = changed || self.p5_remove_this_pop(ci),
                        qDIS2 => {
                            self.set_cc_inst(ci, qDIS);
                            self.p5.codeptr = ci;
                            self.p5_c0(qDIS);
                            next = self.p5.codeptr;
                            changed = changed || self.p5_remove_this_pop(ci);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    /// RemoveThisPop: remove POP by modifying previous instruction, if possible.
    pub fn p5_remove_this_pop(&mut self, ci: CCIndex) -> bool {
        let mut did_this_time = false;
        if !self.p5pq_is_code(ci) { return false }
        let state = self.p5_init_parameters(ci, StateExtent::Abc);
        let (a, b, c) = (state.a.index, state.b.index, state.c.index);
        if state.c.inst != qDIS { return false }
        if p5pq_popable(state.b.inst) {
            self.p5_delete_cell(b);
            self.p5_delete_cell(c);
            return true;
        }
        match state.b.inst {
            qR | qRF | qNEG | qDBS | qINC | qDEC => {
                self.p5_delete_cell(b);
                // the blink may be popable now
                self.p5_remove_this_pop(c);
                did_this_time = true;
            }
            qRSTR | qADD | qSUB | qMUL | qAMUL | qUDIV | qSDIV | qAND | qIOR | qXOR | qSHIFT | qRL | qRLF => {
                self.p5_delete_cell(b);
                self.p5.codeptr = self.cc_blink(c);
                self.p5_c0(qDIS);
                let np = self.p5.codeptr;
                self.p5_remove_this_pop(np);
                self.p5_remove_this_pop(c);
            }
            qDADD => if p5pq_popable(state.a.inst) {
                self.p5_delete2(a, b);
                self.p5pq_insert_pop(1);
                self.p5_c0(qADD);
                self.p5_delete_cell(c);
                did_this_time = true;
            },
            qLGD | qLLD | qLID | qRD | qRDL | qRGDI | qRGDIL | qRKDI | qRLDI | qRLDIL => {
                let single = match state.b.inst {
                    qLGD => qLG, qLLD => qLL, qLID => qLI, qRD => qR, qRDL => qRL,
                    qRGDI => qRGI, qRGDIL => qRGIL, qRKDI => qRKI, qRLDI => qRLI, _ => qRLIL,
                };
                self.set_cc_inst(b, single);
                self.p5_delete_cell(c);
                did_this_time = true;
            }
            qDI | qEI => { self.p5_commute_cells(b, c); did_this_time = true }
            qEXCH => if p5pq_is_load(state.a.inst) {
                self.p5_delete2(b, c);
                self.p5.codeptr = self.cc_blink(a);
                self.p5_c0(qDIS);
                let cp = self.p5.codeptr;
                self.p5_remove_this_pop(cp);
                did_this_time = true;
            } else {
                self.set_cc_inst(c, qEXDIS);
                self.p5_delete_cell(b);
                did_this_time = true;
            },
            _ => {}
        }
        did_this_time
    }

    /// Peep5: discover long magic.
    pub fn p5_peep5(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c, bp, cp) = (state.b.index, state.c.index, state.b.p, state.c.p);
            // (local op, global op, field)
            let ops = match state.c.inst {
                qRL => (qRLIL, qRGIL, false),
                qWL => (qWLIL, qWGIL, false),
                qRDL => (qRLDIL, qRGDIL, false),
                qWDL => (qWLDIL, qWGDIL, false),
                qRLF => (qRLILF, qRGILF, true),
                qWLF => (qWLILF, qWGILF, true),
                _ => { can_slide = true; continue }
            };
            // IF cP[1] IN HB THEN SELECT ...: no ELSE
            if !hb(cp[1]) { continue }
            let op = match state.b.inst {
                qLLD => if local_hb(bp[1]) { ops.0 } else { can_slide = true; continue },
                qLGD => if global_hb(bp[1]) { ops.1 } else { can_slide = true; continue },
                _ => { can_slide = true; continue }
            };
            if ops.2 { self.p5_c3(op, bp[1], cp[1], cp[2]) } else { self.p5_c2(op, bp[1], cp[1]) }
            self.p5_delete2(b, c);
        }
    }

    /// The qPSF/qWSF and qPSLF/qWSLF arms of Peep5a: merge two field stores
    /// of constants into one. Some(slide) is the GO TO slide exit, None the
    /// fall-through without a change.
    fn p5pq_merge_fields(&mut self, st: &ConsPeepState, first: Byte, whole: Byte) -> Option<bool> {
        let (a, b, c, d) = (st.a, st.b, st.c, st.d);
        if !(c.inst == qLI && b.inst == first && a.inst == qLI) { return None }
        let new_op = if d.inst == first { whole } else if whole == qPS { qWS } else { qWSL };
        if b.p[1] != d.p[1] { return Some(true) }
        let (p1, s1) = unpack_fd(b.p[2]);
        let (p2, s2) = unpack_fd(d.p[2]);
        if p1 + s1 != p2 { return Some(true) }
        let mask = if s2 >= 16 { 0xFFFF } else { (1u32 << s2) - 1 };
        let v = add16(super::varutils::bitshift(a.p[1], s2 as i32), c.p[1] & mask);
        if p1 == 0 && s1 + s2 == 16 {
            self.p5_c1(new_op, d.p[1]);
            self.p5_delete3(a.index, b.index, d.index);
        } else {
            let fd = ((p1 & 0xF) << 4) | ((s1 + s2 - 1) & 0xF);
            self.set_cc_param(d.index, 2, fd);
            self.p5_delete2(a.index, b.index);
        }
        self.set_cc_param(c.index, 1, v);
        Some(false)
    }

    /// Peep5a: constructor stuff.
    pub fn p5_peep5a(&mut self) {
        let mut state = NULL_CONS_STATE;
        let mut did_something = true;
        let mut can_slide = false;
        while did_something {
            let mut next = self.p5.peep.start;
            did_something = false;
            while next != CC_NULL {
                let di = next;
                next = self.p5_next_interesting(di);
                if !self.p5pq_is_code(di) { can_slide = false; continue }
                if can_slide { self.p5_slide_cons_state(&mut state, di) } else { state = self.p5_init_cons_state(di) }
                let (a, b, c, d) = (state.a, state.b, state.c, state.d);
                let changed = |s: &mut Compiler, ok: bool, new_op: Byte| -> bool {
                    if ok {
                        s.set_cc_inst(d.index, new_op);
                        s.set_cc_param(d.index, 1, b.p[1]);
                        s.p5_delete_cell(b.index);
                    }
                    ok
                };
                match d.inst {
                    qPSF | qWSF => match self.p5pq_merge_fields(&state, qPSF, qPS) {
                        Some(true) => can_slide = true,
                        Some(false) => { did_something = true; can_slide = false }
                        None => {}
                    },
                    qPSLF | qWSLF => match self.p5pq_merge_fields(&state, qPSLF, qPSL) {
                        Some(true) => can_slide = true,
                        Some(false) => { did_something = true; can_slide = false }
                        None => {}
                    },
                    qPS | qWS => {
                        let new_op = if d.inst == qPS { qPSD } else { qWSD };
                        let ok = self.p5_load_inst(c.index) && b.inst == qPS && self.p5_load_inst(a.index)
                            && add16(b.p[1], 1) == d.p[1];
                        if changed(self, ok, new_op) { did_something = true; can_slide = false } else { can_slide = true }
                    }
                    qPSL | qWSL => {
                        let new_op = if d.inst == qPSL { qPSDL } else { qWSDL };
                        let ok = self.p5_load_inst(c.index) && b.inst == qPSL && self.p5_load_inst(a.index)
                            && add16(b.p[1], 1) == d.p[1];
                        if changed(self, ok, new_op) { did_something = true; can_slide = false } else { can_slide = true }
                    }
                    // there have been at least three subtle bugs here, comment it out
                    // for now (latest was SL0, RLI01, SL1)
                    qSL => {
                        let ok = self.p5_load_inst(c.index) && b.inst == qSL && self.p5_load_inst(a.index)
                            && add16(b.p[1], 1) == d.p[1]
                            && !self.p5pq_local_conflict(c.index, b.p[1])
                            && !self.p5_next_is_push(d.index);
                        if changed(self, ok, qSLD) { did_something = true; can_slide = false } else { can_slide = true }
                    }
                    qSG => {
                        let ok = self.p5_load_inst(c.index) && b.inst == qSG && self.p5_load_inst(a.index)
                            && add16(b.p[1], 1) == d.p[1]
                            && !self.p5pq_global_conflict(c.index, b.p[1])
                            && !self.p5_next_is_push(d.index);
                        if changed(self, ok, qSGD) { did_something = true; can_slide = false } else { can_slide = true }
                    }
                    _ => can_slide = true,
                }
            }
        }
    }

    /// LocalConflict: does the instruction at cb[c] use the value of local at l?
    fn p5pq_local_conflict(&self, c: CCIndex, l: u32) -> bool {
        if !self.p5pq_is_code(c) { return false }
        let p1 = self.cc_param(c, 1);
        match self.cc_inst(c) {
            qAL0IB => l == 0,
            qLL => l == p1,
            qRLI | qRLIF => l == p1,
            qRLIL | qRLILF => l >= p1 && l <= p1 + 1,
            _ => false,
        }
    }

    /// GlobalConflict: does the instruction at cb[c] use the value of global at g?
    fn p5pq_global_conflict(&self, c: CCIndex, g: u32) -> bool {
        if !self.p5pq_is_code(c) { return false }
        let p1 = self.cc_param(c, 1);
        match self.cc_inst(c) {
            qLG => g == p1,
            qRGI | qRGIF => g == p1,
            qRGIL | qRGILF => g >= p1 && g <= p1 + 1,
            _ => false,
        }
    }

    /// Peep8: PUTs and PUSHs, RF and WF to RSTR and WSTR.
    pub fn p5_peep8(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c, bi, bp, cp) = (state.b.index, state.c.index, state.b.inst, state.b.p, state.c.p);
            let rec = |s: &mut Compiler| { s.p5.codeptr = b; s.p5_c0(qREC); s.p5_delete_cell(c) };
            let slide = match state.c.inst {
                qLL => if bi == qSL && in_byte(cp[1]) && cp[1] == bp[1] { self.set_cc_inst(b, qPL); self.p5_delete_cell(c); false }
                    else if bi == qSLD && cp[1] == bp[1] { rec(self); false }
                    else { true },
                qREC => match bi {
                    qSL => { if in_byte(bp[1]) { self.set_cc_inst(b, qPL); self.p5_delete_cell(c) } false }
                    qREC => { self.set_cc_inst(b, qREC2); self.p5_delete_cell(c); false }
                    _ => true,
                },
                qLG => if (bi == qSG || bi == qSGD) && cp[1] == bp[1] { rec(self); false } else { true },
                qRLI => if (bi == qWLI || bi == qWLDI) && cp[1] == bp[1] && cp[2] == bp[2] { rec(self); false } else { true },
                qRLIL => if (bi == qWLIL || bi == qWLDIL) && cp[1] == bp[1] && cp[2] == bp[2] { rec(self); false } else { true },
                qRF | qWF | qRLF | qWLF => {
                    let (position, size) = unpack_fd(cp[2]);
                    if size == 8 && cp[1] <= 255 / 2 && (position == 0 || position == 8) {
                        self.p5_load_constant(0);
                        let op = match state.c.inst { qRF => qRSTR, qWF => qWSTR, qRLF => qRSTRL, _ => qWSTRL };
                        self.p5_c1(op, cp[1] * 2 + position / 8);
                        self.p5_delete_cell(c);
                        false
                    } else { true }
                }
                _ => true,
            };
            if slide { can_slide = true }
        }
    }

    /// Peep9: long PUTs and PUSHs.
    pub fn p5_peep9(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (a, b, c, bi, ap, bp, cp) = (state.a.index, state.b.index, state.c.index, state.b.inst, state.a.p, state.b.p, state.c.p);
            let rec2 = |s: &mut Compiler| { s.p5.codeptr = b; s.p5_c0(qREC2); s.p5_delete_cell(c) };
            let put = |s: &mut Compiler, op: Byte| { s.set_cc_inst(b, op); s.p5_delete_cell(c) };
            let slide = match state.c.inst {
                qLL => if bi == qPL && cp[1] == add16(bp[1], 1) && state.a.inst == qSL && ap[1] == cp[1] {
                    self.set_cc_inst(b, qPLD); self.p5_delete2(a, c); false
                } else { true },
                qLLD => if bi == qSLD && in_byte(cp[1]) && cp[1] == bp[1] { put(self, qPLD); false } else { true },
                qREC2 => match bi {
                    qSLD => { if in_byte(bp[1]) { put(self, qPLD) } false }
                    qWSL => { put(self, qPSL); false }
                    qWSDL => { put(self, qPSDL); false }
                    qWSLF => { put(self, qPSLF); false }
                    _ => true,
                },
                qLGD => if bi == qSGD && cp[1] == bp[1] { rec2(self); false } else { true },
                qRLDI => if bi == qWLDI && cp[1] == bp[1] && cp[2] == bp[2] { rec2(self); false } else { true },
                qRLDIL => if bi == qWLDIL && cp[1] == bp[1] && cp[2] == bp[2] { rec2(self); false } else { true },
                _ => true,
            };
            if slide { can_slide = true }
        }
    }

    /// Peep3: discover doubles.
    pub fn p5_peep3(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c, bi, bp, cp) = (state.b.index, state.c.index, state.b.inst, state.b.p, state.c.p);
            let ci_ = state.c.inst;
            // loads: b becomes the double, c goes; stores: c becomes the double, b goes
            let load = |s: &mut Compiler, op: Byte| { s.set_cc_inst(b, op); s.p5_delete_cell(c) };
            let store = |s: &mut Compiler, op: Byte| { s.set_cc_inst(c, op); s.p5_delete_cell(b) };
            let slide = match ci_ {
                qLL => if bi == qLL && cp[1] == add16(bp[1], 1) { load(self, qLLD); false } else { true },
                qSL => if bi == qSL && cp[1] == sub16(bp[1], 1) { store(self, qSLD); false } else { true },
                qLG => if bi == qLG && cp[1] == add16(bp[1], 1) { load(self, qLGD); false } else { true },
                qSG => if bi == qSG && cp[1] == sub16(bp[1], 1) { store(self, qSGD); false } else { true },
                qRLI | qRGI | qRLIL | qRGIL | qRKI => {
                    if bi == ci_ && cp[1] == bp[1] && cp[2] == add16(bp[2], 1) {
                        let op = match ci_ { qRLI => qRLDI, qRGI => qRGDI, qRLIL => qRLDIL, qRGIL => qRGDIL, _ => qRKDI };
                        load(self, op);
                        false
                    } else { true }
                }
                qWLI | qWGI | qWLIL | qWGIL => {
                    if bi == ci_ && cp[1] == bp[1] && add16(cp[2], 1) == bp[2] {
                        let op = match ci_ { qWLI => qWLDI, qWGI => qWGDI, qWLIL => qWLDIL, _ => qWGDIL };
                        store(self, op);
                        false
                    } else { true }
                }
                qDIS => if bi == qDIS { load(self, qDIS2); false } else { true },
                _ => true,
            };
            if slide { can_slide = true }
        }
    }

    /// CommuteCells: move a to after b (there could be a "source other
    /// CCItem" between).
    pub fn p5_commute_cells(&mut self, a: CCIndex, b: CCIndex) {
        let a_prev = self.cc_blink(a); // never Null
        let a_next = self.cc_flink(a); // probably b
        let b_next = self.cc_flink(b);
        self.set_cc_flink(a_prev, a_next);
        self.set_cc_blink(a_next, a_prev);
        self.set_cc_flink(b, a);
        self.set_cc_blink(a, b);
        self.set_cc_flink(a, b_next);
        if b_next != CC_NULL { self.set_cc_blink(b_next, a) }
    }

    /// Peep11: short arithmetic: INC and DEC, MUL to SHIFT etc.
    pub fn p5_peep11(&mut self) {
        let mut next = self.p5.peep.start;
        let mut can_slide = false;
        let mut state = NULL_STATE;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (a, b, c) = (state.a.index, state.b.index, state.c.index);
            let (ai, bi) = (state.a.inst, state.b.inst);
            let ap = state.a.p;
            // D2: Delete2[b, c]; IF negate THEN C0[qNEG]
            let d2 = |s: &mut Compiler, negate: bool| { s.p5_delete2(b, c); if negate { s.p5_c0(qNEG) } };
            let slide = match state.c.inst {
                qADD => if bi == qLI {
                    let mut done = false;
                    match ai {
                        qLL => if ap[1] == LOCAL_BASE && in_byte(state.b.p[1]) {
                            self.p5_c1(qAL0IB, state.b.p[1]);
                            self.p5_delete3(a, b, c);
                            done = true;
                        },
                        qGA | qLA | qLI => {
                            let v = add16(self.cc_param(a, 1), state.b.p[1]);
                            self.set_cc_param(a, 1, v);
                            self.p5_delete2(b, c);
                            done = true;
                        }
                        qADD => {
                            let z = self.cc_blink(a);
                            if z != CC_NULL && self.p5pq_is_code(z) && !self.cc_realinst(z) && self.cc_inst(z) == qLI {
                                state.b.p[1] = add16(state.b.p[1], self.cc_param(z, 1));
                                self.set_cc_param(b, 1, state.b.p[1]);
                                self.p5_delete2(z, a);
                            }
                        }
                        qADDSB => {
                            state.b.p[1] = add16(state.b.p[1], ap[1]);
                            self.set_cc_param(b, 1, state.b.p[1]);
                            self.p5_delete_cell(a);
                        }
                        qINC => {
                            state.b.p[1] = add16(state.b.p[1], 1);
                            self.set_cc_param(b, 1, state.b.p[1]);
                            self.p5_delete_cell(a);
                        }
                        qDEC => {
                            state.b.p[1] = sub16(state.b.p[1], 1);
                            self.set_cc_param(b, 1, state.b.p[1]);
                            self.p5_delete_cell(a);
                        }
                        _ => {}
                    }
                    if done { false } else {
                        match int(state.b.p[1]) {
                            0 => { self.p5_delete2(b, c); false }
                            1 => { self.set_cc_inst(c, qINC); self.p5_delete_cell(b); false }
                            -1 => { self.set_cc_inst(c, qDEC); self.p5_delete_cell(b); false }
                            v if (-128..128).contains(&v) => { self.p5_c1(qADDSB, state.b.p[1]); self.p5_delete2(b, c); false }
                            _ => true,
                        }
                    }
                } else if bi == qNEG { self.set_cc_inst(c, qSUB); self.p5_delete_cell(b); false } else { true },
                qSUB => if bi == qLI {
                    let bp1 = state.b.p[1];
                    match int(bp1) {
                        0 => { self.p5_delete2(b, c); false }
                        1 => { self.set_cc_inst(c, qDEC); self.p5_delete_cell(b); false }
                        -1 => { self.set_cc_inst(c, qINC); self.p5_delete_cell(b); false }
                        v if v > -128 && v <= 128 => { self.p5_c1(qADDSB, (-v) as u32 & 0xFFFF); self.p5_delete2(b, c); false }
                        _ => true,
                    }
                } else if bi == qNEG { self.set_cc_inst(c, qADD); self.p5_delete_cell(b); false } else { true },
                qSHIFT => if bi == qLI {
                    let bp1 = state.b.p[1];
                    match int(bp1) {
                        1 => {
                            if ai == qSHIFTSB && ap[1] > 0 {
                                self.set_cc_param(a, 1, add16(ap[1], bp1));
                                self.p5_delete2(b, c);
                            } else { self.set_cc_inst(c, qDBL); self.p5_delete_cell(b) }
                            false
                        }
                        0 => { self.p5_delete2(b, c); false }
                        v if (-128..128).contains(&v) => {
                            if ai == qSHIFTSB && same_sign(ap[1], bp1) {
                                self.set_cc_param(a, 1, add16(ap[1], bp1));
                                self.p5_delete2(b, c);
                            } else {
                                self.p5_c1(qSHIFTSB, bp1);
                                self.p5_delete2(b, c);
                            }
                            false
                        }
                        _ => true,
                    }
                } else { true },
                qSHIFTSB => if bi == qSHIFTSB && same_sign(state.b.p[1], state.c.p[1]) {
                    self.set_cc_param(c, 1, add16(state.b.p[1], state.c.p[1]));
                    self.p5_delete_cell(b);
                    false
                } else { true },
                qMUL => {
                    if bi == qLI {
                        let mut negate = false;
                        if int(state.b.p[1]) < 0 { negate = true; state.b.p[1] = (-int(state.b.p[1])) as u32 & 0xFFFF }
                        let c0s: &[Byte] = match state.b.p[1] {
                            1 => &[],
                            2 => &[qDBL],
                            3 => &[qTRPL],
                            4 => &[qDBL, qDBL],
                            5 => &[qDUP, qDBL, qDBL, qADD],
                            6 => &[qDBL, qTRPL],
                            7 => &[qDUP, qDBL, qTRPL, qADD],
                            9 => &[qTRPL, qTRPL],
                            10 => &[qDUP, qTRPL, qTRPL, qADD],
                            _ => &[qNULL],
                        };
                        if c0s == [qNULL] {
                            let (power_of2, log) = log2(state.b.p[1]);
                            if power_of2 { self.p5_c1(qSHIFTSB, log); d2(self, negate); false } else { true }
                        } else {
                            for &op in c0s { self.p5_c0(op) }
                            d2(self, negate);
                            false
                        }
                    } else { false }
                }
                qUDIV => {
                    if bi == qLI && !self.p5_next_is_push(c) {
                        let (power_of2, log) = log2(state.b.p[1]);
                        if power_of2 { self.p5_c1(qSHIFTSB, (-(log as i32)) as u32 & 0xFFFF); d2(self, false); false } else { true }
                    } else { false }
                }
                qDIS => if bi == qEXCH { self.set_cc_inst(c, qEXDIS); self.p5_delete_cell(b); false } else { true },
                _ => true,
            };
            if slide { can_slide = true }
        }
    }

    /// Peep4: long arithmetic: INC and DEC, MUL to SHIFT etc.
    pub fn p5_peep4(&mut self) {
        let mut next = self.p5.peep.start;
        let mut can_slide = false;
        let mut state = NULL_STATE;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if !self.p5pq_is_code(ci) { can_slide = false; continue }
            self.p5pq_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (a, b, c) = (state.a.index, state.b.index, state.c.index);
            let (ai, bi, ap, bp) = (state.a.inst, state.b.inst, state.a.p, state.b.p);
            let d3 = |s: &mut Compiler| s.p5_delete3(a, b, c);
            let slide = match state.c.inst {
                qDADD => if bi == qLI && bp[1] == 0 {
                    if ai == qLI && ap[1] == 0 { d3(self) }
                    else if ai == qLI && ap[1] == 1 { self.set_cc_inst(c, qDINC); self.p5_delete2(a, b) }
                    else { self.set_cc_inst(c, qADC); self.p5_delete_cell(b) }
                    false
                } else if self.p5_dbl_load_inst(b) && ai == qLI && ap[1] == 0 {
                    self.set_cc_inst(c, qACD); self.p5_delete_cell(a); false
                } else if bi == qLID && bp[1] == 0 { d3(self); false }
                else if bi == qLID && ai == qLGA {
                    let v = add16(self.cc_param(a, 1), bp[1]);
                    self.set_cc_param(a, 1, v);
                    self.p5_delete2(b, c);
                    false
                } else if bi == qLGA && ai == qLID {
                    let v = add16(self.cc_param(b, 1), ap[1]);
                    self.set_cc_param(b, 1, v);
                    self.p5_delete2(b, c);
                    false
                } else { true },
                qDSUB => if bi == qLI && bp[1] == 0 && ai == qLI && ap[1] == 0 { d3(self); false }
                    else if bi == qLID && bp[1] == 0 { d3(self); false }
                    else { true },
                qADC => if bi == qLI {
                    match bp[1] {
                        1 => { self.set_cc_inst(c, qDINC); self.p5_delete_cell(b); false }
                        0 => { d3(self); false }
                        _ => if ai == qLGA {
                            let v = add16(self.cc_param(a, 1), bp[1]);
                            self.set_cc_param(a, 1, v);
                            self.p5_delete2(b, c);
                            false
                        } else { true },
                    }
                } else { true },
                qREC => {
                    if bi == qAMUL && ai == qLI {
                        let n = match ap[1] { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 4 };
                        if n == 4 { true } else {
                            if n > 0 { self.p5_c1(qLI, 0) }
                            for _ in 0..n { self.p5_c0(qDDBL) }
                            d3(self);
                            false
                        }
                    } else { false }
                }
                qDUDIV => {
                    if bi == qLI && bp[1] == 0 && ai == qLI {
                        let (power_of2, log) = log2(ap[1]);
                        if power_of2 {
                            self.p5_c1(qLI, (-(log as i32)) as u32 & 0xFFFF);
                            self.p5_c0(qDSHIFT);
                            d3(self);
                            false
                        } else { true }
                    } else { false }
                }
                qDMUL => {
                    if bi == qLI && bp[1] == 0 && ai == qLI {
                        let c0s: &[Byte] = match ap[1] {
                            1 => &[],
                            2 => &[qDDBL],
                            3 => &[qDDUP, qDDBL, qDADD],
                            4 => &[qDDBL, qDDBL],
                            5 => &[qDDUP, qDDBL, qDDBL, qDADD],
                            6 => &[qDDBL, qDDUP, qDDBL, qDADD],
                            8 => &[qDDBL, qDDBL, qDDBL],
                            _ => &[qNULL],
                        };
                        if c0s == [qNULL] {
                            let (power_of2, log) = log2(ap[1]);
                            if power_of2 {
                                self.p5_c1(qLI, log);
                                self.p5_c0(qDSHIFT);
                                d3(self);
                                false
                            } else { true }
                        } else {
                            for &op in c0s { self.p5_c0(op) }
                            d3(self);
                            false
                        }
                    } else { false }
                }
                _ => true,
            };
            if slide { can_slide = true }
        }
    }

    /// Peep13: find special jumps.
    pub fn p5_peep13(&mut self) {
        let mut next = self.p5.peep.start;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if self.cc_tag(ci) != cct::JUMP { continue }
            let js = self.p5_init_jparameters_bc(ci);
            let (b, bi, bp1) = (js.b, js.b_inst, js.b_p[1]);
            match self.cc_jtype(ci) {
                t @ (jt::JUMP_E | jt::JUMP_N) => if bi == qLI {
                    let (z, byte) = if t == jt::JUMP_E { (jt::ZJUMP_E, jt::BYTE_JUMP_E) } else { (jt::ZJUMP_N, jt::BYTE_JUMP_N) };
                    if bp1 == 0 { self.set_cc_jtype(ci, z); self.p5_delete_cell(b) }
                    else if bp1 < 256 { self.set_cc_jtype(ci, byte); self.set_cc_jparam(ci, bp1); self.p5_delete_cell(b) }
                },
                jt::UJUMP_GE => if bi == qLI && bp1 == 0 { self.set_cc_jtype(ci, jt::ZJUMP_N); self.p5_delete_cell(b) },
                _ => {}
            }
        }
    }
}

/// Popable: a one-word push with no pops (or DUP).
fn p5pq_popable(inst: Byte) -> bool {
    inst != qNULL && (p5_pop_effect(inst) == 0 && p5_push_effect(inst) == 1 || inst == qDUP)
}

/// IsLoad: a one-word push with no pops, other than REC.
fn p5pq_is_load(inst: Byte) -> bool {
    inst != qNULL && inst != qREC && (p5_pop_effect(inst) == 0 && p5_push_effect(inst) == 1)
}

