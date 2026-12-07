//! DJumps: sizing and coding of jump instructions (the Dandelion/D* set).

use super::*;
use super::opparams::*;
use super::optable::mop::*;
use super::peepholeu::{cjump, pack_pair};

/// dMinMaxDStar[class][forward]: (min, max) bytes of a jump not yet bound.
mod jclass { pub const UNCONDITIONAL: usize = 0; pub const EQUAL: usize = 1; pub const BYTE: usize = 2; pub const RELATIONAL: usize = 3; pub const ENABLE: usize = 4; }
const D_MIN_MAX_DSTAR: [[(u32, u32); 2]; 5] = [
    [(2, 3), (1, 3)], // unconditional (backward, forward)
    [(2, 4), (1, 4)], // equal
    [(3, 4), (2, 4)], // byte
    [(2, 5), (2, 5)], // relational
    [(3, 3), (3, 3)], // enable
];

impl Compiler {
    /// BindJumpDStar: compute size of jump instruction(s). max and min are
    /// counts of the number of bytes between the jump and the label.
    pub fn p5_bind_jump_dstar(&mut self, min: i32, max: i32, c: JumpCCIndex) -> bool {
        let mut bindable = true;
        let t = self.cc_jtype(c);
        let mut js: u32 = 0;
        if t == jt::JUMP_C {
            // "bound" by OutBinary
            self.set_cc_fixedup(c, true);
            self.set_cc_completed(c, true);
            return true;
        }
        let (mut min, mut max) = (min, max);
        if !self.cc_forward(c) { max = -max; min = -min }
        let near = |x: i32| (-MAX_BB_JUMPS..=MAX_FB_JUMPS - 2).contains(&x);
        match t {
            jt::JUMP | jt::JUMP_A => {
                if min == max {
                    js = if (1..=MAX_FIA_JUMPS).contains(&min) { 1 } else if near(min) { 2 } else { 3 };
                } else if min >= 1 && max <= MAX_FIA_JUMPS { js = 1 }
                else if min > MAX_FIA_JUMPS && max <= MAX_FB_JUMPS - 2 { js = 2 }
                else if (-MAX_BB_JUMPS..=0).contains(&max) { js = 2 }
                else if !near(min) { js = 3 }
                else { bindable = false }
            }
            jt::JUMP_LIO | jt::JUMP_DESC => js = 3,
            jt::JUMP_CA => {
                if near(max) { js = 2 } else if !near(min) { js = 3 } else { bindable = false }
            }
            jt::BYTE_JUMP_N | jt::BYTE_JUMP_E => {
                let jp = self.cc_jparam(c);
                let near3 = |x: i32| (-MAX_BB_JUMPS..=MAX_FB_JUMPS - 3).contains(&x);
                if hb(jp) && min >= 2 && max <= 17 { js = 2 }
                else if near3(max) { js = 3 }
                else if !near3(min) { js = if hb(jp) { 5 } else { 6 } }
                else { bindable = false }
            }
            jt::ZJUMP_E | jt::ZJUMP_N => {
                if min >= 2 && max <= 3 { js = 1 }
                else if min > 3 && max <= MAX_FB_JUMPS - 2 { js = 2 }
                else if (-MAX_BB_JUMPS..2).contains(&max) { js = 2 }
                else if !near(min) { js = 4 }
                else { bindable = false }
            }
            _ => {
                if near(max) { js = 2 } else if !near(min) { js = 5 } else { bindable = false }
            }
        }
        if bindable { self.set_cc_fixedup(c, true); self.set_cc_jsize(c, js) }
        bindable
    }

    /// CodeJumpDStar: code all jump instruction(s). The parameter to a jump
    /// instruction is added to the byte pc of the first byte of the
    /// instruction; nbytes is the number of bytes between the jump and its
    /// label.
    pub fn p5_code_jump_dstar(&mut self, nbytes: i32, c: JumpCCIndex) {
        const REL_JUMP_OPS: [u32; 12] = [zJEB, zJNEB, zJLB, zJGEB, zJGB, zJLEB, zJULB, zJUGEB, zJUGB, zJULEB, zJZB, zJNZB];
        let l = self.cc_jsize(c);
        let forward = self.cc_forward(c);
        let mut j_dist: i32 = if !forward { -nbytes } else { nbytes + l as i32 };
        if l > 3 { j_dist = j_dist + 3 - l as i32 }
        let jd = (j_dist as u32) & 0xFFFF;
        self.p5.codeptr = c;
        let t = self.cc_jtype(c);
        match t {
            jt::JUMP | jt::JUMP_A | jt::JUMP_CA => match l {
                1 => self.p5_c0((zJn as i32 + j_dist - 2) as u32),
                2 => self.p5_c1(zJB, jd),
                _ => self.p5_c1w(zJW, jd),
            },
            jt::ZJUMP_E | jt::ZJUMP_N => {
                let ze = t == jt::ZJUMP_E;
                match l {
                    1 => self.p5_c0(((if ze { zJZn } else { zJNZn }) as i32 + j_dist - 3) as u32),
                    2 => self.p5_c1(if ze { zJZB } else { zJNZB }, jd),
                    _ => {
                        self.p5_c0(if ze { zJNZ4 } else { zJZ4 });
                        self.p5_c1w(zJW, jd);
                    }
                }
            }
            jt::BYTE_JUMP_E | jt::BYTE_JUMP_N => {
                let jp = self.cc_jparam(c);
                let (same_p, same_bb, other_p, other_bb) =
                    if t == jt::BYTE_JUMP_E { (zJEP, zJEBB, zJNEP, zJNEBB) } else { (zJNEP, zJNEBB, zJEP, zJEBB) };
                match l {
                    2 => self.p5_c1(same_p, pack_pair(jp, (j_dist - 4) as u32)),
                    3 => self.p5_c2(same_bb, jp, jd),
                    5 => { self.p5_c1(other_p, pack_pair(jp, 5 - 4)); self.p5_c1w(zJW, jd) }
                    6 => { self.p5_c2(other_bb, jp, 6); self.p5_c1w(zJW, jd) }
                    _ => self.p5_code_pass_inconsistency(),
                }
            }
            jt::JUMP_C => {}
            jt::JUMP_LIO | jt::JUMP_DESC => {} // later fixed up by OutBinary
            _ => match l {
                2 => self.p5_c1(REL_JUMP_OPS[t as usize], jd),
                _ => {
                    self.p5_c1(REL_JUMP_OPS[cjump(t) as usize], 5);
                    self.p5_c1w(zJW, jd);
                }
            },
        }
        self.set_cc_completed(c, true);
        self.set_cc_jsize(c, 0); // so it doesn't have to be ignored in ComputeJumpDistance
    }

    /// FillInPCEstimatesDStar.
    pub fn p5_fill_in_pc_estimates_dstar(&mut self) {
        let (mut min, mut max): (u32, u32) = (0, 0);
        let mut k = self.p5.fin.start_index;
        while k != CC_NULL {
            match self.cc_tag(k) {
                cct::CODE => {
                    let t = self.cc_isize(k);
                    min += t;
                    max += t;
                }
                cct::JUMP => if self.cc_jtype(k) != jt::JUMP_C {
                    let fwd = self.cc_forward(k);
                    if !self.cc_fixedup(k) {
                        let jt_ = self.cc_jtype(k);
                        let class = match jt_ {
                            jt::JUMP | jt::JUMP_A | jt::JUMP_CA => jclass::UNCONDITIONAL,
                            jt::JUMP_E | jt::JUMP_N | jt::ZJUMP_E | jt::ZJUMP_N => jclass::EQUAL,
                            jt::JUMP_ENABLE => jclass::ENABLE,
                            jt::BYTE_JUMP_N => jclass::BYTE,
                            _ => jclass::RELATIONAL,
                        };
                        let (d_min, mut d_max) = D_MIN_MAX_DSTAR[class][fwd as usize];
                        if jt_ == jt::BYTE_JUMP_N || jt_ == jt::BYTE_JUMP_E {
                            d_max += if hb(self.cc_jparam(k)) { 1 } else { 2 };
                        }
                        if !fwd { self.set_cc_jmin_pc(k, min); self.set_cc_jmax_pc(k, max) }
                        min += d_min;
                        max += d_max;
                        if fwd { self.set_cc_jmin_pc(k, min); self.set_cc_jmax_pc(k, max) }
                    } else if !self.cc_completed(k) {
                        let t = self.cc_jsize(k);
                        if !fwd { self.set_cc_jmin_pc(k, min); self.set_cc_jmax_pc(k, max) }
                        min += t;
                        max += t;
                        if fwd { self.set_cc_jmin_pc(k, min); self.set_cc_jmax_pc(k, max) }
                    }
                },
                cct::LABEL => { self.set_cc_lmin_pc(k, min); self.set_cc_lmax_pc(k, max) }
                _ => match self.cc_otag(k) {
                    ot::TABLE => { min += TABLE_CODE_BYTES; max += TABLE_CODE_BYTES }
                    ot::LOCAL_CALL => { min += 3; max += 3 }
                    _ => {}
                },
            }
            k = self.cc_flink(k);
        }
    }
}
