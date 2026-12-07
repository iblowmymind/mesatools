//! PeepholeA: peephole passes 1, 2, 6, 7 and 10.

use super::*;
use super::opparams::*;
use super::optable::fop::*;
use super::peepholeu::*;

fn ri(r: usize, g: usize, s: usize, a: usize) -> bool { RI_IMPLEMENTED[r][g][s][a] }

impl Compiler {
    fn p5pa_load_state(&mut self, state: &mut PeepState, can_slide: bool, ci: CCIndex) {
        if can_slide { self.p5_slide_peep_state2(state, ci) } else { *state = self.p5_init_parameters(ci, StateExtent::Abc) }
    }

    /// Peep2: discover short magic.
    pub fn p5_peep2(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if self.cc_tag(ci) != cct::CODE { can_slide = false; continue }
            self.p5pa_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c) = (state.b.index, state.c.index);
            let (bp, cp) = (state.b.p, state.c.p);
            let st = state;
            let pair = |c: &mut Compiler, lop: Byte, gop: Byte, lok: bool, three: bool| c.p5pa_pair(&st, lop, gop, lok, three);
            // IF cP[1] IN HB THEN SELECT bInst ... : with no ELSE, a cP[1]
            // outside HB leaves canSlide FALSE.
            let magic = matches!(state.c.inst, qR | qRL | qW | qRD | qRDL | qWD | qRF | qWF);
            if magic && !hb(cp[1]) { continue }
            let done = match state.c.inst {
                qR => pair(self, qRLI, qRGI, true, false),
                qRL => state.b.inst == qLLK && cp[1] == 0 && { self.p5_c1(qRKI, bp[1]); self.p5_delete2(b, c); true },
                qW => pair(self, qWLI, qWGI, true, false),
                qRD => pair(self, qRLDI, qRGDI, true, false),
                qRDL => state.b.inst == qLLK && cp[1] == 0 && { self.p5_c1(qRKDI, bp[1]); self.p5_delete2(b, c); true },
                qWD => pair(self, qWLDI, qWGDI, true, false),
                qRF => pair(self, qRLIF, qRGIF, true, true),
                qWF => pair(self, qWLIF, qWGIF, ri(rw::WRITE, gl::LOCAL, sl::SHORT, amount::FIELD), true),
                _ => false,
            };
            if !done { can_slide = true }
        }
    }

    /// The qLL/qLG cases of Peep2: a short-magic family member from b, c.
    fn p5pa_pair(&mut self, st: &PeepState, lop: Byte, gop: Byte, lok: bool, three: bool) -> bool {
        let (bp, cp) = (st.b.p, st.c.p);
        let op = match st.b.inst {
            qLL if lok && local_hb(bp[1]) => lop,
            qLG if global_hb(bp[1]) => gop,
            _ => return false,
        };
        if three { self.p5_c3(op, bp[1], cp[1], cp[2]) } else { self.p5_c2(op, bp[1], cp[1]) }
        self.p5_delete2(st.b.index, st.c.index);
        true
    }

    /// Peep6: sprinkle single DUPs (replace load,load with load,DUP).
    pub fn p5_peep6(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if self.cc_tag(ci) != cct::CODE { can_slide = false; continue }
            self.p5pa_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c) = (state.b.index, state.c.index);
            let (bi, bp, cp) = (state.b.inst, state.b.p, state.c.p);
            let ci_ = state.c.inst;
            match ci_ {
                qLI => if bi == ci_ && cp[1] == bp[1] {
                    if cp[1] == 0 { self.p5_c1(qLID, 0); self.p5_delete2(b, c) } else { self.p5_c0(qDUP); self.p5_delete_cell(c) }
                } else { can_slide = true },
                qLP => if bi == qLI && bp[1] == 0 { self.p5_c1(qLID, 0); self.p5_delete2(b, c) } else { can_slide = true },
                qLL | qLG | qLA => if bi == ci_ && cp[1] == bp[1] { self.p5_c0(qDUP); self.p5_delete_cell(c) } else { can_slide = true },
                qRLI | qRGI | qRLIL | qRGIL | qRKI => if bi == ci_ && cp[1] == bp[1] && cp[2] == bp[2] { self.p5_c0(qDUP); self.p5_delete_cell(c) } else { can_slide = true },
                qRLIF | qRLILF => if bi == ci_ && cp[1] == bp[1] && cp[2] == bp[2] && cp[3] == bp[3] { self.p5_c0(qDUP); self.p5_delete_cell(c) } else { can_slide = true },
                _ => can_slide = true,
            }
        }
    }

    /// Peep7: sprinkle double DUPs (replace load,load with load,DDUP).
    pub fn p5_peep7(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if self.cc_tag(ci) != cct::CODE { can_slide = false; continue }
            self.p5pa_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (c, bi, bp, cp, ci_) = (state.c.index, state.b.inst, state.b.p, state.c.p, state.c.inst);
            match ci_ {
                qLLD | qLGD | qLLK | qLGA => if bi == ci_ && cp[1] == bp[1] { self.p5_c0(qDDUP); self.p5_delete_cell(c) },
                qRLDI | qRLDIL | qRKDI => if bi == ci_ && cp[1] == bp[1] && cp[2] == bp[2] { self.p5_c0(qDDUP); self.p5_delete_cell(c) },
                _ => can_slide = true,
            }
        }
    }

    /// Peep10: expand families (out-of-range families).
    pub fn p5_peep10(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            if self.cc_tag(ci) != cct::CODE { can_slide = false; continue }
            self.p5pa_load_state(&mut state, can_slide, ci);
            can_slide = false;
            let (b, c, bi, bp, cp) = (state.b.index, state.c.index, state.b.inst, state.b.p, state.c.p);
            let load_local = |s: &mut Compiler| {
                match bi {
                    qSL => if bp[1] == cp[1] { s.set_cc_inst(b, qPL); return },
                    qLL => if bp[1] == cp[1] { s.p5_c0(qDUP); return },
                    _ => {}
                }
                s.p5_c1(qLL, cp[1]);
            };
            let load_global = |s: &mut Compiler| {
                match bi {
                    qSG => if bp[1] == cp[1] { s.p5_c0(qREC); return },
                    qLG => if bp[1] == cp[1] { s.p5_c0(qDUP); return },
                    _ => {}
                }
                s.p5_c1(qLG, cp[1]);
            };
            let load_local_dbl = |s: &mut Compiler| {
                match bi {
                    qSLD => if bp[1] == cp[1] { s.set_cc_inst(b, qPLD); return },
                    qLLD => if bp[1] == cp[1] { s.p5_c0(qDDUP); return },
                    _ => {}
                }
                s.p5_c1(qLLD, cp[1]);
            };
            let load_global_dbl = |s: &mut Compiler| {
                match bi {
                    qSGD => if bp[1] == cp[1] { s.p5_c0(qREC2); return },
                    qLGD => if bp[1] == cp[1] { s.p5_c0(qDDUP); return },
                    _ => {}
                }
                s.p5_c1(qLGD, cp[1]);
            };
            use super::opparams::{rw::*, gl::*, sl::*, amount::*};
            // (cInst) => (rw, gl, sl, amount, replacement op)
            let e = match state.c.inst {
                qRLI => Some((READ, LOCAL, SHORT, SINGLE, qR)),
                qRGI => Some((READ, GLOBAL, SHORT, SINGLE, qR)),
                qRLDI => Some((READ, LOCAL, SHORT, DOUBLE, qRD)),
                qRGDI => Some((READ, GLOBAL, SHORT, DOUBLE, qRD)),
                qRLIF => Some((READ, LOCAL, SHORT, FIELD, qRF)),
                qRGIF => Some((READ, GLOBAL, SHORT, FIELD, qRF)),
                qRLIL => Some((READ, LOCAL, LONG, SINGLE, qRL)),
                qRGIL => Some((READ, GLOBAL, LONG, SINGLE, qRL)),
                qRLDIL => Some((READ, LOCAL, LONG, DOUBLE, qRDL)),
                qRGDIL => Some((READ, GLOBAL, LONG, DOUBLE, qRDL)),
                qRLILF => Some((READ, LOCAL, LONG, FIELD, qRLF)),
                qRGILF => Some((READ, GLOBAL, LONG, FIELD, qRLF)),
                qWLI => Some((WRITE, LOCAL, SHORT, SINGLE, qW)),
                qWGI => Some((WRITE, GLOBAL, SHORT, SINGLE, qW)),
                qWLDI => Some((WRITE, LOCAL, SHORT, DOUBLE, qWD)),
                qWGDI => Some((WRITE, GLOBAL, SHORT, DOUBLE, qWD)),
                qWLIF => Some((WRITE, LOCAL, SHORT, FIELD, qWF)),
                qWGIF => Some((WRITE, GLOBAL, SHORT, FIELD, qWF)),
                qWLIL => Some((WRITE, LOCAL, LONG, SINGLE, qWL)),
                qWGIL => Some((WRITE, GLOBAL, LONG, SINGLE, qWL)),
                qWLDIL => Some((WRITE, LOCAL, LONG, DOUBLE, qWDL)),
                qWGDIL => Some((WRITE, GLOBAL, LONG, DOUBLE, qWDL)),
                qWLILF => Some((WRITE, LOCAL, LONG, FIELD, qWLF)),
                qWGILF => Some((WRITE, GLOBAL, LONG, FIELD, qWLF)),
                _ => None,
            };
            match e {
                None => can_slide = true,
                Some((r, g, s, a, op)) => if !ri(r, g, s, a) {
                    match (g == LOCAL, s == LONG) {
                        (true, false) => load_local(self),
                        (false, false) => load_global(self),
                        (true, true) => load_local_dbl(self),
                        (false, true) => load_global_dbl(self),
                    }
                    if a == FIELD { self.p5_c2(op, cp[2], cp[3]) } else { self.p5_c1(op, cp[2]) }
                    self.p5_delete_cell(c);
                },
            }
        }
    }

    /// Peep1: expand families; commute and fold exchanges.
    pub fn p5_peep1(&mut self) {
        let mut next = self.p5.peep.start;
        let mut state = NULL_STATE;
        let mut can_slide = false;
        while next != CC_NULL {
            let ci = next;
            next = self.p5_next_interesting(ci);
            match self.cc_tag(ci) {
                cct::CODE => {
                    self.p5pa_load_state(&mut state, can_slide, ci);
                    can_slide = false;
                    let (a, b, c) = (state.a.index, state.b.index, state.c.index);
                    let (ai, bi, cp) = (state.a.inst, state.b.inst, state.c.p);
                    let slide = match state.c.inst {
                        qEFC | qLLK => { if cp[1] > 255 { self.p5_code_not_implemented() } false }
                        qLKB => if cp[1] > 255 {
                            self.set_cc_param(c, 1, 0o377);
                            self.p5_c1(qLL, LOCAL_BASE);
                            self.p5_load_constant(cp[1] - 0o377);
                            self.p5_c0(qSUB); self.p5_c1(qSL, LOCAL_BASE);
                            false
                        } else { true },
                        qREC => match bi {
                            qWS => { self.set_cc_inst(b, qPS); self.p5_delete_cell(c); false }
                            qWSD => { self.set_cc_inst(b, qPSD); self.p5_delete_cell(c); false }
                            qWSF => { self.set_cc_inst(b, qPSF); self.p5_delete_cell(c); false }
                            qREC => match ai {
                                qWSL => { self.set_cc_inst(a, qPSL); self.p5_delete2(b, c); false }
                                qWSDL => { self.set_cc_inst(a, qPSDL); self.p5_delete2(b, c); false }
                                qWSLF => { self.set_cc_inst(a, qPSLF); self.p5_delete2(b, c); false }
                                _ => true,
                            },
                            _ => true,
                        },
                        qREC2 => match bi {
                            qWSL => { self.set_cc_inst(b, qPSL); self.p5_delete_cell(c); false }
                            qWSDL => { self.set_cc_inst(b, qPSDL); self.p5_delete_cell(c); false }
                            qWSLF => { self.set_cc_inst(b, qPSLF); self.p5_delete_cell(c); false }
                            _ => true,
                        },
                        qADD | qMUL | qAND | qIOR | qXOR => if bi == qEXCH { self.p5_delete_cell(b); false } else { true },
                        qDADD | qDMUL => if bi == qDEXCH { self.p5_delete_cell(b); false } else { true },
                        qW | qWF => if bi == qEXCH {
                            self.p5_delete_cell(b);
                            self.set_cc_inst(ci, if state.c.inst == qW { qWS } else { qWSF });
                            false
                        } else { true },
                        qWS | qWSF => if bi == qEXCH && !self.p5_next_is_push(c) {
                            self.p5_delete_cell(b);
                            self.set_cc_inst(ci, if state.c.inst == qWS { qW } else { qWF });
                            false
                        } else { true },
                        qEXCH => if bi == qEXCH { self.p5_delete2(b, c); false }
                            else if self.p5_load_inst(b) && self.p5_load_inst(a) { self.p5_delete_cell(c); self.p5_commute_cells(a, b); false }
                            else { true },
                        qDEXCH => if bi == qDEXCH { self.p5_delete2(b, c); false }
                            else if self.p5_dbl_load_inst(b) && self.p5_dbl_load_inst(a) { self.p5_delete_cell(c); self.p5_commute_cells(a, b); false }
                            else { true },
                        _ => true,
                    };
                    if slide { can_slide = true }
                }
                cct::JUMP => {
                    const RJUMP: [u32; 10] = [jt::JUMP_E, jt::JUMP_N, jt::JUMP_G, jt::JUMP_LE, jt::JUMP_L, jt::JUMP_GE,
                        jt::UJUMP_G, jt::UJUMP_LE, jt::UJUMP_L, jt::UJUMP_GE];
                    can_slide = false;
                    let jt_ = self.cc_jtype(ci);
                    if jt_ <= jt::UJUMP_LE {
                        let prev = self.p5_prev_interesting(ci);
                        if self.cc_tag(prev) == cct::CODE && !self.cc_realinst(prev) && self.cc_inst(prev) == qEXCH && !self.p5pa_push_follows(ci) {
                            self.p5_delete_cell(prev);
                            self.set_cc_jtype(ci, RJUMP[jt_ as usize]);
                        }
                    }
                }
                _ => can_slide = false,
            }
        }
    }

    /// PushFollows: c is conditional jump; TRUE if PUSH follows on either branch.
    fn p5pa_push_follows(&mut self, c: JumpCCIndex) -> bool {
        if self.p5_next_is_push(c) { return true }
        let next = self.p5_next_interesting(self.cc_destlabel(c));
        if next != CC_NULL && self.cc_tag(next) == cct::CODE && !self.cc_realinst(next) && self.cc_inst(next) == qREC { return true }
        false
    }

    /// NextIsPush: TRUE if PUSH follows.
    pub fn p5_next_is_push(&self, c: CCIndex) -> bool {
        let mut next = self.p5_next_interesting(c);
        while next != CC_NULL {
            match self.cc_tag(next) {
                cct::CODE => return !self.cc_realinst(next) && self.cc_inst(next) == qREC,
                cct::LABEL => {}
                _ => return false,
            }
            next = self.p5_next_interesting(next);
        }
        false
    }
}
