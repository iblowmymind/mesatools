//! PeepholeDefs and PeepholeU: peephole state and utilities, and the
//! instruction emitters C0..C3 (P5).

use super::*;
use super::opparams::*;

/// PeepholeDefs.PeepComponent; `p[1..3]` are the parameters (p[0] unused).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeepComponent {
    pub index: CodeCCIndex,
    pub inst: Byte,
    pub min: bool,
    pub p: [u32; 4],
}
pub const NULL_COMPONENT: PeepComponent = PeepComponent { index: CC_NULL, inst: fop::qNULL, min: false, p: [0; 4] };

/// PeepholeDefs.PeepState (aComp, bComp, cComp).
#[derive(Clone, Copy, Debug)]
pub struct PeepState { pub a: PeepComponent, pub b: PeepComponent, pub c: PeepComponent }
pub const NULL_STATE: PeepState = PeepState { a: NULL_COMPONENT, b: NULL_COMPONENT, c: NULL_COMPONENT };

/// PeepholeDefs.JumpPeepState.
#[derive(Clone, Copy, Debug)]
pub struct JumpPeepState {
    pub c: JumpCCIndex,
    pub b_p: [u32; 4],
    pub c_p: [u32; 4],
    pub b_inst: Byte,
    pub b_min: bool,
    pub b: CodeCCIndex,
    pub c_inst: Byte,
    pub c_min: bool,
}
pub const NULL_JUMP_STATE: JumpPeepState = JumpPeepState {
    c: CC_NULL, b_p: [0; 4], c_p: [0; 4], b_inst: fop::qNULL, b_min: false, b: CC_NULL, c_inst: fop::qNULL, c_min: false,
};

/// PeepholeDefs.ConsPeepState.
#[derive(Clone, Copy, Debug)]
pub struct ConsPeepState { pub a: PeepComponent, pub b: PeepComponent, pub c: PeepComponent, pub d: PeepComponent }
pub const NULL_CONS_STATE: ConsPeepState = ConsPeepState { a: NULL_COMPONENT, b: NULL_COMPONENT, c: NULL_COMPONENT, d: NULL_COMPONENT };

/// PeepholeDefs.StateExtent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateExtent { Abc, Bc, C }

/// PeepholeDefs.CJump: the complementary jump of JumpE..ZJumpN.
pub fn cjump(j: u32) -> u32 {
    const T: [u32; 12] = [jt::JUMP_N, jt::JUMP_E, jt::JUMP_GE, jt::JUMP_L, jt::JUMP_LE, jt::JUMP_G,
        jt::UJUMP_GE, jt::UJUMP_L, jt::UJUMP_LE, jt::UJUMP_G, jt::ZJUMP_N, jt::ZJUMP_E];
    T[(j - jt::JUMP_E) as usize]
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub gen_real_inst: bool,
    /// PeepholeDefs.start
    pub start: CodeCCIndex,
}

pub fn pack_pair(l: u32, r: u32) -> u32 { ((l << 4) & 0xFFFF) | (r & 0o17) }
pub fn unpack_pair(w: u32) -> (u32, u32) { ((w >> 4) & 0o17, w & 0o17) }
/// UnpackFD: (posn, size) of a FieldDescriptor word.
pub fn unpack_fd(d: u32) -> (u32, u32) { ((d >> 4) & 0xF, (d & 0xF) + 1) }

impl Compiler {
    pub fn p5_set_real_inst(&mut self, b: bool) { self.p5.peep.gen_real_inst = b }

    fn p5pu_code_is(&self, c: CCIndex, op: Byte) -> bool {
        c != CC_NULL && self.cc_tag(c) == cct::CODE && self.cc_inst(c) == op
    }

    pub fn p5_half_byte_global(&self, c: CCIndex, double: bool) -> bool {
        let op = if double { fop::qLGD } else { fop::qLG };
        self.p5pu_code_is(c, op) && global_hb(self.cc_param(c, 1))
    }

    pub fn p5_half_byte_local(&self, c: CCIndex, double: bool) -> bool {
        let op = if double { fop::qLLD } else { fop::qLL };
        self.p5pu_code_is(c, op) && local_hb(self.cc_param(c, 1))
    }

    pub fn p5_load_inst(&self, c: CCIndex) -> bool {
        if c == CC_NULL || self.cc_tag(c) != cct::CODE { return false }
        !self.cc_realinst(c) && matches!(self.cc_inst(c), fop::qLI | fop::qLL | fop::qLG | fop::qRLI | fop::qRGI | fop::qRKI | fop::qLA | fop::qGA)
    }

    pub fn p5_dbl_load_inst(&self, c: CCIndex) -> bool {
        if c == CC_NULL || self.cc_tag(c) != cct::CODE { return false }
        !self.cc_realinst(c) && matches!(self.cc_inst(c), fop::qLLD | fop::qLGD | fop::qRLDI | fop::qRGDI | fop::qRKDI | fop::qLGA)
    }

    /// InitComponent: pc is initialized to NullComponent by the caller.
    fn p5pu_init_component(&self, pc: &mut PeepComponent, c: CCIndex) -> bool {
        pc.index = c;
        if self.cc_tag(c) != cct::CODE { return false }
        if !(self.p5.peep.gen_real_inst || !self.cc_realinst(c)) { return false }
        pc.inst = self.cc_inst(c);
        for i in 1..=self.p5_param_count(c) { pc.p[i as usize] = self.cc_param(c, i) }
        true
    }

    /// InitParameters: ci # CCNull and cb[ci].cctag = code.
    pub fn p5_init_parameters(&mut self, ci: CodeCCIndex, extent: StateExtent) -> PeepState {
        let mut p = NULL_STATE;
        if !self.p5pu_init_component(&mut p.c, ci) { return p }
        self.p5.codeptr = ci;
        if extent == StateExtent::C { return p }
        let bi = self.p5_prev_interesting(ci);
        if bi == CC_NULL { return p }
        self.p5pu_init_component(&mut p.b, bi);
        if extent == StateExtent::Bc { return p }
        let ai = self.p5_prev_interesting(bi);
        if ai == CC_NULL { return p }
        self.p5pu_init_component(&mut p.a, ai);
        p
    }

    fn p5pu_cond_fill_in_c(&mut self, p: &mut PeepState, ci: CodeCCIndex) {
        p.c = NULL_COMPONENT;
        if self.p5pu_init_component(&mut p.c, ci) { self.p5.codeptr = ci }
    }

    pub fn p5_init_cons_state(&mut self, di: CodeCCIndex) -> ConsPeepState {
        let mut p = NULL_CONS_STATE;
        if !self.p5pu_init_component(&mut p.d, di) { return p }
        self.p5.codeptr = di;
        let ci = self.p5_prev_interesting(di);
        if ci == CC_NULL { return p }
        self.p5pu_init_component(&mut p.c, ci);
        let bi = self.p5_prev_interesting(ci);
        if bi == CC_NULL { return p }
        self.p5pu_init_component(&mut p.b, bi);
        let ai = self.p5_prev_interesting(bi);
        if ai == CC_NULL { return p }
        self.p5pu_init_component(&mut p.a, ai);
        p
    }

    pub fn p5_slide_cons_state(&mut self, p: &mut ConsPeepState, di: CodeCCIndex) {
        p.a = p.b; p.b = p.c; p.c = p.d;
        p.d = NULL_COMPONENT;
        if self.p5pu_init_component(&mut p.d, di) { self.p5.codeptr = di }
    }

    /// InitJParametersBC: ci # CCNull and cb[ci].cctag = jump.
    pub fn p5_init_jparameters_bc(&mut self, ci: JumpCCIndex) -> JumpPeepState {
        let mut p = NULL_JUMP_STATE;
        p.c = ci;
        let bi = self.p5_prev_interesting(ci);
        if bi == CC_NULL { return p }
        self.p5.codeptr = ci;
        if self.cc_tag(bi) == cct::CODE {
            if !(self.p5.peep.gen_real_inst || !self.cc_realinst(bi)) { return p }
            p.b = bi;
            p.b_inst = self.cc_inst(bi);
            for i in 1..=self.p5_param_count(bi) { p.b_p[i as usize] = self.cc_param(bi, i) }
        }
        p
    }

    pub fn p5_slide_peep_state1(&mut self, p: &mut PeepState, ci: CodeCCIndex) {
        p.b = p.c;
        self.p5pu_cond_fill_in_c(p, ci);
    }

    pub fn p5_slide_peep_state2(&mut self, p: &mut PeepState, ci: CodeCCIndex) {
        p.a = p.b; p.b = p.c;
        self.p5pu_cond_fill_in_c(p, ci);
    }

    fn p5pu_boring(&self, c: CCIndex) -> bool {
        self.cc_tag(c) == cct::OTHER && !matches!(self.cc_otag(c), ot::TABLE | ot::LOCAL_CALL)
    }

    /// NextInteresting: skip over startbody, endbody, and source other CCItems.
    pub fn p5_next_interesting(&self, c: CCIndex) -> CCIndex {
        let mut c = c;
        loop {
            c = self.cc_flink(c);
            if c == CC_NULL || !self.p5pu_boring(c) { return c }
        }
    }

    pub fn p5_prev_interesting(&self, c: CCIndex) -> CCIndex {
        let mut c = c;
        loop {
            c = self.cc_blink(c);
            if c == CC_NULL || !self.p5pu_boring(c) { return c }
        }
    }

    pub fn p5_load_constant(&mut self, c: u32) {
        use super::optable::mop::*;
        if !self.p5.peep.gen_real_inst { self.p5_c1(fop::qLI, c); return }
        let ic = c as u16 as i16 as i32;
        if ic >= 0 && load_immediate_slots(ic as u32) { self.p5_c0(zLIn + ic as u32) }
        else if ic == -1 { self.p5_c0(zLIN1) }
        else if ic == -32768 { self.p5_c0(zLINI) }
        else if (0..=255).contains(&ic) { self.p5_c1(zLIB, ic as u32) }
        else if (0..=255).contains(&-ic) { self.p5_c1(zLINB, (ic as u32) & 0o377) }
        else if (ic as u32 & 0xFFFF) % 256 == 0 { self.p5_c1(zLIHB, (ic as u32 & 0xFFFF) / 256) }
        else {
            self.p5_c1w(zLIW, ic as u32 & 0xFFFF);
            let cp = self.p5.codeptr;
            if self.cc_tag(cp) != cct::CODE { panic!("LoadConstant") }
            self.set_cc_lco(cp, false);
        }
    }

    /// C0: outputs a parameter-less instruction.
    pub fn p5_c0(&mut self, i: Byte) {
        if self.p5pu_inst_param_count(i) != 0 { self.p5_error(962) }
        let c = self.p5pu_peep_alloc_code_cc_item(i, 0);
        self.set_cc_inst(c, i);
    }

    pub fn p5_c1(&mut self, i: Byte, p1: u32) {
        let c = self.p5pu_peep_alloc_code_cc_item(i, 1);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
    }

    /// C1W: outputs a one-parameter (two-byte-param) instruction.
    pub fn p5_c1w(&mut self, i: Byte, p1: u32) {
        let c = self.p5pu_peep_alloc_code_cc_item(i, 2);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, (p1 & 0xFFFF) >> 8);
        self.set_cc_param(c, 2, p1 & 0o377);
    }

    pub fn p5_c2(&mut self, i: Byte, p1: u32, p2: u32) {
        let c = self.p5pu_peep_alloc_code_cc_item(i, 2);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
        self.set_cc_param(c, 2, p2);
    }

    pub fn p5_c3(&mut self, i: Byte, p1: u32, p2: u32, p3: u32) {
        let c = self.p5pu_peep_alloc_code_cc_item(i, 3);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
        self.set_cc_param(c, 2, p2);
        self.set_cc_param(c, 3, p3);
    }

    fn p5pu_inst_param_count(&self, i: Byte) -> u32 {
        if self.p5.peep.gen_real_inst { p5_inst_length(i) - 1 } else { p5_number_of_params(i) }
    }

    fn p5pu_peep_alloc_code_cc_item(&mut self, i: Byte, n: u32) -> CodeCCIndex {
        if self.p5pu_inst_param_count(i) != n { self.p5_error(963) }
        let c = self.p5_alloc_code_cc_item(n);
        let g = self.p5.peep.gen_real_inst;
        self.set_cc_realinst(c, g);
        if g { self.set_cc_isize(c, n + 1) }
        c
    }

    pub fn p5_delete2(&mut self, a: CCIndex, b: CCIndex) { self.p5_delete_cell(a); self.p5_delete_cell(b) }
    pub fn p5_delete3(&mut self, a: CCIndex, b: CCIndex, c: CCIndex) { self.p5_delete_cell(a); self.p5_delete_cell(b); self.p5_delete_cell(c) }
}
