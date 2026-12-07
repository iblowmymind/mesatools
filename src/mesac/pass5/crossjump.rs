//! CrossJump: cross jumping (switch 'j'), pass 5 of Final.

use super::*;

/// CodeDefs.CJItem: an instruction and how control reaches the label
/// (fallIn[lc] or jumpIn[jc]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CjItem {
    pub inst: CCIndex,
    pub jump_in: bool,
    /// lc (fallIn) or jc (jumpIn)
    pub x: CCIndex,
}

/// CJNull = [CCNull, fallIn[LabelCCNull]].
pub const CJ_NULL: CjItem = CjItem { inst: CC_NULL, jump_in: false, x: LABEL_CC_NULL };

impl Compiler {
    /// CPass5: cross jumping.
    pub fn p5_cpass5(&mut self) {
        self.p5cj_cpass5a();
        self.p5cj_cpass5b();
    }

    /// CPass5a: set enable index in jumps and labels.
    fn p5cj_cpass5a(&mut self) {
        let mut stack = [EI_NULL; 15];
        let mut sptr: usize = 0;
        let mut cur_ei = EI_NULL;
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            match self.cc_tag(c) {
                cct::LABEL | cct::JUMP => self.set_cc_ei(c, cur_ei),
                cct::OTHER => if self.cc_otag(c) == ot::MARK_ENABLE {
                    if self.cc_start(c) {
                        stack[sptr] = cur_ei;
                        cur_ei = self.cc_oindex(c);
                        sptr += 1;
                    } else {
                        sptr -= 1;
                        cur_ei = stack[sptr];
                    }
                },
                _ => {}
            }
            c = self.cc_flink(c);
        }
    }

    /// CPass5b: pass 5: cross jumping.
    fn p5cj_cpass5b(&mut self) {
        let mut c = self.cc_flink(self.p5.fin.start_index);
        while c != CC_NULL {
            if self.cc_tag(c) == cct::LABEL {
                let lc = c;
                let mut i1 = self.p5cj_first_item(lc);
                let mut cjed = false;
                while i1.inst != CC_NULL {
                    let mut i2 = self.p5cj_next_item(i1);
                    while i2.inst != CC_NULL {
                        let next2 = self.p5cj_next_item(i2);
                        if i1.inst != i2.inst && self.p5cj_equal_items(i1, i2) {
                            self.p5cj_cross_jump_it(i1, i2);
                            cjed = true;
                            self.p5.fin.did_something = true;
                        }
                        i2 = next2;
                    }
                    if cjed { break }
                    i1 = self.p5cj_next_item(i1);
                }
            }
            c = self.cc_flink(c);
        }
    }

    /// EqualItems: can't cross jump into different enable scopes.
    fn p5cj_equal_items(&self, i1: CjItem, i2: CjItem) -> bool {
        if !self.p5cj_equal_inst(i1.inst, i2.inst) { return false }
        // fallIn: cb[lc].ei; jumpIn: cb[jc].ei
        self.cc_ei(i1.x) == self.cc_ei(i2.x)
    }

    fn p5cj_executable(&self, c: CCIndex) -> bool {
        match self.cc_tag(c) {
            cct::CODE => true,
            cct::JUMP => !(self.p5_uc_jump(c) || self.p5cj_funny_uc_jump(c)),
            cct::OTHER => self.cc_otag(c) == ot::LOCAL_CALL,
            _ => false,
        }
    }

    fn p5cj_first_item(&self, lc: LabelCCIndex) -> CjItem {
        let j = self.cc_jumplist(lc);
        if j == JUMP_CC_NULL { return CJ_NULL }
        let pred = self.p5cj_prev_inst(lc);
        if pred == CC_NULL { return CJ_NULL }
        let item = CjItem { inst: pred, jump_in: false, x: lc };
        if self.p5cj_executable(pred) { return item }
        self.p5cj_next_item(item)
    }

    fn p5cj_next_item(&self, item: CjItem) -> CjItem {
        let mut item = item;
        let (inst, j);
        loop {
            let jj = if item.jump_in { self.cc_thread(item.x) } else { self.cc_jumplist(item.x) };
            if jj == CC_NULL { return CJ_NULL }
            if self.p5cj_funny_uc_jump(jj) { item = CjItem { inst: CC_NULL, jump_in: true, x: jj }; continue }
            if self.p5cj_executable(jj) { inst = jj; j = jj; break }
            let p = self.p5cj_prev_inst(jj);
            if p != CC_NULL && self.p5cj_executable(p) { inst = p; j = jj; break }
            item = CjItem { inst: CC_NULL, jump_in: true, x: jj };
        }
        CjItem { inst, jump_in: true, x: j }
    }

    /// FunnyUCjump: predicate testing if c is not interesting jump for crossjumping.
    fn p5cj_funny_uc_jump(&self, j: CCIndex) -> bool {
        self.cc_tag(j) == cct::JUMP && matches!(self.cc_jtype(j), jt::JUMP_C | jt::JUMP_A | jt::JUMP_CA | jt::JUMP_RET)
    }

    fn p5cj_equal_inst(&self, c: CCIndex, cc: CCIndex) -> bool {
        match self.cc_tag(c) {
            cct::CODE => {
                if self.cc_tag(cc) != cct::CODE { return false }
                if self.cc_realinst(c) != self.cc_realinst(cc) { return false }
                if self.cc_inst(c) != self.cc_inst(cc) { return false }
                let np = if self.cc_realinst(c) { super::opparams::p5_inst_length(self.cc_inst(c)) - 1 } else { self.p5_param_count(c) };
                for i in 1..=np {
                    if self.cc_param(c, i) != self.cc_param(cc, i) { return false }
                }
                true
            }
            cct::JUMP => {
                if self.cc_tag(cc) != cct::JUMP { return false }
                if self.cc_jtype(c) != self.cc_jtype(cc) { return false }
                if self.cc_destlabel(c) != self.cc_destlabel(cc) { return false }
                let c1fwd = self.p5cj_next_inst(c);
                let c2fwd = self.p5cj_next_inst(cc);
                // cb[CCNull] is never a jump or label here
                if c1fwd == CC_NULL || c2fwd == CC_NULL { return false }
                match self.cc_tag(c1fwd) {
                    cct::JUMP => if self.cc_jtype(c1fwd) == jt::JUMP {
                        match self.cc_tag(c2fwd) {
                            cct::JUMP => if self.cc_jtype(c2fwd) == jt::JUMP && self.cc_destlabel(c1fwd) == self.cc_destlabel(c2fwd) { return true },
                            cct::LABEL => if self.cc_destlabel(c1fwd) == c2fwd { return true },
                            _ => {}
                        }
                    },
                    cct::LABEL => if self.cc_tag(c2fwd) == cct::JUMP && self.cc_jtype(c2fwd) == jt::JUMP && self.cc_destlabel(c2fwd) == c1fwd { return true },
                    _ => {}
                }
                false
            }
            cct::OTHER => {
                self.cc_otag(c) == ot::LOCAL_CALL && self.cc_tag(cc) == cct::OTHER && self.cc_otag(cc) == ot::LOCAL_CALL
                    && self.cc_target(c) == self.cc_target(cc)
            }
            _ => false,
        }
    }

    fn p5cj_cross_jump_it(&mut self, i1: CjItem, i2: CjItem) {
        let fb = self.p5cj_prev_inst(i1.inst);
        let l = if self.cc_tag(fb) == cct::LABEL { fb } else { self.p5.codeptr = fb; self.p5_create_label() };
        self.p5.codeptr = self.cc_blink(i2.inst); // don't skip over source here
        self.p5_out_jump(jt::JUMP, l);
        if self.cc_tag(i2.inst) == cct::JUMP { self.p5_unthread_jump(i2.inst) }
        self.p5_delete_cell(i2.inst);
        if i2.jump_in && i2.x != i2.inst {
            self.p5_unthread_jump(i2.x);
            self.p5_delete_cell(i2.x);
        }
    }

    /// NextInst: like NextInteresting, but won't skip over a MarkCatch.
    fn p5cj_next_inst(&self, c: CCIndex) -> CCIndex {
        let mut c = c;
        loop {
            c = self.cc_flink(c);
            if c == CC_NULL { return c }
            if self.cc_tag(c) != cct::OTHER || matches!(self.cc_otag(c), ot::TABLE | ot::LOCAL_CALL | ot::MARK_ENABLE) { return c }
        }
    }

    /// PrevInst: like PrevInteresting, but won't skip over a MarkCatch.
    fn p5cj_prev_inst(&self, c: CCIndex) -> CCIndex {
        let mut c = c;
        loop {
            c = self.cc_blink(c);
            if c == CC_NULL { return c }
            if self.cc_tag(c) != cct::OTHER || matches!(self.cc_otag(c), ot::TABLE | ot::LOCAL_CALL | ot::MARK_ENABLE) { return c }
        }
    }
}
