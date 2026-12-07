//! CgenUtil (P5U): code chunk allocation, the code stream, and tree and
//! type utilities.
//!
//! The debugging monitor list of CgenUtil (Monitor/UnMonitor, which only
//! a debugger session could fill) is left out.

use super::*;
use super::opparams::{p5_inst_length, p5_number_of_params, p5_push_effect};
use crate::mesac::alloc::{CODE, CONST};
use crate::mesac::symops::BitAddress;
use crate::mesac::L;

#[derive(Clone, Debug, Default)]
pub struct State {}

/// PrincOps.FrameVec.
pub const FRAME_VEC: [u32; 31] = [
    8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 68, 80, 96, 112, 128, 148, 168, 192,
    224, 252, 508, 764, 1020, 1276, 1532, 1788, 2044, 2556, 3068, 3580, 4092,
];
/// SIZE[PrincOps.LocalOverhead].
pub const LOCAL_OVERHEAD: u32 = 4;

impl Compiler {
    pub fn p5_alloc_code_cc_item(&mut self, n: u32) -> CodeCCIndex {
        let c = self.p5_get_chunk(SIZE_CODE_CC + n);
        self.set_cc_free(c, false);
        self.set_cc_flink(c, CC_NULL);
        self.set_cc_blink(c, CC_NULL);
        self.set_cc_tag(c, cct::CODE);
        self.set_cc_inst(c, 0);
        self.set_cc_realinst(c, false);
        self.set_cc_isize(c, 0);
        self.set_cc_lco(c, false);
        self.set_cc_fill(c, 0);
        self.p5cg_link_cc_item(c);
        c
    }

    pub fn p5_begin_catch(&mut self) -> (CCIndex, CCIndex) {
        let first = self.p5.code_start;
        let cur = self.p5.codeptr;
        let lbl = self.p5_label_alloc();
        self.set_cc_catch(lbl, true);
        self.p5.code_start = lbl;
        self.p5.codeptr = lbl;
        (first, cur)
    }

    pub fn p5_bits_for_operand(&mut self, t: Link) -> u32 {
        match t.kind() {
            L::Lit(_) | L::Str(_) => WORD_LENGTH,
            _ => { let s = self.p5_operand_type(t); self.p5_bits_for_type(s) }
        }
    }

    pub fn p5_bits_for_type(&self, sei: SEIndex) -> u32 {
        let csei = self.own.under_type(sei);
        if self.own.se_is_cons(csei) && self.own.cons_tag(csei) == tc::RECORD { self.own.rec_length(csei) }
        else { self.own.words_for_type(csei) * WORD_LENGTH }
    }

    /// CCellAlloc: allocates a cell for other than code or label.
    pub fn p5_ccell_alloc(&mut self, t: u32) {
        let nwords = match t {
            cct::CODE => self.p5_error(262),
            cct::LABEL => self.p5_error(263),
            cct::JUMP => SIZE_JUMP_CC,
            _ => SIZE_OTHER_CC,
        };
        let c = self.p5_get_chunk(nwords);
        self.set_cc_free(c, false);
        self.set_cc_tag(c, t);
        self.p5cg_link_cc_item(c);
    }

    pub fn p5_cgen_util_init(&mut self) {
        let z = self.own.lit_find(0);
        self.p5.zero_lexeme = Lexeme::Lit(z);
        self.p5.fileindex = 0;
        if self.p5_get_chunk(2) != CC_NULL { panic!("CgenUtilInit") }
    }

    /// ComputeFrameSize: finds alloc-vector index for frame of size fs.
    pub fn p5_compute_frame_size(&mut self, fs: u32) -> u32 {
        let fs = fs + LOCAL_OVERHEAD;
        for (fx, &v) in FRAME_VEC.iter().enumerate() {
            if fs <= v { return fx as u32 }
        }
        panic!("ComputeFrameSize")
    }

    /// CreateLabel: allocates and inserts a label at codeptr.
    pub fn p5_create_label(&mut self) -> LabelCCIndex {
        let c = self.p5_label_alloc();
        self.p5_insert_label(c);
        c
    }

    /// DeleteCell: deletes cell from code stream.
    pub fn p5_delete_cell(&mut self, c: CCIndex) {
        let (b, f) = (self.cc_blink(c), self.cc_flink(c));
        if b != CC_NULL { self.set_cc_flink(b, f) }
        if f != CC_NULL { self.set_cc_blink(f, b) }
        let nwords = match self.cc_tag(c) {
            cct::CODE => self.p5_param_count(c) + SIZE_CODE_CC,
            cct::LABEL => SIZE_LABEL_CC,
            cct::JUMP => SIZE_JUMP_CC,
            _ => SIZE_OTHER_CC,
        };
        self.p5_free_chunk(c, nwords);
    }

    pub fn p5_end_catch(&mut self, oldfirst: CCIndex, oldcur: CCIndex) {
        let cfirst = self.p5.code_start;
        let mut c = oldcur;
        self.p5.code_start = oldfirst;
        self.p5.codeptr = oldcur;
        while self.cc_flink(c) != CC_NULL { c = self.cc_flink(c) }
        self.set_cc_blink(cfirst, c);
        self.set_cc_flink(c, cfirst);
    }

    pub fn p5_enumerate_case_arms(&mut self, node: TreeIndex, action: &mut dyn FnMut(&mut Compiler, Link)) {
        fn process_item(c: &mut Compiler, t: Link, action: &mut dyn FnMut(&mut Compiler, Link)) {
            let inode = t.index();
            match c.own.tn_name(inode) {
                nn::ITEM | nn::CASETEST => { let s = c.own.son(inode, 2); action(c, s) }
                nn::CASESWITCH => {
                    let s = c.own.son(inode, 3);
                    c.scan_list(s, &mut |c, t| process_item(c, t, action));
                }
                _ => {}
            }
        }
        let s2 = self.own.son(node, 2);
        self.scan_list(s2, &mut |c, t| process_item(c, t, action));
        let s3 = self.own.son(node, 3);
        if s3 != TREE_NULL { action(self, s3) }
    }

    pub fn p5_field_address(&self, sei: ISEIndex) -> (BitAddress, u32) {
        (BitAddress::from_unspec(self.own.id_value(sei)), self.own.id_info(sei))
    }

    pub fn p5_free_chunk(&mut self, i: ChunkIndex, size: u32) {
        self.own.a.free_chunk(i, size, CODE);
    }

    pub fn p5_full_word_bits(&self, bits: u32) -> u32 {
        ((bits + WORD_LENGTH - 1) / WORD_LENGTH) * WORD_LENGTH
    }

    pub fn p5_get_chunk(&mut self, size: u32) -> ChunkIndex {
        self.own.a.get_chunk(size, CODE)
    }

    pub fn p5_insert_label(&mut self, c: LabelCCIndex) { self.p5cg_link_cc_item(c) }

    /// LabelAlloc: gets a chunk for a label but does not insert it in stream.
    pub fn p5_label_alloc(&mut self) -> LabelCCIndex {
        let c = self.p5_get_chunk(SIZE_LABEL_CC);
        self.set_cc_free(c, false);
        self.set_cc_flink(c, CC_NULL);
        self.set_cc_blink(c, CC_NULL);
        self.set_cc_tag(c, cct::LABEL);
        self.set_cc_offset_loaded(c, false);
        self.set_cc_catch(c, false);
        self.set_cc_labelseen(c, false);
        self.set_cc_proc_entry(c, false);
        self.set_cc_lei(c, EI_NULL);
        self.set_cc_jumplist(c, JUMP_CC_NULL);
        c
    }

    /// LinkCCItem: inserts a CCItem in list @ codeptr.
    pub fn p5cg_link_cc_item(&mut self, c: CCIndex) {
        let cp = self.p5.codeptr;
        if cp != CC_NULL {
            let f = self.cc_flink(cp);
            self.set_cc_flink(c, f);
            if f != CC_NULL { self.set_cc_blink(f, c) }
            self.set_cc_flink(cp, c);
        } else {
            self.set_cc_flink(c, CC_NULL);
        }
        self.set_cc_blink(c, cp);
        self.p5.codeptr = c;
    }

    /// LongLiteralValue: the two words, low word first (LOOPHOLE of w[0..1]).
    pub fn p5_long_literal_value(&mut self, t: Link) -> u32 {
        let (offset, length) = self.p5_tree_literal_desc(t);
        if length != 2 { panic!("LongLiteralValue") }
        let w0 = self.own.word(crate::mesac::alloc::LT, offset) as u32;
        let w1 = self.own.word(crate::mesac::alloc::LT, offset + 1) as u32;
        w0 | (w1 << 16)
    }

    pub fn p5_long_tree_address(&mut self, t: Link) -> bool {
        let mut long = false;
        match t.kind() {
            L::Symbol(index) => {
                let ctxi = self.own.id_ctx(index);
                long = !self.data.switch('o') && self.own.ctx_level(ctxi) == LG;
            }
            L::Subtree(node) => {
                if node != 0 {
                    match self.own.tn_name(node) {
                        nn::LOOPHOLE | nn::CAST | nn::OPENX | nn::PAD | nn::CHOP => {
                            let s = self.own.son(node, 1);
                            long = self.p5_long_tree_address(s);
                        }
                        nn::DOT | nn::UPARROW | nn::DINDEX | nn::SEQINDEX | nn::DOLLAR | nn::INDEX | nn::NEW | nn::RELOC => {
                            long = self.own.tn_attr2(node);
                        }
                        nn::ASSIGNX => {
                            let s2 = self.own.son(node, 2);
                            match s2.kind() {
                                L::Subtree(index) => {
                                    if self.own.tn_name(index) == nn::MWCONST {
                                        let s1 = self.own.son(node, 1);
                                        long = self.p5_long_tree_address(s1);
                                    } else {
                                        long = self.p5_long_tree_address(s2);
                                    }
                                }
                                _ => long = self.p5_long_tree_address(s2),
                            }
                        }
                        nn::IFX => {
                            let (s2, s3) = (self.own.son(node, 2), self.own.son(node, 3));
                            long = self.p5_long_tree_address(s2) || self.p5_long_tree_address(s3);
                        }
                        nn::CASEX => {
                            let mut l = false;
                            self.p5_enumerate_case_arms(node, &mut |c, t| { l = l || c.p5_long_tree_address(t) });
                            long = l;
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        long
    }

    pub fn p5_make_long_tree_literal(&mut self, d: &[u16], typ: CSEIndex) -> Link {
        let lti = self.own.lit_find_descriptor(d);
        self.own.push_tree(Link::lit(lti));
        self.own.push_node(nn::MWCONST, 1);
        self.own.set_info(typ);
        self.own.pop_tree()
    }

    pub fn p5_make_tree_literal(&mut self, val: u32) -> Link {
        let lti = self.own.lit_find(val as u16);
        Link::lit(lti)
    }

    pub fn p5_marked_type(&self, typ: SEIndex) -> CSEIndex {
        let sub_type = self.own.normal_type(self.own.under_type(typ));
        if self.own.se_is_cons(sub_type) {
            match self.own.cons_tag(sub_type) {
                tc::REF => return self.own.under_type(self.own.type_root(self.own.ref_type(sub_type))),
                tc::TRANSFER => return sub_type,
                _ => {}
            }
        }
        TYPE_ANY
    }

    /// NewEnableItem: don't bother to keep sorted, OutCode sorts them.
    pub fn p5_new_enable_item(&mut self, bti: CBTIndex) -> EnableIndex {
        if self.p5.enable_level as usize == self.p5.enable_list.len() { self.p5_code_not_implemented() }
        let et = self.p5_get_chunk(SIZE_ENABLE_ITEM);
        let lvl = self.p5.enable_level as usize;
        self.set_ei_free(et, false);
        self.set_ei_next(et, self.p5.enable_list[lvl]);
        self.set_ei_bti(et, bti);
        self.p5.enable_list[lvl] = et;
        et
    }

    /// NextVar: starting at sei returns first variable on ctx-list.
    pub fn p5_next_var(&self, sei: ISEIndex) -> ISEIndex {
        let mut sei = sei;
        loop {
            if sei == ISE_NULL { return ISE_NULL }
            if self.own.id_type(sei) != TYPE_TYPE { return sei }
            sei = self.own.next_se(sei);
        }
    }

    /// OperandType: compute type of tree.
    pub fn p5_operand_type(&self, t: Link) -> CSEIndex {
        match t.kind() {
            L::Symbol(index) => self.own.under_type(self.own.id_type(index)),
            L::Str(_) => self.data.type_string,
            L::Lit(_) => panic!("OperandType: word literal"),
            L::Subtree(index) => {
                if t == TREE_NULL {
                    if self.p5.xtracting { self.own.under_type(self.own.id_type(self.p5.xtractsei)) }
                    else { panic!("OperandType: Tree.Null") }
                } else { self.own.tn_info(index) }
            }
            L::Hash(_) => panic!("OperandType: hash"),
        }
    }

    /// Out0: outputs a parameter-less instruction.
    pub fn p5_out0(&mut self, i: Byte) {
        let _push_effect = p5_push_effect(i);
        if self.p5.stking { self.p5_stk_check(i) }
        if p5_number_of_params(i) != 0 { self.p5_error(257) }
        let c = self.p5_alloc_code_cc_item(0);
        self.set_cc_inst(c, i);
    }

    /// Out1: outputs a one-parameter instruction.
    pub fn p5_out1(&mut self, i: Byte, p1: u32) {
        let _push_effect = p5_push_effect(i);
        if self.p5.stking {
            self.p5_stk_check(i);
            if i == fop::qLI { self.p5_stk_also(StackBackup::konst(p1 & 0xFFFF), 1) }
        }
        if p5_number_of_params(i) != 1 { self.p5_error(258) }
        let c = self.p5_alloc_code_cc_item(1);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
    }

    /// Out2: outputs a two-parameter instruction.
    pub fn p5_out2(&mut self, i: Byte, p1: u32, p2: u32) {
        let _push_effect = p5_push_effect(i);
        if self.p5.stking { self.p5_stk_check(i) }
        if p5_number_of_params(i) != 2 { self.p5_error(259) }
        let c = self.p5_alloc_code_cc_item(2);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
        self.set_cc_param(c, 2, p2);
    }

    /// Out3: outputs a three-parameter instruction.
    pub fn p5_out3(&mut self, i: Byte, p1: u32, p2: u32, p3: u32) {
        let _push_effect = p5_push_effect(i);
        if self.p5.stking { self.p5_stk_check(i) }
        if p5_number_of_params(i) != 3 { self.p5_error(260) }
        let c = self.p5_alloc_code_cc_item(3);
        self.set_cc_inst(c, i);
        self.set_cc_param(c, 1, p1);
        self.set_cc_param(c, 2, p2);
        self.set_cc_param(c, 3, p3);
    }

    pub fn p5_out_enable_mark(&mut self, index: EnableIndex, start: bool) {
        self.p5_ccell_alloc(cct::OTHER);
        let c = self.p5.codeptr;
        self.set_cc_otag(c, ot::MARK_ENABLE);
        self.set_cc_start(c, start);
        self.set_cc_oindex(c, index);
    }

    /// OutJump: outputs a jump-type code cell into the code stream.
    pub fn p5_out_jump(&mut self, jtype: u32, l: LabelCCIndex) {
        match jtype {
            jt::JUMP | jt::JUMP_A | jt::JUMP_C | jt::JUMP_CA | jt::JUMP_RET | jt::JUMP_LIO | jt::JUMP_DESC => {}
            _ => if self.p5.stking { self.p5_stk_check(fop::qJREL) },
        }
        self.p5_ccell_alloc(cct::JUMP);
        let c = self.p5.codeptr;
        self.set_cc_fixedup(c, false);
        self.set_cc_completed(c, false);
        self.set_cc_jtype(c, jtype);
        self.set_cc_destlabel(c, l);
        if l != LABEL_CC_NULL {
            let jl = self.cc_jumplist(l);
            self.set_cc_thread(c, jl);
            self.set_cc_jumplist(l, c);
        } else {
            self.set_cc_thread(c, JUMP_CC_NULL);
        }
    }

    pub fn p5_out_local_call(&mut self, target: LabelCCIndex) {
        self.p5_ccell_alloc(cct::OTHER);
        let c = self.p5.codeptr;
        self.set_cc_otag(c, ot::LOCAL_CALL);
        self.set_cc_target(c, target);
        self.set_cc_offset_loaded(target, true);
    }

    pub fn p5_out_source(&mut self, index: u32) {
        self.p5_ccell_alloc(cct::OTHER);
        let c = self.p5.codeptr;
        self.set_cc_otag(c, ot::SOURCE);
        self.set_cc_oindex(c, index);
    }

    pub fn p5_param_count(&self, c: CodeCCIndex) -> u32 {
        if self.cc_isize(c) != 0 { self.cc_isize(c) - 1 }
        else if self.cc_realinst(c) { p5_inst_length(self.cc_inst(c)) - 1 }
        else { p5_number_of_params(self.cc_inst(c)) }
    }

    /// PrevVar: returns vars in reverse order as those returned by nextvar.
    pub fn p5_prev_var(&self, ssei: ISEIndex, sei: ISEIndex) -> ISEIndex {
        let mut psei = self.p5_next_var(ssei);
        let mut rsei = ISE_NULL;
        if psei == sei { return psei }
        while psei != sei { rsei = psei; psei = self.p5_next_var(self.own.next_se(psei)) }
        rsei
    }

    /// PushLitVal: forces a constant onto the stack.
    pub fn p5_push_lit_val(&mut self, v: u32) { self.p5_out1(fop::qLI, v & 0xFFFF) }

    pub fn p5_record_constant(&mut self, offset: u32, length: u32) {
        let csti = self.own.a.words(CONST, 2);
        self.own.set_word(CONST, csti, offset as u16);
        self.own.set_word(CONST, csti + 1, length as u16);
    }

    pub fn p5_referent_type(&self, typ: SEIndex) -> SEIndex {
        let sub_type = self.own.normal_type(self.own.under_type(typ));
        if self.own.se_is_cons(sub_type) && self.own.cons_tag(sub_type) == tc::REF { self.own.ref_type(sub_type) }
        else { TYPE_ANY }
    }

    pub fn p5_tree_literal(&self, t: Link) -> bool {
        match t.kind() {
            L::Lit(_) => true,
            L::Subtree(index) => match self.own.tn_name(index) {
                nn::CAST => self.p5_tree_literal(self.own.son(index, 1)),
                nn::MWCONST => true,
                _ => false,
            },
            _ => false,
        }
    }

    /// TreeLiteralDesc: (offset in the literal table, length).
    pub fn p5_tree_literal_desc(&self, t: Link) -> (u32, u32) {
        match t.kind() {
            L::Lit(index) => return self.own.lit_descriptor_value(index),
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::MWCONST | nn::CAST => return self.p5_tree_literal_desc(self.own.son(node, 1)),
                _ => {}
            },
            _ => {}
        }
        panic!("TreeLiteralDesc")
    }

    pub fn p5_tree_literal_value(&self, t: Link) -> u32 {
        match t.kind() {
            L::Lit(index) => self.own.lit_value(index) as u32,
            L::Subtree(index) => match self.own.tn_name(index) {
                nn::CAST | nn::MWCONST => self.p5_tree_literal_value(self.own.son(index, 1)),
                _ => panic!("TreeLiteralValue"),
            },
            _ => panic!("TreeLiteralValue"),
        }
    }

    pub fn p5_type_for_tree(&self, t: Link) -> SEIndex {
        match t.kind() {
            L::Subtree(index) => self.own.tn_info(index),
            L::Symbol(index) => index,
            _ => panic!("TypeForTree"),
        }
    }

    pub fn p5_variant_tag(&self, typ: SEIndex, ctx: CTXIndex) -> u32 {
        let mut sei = typ;
        while sei != SE_NULL {
            if self.own.se_is_cons(sei) { break }
            if self.own.id_ctx(sei) == ctx { return self.own.id_value(sei) }
            sei = self.own.id_info(sei);
        }
        panic!("VariantTag")
    }

    /// WordAligned: sees if a word-aligned record (never TRUE for a variant
    /// record); always true for an argument record.
    pub fn p5_word_aligned(&self, tsei: RecordSEIndex) -> bool {
        let tsei = self.own.record_root(tsei);
        if self.own.rec_variant(tsei) { return false }
        if self.own.rec_argument(tsei) { return true }
        let mut wa: i32 = 0;
        let mut sei = self.p5_next_var(self.own.first_ctx_se(self.own.rec_field_ctx(tsei)));
        while sei != ISE_NULL {
            let a = BitAddress::from_unspec(self.own.id_value(sei));
            if a.bd != 0 { return false }
            if (a.wd as i32) < wa { return false }
            wa = a.wd as i32;
            sei = self.p5_next_var(self.own.next_se(sei));
        }
        true
    }

    /// WordsForOperand: compute number of words for storing value of tree.
    pub fn p5_words_for_operand(&self, t: Link) -> u32 {
        match t.kind() {
            L::Lit(_) | L::Str(_) => 1,
            L::Symbol(index) => self.p5_words_for_sei(self.own.id_type(index)),
            L::Subtree(_) => self.own.words_for_type(self.p5_operand_type(t)),
            L::Hash(_) => 0,
        }
    }

    pub fn p5_words_for_sei(&self, sei: SEIndex) -> u32 {
        if sei == SE_NULL { 0 } else { self.own.words_for_type(self.own.under_type(sei)) }
    }

    /// WordsForString: computed for the object machine.
    pub fn p5_words_for_string(&self, n_chars: u32) -> u32 { (n_chars + 1) / 2 + 2 }
}
