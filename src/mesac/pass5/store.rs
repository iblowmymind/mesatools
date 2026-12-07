//! Store: assignment, extraction (record destructuring), and the
//! initialization of procedure variables and strings.

use super::*;
use crate::mesac::symops::BitAddress;
use crate::mesac::L;

impl Compiler {
    /// The StoreOptions of an assign or assignx node.
    fn p5so_options(&self, node: TreeIndex, expr: bool) -> StoreOptions {
        StoreOptions { expr, init: self.own.tn_attr1(node), counted: self.own.tn_attr2(node), composite: self.own.tn_attr3(node) }
    }

    /// Assign: generates code for assignment statement (RRA).
    pub fn p5_assign(&mut self, node: TreeIndex) {
        let (s1, s2) = (self.own.son(node, 1), self.own.son(node, 2));
        let o = self.p5so_options(node, false);
        self.p5so_com_assign(s1, s2, o);
    }

    /// AssignExp: generates code for assignment expression (RRA).
    pub fn p5_assign_exp(&mut self, node: TreeIndex) -> Lexeme {
        let (s1, s2) = (self.own.son(node, 1), self.own.son(node, 2));
        let o = self.p5so_options(node, true);
        self.p5so_com_assign(s1, s2, o)
    }

    /// ComAssign: can support counted assignments (RRA).
    fn p5so_com_assign(&mut self, t1: Link, t2: Link, options: StoreOptions) -> Lexeme {
        let mut t2 = t2;
        let long_address_lhs = self.p5_long_tree_address(t1);
        let mut aligned = false;
        let mut l = NULL_LEX;
        let mut nbits = self.p5_bits_for_operand(t1);
        loop {
            // until we get to something interesting
            match self.own.op_name(t2) {
                nn::PAD => {
                    t2 = self.own.nth_son(t2, 1);
                    aligned = true;
                    nbits = self.p5_bits_for_operand(t2);
                }
                nn::CAST | nn::SAFEN => t2 = self.own.nth_son(t2, 1),
                _ => break,
            }
        }
        match self.own.op_name(t2) {
            nn::CONSTRUCT => {
                let n = self.own.get_node(t2);
                if options.expr { l = self.p5_construct_exp(t1, n, options) }
                else { self.p5_construct(t1, n, options) }
                return l;
            }
            nn::UNION => if !options.expr {
                self.p5_variant_construct(t1, t2, options);
                return l;
            },
            nn::ROWCONS => {
                if !long_address_lhs || options.counted {
                    let n = self.own.get_node(t2);
                    return self.p5_row_cons(t1, n, options);
                } else if nbits > 2 * WORD_LENGTH {
                    let tlex = self.p5_gen_temp_lex((nbits + WORD_LENGTH - 1) / WORD_LENGTH);
                    let n = self.own.get_node(t2);
                    self.p5_row_cons(Link::symbol(tlex.sei()), n, p5so_temp_options(options));
                    t2 = Link::symbol(tlex.sei());
                }
            }
            nn::ALL => {
                let n = self.own.get_node(t2);
                return self.p5_all(t1, n, options);
            }
            _ => {}
        }
        let l2 = self.p5_exp(t2);
        let mut rv = self.p5_var_for_lex(l2);
        if nbits <= 2 * WORD_LENGTH && !self.p5_probably_dump_stack(t1) {
            self.p5_load_var(rv);
            let l = self.p5_tos_lex((nbits + WORD_LENGTH - 1) / WORD_LENGTH);
            rv = self.p5_var_for_lex(l);
        }
        let l1 = self.p5_exp(t1);
        let lv = self.p5_var_for_lex(l1);
        if aligned { self.p5_field_of_var(lv, 0, 0, nbits / WORD_LENGTH, nbits % WORD_LENGTH) }
        if options.counted {
            let ot = self.p5_operand_type(t1);
            l = self.p5_cnt_var_var_assign_counted(lv, rv, options, ot);
        } else { l = self.p5_var_var_assign(lv, rv, options.expr) }
        l
    }

    pub fn p5_extract(&mut self, node: TreeIndex) {
        self.p5so_sextract(node);
        self.p5_stk_clear();
    }

    fn p5so_sextract(&mut self, node: TreeIndex) {
        let t1 = self.own.son(node, 1);
        let tsei = self.p5_operand_type(t1);
        let s2 = self.own.son(node, 2);
        let (l, h) = self.p5_with_hf(Hf::FlagIfCall { t: s2, flag: false }, |c| c.p5_exp(s2));
        let transferrec = matches!(h, Hf::FlagIfCall { flag: true, .. });
        let r = self.p5_var_for_lex(l);
        self.p5_extract_from(t1, tsei, r, transferrec);
    }

    pub fn p5_extract_exp(&mut self, node: TreeIndex) -> Lexeme {
        let t1 = self.own.son(node, 1);
        let tsei = self.p5_operand_type(t1);
        let s2 = self.own.son(node, 2);
        let (l, _) = self.p5_with_hf(Hf::RejectIfCall { t: s2 }, |c| c.p5_exp(s2));
        let r = self.p5_var_for_lex(l);
        let (r, rret) = self.p5_reusable_copies(r, md::STORE, false, false);
        self.p5_extract_from(t1, tsei, r, false);
        Lexeme::Bdo(rret)
    }

    pub fn p5_extract_from(&mut self, t1: Link, tsei: RecordSEIndex, r: VarIndex, transferrec: bool) {
        let mut r = r;
        let save_extract_state = (self.p5.xtracting, self.p5.xtractlex, self.p5.xtractsei);
        let fn_field = self.own.rec_argument(tsei);
        let startsei = self.own.first_ctx_se(self.own.rec_field_ctx(tsei));
        let mut sei = startsei;
        let mut isei;
        let node = self.own.get_node(t1);
        let mut soncount = 0u32;
        let mut tbase = VarComponent::default();
        let mut toffset = VarComponent::default();
        let (mut on_stack, mut use_dup) = (false, false);
        let total_bits;
        let mut trash_on_stack = 0u32;

        let xlist = self.own.son(node, 1);
        loop {
            isei = self.own.next_se(sei);
            if isei == ISE_NULL { break }
            isei = self.p5_next_var(isei);
            if isei == ISE_NULL { break }
            sei = isei;
        }
        if self.vi_tag(r) == vt::O {
            let mut var = self.vi_var(r);
            if var.tag == vs::STACK {
                if self.p5_word_aligned(tsei) {
                    trash_on_stack = var.wd;
                    var.wd = 0;
                    self.set_vi_var(r, var);
                    toffset = var;
                    if trash_on_stack != 0 { self.p5_mod_component(&mut toffset, trash_on_stack, 0) }
                    self.p5_release_var_item(r);
                    on_stack = true;
                } else {
                    // copy whole thing to temp
                    let v = self.p5_copy_to_temp(r, ISE_NULL).0;
                    r = self.p5_o_var_item(v);
                }
            }
        }
        if !on_stack {
            let mut bor = self.p5_make_bo(r);
            if bor == VAR_NULL {
                // not addressable; r was not freed in this case
                let v = self.p5_copy_to_temp(r, ISE_NULL).0;
                r = self.p5_o_var_item(v);
                bor = self.p5_make_bo(r); // it will work this time
            }
            tbase = self.vi_base(bor);
            toffset = self.vi_offset(bor);
            self.p5_release_var_item(bor);
            if tbase.w_size > 1 { tbase = self.p5_easily_loadable(tbase, md::STORE) }
            else if !self.p5_easy_to_load(tbase, md::STORE) {
                self.p5_load_component(tbase);
                use_dup = true;
            }
        }
        total_bits = toffset.w_size * WORD_LENGTH + toffset.b_size;
        self.scan_list(xlist, &mut |_, t| if t != TREE_NULL { soncount += 1 });
        if soncount == 0 {
            if on_stack { trash_on_stack += (total_bits + (WORD_LENGTH - 1)) / WORD_LENGTH }
        } else {
            self.p5.xtracting = true;
            let v = self.reverse_update_list(xlist, &mut |c, t| {
                // ExtractItem
                let (posn, size): (BitAddress, u32) = if fn_field { c.own.fn_field(sei) } else { c.p5_field_address(sei) };
                if t != TREE_NULL {
                    let sub_node = c.own.get_node(t);
                    let rr;
                    let mut offset;
                    let mut base = VarComponent::default();
                    soncount -= 1;
                    if on_stack { offset = toffset } // original record on stack
                    else {
                        if use_dup {
                            if transferrec || soncount > 0 { c.p5_stk_dup(false) }
                            base = c.p5_tos_component(1);
                        } else { base = tbase }
                        offset = toffset;
                    }
                    c.p5_field_of_component(&mut offset, posn.wd, posn.bd, size / WORD_LENGTH, size % WORD_LENGTH);
                    if !fn_field && total_bits <= WORD_LENGTH {
                        c.p5_adjust_component(&mut offset, tsei, sei, total_bits);
                    }
                    if on_stack { rr = c.p5_o_var_item(offset) }
                    else {
                        rr = c.p5_gen_var_item(vt::BO);
                        c.p5vu_set_header(rr, vt::BO);
                        c.set_vi_base(rr, base);
                        c.set_vi_offset(rr, offset);
                    }
                    c.p5.xtractlex = Lexeme::Bdo(rr);
                    c.p5.xtractsei = sei;
                    match c.own.tn_name(sub_node) {
                        nn::ASSIGN => c.p5_assign(sub_node),
                        nn::EXTRACT => c.p5so_sextract(sub_node),
                        _ => panic!("ExtractItem"),
                    }
                } else if on_stack { c.p5_stk_pop(size / WORD_LENGTH) }
                sei = c.p5_prev_var(startsei, sei);
                t
            });
            self.own.set_son(node, 1, v);
        }
        if transferrec {
            if !use_dup { self.p5_load_component(tbase) }
            self.p5_out0(fop::qFF);
        }
        for _ in 0..trash_on_stack { self.p5_stk_pop(1) }
        (self.p5.xtracting, self.p5.xtractlex, self.p5.xtractsei) = save_extract_state;
    }

    /// ProbablyDumpStack: only a hint.
    pub fn p5_probably_dump_stack(&self, t: Link) -> bool {
        let node = match t.kind() { L::Subtree(index) => index, _ => return false };
        let s = |n| self.own.son(node, n);
        match self.own.tn_name(node) {
            nn::LOOPHOLE | nn::PAD | nn::CHOP | nn::UPARROW | nn::DOT | nn::DOLLAR | nn::NOT =>
                self.p5_probably_dump_stack(s(1)),
            nn::AND | nn::OR => self.p5_probably_dump_stack(s(2)) || self.p5_probably_dump_stack(s(1)),
            nn::PLUS | nn::MINUS | nn::TIMES | nn::DIV | nn::MOD | nn::INDEX | nn::DINDEX | nn::SEQINDEX =>
                self.p5_probably_dump_stack(s(2)) || self.p5_probably_dump_stack(s(1)),
            nn::IFX => self.p5_probably_dump_stack(s(3)) || self.p5_probably_dump_stack(s(2))
                || self.p5_probably_dump_stack(s(1)),
            n if (nn::REL_E..=nn::NOTIN).contains(&n) =>
                self.p5_probably_dump_stack(s(2)) || self.p5_probably_dump_stack(s(1)),
            n if (nn::CALLX..=nn::JOINX).contains(&n) => true,
            _ => false,
        }
    }

    /// SAssign: assigns to a simple variable from the stack.
    pub fn p5_s_assign(&mut self, sei: ISEIndex) {
        let var = self.p5_component_for_se(sei);
        self.p5_store_component(var);
    }

    /// SLAssign (obsolete?).
    pub fn p5_sl_assign(&mut self, sei: ISEIndex, l: Lexeme, exp: bool, nwords: u32) {
        self.p5_tll_assign(TREE_NULL, Lexeme::Se(sei), l, exp, nwords * WORD_LENGTH);
    }

    /// TTAssign: not called for counted assignments (RRA).
    pub fn p5_tt_assign(&mut self, t1: Link, t2: Link) {
        self.p5so_com_assign(t1, t2, StoreOptions { expr: false, ..Default::default() });
    }

    /// TLLAssign (obsolete?).
    pub fn p5_tll_assign(&mut self, leftson: Link, leftlex: Lexeme, l: Lexeme, exp: bool, nbits: u32) {
        let _ = nbits;
        let mut leftlex = leftlex;
        let rightr = self.p5_var_for_lex(l);
        if leftson != TREE_NULL { leftlex = self.p5_exp(leftson) }
        let leftr = self.p5_var_for_lex(leftlex);
        self.p5_var_var_assign(leftr, rightr, exp);
    }

    pub fn p5_assign_text(&mut self, coffset: u32, foffset: u32) {
        self.p5_stk_mark();
        self.p5_out1(fop::qLCO, coffset);
        self.p5_sys_call_n(0o174, 2); // CedarSD.sInitHeapLiteral
        let r = self.p5_gen_var_item(vt::O);
        let mut var = VarComponent::new(vs::FRAME);
        var.w_size = 2;
        var.level = LG;
        var.wd = foffset;
        self.p5vu_set_header(r, vt::O);
        self.set_vi_var(r, var);
        self.p5_store_var(r);
    }

    /// BodyInit: assigns proc. desc for proc. variable.
    pub fn p5_body_init(&mut self, node: TreeIndex) -> Lexeme {
        let bti = self.own.tn_info(node);
        self.p5.fileindex = self.own.bb_source_index(bti);
        self.p5_push_lproc_desc(bti);
        self.p5_tos_lex(1)
    }

    pub fn p5_proc_init(&mut self, node: TreeIndex) {
        let bti = self.own.tn_info(node);
        if self.own.bb_nesting(bti) == body::INNER {
            let mut var = VarComponent::new(vs::PDESC);
            var.w_size = 2;
            var.ep = self.own.bb_entry_index(bti);
            var.part = pdp::ALL;
            self.p5_load_component(var);
            let fo = self.own.bb_frame_offset(bti);
            self.p5_out1(fop::qSLD, fo);
        }
        self.p5.tail_jump_ok = false;
    }

    /// StringInit: inits string storage and pushes pointer on stack.
    pub fn p5_string_init(&mut self, node: TreeIndex) -> Lexeme {
        let s2 = self.own.son(node, 2);
        let nchars = self.p5_tree_literal_value(s2);
        let l = self.p5_gen_string_body_lex(nchars);
        let r = self.p5_var_for_lex(l);
        let long = self.p5_load_address(r, false);
        self.p5_free_temp_sei(l.sei());
        self.p5_push_lit_val(0);
        self.p5_push_lit_val(nchars);
        if long {
            self.p5_out1(fop::qPSDL, 0);
            self.p5_tos_lex(2)
        } else {
            self.p5_out1(fop::qPSD, 0);
            self.p5_tos_lex(1)
        }
    }
}

/// TempOptions.
fn p5so_temp_options(options: StoreOptions) -> StoreOptions {
    StoreOptions { init: true, counted: false, ..options }
}
