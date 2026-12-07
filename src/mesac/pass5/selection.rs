//! SelectionCode: CASE statements and expressions (with branch tables),
//! discrimination with binding (WITH ... SELECT), NARROW and ISTYPE.

use super::*;
use super::sdd;
use crate::mesac::L;

/// The item procedure CaseDriver calls for each arm: (node, isExp,
/// tempSei, failLabel) -> (r, tSei).
type CaseItemProc<'a> = &'a mut dyn FnMut(&mut Compiler, TreeIndex, bool, ISEIndex, LabelCCIndex) -> (VarIndex, ISEIndex);

const INIT: StoreOptions = StoreOptions { expr: false, init: true, counted: false, composite: false };

impl Compiler {
    fn p5sel_case_driver(&mut self, node: TreeIndex, is_exp: bool, item: CaseItemProc,
            end_case_label: LabelCCIndex) -> Lexeme {
        let case_end_label = self.p5_label_alloc();
        let case_lp_end_label = self.p5_label_alloc();
        let n_words = if is_exp { self.own.words_for_type(self.own.tn_info(node)) } else { 0 };
        let mut val_tsei = ISE_NULL;
        let mut all_const = false;

        if is_exp {
            all_const = true;
            self.p5_enumerate_case_arms(node, &mut |c, t| {
                // CheckConst
                all_const = all_const && c.p5_tree_literal(t);
            });
        } else { self.p5_purge_pend_temp_list() }

        self.p5.hf.push(Hf::Reject);
        let s2 = self.own.son(node, 2);
        let s2 = self.update_list(s2, &mut |c, t| {
            // CaseItem
            let fail_label = c.p5_label_alloc();
            let mut long = false;
            let n = c.own.get_node(t);
            let (r, ts) = item(c, n, is_exp, val_tsei, fail_label);
            val_tsei = ts;
            if is_exp {
                let (_, lg, ts) = c.p5_normalize_exp(r, val_tsei, all_const);
                long = lg;
                val_tsei = ts;
                c.p5_stk_reset_to_mark();
            }
            c.p5_out_jump(jt::JUMP, if long { case_lp_end_label } else { case_end_label });
            c.p5_insert_label(fail_label);
            c.own.free_tree(t)
        });
        let s2 = self.own.free_tree(s2);
        self.own.set_son(node, 2, s2);
        if self.p5.case_cv_state == ccvs::SINGLE_LOADED { self.p5_out0(fop::qDIS) }
        if end_case_label != LABEL_CC_NULL { self.p5_insert_label(end_case_label) }
        if is_exp {
            let s3 = self.own.son(node, 3);
            let (r, ts) = self.p5sel_case_value(s3, val_tsei);
            val_tsei = ts;
            let long = self.p5_normalize_exp(r, val_tsei, all_const).1;
            self.p5_out_jump(jt::JUMP, if long { case_lp_end_label } else { case_end_label });
            self.p5_stk_delete_to_mark();
        } else {
            let s3 = self.own.son(node, 3);
            let s3 = self.p5_statement_tree(s3);
            self.own.set_son(node, 3, s3);
        }
        self.p5.hf.pop();

        self.p5_insert_label(case_end_label);
        let long_exp_value = self.cc_jumplist(case_lp_end_label) != JUMP_CC_NULL;
        if long_exp_value {
            // unreached if all arms long
            self.p5_stk_off();
            self.p5_out0(fop::qLP);
            self.p5_stk_on();
        }
        self.p5_insert_label(case_lp_end_label);
        if val_tsei != ISE_NULL { self.p5_release_temp_lex(Lexeme::Se(val_tsei)) }
        if is_exp {
            self.p5_stk_incr(if n_words <= 2 { n_words } else if long_exp_value { 2 } else { 1 });
            self.p5_normal_lex(n_words, long_exp_value, all_const)
        } else { NULL_LEX }
    }

    fn p5sel_case_value(&mut self, t: Link, o_tsei: ISEIndex) -> (VarIndex, ISEIndex) {
        let mut tsei = o_tsei;
        let setup_temp = |c: &mut Compiler, tsei: &mut ISEIndex| {
            if *tsei == ISE_NULL {
                let n = c.p5_words_for_operand(t);
                *tsei = c.p5_gen_anon_lex(n).sei();
            }
        };
        let r = match self.own.op_name(t) {
            nn::CONSTRUCT => {
                setup_temp(self, &mut tsei);
                let n = self.own.get_node(t);
                self.p5_construct(Link::symbol(tsei), n, INIT);
                self.p5_var_for_lex(Lexeme::Se(tsei))
            }
            nn::UNION => {
                setup_temp(self, &mut tsei);
                self.p5_variant_construct(Link::symbol(tsei), t, INIT);
                self.p5_var_for_lex(Lexeme::Se(tsei))
            }
            nn::ROWCONS => {
                setup_temp(self, &mut tsei);
                let n = self.own.get_node(t);
                self.p5_row_cons(Link::symbol(tsei), n, INIT);
                self.p5_var_for_lex(Lexeme::Se(tsei))
            }
            nn::ALL => {
                setup_temp(self, &mut tsei);
                let n = self.own.get_node(t);
                self.p5_all(Link::symbol(tsei), n, INIT);
                self.p5_var_for_lex(Lexeme::Se(tsei))
            }
            // mergecons => ...
            _ => { let l = self.p5_exp(t); self.p5_var_for_lex(l) }
        };
        (r, tsei)
    }

    /// CaseStmtExp: generate code for CASE statment and expression.
    pub fn p5_case_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme {
        let s1 = self.own.son(root_node, 1);
        let cv_size = self.p5_words_for_operand(s1);
        let save_mw_case_cv = self.p5.mw_case_cv;
        let save_extracting = self.p5.xtracting;
        let save_case_cv_state = self.p5.case_cv_state;
        let mut cv_tlex = NULL_LEX;
        self.p5.xtracting = false;
        if is_exp { self.p5_stk_mark() }
        let (l, _) = self.p5_with_hf(Hf::Reject, |c| c.p5_exp(s1));
        let cvr = self.p5_var_for_lex(l);
        if cv_size == 1 {
            self.p5_load_var(cvr);
            self.p5.case_cv_state = ccvs::SINGLE_LOADED;
        } else {
            cv_tlex = self.p5_gen_anon_lex(cv_size);
            let v = self.p5_copy_to_temp(cvr, cv_tlex.sei()).0;
            let r = self.p5_o_var_item(v);
            self.p5.mw_case_cv = Lexeme::Bdo(r);
            self.p5.case_cv_state = ccvs::MULTI;
        }
        let lex = self.p5sel_case_driver(root_node, is_exp, &mut |c, n, e, ts, fl| c.p5sel_case_item(n, e, ts, fl), LABEL_CC_NULL);
        if cv_tlex != NULL_LEX {
            self.p5_release_temp_lex(cv_tlex);
            let cv = self.p5.mw_case_cv;
            self.p5_release_lex(cv);
        }
        self.p5.mw_case_cv = save_mw_case_cv;
        self.p5.case_cv_state = save_case_cv_state;
        self.p5.xtracting = save_extracting;
        for i in 1..=3 {
            let s = self.own.son(root_node, i);
            let s = self.own.free_tree(s);
            self.own.set_son(root_node, i, s);
        }
        if self.own.tn_n_sons(root_node) > 3 {
            let s4 = self.own.son(root_node, 4);
            self.own.set_shared(s4, false);
        }
        lex
    }

    /// CaseItem: generate code for a CASE item.
    fn p5sel_case_item(&mut self, node: TreeIndex, is_exp: bool, temp_sei: ISEIndex, fail_label: LabelCCIndex) -> (VarIndex, ISEIndex) {
        if self.own.tn_name(node) == nn::CASESWITCH {
            return self.p5sel_branch(node, is_exp, temp_sei, fail_label);
        }
        let t_sei = temp_sei;
        let s1 = self.own.son(node, 1);
        self.p5_case_test(s1, fail_label);
        let r;
        if is_exp {
            // [r, tempSei] _ CaseValue[...]: the new temporary goes to the
            // parameter tempSei, not to the result tSei (as in Mesa)
            let s2 = self.own.son(node, 2);
            r = self.p5sel_case_value(s2, temp_sei).0;
        } else {
            let s2 = self.own.son(node, 2);
            let s2 = self.p5_statement_tree(s2);
            self.own.set_son(node, 2, s2);
            r = VAR_NULL;
        }
        (r, t_sei)
    }

    pub fn p5_case_test(&mut self, t: Link, fail_label: LabelCCIndex) {
        let n = self.own.list_length(t);
        if n == 1 { self.p5_flow_tree(t, false, fail_label) }
        else {
            let last_son = n - 1;
            let mut this_son = 0;
            let item_label = self.p5_label_alloc();
            self.scan_list(t, &mut |c, t| {
                // Test
                if this_son != last_son { c.p5_flow_tree(t, true, item_label); this_son += 1 }
                else { c.p5_flow_tree(t, false, fail_label); c.p5_insert_label(item_label) }
            });
        }
    }

    /// NewBranches: sees if any new branches need to be added to branch
    /// table.
    fn p5sel_new_branches(&mut self, t: Link, item_label: LabelCCIndex, fail_label: LabelCCIndex,
            bt: &mut Vec<LabelCCIndex>) -> bool {
        let mut new = false;
        self.scan_list(t, &mut |c, t| {
            // AddEntry
            let i = c.p5_tree_literal_value(t) as usize;
            if bt[i] == fail_label { bt[i] = item_label; new = true }
        });
        new
    }

    /// Branch: generate code for case switch if range is densely packed.
    fn p5sel_branch(&mut self, node: TreeIndex, is_exp: bool, temp_sei: ISEIndex, fail_label: LabelCCIndex) -> (VarIndex, ISEIndex) {
        let mut n_words = 0;
        let mut first = true;
        let mut all_const = false;
        let mut t_sei = temp_sei;
        if is_exp {
            all_const = true;
            let s3 = self.own.son(node, 3);
            self.scan_list(s3, &mut |c, t| {
                // LookForConst: t is a casetest node
                match t.kind() {
                    L::Subtree(index) => { let s = c.own.son(index, 2); all_const = all_const && c.p5_tree_literal(s) }
                    _ => panic!("LookForConst"),
                }
            });
        }
        let s2 = self.own.son(node, 2);
        let range = self.p5_tree_literal_value(s2);
        let val_label = self.p5_label_alloc();
        let val_lp_label = self.p5_label_alloc();
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        self.p5_push_lit_val(range);
        self.p5_stk_decr(2);
        self.p5_ccell_alloc(cct::OTHER);
        let cp = self.p5.codeptr;
        // obody _ table[btab: , tableSize: range, taboffset: ]
        self.set_cc_otag(cp, ot::TABLE);
        self.set_cc_table_size(cp, range);
        let btcp = self.p5.codeptr;
        self.p5_out_jump(jt::JUMP_CA, fail_label);
        let mut bt: Vec<LabelCCIndex> = vec![fail_label; range as usize];
        let s3 = self.own.son(node, 3);
        let s3 = self.update_list(s3, &mut |c, t| {
            // CaseItem
            if let L::Subtree(b_node) = t.kind() {
                // is an item
                let mut long = false;
                let item_label = c.p5_label_alloc();
                let bs1 = c.own.son(b_node, 1);
                if c.p5sel_new_branches(bs1, item_label, fail_label, &mut bt) {
                    c.p5_insert_label(item_label);
                    if is_exp {
                        if first { first = false } else { c.p5_stk_reset_to_mark() }
                        let bs2 = c.own.son(b_node, 2);
                        let (tr, ts) = c.p5sel_case_value(bs2, t_sei);
                        t_sei = ts;
                        let (nw, lg, ts) = c.p5_normalize_exp(tr, t_sei, all_const);
                        n_words = nw;
                        long = lg;
                        t_sei = ts;
                    } else {
                        let bs2 = c.own.son(b_node, 2);
                        let bs2 = c.p5_statement_tree(bs2);
                        c.own.set_son(b_node, 2, bs2);
                    }
                    c.p5_out_jump(jt::JUMP, if long { val_lp_label } else { val_label });
                } else { c.p5_free_chunk(item_label, SIZE_LABEL_CC) }
            }
            c.own.free_tree(t)
        });
        let s3 = self.own.free_tree(s3);
        self.own.set_son(node, 3, s3);
        let save_code_ptr = self.p5.codeptr;
        self.p5.codeptr = btcp;
        for i in 0..range as usize { self.p5_out_jump(jt::JUMP_C, bt[i]) }
        self.p5.codeptr = save_code_ptr;
        self.p5_insert_label(val_label);
        let long_exp = self.cc_jumplist(val_lp_label) != JUMP_CC_NULL;
        if long_exp { self.p5_out0(fop::qLP) }
        self.p5_insert_label(val_lp_label);
        if is_exp {
            let l = self.p5_normal_lex(n_words, long_exp, all_const);
            (self.p5_var_for_lex(l), t_sei)
        } else { (VAR_NULL, t_sei) }
    }

    /// BindStmtExp: discrimination with copying.
    pub fn p5_bind_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme {
        let save_mw_case_cv = self.p5.mw_case_cv;
        let save_extracting = self.p5.xtracting;
        let save_case_cv_state = self.p5.case_cv_state;
        let type_lex = NULL_LEX;
        let mut pushable_tag = false;
        let mut n_items = 0u32;
        let s1 = self.own.son(root_node, 1);
        let source_type = self.p5_operand_type(s1);

        let mut bind_item = |c: &mut Compiler, node: TreeIndex, is_exp: bool, temp_sei: ISEIndex, fail_label: LabelCCIndex| -> (VarIndex, ISEIndex) {
            let bti = c.own.tn_info(node);
            let sub_node = c.own.get_node(c.own.son(node, 1));
            let typ = c.own.id_type(c.own.get_se(c.own.son(sub_node, 1)));
            let indirect = c.own.tn_attr1(node);
            n_items += 1;
            let mut t_sei = temp_sei;
            c.p5_enter_block(bti, false);
            let sub_type = if c.own.tn_attr2(root_node) { panic!("BindItem: attr2") }
                else if indirect { c.p5_referent_type(source_type) } else { source_type };
            {
                let save_cv_state = c.p5.case_cv_state;
                c.p5.case_cv_state = ccvs::MULTI; // the value being discriminated
                if c.own.tn_attr3(node) {
                    let target = if indirect { c.p5_referent_type(typ) } else { typ };
                    let long = indirect && c.own.words_for_type(source_type) != 1;
                    pushable_tag = c.p5sel_test_tag(sub_type, target, fail_label, indirect, long, pushable_tag);
                }
                c.p5_assign(sub_node);
                c.p5.case_cv_state = save_cv_state;
            }
            let r;
            if is_exp {
                let s2 = c.own.son(node, 2);
                let (rr, ts) = c.p5sel_case_value(s2, t_sei);
                r = rr;
                t_sei = ts;
            } else {
                let s2 = c.own.son(node, 2);
                let s2 = c.p5_statement_tree(s2);
                c.own.set_son(node, 2, s2);
                r = VAR_NULL;
            }
            c.p5_exit_block(bti);
            (r, t_sei)
        };

        let mut end_case_label = LABEL_CC_NULL;
        self.p5.xtracting = false;
        self.p5_stk_dump();
        if is_exp { self.p5_stk_mark() }
        let attr1 = self.own.tn_attr1(root_node);
        self.p5.mw_case_cv = self.p5sel_select_arg(s1, attr1);
        if self.own.tn_attr2(root_node) { panic!("BindStmtExp: attr2") }
        else if attr1 {
            let t = self.p5sel_nil_predicate(source_type);
            end_case_label = self.p5_label_alloc();
            self.p5.case_cv_state = ccvs::MULTI;
            self.p5_flow_tree(t, true, end_case_label);
            self.own.free_tree(t);
        }
        let lex = self.p5sel_case_driver(root_node, is_exp, &mut bind_item, end_case_label);
        if type_lex != NULL_LEX { self.p5_release_temp_lex(type_lex) }
        let cv = self.p5.mw_case_cv;
        self.p5_release_lex(cv);
        self.p5.mw_case_cv = save_mw_case_cv;
        self.p5.case_cv_state = save_case_cv_state;
        self.p5.xtracting = save_extracting;
        lex
    }

    fn p5sel_select_arg(&mut self, t: Link, indirect: bool) -> Lexeme {
        let (l, _) = self.p5_with_hf(Hf::Reject, |c| c.p5_exp(t));
        let r;
        if indirect {
            let v = self.p5_component_for_lex(l, false);
            let v = self.p5_easily_loadable(v, md::LOAD);
            r = self.p5_o_var_item(v);
        } else {
            let vl = self.p5_var_for_lex(l);
            let (r1, rn) = self.p5_reusable_copies(vl, md::LOAD, false, true);
            r = rn;
            self.p5_release_var_item(r1);
        }
        Lexeme::Bdo(r)
    }

    fn p5sel_push_copy(&mut self, l: Lexeme) {
        let c = self.p5_copy_lex(l);
        self.p5_push_lex(c);
    }

    fn p5sel_check_union(&self, u_type: CSEIndex) {
        if !(self.own.se_is_cons(u_type) && self.own.cons_tag(u_type) == tc::UNION) { panic!("not a union") }
    }

    fn p5sel_test_tag(&mut self, typ: SEIndex, target: SEIndex, fail_label: LabelCCIndex,
            indirect: bool, long: bool, on_stack: bool) -> bool {
        let mut on_stack = on_stack;
        let pushable;
        let link = self.own.type_link(target);
        let sub_link = self.own.under_type(link);
        let u_type = self.own.under_type(self.own.id_type(self.own.variant_field(sub_link)));
        if self.own.under_type(typ) != sub_link {
            // discriminate to the link type
            self.p5sel_test_tag(typ, link, fail_label, indirect, long, on_stack);
            on_stack = false;
            pushable = false;
        } else { pushable = true } // should force non-commutativity
        self.p5sel_check_union(u_type);
        let save_cv_state = self.p5.case_cv_state;
        let tag_sei = self.own.union_tag_sei(u_type);
        self.own.push_tree(TREE_NULL);
        if on_stack { self.p5.case_cv_state = ccvs::SINGLE }
        else {
            // CPtr.caseCVState = multi
            self.p5sel_push_tag_access(sub_link, tag_sei, indirect, long);
        }
        let vt = self.p5_variant_tag(target, self.own.union_case_ctx(u_type));
        let lit = self.p5_make_tree_literal(vt);
        self.own.push_tree(lit);
        self.own.push_node(nn::REL_E, 2);
        let tb = self.data.type_bool;
        self.own.set_info(tb);
        let t = self.own.pop_tree();
        self.p5_flow_tree(t, false, fail_label);
        self.own.free_tree(t);
        self.p5.case_cv_state = save_cv_state;
        pushable
    }

    /// The uparrow/cast and dollar nodes that select the tag field of the
    /// value on the tree stack.
    fn p5sel_push_tag_access(&mut self, sub_link: CSEIndex, tag_sei: ISEIndex, indirect: bool, long: bool) {
        if indirect {
            self.own.push_node(nn::UPARROW, 1);
            self.own.set_attr(1, false);
            self.own.set_attr(2, long);
        } else { self.own.push_node(nn::CAST, 1) }
        self.own.set_info(sub_link);
        self.own.push_se(tag_sei);
        self.own.push_node(nn::DOLLAR, 2);
        let tt = self.own.under_type(self.own.id_type(tag_sei));
        self.own.set_info(tt);
        self.own.set_attr(2, long);
    }

    fn p5sel_tag_predicate(&mut self, typ: SEIndex, target: SEIndex, indirect: bool, long: bool) -> Link {
        let link = self.own.type_link(target);
        let sub_link = self.own.under_type(link);
        let u_type = self.own.under_type(self.own.id_type(self.own.variant_field(sub_link)));
        self.p5sel_check_union(u_type);
        let tag_sei = self.own.union_tag_sei(u_type);
        self.own.push_tree(TREE_NULL);
        self.p5sel_push_tag_access(sub_link, tag_sei, indirect, long);
        let vt = self.p5_variant_tag(target, self.own.union_case_ctx(u_type));
        let lit = self.p5_make_tree_literal(vt);
        self.own.push_tree(lit);
        self.own.push_node(nn::REL_E, 2);
        let tb = self.data.type_bool;
        self.own.set_info(tb);
        if self.own.under_type(typ) != sub_link {
            // discriminate to the link type
            let p = self.p5sel_tag_predicate(typ, link, indirect, long);
            self.own.push_tree(p);
            self.own.push_node(nn::AND, -2);
        }
        self.own.pop_tree()
    }

    /// TypePredicate: attrs, son[1] as in narrow, istype.
    fn p5sel_type_predicate(&mut self, source: CSEIndex, dest: SEIndex, node: TreeIndex) -> Link {
        let mut t = TREE_NULL;
        let indirect = self.own.tn_attr1(node);
        let long = indirect && self.own.words_for_type(source) == 2;
        let typ = if self.own.tn_attr2(node) { panic!("TypePredicate: attr2") }
            else if indirect { self.p5_referent_type(source) } else { source };
        if self.own.tn_attr3(node) {
            // add NIL test here if not attr2?
            let target = if indirect { self.p5_referent_type(dest) } else { dest };
            let p = self.p5sel_tag_predicate(typ, target, indirect, long);
            self.own.push_tree(p);
            if t != TREE_NULL { self.own.push_tree(t); self.own.push_node(nn::AND, -2) }
            t = self.own.pop_tree();
        }
        t
    }

    fn p5sel_nil_predicate(&mut self, typ: CSEIndex) -> Link {
        self.own.push_tree(TREE_NULL);
        match self.own.words_for_type(typ) {
            1 => { let l = self.p5_make_tree_literal(0); self.own.push_tree(l) }
            2 => {
                let zeros = [0u16, 0u16];
                let l = self.p5_make_long_tree_literal(&zeros, typ);
                self.own.push_tree(l);
            }
            _ => panic!("NilPredicate"),
        }
        self.own.push_node(nn::REL_E, 2);
        let tb = self.data.type_bool;
        self.own.set_info(tb);
        self.own.pop_tree()
    }

    fn p5sel_or_test(&mut self, t1: Link, t2: Link) -> Link {
        self.own.push_tree(t1);
        self.own.push_tree(t2);
        self.own.push_node(nn::OR, 2);
        let tb = self.data.type_bool;
        self.own.set_info(tb);
        self.own.pop_tree()
    }

    pub fn p5_narrow_exp(&mut self, node: TreeIndex) -> Lexeme {
        let save_mw_case_cv = self.p5.mw_case_cv;
        let save_extracting = self.p5.xtracting;
        let save_case_cv_state = self.p5.case_cv_state;
        let e_label = self.p5_label_alloc();
        let indirect = self.own.tn_attr1(node);
        let s1 = self.own.son(node, 1);
        let source_type = self.p5_operand_type(s1);
        let s2 = self.own.son(node, 2);
        let target_type = if s2 != TREE_NULL { self.p5_type_for_tree(s2) } else { self.own.tn_info(node) };
        let n_words = self.own.words_for_type(source_type);
        let counted = indirect && self.own.rc_type(source_type) == ref_class::SIMPLE;
        let l;
        self.p5.xtracting = false;
        self.p5_stk_dump();
        self.p5_stk_mark();
        let mut t = self.p5sel_type_predicate(source_type, target_type, node);
        if indirect != self.own.tn_attr2(node) {
            let np = self.p5sel_nil_predicate(source_type);
            t = self.p5sel_or_test(np, t);
        }
        self.p5.mw_case_cv = self.p5sel_select_arg(s1, indirect);
        self.p5.case_cv_state = ccvs::MULTI;
        if indirect { let cv = self.p5.mw_case_cv; self.p5sel_push_copy(cv) }
        self.p5_flow_tree(t, true, e_label);
        self.own.free_tree(t);
        if indirect {
            if counted { panic!("NarrowExp: counted") }
            self.p5_stk_pop(n_words); // throw away pointer on this arm of conditional
            self.p5_stk_mark();
            self.p5_sys_call(sdd::S_NARROW_FAULT);
            let cv = self.p5.mw_case_cv;
            self.p5_release_lex(cv);
            self.p5_stk_incr(n_words); // the pointer is already there from PushCopy
            l = self.p5_tos_lex(n_words);
        } else {
            let len = self.own.words_for_type(self.own.under_type(target_type));
            self.p5_stk_dump();
            self.p5_stk_mark();
            self.p5_sys_call(sdd::S_NARROW_FAULT);
            if len == n_words { l = self.p5.mw_case_cv }
            else {
                // simulate a chop
                let cv = self.p5.mw_case_cv;
                let r = self.p5_var_for_lex(cv);
                self.p5_field_of_var_only(r, 0, 0, len, 0);
                l = Lexeme::Bdo(r);
            }
        }
        self.p5.mw_case_cv = save_mw_case_cv;
        self.p5.case_cv_state = save_case_cv_state;
        self.p5.xtracting = save_extracting;
        let c = if self.own.tn_n_sons(node) > 2 { self.own.son(node, 3) } else { TREE_NULL };
        self.p5_call_catch(c);
        self.p5_insert_label(e_label);
        self.p5_stk_un_mark();
        l
    }

    pub fn p5_type_rel(&mut self, node: TreeIndex, tf: bool, label: LabelCCIndex) {
        let save_mw_case_cv = self.p5.mw_case_cv;
        let save_extracting = self.p5.xtracting;
        let save_case_cv_state = self.p5.case_cv_state;
        let s1 = self.own.son(node, 1);
        let source_type = self.p5_operand_type(s1);
        self.p5.xtracting = false;
        self.p5_stk_dump();
        let s2 = self.own.son(node, 2);
        let dest = self.p5_type_for_tree(s2);
        let mut t = self.p5sel_type_predicate(source_type, dest, node);
        if self.own.tn_attr1(node) || self.own.tn_attr2(node) {
            let np = self.p5sel_nil_predicate(source_type);
            t = self.p5sel_or_test(np, t);
        }
        let attr1 = self.own.tn_attr1(node);
        self.p5.mw_case_cv = self.p5sel_select_arg(s1, attr1);
        self.p5.case_cv_state = ccvs::MULTI;
        self.p5_flow_tree(t, tf, label);
        self.own.free_tree(t);
        let cv = self.p5.mw_case_cv;
        self.p5_release_lex(cv);
        self.p5.mw_case_cv = save_mw_case_cv;
        self.p5.case_cv_state = save_case_cv_state;
        self.p5.xtracting = save_extracting;
    }

    pub fn p5_get_canonical_type(&mut self, _node: TreeIndex) -> Lexeme { panic!("GetCanonicalType") }
}
