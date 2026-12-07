//! Expression: code for expressions (arithmetic, field selection,
//! relocation, constants) and for pushing values onto the stack.

use super::*;
use crate::mesac::log::ec;
use crate::mesac::L;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// recentExp: for debugging.
    pub recent_exp: Link,
}

/// ExprOptions: [expr: TRUE, init: TRUE].
pub const EXPR_OPTIONS: StoreOptions = StoreOptions { expr: true, init: true, counted: false, composite: false };

/// CheckOver: a LONG CARDINAL that must fit a CARDINAL.
fn check_over(lc: u32) -> u32 { if lc > 0xFFFF { panic!("CheckOver") } else { lc } }

/// Log2: is i a power of two, and which.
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
    /// Exp: generates code for an expression.
    pub fn p5_exp(&mut self, t: Link) -> Lexeme {
        let node;
        match t.kind() {
            L::Lit(index) => return Lexeme::Lit(index),
            L::Str(index) => return Lexeme::Str(index),
            L::Symbol(index) => return Lexeme::Se(index),
            L::Subtree(index) => {
                self.p5.expr.recent_exp = t;
                if t == TREE_NULL {
                    if self.p5.xtracting { return self.p5.xtractlex }
                    match self.p5.case_cv_state {
                        ccvs::SINGLE => self.p5_out0(fop::qREC),
                        ccvs::SINGLE_LOADED => self.p5.case_cv_state = ccvs::SINGLE,
                        ccvs::MULTI => { let l = self.p5.mw_case_cv; return self.p5_copy_lex(l) }
                        _ => panic!("Exp: caseCVState"),
                    }
                    return self.p5_tos_lex(1);
                }
                node = index;
            }
            k => panic!("Exp: {k:?}"),
        }
        match self.own.tn_name(node) {
            nn::CASEX => self.p5_case_stmt_exp(node, true),
            nn::ASSIGNX => self.p5_assign_exp(node),
            nn::EXTRACTX => self.p5_extract_exp(node),
            nn::PLUS => self.p5ex_plus_times(node, fop::qFADD, fop::qDADD, fop::qADD),
            nn::MINUS => self.p5ex_minus(node),
            nn::DIV => self.p5ex_div(node),
            nn::MOD => self.p5ex_mod(node),
            nn::TIMES => self.p5ex_plus_times(node, fop::qFMUL, fop::qDMUL, fop::qMUL),
            nn::DOT | nn::UPARROW => self.p5ex_dot_or_uparrow(node),
            nn::RELOC => self.p5_reloc(node),
            nn::DOLLAR => self.p5ex_dollar(node),
            nn::UMINUS => self.p5ex_uminus(node),
            nn::ADDR => self.p5ex_addr(node),
            nn::INDEX => self.p5_index(node),
            nn::DINDEX => self.p5_dindex(node),
            nn::CONSTRUCT => self.p5_construct_exp(TREE_NULL, node, EXPR_OPTIONS),
            nn::ARRAYDESC => self.p5ex_array_desc(node),
            nn::LENGTH => self.p5ex_length(node),
            nn::BASE => self.p5ex_base(node),
            nn::BODY => self.p5_body_init(node),
            nn::ROWCONS => self.p5_row_cons(TREE_NULL, node, EXPR_OPTIONS),
            nn::STRINGINIT => self.p5_string_init(node),
            nn::PAD => {
                let psei = self.own.tn_info(node);
                let n = check_over(self.own.words_for_type(psei));
                let tlex = self.p5_gen_temp_lex(n);
                self.p5_tt_assign(Link::symbol(tlex.sei()), t);
                tlex
            }
            nn::MERGECONS => {
                let psei = self.own.tn_info(node);
                let n = check_over(self.own.words_for_type(psei));
                let tlex = self.p5_gen_temp_lex(n);
                let s1 = self.own.son(node, 1);
                self.p5_tt_assign(Link::symbol(tlex.sei()), s1);
                match self.own.son(node, 2).kind() {
                    L::Subtree(node2) => match self.own.tn_name(node2) {
                        nn::CONSTRUCT => self.p5_construct(Link::symbol(tlex.sei()), node2, EXPR_OPTIONS),
                        nn::ROWCONS => { self.p5_row_cons(Link::symbol(tlex.sei()), node2, EXPR_OPTIONS); }
                        _ => panic!("Exp: mergecons"),
                    },
                    _ => panic!("Exp: mergecons"),
                }
                tlex
            }
            nn::CAST | nn::SAFEN | nn::TEXTLIT | nn::ORD | nn::VAL => { let s1 = self.own.son(node, 1); self.p5_exp(s1) }
            nn::SEQINDEX => self.p5_seq_index(node),
            nn::ITEM => { let s2 = self.own.son(node, 2); self.p5_exp(s2) }
            nn::CALLX | nn::PORTCALLX => self.p5_call_exp(node),
            nn::SUBSTX => self.p5_subst_exp(node),
            nn::SIGNALX => self.p5_sig_exp(node),
            nn::ERRORX => self.p5_err_exp(node),
            nn::SYSERRORX => self.p5_sys_err_exp(node),
            nn::STARTX => self.p5_start_exp(node),
            nn::NEW => self.p5_new(node),
            nn::CREATE => self.p5_create(node),
            nn::MWCONST => self.p5ex_mw_const(node),
            nn::SIGNALINIT => {
                let mut var = VarComponent::new(vs::SIGDESC);
                var.w_size = 2;
                var.sig = self.own.tn_info(node);
                self.p5_load_component(var);
                self.p5_tos_lex(2)
            }
            nn::FORK => self.p5_fork_exp(node),
            nn::JOINX => self.p5_join_exp(node),
            nn::FLOAT => {
                if !self.data.switch('f') { self.p5_stk_dump() }
                let s1 = self.own.son(node, 1);
                self.p5_push_rhs(s1);
                self.p5_out0(fop::qFLOAT);
                self.p5_tos_lex(2)
            }
            nn::NARROW => self.p5_narrow_exp(node),
            nn::CHECK => {
                let s1 = self.own.son(node, 1);
                self.p5_push_rhs(s1);
                let s2 = self.own.son(node, 2);
                self.p5_push_rhs(s2);
                self.p5_out0(fop::qBNDCK);
                self.p5_tos_lex(1)
            }
            nn::CHOP => {
                let len = self.p5_words_for_sei(self.own.tn_info(node));
                let s1 = self.own.son(node, 1);
                let l = self.p5_exp(s1);
                let r = self.p5_var_for_lex(l);
                self.p5_field_of_var_only(r, 0, 0, len, 0);
                Lexeme::Bdo(r)
            }
            nn::ALL => self.p5_all(TREE_NULL, node, EXPR_OPTIONS),
            _ => self.p5_flow_exp(node),
        }
    }

    /// ConstOperand: if t is a literal node, return [TRUE, val(t)].
    fn p5ex_const_operand(&self, t: Link) -> (bool, u32) {
        if self.p5_tree_literal(t) { (true, self.p5_tree_literal_value(t)) } else { (false, 0) }
    }

    /// Plus and Times: generate code for + and * (ops for real, long, short).
    fn p5ex_plus_times(&mut self, node: TreeIndex, op_real: Byte, op_long: Byte, op_short: Byte) -> Lexeme {
        let mut t1 = self.own.son(node, 1);
        let mut t2 = self.own.son(node, 2);
        if self.p5_small_const(t1).0 { std::mem::swap(&mut t1, &mut t2) }
        let (nw, op) = if self.own.tn_attr1(node) {
            if !self.data.switch('f') { self.p5_stk_dump() }
            (2, op_real)
        } else if self.own.tn_attr2(node) { (2, op_long) } else { (1, op_short) };
        let l1 = self.p5_exp(t1);
        let mut op1 = self.p5_component_for_lex(l1, false);
        let l2 = self.p5_exp(t2);
        let mut op2 = self.p5_component_for_lex(l2, false);
        self.p5_load_both(&mut op1, &mut op2, true);
        self.p5_out0(op);
        self.p5_tos_lex(nw)
    }

    /// The stack check of Minus and Div.
    fn p5ex_room_for(&mut self, nw: u32) {
        if !self.p5_stk_room_for(2 * nw) {
            self.p5_stk_dump();
            if self.data.switch('l') { self.log_warning(ec::AWFUL_CODE) }
        }
    }

    /// Minus: generate code for (binary) -.
    fn p5ex_minus(&mut self, node: TreeIndex) -> Lexeme {
        let (nw, op) = if self.own.tn_attr1(node) {
            if !self.data.switch('f') { self.p5_stk_dump() }
            (2, fop::qFSUB)
        } else if self.own.tn_attr2(node) { (2, fop::qDSUB) } else { (1, fop::qSUB) };
        self.p5ex_room_for(nw);
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        let s2 = self.own.son(node, 2);
        self.p5_push_rhs(s2);
        self.p5_out0(op);
        self.p5_tos_lex(nw)
    }

    /// UMinus: generate code for (unary) -.
    fn p5ex_uminus(&mut self, node: TreeIndex) -> Lexeme {
        let tt = self.own.son(node, 1);
        let real = self.own.tn_attr1(node);
        let nw = if real || self.own.tn_attr2(node) { 2 } else { 1 };
        if self.own.op_name(tt) == nn::UMINUS {
            let sub_node = self.own.get_node(tt);
            let s = self.own.son(sub_node, 1);
            self.p5_push_rhs(s);
        } else {
            if nw == 2 {
                if real && !self.data.switch('f') { self.p5_stk_dump() }
                self.p5_push_lit_val(0);
                self.p5_push_lit_val(0);
            }
            self.p5_push_rhs(tt);
            self.p5_out0(if nw == 2 { if real { fop::qFSUB } else { fop::qDSUB } } else { fop::qNEG });
        }
        self.p5_tos_lex(nw)
    }

    /// StoreMod: see if store into field with width bSize performs the MOD
    /// operation.
    pub fn p5_store_mod(&mut self, t: Link, b_size: u32) -> Link {
        if self.own.op_name(t) != nn::MOD { return t }
        let node = self.own.get_node(t);
        let t2 = self.own.son(node, 2);
        let (mut powerof2, mut log) = (false, 0);
        if self.p5_tree_literal(t2) { (powerof2, log) = log2(self.p5_tree_literal_value(t2)) }
        if !self.own.tn_attr3(node) && powerof2 && log == b_size { self.own.son(node, 1) } else { t }
    }

    /// Div: generate code for /.
    fn p5ex_div(&mut self, node: TreeIndex) -> Lexeme {
        let signed = self.own.tn_attr3(node);
        let (nw, op) = if self.own.tn_attr1(node) {
            if !self.data.switch('f') { self.p5_stk_dump() }
            (2, fop::qFDIV)
        } else if self.own.tn_attr2(node) { (2, if signed { fop::qDDIV } else { fop::qDUDIV }) }
        else { (1, if signed { fop::qSDIV } else { fop::qUDIV }) };
        self.p5ex_room_for(nw);
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        let s2 = self.own.son(node, 2);
        self.p5_push_rhs(s2);
        self.p5_out0(op);
        self.p5_tos_lex(nw)
    }

    /// Mod: generate code for MOD.
    fn p5ex_mod(&mut self, node: TreeIndex) -> Lexeme {
        let real = self.own.tn_attr1(node);
        let double = real || self.own.tn_attr2(node);
        let signed = self.own.tn_attr3(node);
        let mut powerof2 = false;
        let mut rand2val = 0;
        if double {
            if real { self.p5_code_not_implemented() }
            self.p5_stk_dump();
        }
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        let s2 = self.own.son(node, 2);
        if !double && !signed {
            let rand2lit;
            (rand2lit, rand2val) = self.p5ex_const_operand(s2);
            if rand2lit {
                powerof2 = log2(rand2val).0;
                if powerof2 {
                    self.p5_push_lit_val(rand2val.wrapping_sub(1));
                    self.p5_out0(fop::qAND);
                    return self.p5_tos_lex(1);
                }
            }
        }
        if double {
            if !signed {
                let yes;
                (yes, rand2val) = self.p5_small_const(s2);
                if yes { powerof2 = log2(rand2val).0 }
                else {
                    let (yes, v) = self.p5_large_power_of2(s2);
                    rand2val = v;
                    if yes {
                        if rand2val == 1 {
                            self.p5_out0(fop::qDIS);
                            self.p5_push_lit_val(0);
                        } else {
                            self.p5_push_lit_val(rand2val - 1);
                            self.p5_out0(fop::qAND);
                        }
                        return self.p5_tos_lex(2);
                    }
                }
            }
            if powerof2 {
                self.p5_out0(fop::qDIS);
                self.p5_push_lit_val(rand2val.wrapping_sub(1));
                self.p5_out0(fop::qAND);
                self.p5_push_lit_val(0);
            } else {
                self.p5_push_rhs(s2);
                self.p5_out0(if signed { fop::qDMOD } else { fop::qDUMOD });
            }
            return self.p5_tos_lex(2);
        }
        self.p5_push_rhs(s2);
        self.p5_out0(if signed { fop::qSDIV } else { fop::qUDIV });
        self.p5_out0(fop::qREC);
        self.p5_out0(fop::qEXDIS);
        self.p5_tos_lex(1)
    }

    /// Addr: generates code for "@".
    fn p5ex_addr(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        let avar = self.p5_addr_for_var(r, false);
        match avar.tag {
            vs::FRAME | vs::CADDR | vs::LINK => {}
            vs::FADDR => if avar.level == self.own.bb_level(self.data.body_index) { self.p5.tail_jump_ok = false },
            // some day make this test smarter. Only a problem if you are
            // taking the addr of a local variable; current test will set
            // FALSE for any expr that loads addr onto stack
            _ => self.p5.tail_jump_ok = false,
        }
        Lexeme::Bdo(self.p5_o_var_item(avar))
    }

    /// ArrayDesc: pushes two components of an array descriptor onto stack.
    fn p5ex_array_desc(&mut self, node: TreeIndex) -> Lexeme {
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let s1 = self.own.son(sub_node, 1);
        let mut size = self.p5ex_spush_rhs(s1);
        let s2 = self.own.son(sub_node, 2);
        size += self.p5ex_spush_rhs(s2);
        self.p5_tos_lex(size)
    }

    /// Length: generates code to extract length from array descriptor
    /// (relocs need not apply).
    fn p5ex_length(&mut self, node: TreeIndex) -> Lexeme {
        let t1 = self.own.son(node, 1);
        let p_w = self.p5_words_for_operand(t1) - 1;
        let l = self.p5_exp(t1);
        let r = self.p5_var_for_lex(l);
        self.p5_field_of_var_only(r, p_w, 0, 1, 0);
        Lexeme::Bdo(r)
    }

    /// Base: generates code to extract base from array descriptor (relocs
    /// get converted to addr).
    fn p5ex_base(&mut self, node: TreeIndex) -> Lexeme {
        let t1 = self.own.son(node, 1);
        let p_w = self.p5_words_for_operand(t1) - 1;
        let l = self.p5_exp(t1);
        let r = self.p5_var_for_lex(l);
        self.p5_field_of_var_only(r, 0, 0, p_w, 0);
        Lexeme::Bdo(r)
    }

    /// DotOrUparrow: generate code for "exp.field" and "exp^".
    fn p5ex_dot_or_uparrow(&mut self, mainnode: TreeIndex) -> Lexeme {
        let t1 = self.own.son(mainnode, 1);
        let r;
        let long = self.own.tn_attr2(mainnode);
        let nil_check = false; // syms.tb[mainnode].attr1
        let mut offset;
        if nil_check {
            self.p5_push_rhs(t1);
            // P5U.Out0[IF long THEN FOpCodes.qNILCKL ELSE FOpCodes.qNILCK];
            let base = self.p5_tos_component(if long { 2 } else { 1 });
            r = self.p5_gen_var_item(vt::BO);
            self.p5vu_set_header(r, vt::BO);
            self.set_vi_base(r, base);
        } else if self.own.op_name(t1) == nn::PLUS {
            let sub_node = self.own.get_node(t1);
            let s1 = self.own.son(sub_node, 1);
            let l = self.p5_exp(s1);
            let base = self.p5_component_for_lex(l, false);
            let s2 = self.own.son(sub_node, 2);
            let l = self.p5_exp(s2);
            let disp = self.p5_component_for_lex(l, false);
            r = self.p5_gen_var_item(vt::BDO);
            self.p5vu_set_header(r, vt::BDO);
            self.set_vi_base(r, base);
            self.set_vi_disp(r, disp);
        } else {
            let l = self.p5_exp(t1);
            let base = self.p5_component_for_lex(l, false);
            r = self.p5_gen_var_item(vt::BO);
            self.p5vu_set_header(r, vt::BO);
            self.set_vi_base(r, base);
        }
        if self.own.tn_name(mainnode) == nn::UPARROW {
            offset = VarComponent::new(vs::FRAME);
            offset.w_size = self.p5_words_for_sei(self.own.tn_info(mainnode));
            offset.wd = 0;
        } else {
            let sei = self.own.get_se(self.own.son(mainnode, 2));
            if self.own.id_constant(sei) { panic!("DotOrUparrow: constant field") } // disallowed by pass 4
            let ot1 = self.p5_operand_type(t1);
            let psei = self.own.normal_type(ot1);
            offset = self.p5_component_for_se(sei);
            if offset.tag == vs::FRAME { offset.level = LZ } // to take care of pointer to frame
            else { panic!("DotOrUparrow: field of code data") } // fields of code data are dollar nodes
            if self.own.se_is_cons(psei) && self.own.cons_tag(psei) == tc::REF {
                let rcsei = self.own.under_type(self.own.ref_type(psei));
                // if we point to a type, it fills a number of full words
                if self.own.cons_tag(rcsei) == tc::RECORD {
                    let t_bits = check_over(self.own.words_for_type(rcsei) * WORD_LENGTH);
                    self.p5_adjust_component(&mut offset, rcsei, sei, t_bits);
                }
            } else { self.p5_error(642) }
        }
        match self.vi_tag(r) {
            vt::BO | vt::BDO => self.set_vi_offset(r, offset),
            _ => panic!("DotOrUparrow"),
        }
        Lexeme::Bdo(r)
    }

    /// Reloc: generates code for "baseptr[relptr]".
    pub fn p5_reloc(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let l = self.p5_exp(s1);
        let base = self.p5_component_for_lex(l, false);
        let s2 = self.own.son(node, 2);
        let l = self.p5_exp(s2);
        let rd = self.p5_var_for_lex(l);
        if self.own.tn_attr1(node) {
            // reloc of an array descriptor
            let dsize = self.p5_words_for_operand(s2) - 1;
            self.p5_field_of_var_only(rd, 0, 0, dsize, 0);
        }
        let disp = self.p5_make_component(rd, false);
        let rr = self.p5_gen_var_item(vt::BDO);
        let mut offset = VarComponent::new(vs::FRAME);
        offset.w_size = check_over(self.own.words_for_type(self.own.tn_info(node)));
        self.p5vu_set_header(rr, vt::BDO);
        self.set_vi_base(rr, base);
        self.set_vi_disp(rr, disp);
        self.set_vi_offset(rr, offset);
        Lexeme::Bdo(rr)
    }

    /// Dollar: generates code for "exp$field".
    fn p5ex_dollar(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let sei = self.own.get_se(self.own.son(node, 2));
        let recsei = self.p5_operand_type(s1);
        let function_call = self.own.rec_argument(recsei);
        let mut foffset;
        if self.own.id_constant(sei) { panic!("Dollar: constant field") } // disallowed by Pass 4
        let (l, h) = self.p5_with_hf(Hf::TempIfCall { t: s1, hlex: NULL_LEX }, |c| c.p5_exp(s1));
        let hlex = match h { Hf::TempIfCall { hlex, .. } => hlex, _ => NULL_LEX };
        let mut r = self.p5_var_for_lex(l);
        if self.vi_tag(r) == vt::O {
            // special case links
            let var = self.vi_var(r);
            if var.tag == vs::LINK {
                self.p5_load_component(var);
                let v = self.p5_tos_component(var.w_size);
                r = self.p5_o_var_item(v);
            }
        }
        let (_, tbsize, twsize) = self.p5_var_alignment(r, md::LOAD); // [bd, bSize, wSize]
        let t_bits = twsize * WORD_LENGTH + tbsize;
        if function_call {
            let (f_addr, f_size) = self.own.fn_field(sei);
            foffset = VarComponent::new(vs::FRAME);
            foffset.w_size = f_size / WORD_LENGTH;
            foffset.b_size = f_size % WORD_LENGTH;
            foffset.wd = f_addr.wd;
            foffset.bd = f_addr.bd;
        } else { foffset = self.p5_component_for_se(sei) }
        if t_bits <= WORD_LENGTH { self.p5_adjust_component(&mut foffset, recsei, sei, t_bits) }
        self.p5_field_of_var_only(r, foffset.wd, foffset.bd, foffset.w_size, foffset.b_size);
        if hlex != NULL_LEX {
            let v = self.p5_copy_to_temp(r, ISE_NULL).0;
            r = self.p5_o_var_item(v);
            self.p5_push_lex(hlex);
            self.p5_out0(fop::qFF);
        }
        Lexeme::Bdo(r)
    }

    /// MwConst: puts multi-word constant out to code stream.
    fn p5ex_mw_const(&mut self, node: TreeIndex) -> Lexeme {
        let lti = match self.own.son(node, 1).kind() {
            L::Lit(index) => index,
            L::Str(_) => self.p5_error(647),
            _ => self.p5_error(648),
        };
        if self.own.lt_kind(lti) == 0 { return Lexeme::Lit(lti) } // short
        let mut var;
        match self.own.lt_length(lti) {
            0 => self.p5_error(649),
            1 => {
                var = VarComponent::new(vs::CONST);
                var.w_size = 1;
                var.d1 = self.own.lt_long_value(lti, 0) as u32;
            }
            2 => {
                var = VarComponent::new(vs::CONST);
                var.w_size = 2;
                var.d1 = self.own.lt_long_value(lti, 0) as u32;
                var.d2 = self.own.lt_long_value(lti, 1) as u32;
            }
            nwords => {
                if self.own.lt_code_index(lti) == 0 {
                    let ci = self.p5_move_to_code_word();
                    self.own.set_lt_code_index(lti, ci);
                    for i in 0..nwords {
                        let w = self.own.lt_long_value(lti, i) as u32;
                        self.p5_write_code_word(w);
                    }
                    self.p5_record_constant(ci, nwords);
                }
                var = VarComponent::new(vs::CODE);
                var.w_size = nwords;
                var.wd = self.own.lt_code_index(lti);
                var.lti = lti;
            }
        }
        Lexeme::Bdo(self.p5_o_var_item(var))
    }

    pub fn p5_double_zero(&mut self, t: Link) -> bool {
        let (yes, val) = self.p5_small_const(t);
        yes && val == 0
    }

    /// The long literal of an mwconst node t, if it is one.
    fn p5ex_mwconst_lti(&self, t: Link) -> Option<LTIndex> {
        let node = match t.kind() { L::Subtree(n) => n, _ => return None };
        if self.own.tn_name(node) != nn::MWCONST { return None }
        match self.own.son(node, 1).kind() { L::Lit(index) => Some(index), _ => None }
    }

    pub fn p5_small_const(&self, t: Link) -> (bool, u32) {
        match t.kind() {
            L::Subtree(_) => {}
            L::Lit(index) => return (true, self.own.lit_value(index) as u32),
            L::Str(_) => return (false, 0),
            _ => return (false, 0),
        }
        if let Some(lti) = self.p5ex_mwconst_lti(t) {
            if self.own.lt_kind(lti) == 1 && self.own.lt_length(lti) == 2 {
                let lc = self.own.lt_long_value(lti, 0) as u32 | (self.own.lt_long_value(lti, 1) as u32) << 16;
                if lc <= 0xFFFF { return (true, lc) }
            }
        }
        (false, 0)
    }

    pub fn p5_large_power_of2(&self, t: Link) -> (bool, u32) {
        if let Some(lti) = self.p5ex_mwconst_lti(t) {
            if self.own.lt_kind(lti) == 1 && self.own.lt_length(lti) == 2 {
                let low = self.own.lt_long_value(lti, 0) as u32;
                let high = self.own.lt_long_value(lti, 1) as u32;
                if low == 0 && high != 0 && high & (high - 1) == 0 { return (true, high) }
            }
        }
        (false, 0)
    }

    /// LPushRhs: forces a value onto the stack.
    pub fn p5_lpush_rhs(&mut self, t: Link) -> Lexeme {
        let w_size = self.p5ex_spush_rhs(t);
        self.p5_tos_lex(w_size)
    }

    /// PushRhs: forces a value onto the stack.
    pub fn p5_push_rhs(&mut self, t: Link) { self.p5ex_spush_rhs(t); }

    fn p5ex_spush_rhs(&mut self, t: Link) -> u32 {
        let l = self.p5_exp(t);
        self.p5ex_spush_lex(l)
    }

    /// SPushLex: forces a lexeme onto the stack.
    fn p5ex_spush_lex(&mut self, l: Lexeme) -> u32 {
        let r = self.p5_var_for_lex(l);
        let (_, bs, ws) = self.p5_var_alignment(r, md::LOAD); // [bd, bSize, wSize]
        let w_size = self.p5_words(ws, bs);
        self.p5_load_var(r);
        w_size
    }

    pub fn p5_push_lex(&mut self, l: Lexeme) { self.p5ex_spush_lex(l); }

    pub fn p5_lpush_lex(&mut self, l: Lexeme) -> Lexeme {
        let w_size = self.p5ex_spush_lex(l);
        self.p5_tos_lex(w_size)
    }

    /// PushLProcDesc: pushes a descriptor for local procedure on stack.
    pub fn p5_push_lproc_desc(&mut self, bti: CBTIndex) {
        match self.own.bb_nesting(bti) {
            body::INNER => self.p5_push_nested_proc_desc(bti),
            body::OUTER => {
                let mut var = VarComponent::new(vs::PDESC);
                var.w_size = 2;
                var.ep = self.own.bb_entry_index(bti);
                var.part = pdp::ALL;
                self.p5_load_component(var);
            }
            _ => {}
        }
    }

    /// PushNestedProcDesc: pushes a descriptor for nested local procedure on stack.
    pub fn p5_push_nested_proc_desc(&mut self, bti: CBTIndex) {
        if self.own.bb_nesting(bti) == body::INNER {
            let mut avar = VarComponent::new(vs::LFADDR);
            avar.w_size = 2;
            avar.wd = self.own.bb_frame_offset(bti);
            avar.level = self.own.bb_level(bti) - 1;
            avar.op = aop::PAD;
            self.p5_load_component(avar);
        }
    }
}
