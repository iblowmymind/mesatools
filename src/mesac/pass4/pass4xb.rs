//! Pass4Xb: expressions, part B (Pass4Xb.mesa): the value stack, attribute
//! and register accounting, and Exp, the expression dispatcher.

use super::super::log::ec;
use super::super::symtab::*;
use super::super::Compiler;
use super::*;

/// RelOp's ZeroWarning: ARRAY [relE..relLE] OF [0..2].
const ZERO_WARNING: [u32; 6] = [0, 0, 2, 2, 1, 1];
/// RelOp's CommutedOp: ARRAY [relE..relLE] OF NodeName.
const COMMUTED_OP: [u32; 6] = [nn::REL_E, nn::REL_N, nn::REL_G, nn::REL_LE, nn::REL_L, nn::REL_GE];

impl Compiler {
    /// Pass4XbInit: the value stack.
    pub fn p4_xb_init(&mut self) {
        self.p4.v_stack = vec![ValueDescriptor::default(); 32];
        self.p4.v_i = -1;
    }
    pub fn p4_exp_reset(&mut self) { self.p4.v_stack = Vec::new(); }

    // intermediate result bookkeeping

    /// vStack[vI - k].
    fn p4xb_v(&self, k: i32) -> ValueDescriptor { self.p4.v_stack[(self.p4.v_i - k) as usize] }
    /// vStack[vI], to update.
    fn p4xb_top(&mut self) -> &mut ValueDescriptor {
        let i = self.p4.v_i as usize;
        &mut self.p4.v_stack[i]
    }

    pub fn p4_v_push(&mut self, bias: i32, attr: Attr, n_regs: u32) {
        self.p4.v_i += 1;
        while self.p4.v_i as usize >= self.p4.v_stack.len() {
            let n = self.p4.v_stack.len() + 16;
            self.p4.v_stack.resize(n, ValueDescriptor::default());
        }
        *self.p4xb_top() = ValueDescriptor { bias, n_regs, attr };
    }
    pub fn p4_v_pop(&mut self) {
        if self.p4.v_i < 0 {
            panic!("VPop: stack empty");
        }
        self.p4.v_i -= 1;
    }
    pub fn p4_v_bias(&mut self) -> i32 { self.p4xb_v(0).bias }
    pub fn p4_v_attr(&mut self) -> Attr { self.p4xb_v(0).attr }
    pub fn p4_v_prop(&mut self) -> Prop { self.p4xb_v(0).attr.prop }
    pub fn p4_v_rep(&mut self) -> u32 { self.p4xb_v(0).attr.rep }
    pub fn p4_v_regs(&mut self) -> u32 { self.p4xb_v(0).n_regs }

    fn p4xb_type_for_string(&self, sti: STIndex) -> CSEIndex {
        if self.data.switch('o') {
            self.data.type_string
        } else if self.p4.current_level == LG {
            self.data.type_long_string
        } else if self.own.st_info(self.own.master_string(sti)) != 0 {
            self.data.type_long_string
        } else {
            self.data.type_string
        }
    }

    pub fn p4_operand_type(&mut self, t: Link) -> CSEIndex {
        match t.kind() {
            L::Symbol(sei) => self.own.under_type(self.own.id_type(sei)),
            L::Str(sti) => self.p4xb_type_for_string(sti),
            L::Lit(_) => self.data.type_int,
            L::Subtree(index) => {
                if t == TREE_NULL { self.p4.implicit_type } else { self.own.tn_info(index) }
            }
            L::Hash(_) => TYPE_ANY,
        }
    }

    pub fn p4_force_type(&mut self, t: Link, type_: CSEIndex) -> Link {
        self.own.push_tree(t);
        let op = self.own.op_name(t);
        if (op != nn::MWCONST && op != nn::CAST) || self.own.shared(t) {
            self.own.push_node(nn::CAST, 1);
        }
        self.own.set_info(type_);
        self.own.pop_tree()
    }

    fn p4xb_chop_type(&mut self, t: Link, type_: CSEIndex) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::CHOP, 1);
        self.own.set_info(type_);
        self.own.pop_tree()
    }

    // literals

    pub fn p4_make_structured_literal(&mut self, val: u32, type_: CSEIndex) -> Link {
        let t = self.p4_make_tree_literal(val);
        match self.own.type_form(type_) {
            tc::BASIC | tc::ENUMERATED | tc::SUBRANGE | tc::MODE => t,
            _ => self.p4_force_type(t, type_),
        }
    }

    pub fn p4_literal_attr(&mut self, rep: u32) -> Attr { Attr { prop: FULL_PROP, rep } }

    // attribute accounting

    pub fn p4_binary_attr(&mut self) -> Attr { common_attr(self.p4xb_v(1).attr, self.p4xb_v(0).attr) }

    fn p4xb_merge_attr(&mut self, old: Attr) -> Attr { common_attr(old, self.p4xb_v(0).attr) }

    // register accounting

    pub fn p4_regs_for_type(&mut self, type_: CSEIndex) -> u32 {
        let n = if self.own.se_mark4(type_) { self.own.words_for_type(type_) } else { 0 };
        if n == 2 { 2 } else { 1 }
    }

    pub fn p4_compute_regs(&mut self, node: TreeIndex) -> u32 {
        let n1 = self.p4xb_v(1).n_regs;
        let n2 = self.p4xb_v(0).n_regs;
        let k = self.p4_regs_for_type(self.own.tn_info(node));
        n1.max(n2 + k).min(MAX_REGS)
    }

    pub fn p4_compute_index_regs(&mut self, node: TreeIndex) -> u32 {
        let n1 = self.p4xb_v(1).n_regs;
        let n2 = self.p4xb_v(0).n_regs;
        let t1 = self.p4_operand_type(self.own.son(node, 1));
        let k = self.p4_regs_for_type(t1);
        let r = self.p4_regs_for_type(self.own.tn_info(node));
        r.max(n1).max(n2 + k).min(MAX_REGS)
    }

    pub fn p4_adjust_regs(&mut self, node: TreeIndex, commute_op: u32) -> u32 {
        let n1 = self.p4xb_v(1).n_regs;
        let n2 = self.p4xb_v(0).n_regs;
        let k = self.p4_regs_for_type(self.own.tn_info(node));
        let n = if n1 >= n2 {
            n2 + k
        } else {
            let t = self.own.son(node, 1);
            let s2 = self.own.son(node, 2);
            self.own.set_son(node, 1, s2);
            self.own.set_son(node, 2, t);
            self.own.set_tn_name(node, commute_op);
            let i = self.p4.v_i as usize;
            self.p4.v_stack.swap(i, i - 1);
            n1 + k
        };
        n1.max(n2).max(n).min(MAX_REGS)
    }

    // constant folding

    pub fn p4_fold(&mut self, node: TreeIndex, rep: u32) -> Link {
        let full_rep = if self.own.tn_attr2(node) { repr::LONG + rep } else { rep };
        self.p4_fold_expr(node, full_rep)
    }

    pub fn p4_folded_attr(&mut self, val: Link, rep: u32) -> Attr {
        let r = self.p4_literal_rep(val, rep);
        self.p4_literal_attr(r)
    }

    // operators

    fn p4xb_u_minus(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::SIGNED);
        self.own.set_son(node, 1, s);
        let mut rep = self.p4xb_v(0).attr.rep;
        let mut val = Link::subtree(node);
        match rep {
            repr::BOTH => rep = repr::SIGNED,
            repr::NONE => {
                self.log_warning_tree(ec::MIXED_REPRESENTATION, val);
                rep = repr::SIGNED;
            }
            _ => {}
        }
        if !self.p4_structured_literal(self.own.son(node, 1)) {
            self.own.set_tn_attr3(node, true);
            val = Link::subtree(node);
        } else {
            val = self.p4_fold(node, rep);
        }
        if rep == repr::UNSIGNED {
            rep = repr::SIGNED;
        }
        let b = self.p4_v_bias();
        let top = self.p4xb_top();
        top.attr.rep = rep;
        top.bias = int16(-b);
        val
    }

    fn p4xb_abs(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_r_value(self.own.son(node, 1), 0, repr::SIGNED);
        self.own.set_son(node, 1, s);
        let mut val = Link::subtree(node);
        let mut rep = self.p4xb_v(0).attr.rep;
        match rep {
            repr::UNSIGNED | repr::BOTH => {
                self.log_warning_tree(ec::UNSIGNED_COMPARE, val);
                val = self.own.son(node, 1);
                self.own.set_son(node, 1, TREE_NULL);
                self.own.free_node(node);
            }
            repr::NONE => {
                self.log_error_tree(ec::MIXED_REPRESENTATION, val);
                rep = repr::BOTH;
            }
            _ => {
                self.own.set_tn_attr3(node, true);
                if self.p4_structured_literal(self.own.son(node, 1)) {
                    val = self.p4_fold(node, rep);
                }
                if rep != repr::OTHER {
                    rep = repr::BOTH;
                }
            }
        }
        self.p4xb_top().attr.rep = rep;
        val
    }

    fn p4xb_enum_op(&mut self, node0: TreeIndex, target: u32) -> Link {
        let mut node = node0;
        let type_ = self.own.tn_info(node);
        let n_type = self.own.normal_type(type_);
        let long = self.own.type_form(type_) == tc::LONG;
        let mut d: i32 = 0;
        let t;
        loop {
            d = if self.own.tn_name(node) == nn::PRED { d - 1 } else { d + 1 };
            let s = self.own.son(node, 1);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
            match self.own.op_name(s) {
                nn::PRED | nn::SUCC => {}
                _ => {
                    t = s;
                    break;
                }
            }
            node = self.own.get_node(s);
        }
        self.own.push_tree(t);
        let lit = self.p4_make_tree_literal(d.unsigned_abs());
        self.own.push_tree(lit);
        if long {
            self.own.push_node(nn::LENGTHEN, 1);
            self.own.set_info(type_);
        }
        self.own.push_node(if d < 0 { nn::MINUS } else { nn::PLUS }, 2);
        self.own.set_info(type_);
        self.own.set_attr(1, false);
        self.own.set_attr(2, long);
        if self.own.type_form(n_type) == tc::ENUMERATED {
            let e = self.own.pop_tree();
            let bias = self.p4_bias_for_type(n_type);
            let v = self.p4_r_value(e, bias, target);
            let bound = check_over(self.own.cardinality(n_type));
            self.p4_check_range(v, bound, n_type)
        } else {
            let e = self.own.pop_tree();
            let n = self.own.get_node(e);
            self.p4_add_op(n, target)
        }
    }

    pub fn p4_arith_rep(&mut self, rep: u32, target: u32) -> u32 {
        match rep {
            repr::BOTH | repr::NONE => match target {
                repr::BOTH | repr::NONE | repr::OTHER => repr::SIGNED,
                _ => target,
            },
            _ => rep,
        }
    }

    pub fn p4_biased_fold(&mut self, node: TreeIndex, rep: u32) -> Link {
        let full_rep = if self.own.tn_attr2(node) { repr::LONG + rep } else { rep };
        let b1 = self.p4xb_v(1).bias;
        let s1 = self.p4_adjust_bias(self.own.son(node, 1), -b1);
        self.own.set_son(node, 1, s1);
        let b2 = self.p4xb_v(0).bias;
        let s2 = self.p4_adjust_bias(self.own.son(node, 2), -b2);
        self.own.set_son(node, 2, s2);
        self.p4_fold_expr(node, full_rep)
    }

    fn p4xb_rel_op(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let rep1 = self.p4_v_rep();
        let mut d1 = self.p4_v_bias();
        let s = self.p4_exp(self.own.son(node, 2), repr::NONE);
        self.own.set_son(node, 2, s);
        let rep2 = self.p4_v_rep();
        let mut d2 = self.p4_v_bias();
        if !self.p4xb_comparable_sons(node) {
            self.log_error_tree(ec::SIZE_CLASH, self.own.son(node, 2));
        }
        let mut val = Link::subtree(node);
        let mut attr = self.p4_binary_attr();
        let name = self.own.tn_name(node);
        if attr.rep == repr::NONE {
            match name {
                nn::REL_E | nn::REL_N => self.log_warning_tree(ec::MIXED_REPRESENTATION, val),
                _ => self.log_error_tree(ec::MIXED_REPRESENTATION, val),
            }
        }
        let uc = match name {
            nn::REL_E | nn::REL_N => false,
            _ => {
                if rep1 == repr::UNSIGNED || rep2 == repr::UNSIGNED {
                    let s = self.p4_adjust_bias(self.own.son(node, 1), -d1);
                    self.own.set_son(node, 1, s);
                    d1 = 0;
                    let s = self.p4_adjust_bias(self.own.son(node, 2), -d2);
                    self.own.set_son(node, 2, s);
                    d2 = 0;
                }
                common_rep(attr.rep, repr::UNSIGNED) != repr::NONE
            }
        };
        if d1 != d2 {
            if (!uc && self.p4_tree_literal(self.own.son(node, 2))) || (uc && d2 > d1) {
                let s = self.p4_adjust_bias(self.own.son(node, 2), int16(d1 - d2));
                self.own.set_son(node, 2, s);
            } else {
                let s = self.p4_adjust_bias(self.own.son(node, 1), int16(d2 - d1));
                self.own.set_son(node, 1, s);
            }
        }
        if common_rep(attr.rep, repr::SIGNED + repr::OTHER) == repr::NONE {
            let k = ZERO_WARNING[(name - nn::REL_E) as usize];
            let warn = match k {
                1 => {
                    let s = self.own.son(node, 1);
                    self.p4_tree_literal(s) && self.p4_tree_literal_value(s) == 0
                }
                2 => {
                    let s = self.own.son(node, 2);
                    self.p4_tree_literal(s) && self.p4_tree_literal_value(s) == 0
                }
                _ => false,
            };
            if warn {
                self.log_warning_tree(ec::UNSIGNED_COMPARE, val);
            }
        }
        let n_regs;
        if self.p4_structured_literal(self.own.son(node, 1))
            && self.p4_structured_literal(self.own.son(node, 2))
            && !self.own.tn_attr1(node)
        {
            val = self.p4_fold(node, attr.rep);
            n_regs = 1;
        } else {
            let op = COMMUTED_OP[(self.own.tn_name(node) - nn::REL_E) as usize];
            n_regs = self.p4_adjust_regs(node, op);
            self.own.set_tn_attr3(node, attr.rep != repr::UNSIGNED);
        }
        self.p4_v_pop();
        self.p4_v_pop();
        attr.rep = repr::BOTH;
        self.p4_v_push(0, attr, n_regs);
        val
    }

    fn p4xb_comparable_sons(&mut self, node: TreeIndex) -> bool {
        // compatibility version
        let type1 = self.p4_operand_type(self.own.son(node, 1));
        let n1 = check_over(self.p4_words_for_type(type1));
        let type2 = self.p4_operand_type(self.own.son(node, 2));
        let n2 = check_over(self.p4_words_for_type(type2));
        if n1 == 0 || n2 == 0 {
            return false;
        }
        if n1 == n2 {
        } else if self.own.type_form(type1) == tc::RECORD && self.own.type_form(type2) == tc::RECORD {
            if n1 < n2 {
                // account for lost discrimination
                let s = self.p4xb_chop_type(self.own.son(node, 2), type1);
                self.own.set_son(node, 2, s);
            } else {
                let s = self.p4xb_chop_type(self.own.son(node, 1), type2);
                self.own.set_son(node, 1, s);
            }
        } else {
            return false;
        }
        self.p4_comparable_type(type1) || self.p4_comparable_type(type2)
    }

    fn p4xb_in(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let mut bias = self.p4_v_bias();
        let mut attr = self.p4_v_attr();
        {
            let s = self.p4_adjust_bias(self.own.son(node, 1), -bias);
            self.own.set_son(node, 1, s);
            bias = 0;
        }
        let mut void = false;
        let mut val = Link::subtree(node);
        let s = self.p4_normalize_range(self.own.son(node, 2));
        self.own.set_son(node, 2, s);
        let sub_node = self.own.get_node(s);
        let konst = self.p4_interval(sub_node, bias, repr::NONE);
        if konst && !self.own.tn_attr2(node) {
            let (_, _, empty) = self.p4_constant_interval(sub_node);
            if empty {
                void = true;
            }
        }
        attr = self.p4xb_merge_attr(attr);
        if attr.rep == repr::NONE {
            self.log_error_tree(ec::MIXED_REPRESENTATION, val);
        }
        let a3 = attr.rep != repr::UNSIGNED;
        self.own.set_tn_attr3(node, a3);
        self.own.set_tn_attr3(sub_node, a3);
        let n_regs;
        if void && self.own.son(node, 1) != TREE_NULL {
            self.own.free_node(node);
            val = self.p4.t_false;
            n_regs = 1;
        } else if konst && self.p4_structured_literal(self.own.son(node, 1)) && !self.own.tn_attr1(node) {
            val = self.p4_fold(node, attr.rep);
            n_regs = 1;
        } else {
            n_regs = self.p4_compute_regs(node);
        }
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(0, attr, n_regs);
        val
    }

    fn p4xb_bool_op(&mut self, node: TreeIndex) -> Link {
        let is_and = self.own.tn_name(node) == nn::AND;
        let b = if is_and { self.p4.t_true } else { self.p4.t_false };
        let s = self.p4_bool_value(self.own.son(node, 1));
        self.own.set_son(node, 1, s);
        let n1 = self.p4_v_regs();
        let s = self.p4_bool_value(self.own.son(node, 2));
        self.own.set_son(node, 2, s);
        let n2 = self.p4_v_regs();
        let val;
        let mut attr;
        let n_regs;
        if self.p4_tree_literal(self.own.son(node, 1)) {
            if self.own.son(node, 1) == b {
                val = self.own.son(node, 2);
                self.own.set_son(node, 2, TREE_NULL);
                attr = self.p4xb_v(1).attr;
                n_regs = n2;
            } else {
                val = if is_and { self.p4.t_false } else { self.p4.t_true };
                attr = self.p4_literal_attr(repr::BOTH);
                n_regs = 1;
            }
            self.own.free_node(node);
        } else {
            attr = self.p4_binary_attr();
            if self.own.son(node, 2) != b {
                val = Link::subtree(node);
                n_regs = n1.max(n2);
            } else {
                val = self.own.son(node, 1);
                self.own.set_son(node, 1, TREE_NULL);
                n_regs = n1;
                self.own.free_node(node);
            }
        }
        self.p4_v_pop();
        self.p4_v_pop();
        attr.rep = repr::BOTH;
        self.p4_v_push(0, attr, n_regs);
        val
    }

    fn p4xb_check_alt(&mut self, t: Link, target: CSEIndex) -> Link {
        let type_ = self.p4_operand_type(t);
        if self.p4_words_for_type(type_) != self.p4_words_for_type(target) {
            if self.own.type_form(type_) == tc::RECORD && self.own.type_form(target) == tc::RECORD {
                return self.p4_pad_record(t, target);
            }
            self.log_error_tree(ec::SIZE_CLASH, t);
        }
        t
    }

    fn p4xb_if_exp(&mut self, node: TreeIndex, target: u32) -> Link {
        let info = self.own.tn_info(node);
        let bias = self.p4_bias_for_type(info);
        let s = self.p4_bool_value(self.own.son(node, 1));
        self.own.set_son(node, 1, s);
        let prop = self.p4_v_prop();
        let mut n_regs = self.p4_v_regs();
        self.p4_v_pop();
        let val;
        if self.p4_tree_literal(self.own.son(node, 1)) {
            let select;
            if self.p4_tree_literal_value(self.own.son(node, 1)) != 0 {
                select = self.own.son(node, 2);
                self.own.set_son(node, 2, TREE_NULL);
            } else {
                select = self.own.son(node, 3);
                self.own.set_son(node, 3, TREE_NULL);
            }
            self.own.free_node(node);
            val = self.p4_exp(select, target);
        } else {
            let v = self.p4_r_value(self.own.son(node, 2), bias, target);
            let s = self.p4xb_check_alt(v, info);
            self.own.set_son(node, 2, s);
            let mut attr = self.p4_v_attr();
            n_regs = self.p4_v_regs().max(n_regs);
            self.p4_v_pop();
            let v = self.p4_r_value(self.own.son(node, 3), bias, target);
            let s = self.p4xb_check_alt(v, info);
            self.own.set_son(node, 3, s);
            let v0 = Link::subtree(node);
            attr = self.p4xb_merge_attr(attr);
            if attr.rep == repr::NONE {
                if target == repr::NONE {
                    self.log_warning_tree(ec::MIXED_REPRESENTATION, v0);
                    attr.rep = repr::BOTH;
                } else {
                    attr.rep = target;
                }
            }
            self.p4xb_top().attr = attr;
            val = Link::subtree(node);
        }
        let p = common_prop(self.p4_v_prop(), prop);
        let r = self.p4_v_regs().max(n_regs);
        let top = self.p4xb_top();
        top.attr.prop = p;
        top.n_regs = r;
        val
    }

    fn p4xb_case_exp(&mut self, node: TreeIndex, target: u32, case_bias: i32) -> Link {
        let op = self.own.tn_name(node);
        let type_ = self.own.tn_info(node);
        let bias = self.p4_bias_for_type(type_);
        let mut attr = Attr { prop: VOID_PROP, rep: repr::BOTH + repr::OTHER };
        let mut konst = true;
        let mut val = self.p4_case_driver(
            node,
            &mut |c, t| {
                attr.prop = common_prop(attr.prop, c.p4.implicit_attr.prop);
                let r = c.p4_r_value(t, bias, target);
                let v = c.p4xb_check_alt(r, type_);
                attr = c.p4xb_merge_attr(attr);
                c.p4_v_pop();
                konst = konst && c.p4_structured_literal(v);
                v
            },
            case_bias,
        );
        if self.own.op_name(val) == op {
            self.own.push_tree(val);
            self.own.set_attr(1, konst);
            val = self.own.pop_tree();
        }
        if attr.rep == repr::NONE {
            if target == repr::NONE {
                self.log_warning_tree(ec::MIXED_REPRESENTATION, val);
                attr.rep = repr::BOTH;
            } else {
                attr.rep = target;
            }
        }
        self.p4_v_push(bias, attr, MAX_REGS);
        val
    }

    fn p4xb_bind_case_exp(&mut self, node: TreeIndex, target: u32) -> Link {
        self.p4_bind_case(node, nn::CASEX, &mut |c, t, label_bias| {
            let n = c.own.get_node(t);
            c.p4xb_case_exp(n, target, label_bias)
        })
    }

    fn p4xb_bind_type_exp(&mut self, node: TreeIndex, target: u32) -> Link {
        let type_ = self.own.tn_info(node);
        let bias = self.p4_bias_for_type(type_);
        let mut attr = Attr { prop: VOID_PROP, rep: repr::BOTH + repr::OTHER };
        let mut konst = true;
        let val = self.p4_bind_type(node, &mut |c, t| {
            attr.prop = common_prop(attr.prop, c.p4.implicit_attr.prop);
            let r = c.p4_r_value(t, bias, target);
            let v = c.p4xb_check_alt(r, type_);
            attr = c.p4xb_merge_attr(attr);
            c.p4_v_pop();
            konst = konst && c.p4_structured_literal(v);
            v
        });
        if attr.rep == repr::NONE {
            if target == repr::NONE {
                self.log_warning_tree(ec::MIXED_REPRESENTATION, val);
                attr.rep = repr::BOTH;
            } else {
                attr.rep = target;
            }
        }
        self.p4_v_push(bias, attr, MAX_REGS);
        val
    }

    fn p4xb_min_max(&mut self, node: TreeIndex, target: u32) -> Link {
        let mut konst = true;
        let mut zero_test = false;
        let mut attr = Attr { prop: VOID_PROP, rep: repr::BOTH + repr::OTHER };
        let mut n_regs = 0u32;
        let k = self.p4_regs_for_type(self.own.tn_info(node));
        let mut val;
        if self.own.list_length(self.own.son(node, 1)) == 1 {
            val = self.p4_exp(self.own.son(node, 1), target);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
        } else {
            let s = self.update_list(self.own.son(node, 1), &mut |c, t| {
                let v = c.p4_r_value(t, 0, target);
                if !c.p4_structured_literal(v) {
                    konst = false;
                } else if c.p4_tree_literal(v) && c.p4_tree_literal_value(v) == 0 {
                    zero_test = true;
                }
                attr = c.p4xb_merge_attr(attr);
                n_regs = n_regs.max(c.p4_v_regs() + k).min(MAX_REGS);
                c.p4_v_pop();
                v
            });
            self.own.set_son(node, 1, s);
            val = Link::subtree(node);
            if zero_test && common_rep(attr.rep, repr::UNSIGNED) != repr::NONE {
                self.log_warning_tree(ec::UNSIGNED_COMPARE, val);
            }
            match attr.rep {
                repr::BOTH => attr.rep = if target == repr::NONE { repr::BOTH } else { target },
                repr::NONE => {
                    if target == repr::NONE {
                        self.log_error_tree(ec::MIXED_REPRESENTATION, val);
                        attr.rep = repr::BOTH;
                    } else {
                        attr.rep = target;
                    }
                }
                _ => {}
            }
            if konst && !self.own.tn_attr1(node) {
                val = self.p4_fold(node, attr.rep);
                attr = self.p4_folded_attr(val, attr.rep);
                n_regs = k;
            } else {
                self.own.set_tn_attr3(node, attr.rep != repr::UNSIGNED);
            }
            self.p4_v_push(0, attr, n_regs);
        }
        val
    }

    fn p4xb_opt_type_exp(&mut self, t: Link) {
        if t != TREE_NULL {
            self.p4_type_exp(t, false, false);
        }
    }

    fn p4xb_nil(&mut self, node: TreeIndex) -> Link {
        let type_ = self.own.tn_info(node);
        self.p4xb_opt_type_exp(self.own.son(node, 1));
        let n = self.p4_words_for_type(type_);
        let d = vec![0u16; n as usize];
        let lti = self.own.lit_find_descriptor(&d);
        self.own.push_lit(lti);
        if n > 1 {
            self.own.push_node(nn::MWCONST, 1);
            self.own.set_info(type_);
        }
        self.own.free_node(node);
        let bias = self.p4_bias_for_type(type_);
        let rep = self.p4_rep_for_type(type_);
        let attr = self.p4_literal_attr(rep);
        let regs = self.p4_regs_for_type(type_);
        self.p4_v_push(bias, attr, regs);
        let t = self.own.pop_tree();
        self.p4_force_type(t, type_)
    }

    fn p4xb_shorten(&mut self, node: TreeIndex, target: u32) -> Link {
        let s = self.p4_r_value(self.own.son(node, 1), 0, if target == repr::BOTH { repr::UNSIGNED } else { target });
        self.own.set_son(node, 1, s);
        let n_regs = self.p4_v_regs();
        let mut attr = self.p4_v_attr();
        self.p4_v_pop();
        if common_rep(target, repr::UNSIGNED) != repr::NONE {
            attr.rep = repr::UNSIGNED;
        }
        let a1 = self.p4.checked || self.data.switch('b');
        self.own.set_tn_attr1(node, a1);
        if common_rep(attr.rep, repr::UNSIGNED) == repr::NONE {
            self.own.set_tn_attr3(node, true);
        } else {
            self.own.set_tn_attr3(node, false);
            let tc = self.data.type_cardinal;
            self.own.set_tn_info(node, tc);
        }
        let val;
        if !self.p4_structured_literal(self.own.son(node, 1)) {
            val = Link::subtree(node);
        } else {
            val = self.p4_long_to_short(node, attr.rep);
            attr.rep = self.p4_literal_rep(val, attr.rep);
        }
        self.p4_v_push(0, attr, n_regs);
        val
    }

    fn p4xb_loophole(&mut self, node: TreeIndex, target: u32) -> Link {
        let type_ = self.own.tn_info(node);
        let rep = if self.own.son(node, 2) != TREE_NULL || target == repr::NONE {
            self.p4_rep_for_type(type_)
        } else {
            target
        };
        let s = self.p4_exp(self.own.son(node, 1), rep);
        self.own.set_son(node, 1, s);
        self.p4xb_opt_type_exp(self.own.son(node, 2));
        let ot = self.p4_operand_type(self.own.son(node, 1));
        if self.p4_words_for_type(ot) != self.p4_words_for_type(type_) {
            self.log_error_tree(ec::SIZE_CLASH, self.own.son(node, 1));
        }
        let val;
        if self.own.rc_type(type_) != ref_class::NONE {
            val = Link::subtree(node);
        } else {
            val = self.p4_force_type(self.own.son(node, 1), type_);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
        }
        self.p4xb_top().attr.rep = rep;
        val
    }

    fn p4xb_unary_cast(&mut self, node: TreeIndex) -> Link {
        if self.p4_structured_literal(self.own.son(node, 1)) {
            let val = self.p4_force_type(self.own.son(node, 1), self.own.tn_info(node));
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
            val
        } else {
            Link::subtree(node)
        }
    }

    pub fn p4_adjust_bias(&mut self, t: Link, delta0: i32) -> Link {
        let mut delta = delta0;
        if delta == 0 {
            return t;
        }
        if t == TREE_NULL {
            self.p4.implicit_bias = int16(self.p4.implicit_bias + delta);
        }
        let type_ = self.p4_operand_type(t);
        if self.p4_tree_literal(t) {
            let v = self.p4_tree_literal_value(t);
            return self.p4_make_structured_literal((v as i32).wrapping_sub(delta) as u32 & 0xFFFF, type_);
        }
        let op;
        if delta > 0 {
            op = nn::MINUS;
        } else {
            op = nn::PLUS;
            delta = -delta;
        }
        self.own.push_tree(t);
        let lit = self.p4_make_tree_literal(delta as u32);
        self.own.push_tree(lit);
        self.own.push_node(op, 2);
        self.own.set_info(type_);
        self.own.set_attr(1, false);
        self.own.set_attr(2, false);
        self.own.pop_tree()
    }

    pub fn p4_r_value(&mut self, exp: Link, bias: i32, target: u32) -> Link {
        let mut val = self.p4_exp(exp, target);
        let d = int16(bias - self.p4xb_v(0).bias);
        if d != 0 {
            val = self.p4_adjust_bias(val, d);
            self.p4xb_top().bias = bias;
        }
        val
    }

    pub fn p4_exp(&mut self, exp: Link, target: u32) -> Link {
        match exp.kind() {
            L::Symbol(sei) => {
                if !self.own.se_mark4(sei) {
                    self.p4_decl_item(Link::subtree(self.own.id_value(sei)));
                }
                let type_ = self.own.under_type(self.own.id_type(sei));
                let rep = self.p4_rep_for_type(type_);
                let mut attr = Attr { prop: FULL_PROP, rep };
                let val;
                if !self.own.id_constant(sei) {
                    attr.prop.no_free_var = false;
                    val = exp;
                } else {
                    match self.own.xfer_mode(type_) {
                        xm::PROC | xm::SIGNAL | xm::ERROR | xm::PROGRAM => {
                            // let code generators deal with it
                            attr.prop.no_free_var = false;
                            val = exp;
                        }
                        _ => {
                            if self.own.id_extended(sei) {
                                let tree = self.own.find_extension(sei).1;
                                val = self.identity_map(tree);
                                if let L::Subtree(index) = val.kind() {
                                    self.own.set_tn_info(index, type_);
                                }
                            } else {
                                let v = self.own.id_value(sei);
                                val = self.p4_make_structured_literal(v, type_);
                                attr = self.p4_folded_attr(val, attr.rep);
                            }
                        }
                    }
                }
                let bias = self.p4_bias_for_type(type_);
                let regs = self.p4_regs_for_type(type_);
                self.p4_v_push(bias, attr, regs);
                val
            }
            L::Lit(_) => {
                let attr = self.p4_folded_attr(exp, repr::UNSIGNED);
                self.p4_v_push(0, attr, 1);
                exp
            }
            L::Str(index) => {
                let master = self.own.master_string(index);
                self.p4_mark_string(index != master);
                let rep = if index != master || self.data.switch('o') {
                    repr::UNSIGNED
                } else {
                    repr::LONG + repr::UNSIGNED
                };
                let attr = self.p4_literal_attr(rep);
                self.p4_v_push(0, attr, 1);
                exp
            }
            L::Subtree(node) => {
                if exp == TREE_NULL {
                    let (b, a) = (self.p4.implicit_bias, self.p4.implicit_attr);
                    self.p4_v_push(b, a, MAX_REGS);
                    TREE_NULL
                } else {
                    self.p4xb_exp_node(exp, node, target)
                }
            }
            L::Hash(_) => panic!("Exp: hash link"),
        }
    }

    fn p4xb_exp_node(&mut self, expr: Link, node: TreeIndex, target: u32) -> Link {
        let info = self.own.tn_info(node);
        match self.own.tn_name(node) {
            nn::DOT => {
                let s = self.p4_r_value(self.own.son(node, 1), 0, repr::UNSIGNED);
                self.own.set_son(node, 1, s);
                let mut prop = self.p4_v_prop();
                prop.no_select = false;
                // (Mesa clears noFreeVar of Exp's own attr here, which is not used.)
                let n_regs = self.p4_regs_for_type(info).max(self.p4_v_regs());
                self.p4_v_pop();
                let s = self.p4_exp(self.own.son(node, 2), target);
                self.own.set_son(node, 2, s);
                let sei = self.own.get_se(s);
                if self.own.id_constant(sei) {
                    self.log_error_sei(ec::NO_FRAME_PROCS, sei);
                }
                let p = common_prop(self.p4xb_v(0).attr.prop, prop);
                let top = self.p4xb_top();
                top.n_regs = n_regs;
                top.attr.prop = p;
                let a1 = !self.own.tn_attr3(node) && (self.p4.checked || self.data.switch('n'));
                self.own.set_tn_attr1(node, a1);
                expr
            }
            nn::DOLLAR => self.p4_dollar(node),
            nn::CDOT => {
                let val = self.p4_exp(self.own.son(node, 2), target);
                self.own.set_son(node, 2, TREE_NULL);
                self.own.free_node(node);
                val
            }
            nn::UPARROW => {
                let s = self.p4_r_value(self.own.son(node, 1), 0, repr::UNSIGNED);
                self.own.set_son(node, 1, s);
                let rep = self.p4_rep_for_type(info);
                let mut attr = Attr { prop: self.p4_v_prop(), rep };
                attr.prop.no_select = false;
                attr.prop.no_free_var = false;
                let n_regs = self.p4_regs_for_type(info).max(self.p4_v_regs());
                self.p4_v_pop();
                let bias = self.p4_bias_for_type(info);
                self.p4_v_push(bias, attr, n_regs);
                let a1 = !self.own.tn_attr3(node) && (self.p4.checked || self.data.switch('n'));
                self.own.set_tn_attr1(node, a1);
                expr
            }
            nn::CALLX | nn::PORTCALLX | nn::SIGNALX | nn::ERRORX | nn::STARTX | nn::JOINX => self.p4_call(node),
            nn::SUBSTX => self.p4_substx(node),
            nn::INDEX | nn::DINDEX => self.p4_index(node),
            nn::SEQINDEX => self.p4_seq_index(node),
            nn::RELOC => self.p4_reloc(node),
            nn::CONSTRUCT => self.p4_construct(node),
            nn::UNION => self.p4_union(node),
            nn::ROWCONS => self.p4_row_construct(node),
            nn::ALL => self.p4_all(node),
            nn::UMINUS => self.p4xb_u_minus(node),
            nn::ABS => self.p4xb_abs(node),
            nn::PRED | nn::SUCC => self.p4xb_enum_op(node, target),
            nn::PLUS | nn::MINUS => self.p4_add_op(node, target),
            nn::TIMES => self.p4_mult(node, target),
            nn::DIV | nn::MOD => self.p4_div_mod(node, target),
            nn::REL_E | nn::REL_N | nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE => self.p4xb_rel_op(node),
            nn::IN | nn::NOTIN => self.p4xb_in(node),
            nn::NOT => {
                let s = self.p4_bool_value(self.own.son(node, 1));
                self.own.set_son(node, 1, s);
                if !self.p4_tree_literal(s) {
                    expr
                } else {
                    let val = if self.p4_tree_literal_value(s) != 0 { self.p4.t_false } else { self.p4.t_true };
                    self.own.free_node(node);
                    self.p4xb_top().n_regs = 1;
                    val
                }
            }
            nn::OR | nn::AND => self.p4xb_bool_op(node),
            nn::IFX => self.p4xb_if_exp(node, target),
            nn::CASEX => self.p4xb_case_exp(node, target, 0),
            nn::BINDX => {
                if self.own.tn_attr3(node) {
                    self.p4xb_bind_type_exp(node, target)
                } else {
                    self.p4xb_bind_case_exp(node, target)
                }
            }
            nn::ASSIGNX => self.p4_assignment(node),
            nn::EXTRACTX => self.p4_extract(node),
            nn::MIN | nn::MAX => self.p4xb_min_max(node, target),
            nn::MWCONST => {
                let rep = self.p4_rep_for_type(info);
                let attr = self.p4_folded_attr(expr, rep);
                let regs = self.p4_regs_for_type(info);
                self.p4_v_push(0, attr, regs);
                expr
            }
            nn::CLIT => {
                let val = self.own.son(node, 1);
                self.own.free_node(node);
                let attr = self.p4_literal_attr(repr::BOTH);
                self.p4_v_push(0, attr, 1);
                val
            }
            nn::LLIT => {
                if self.p4.current_level > LG {
                    if let L::Str(index) = self.own.son(node, 1).kind() {
                        let local = self.own.find_local_string(index);
                        self.own.set_son(node, 1, Link::string(local));
                    }
                }
                let val = self.p4_exp(self.own.son(node, 1), repr::NONE);
                self.p4xb_top().attr.prop.no_free_var = false;
                self.own.set_son(node, 1, TREE_NULL);
                self.own.free_node(node);
                val
            }
            nn::NEW => self.p4_new(node),
            nn::NIL => self.p4xb_nil(node),
            nn::CREATE | nn::FORK => self.p4_misc_xfer(node),
            nn::SYSERRORX => {
                let rep = self.p4_rep_for_type(info);
                self.p4_v_push(0, Attr { prop: EMPTY_PROP, rep }, MAX_REGS);
                expr
            }
            nn::LENGTHEN => self.p4_lengthen(node, target),
            nn::SHORTEN => self.p4xb_shorten(node, target),
            nn::FLOAT => {
                let s = self.p4_r_value(self.own.son(node, 1), 0, repr::SIGNED);
                self.own.set_son(node, 1, s);
                let val;
                if self.p4_structured_literal(s) && self.p4xb_v(0).attr.rep != repr::UNSIGNED {
                    val = self.p4_int_to_real(node);
                } else {
                    val = expr;
                    self.p4xb_top().n_regs = MAX_REGS;
                }
                self.p4xb_top().attr.rep = repr::OTHER;
                val
            }
            nn::SAFEN => {
                let s = self.p4_exp(self.own.son(node, 1), target);
                self.own.set_son(node, 1, s);
                expr
            }
            nn::LOOPHOLE => self.p4xb_loophole(node, target),
            nn::CAST => {
                let rep = self.p4_rep_for_type(info);
                let nw = self.p4_words_for_type(info);
                let s = self.p4_exp(self.own.son(node, 1), rep);
                self.own.set_son(node, 1, s);
                self.p4xb_top().attr.rep = rep;
                let ot = self.p4_operand_type(s);
                let w = self.p4_words_for_type(ot);
                if w < nw {
                    self.own.set_tn_name(node, nn::PAD);
                } else if w > nw {
                    self.own.set_tn_name(node, nn::CHOP);
                }
                expr
            }
            nn::ORD => {
                let s = self.p4_exp(self.own.son(node, 1), target);
                self.own.set_son(node, 1, s);
                self.p4xb_unary_cast(node)
            }
            nn::VAL => {
                let rep = self.p4_rep_for_type(info);
                let sub_type = self.p4_operand_type(self.own.son(node, 1));
                let bias = self.p4_bias_for_type(info);
                let v = self.p4_r_value(self.own.son(node, 1), bias, rep);
                let bound = check_over(self.own.cardinality(info));
                let s = self.p4_check_range(v, bound, sub_type);
                self.own.set_son(node, 1, s);
                if self.p4_words_for_type(sub_type) != self.p4_words_for_type(info) {
                    self.log_error_tree(ec::SIZE_CLASH, self.own.son(node, 1));
                }
                self.p4xb_top().attr.rep = rep;
                self.p4xb_unary_cast(node)
            }
            nn::CHECK => {
                self.p4xb_opt_type_exp(self.own.son(node, 2));
                let val = self.p4_rhs(self.own.son(node, 1), info, false);
                let rep = self.p4_rep_for_type(info);
                self.p4xb_top().attr.rep = rep;
                self.own.set_son(node, 1, TREE_NULL);
                self.own.free_node(node);
                val
            }
            nn::NARROW => self.p4_narrow(node),
            nn::ISTYPE => {
                let ot = self.p4_operand_type(self.own.son(node, 1));
                let rep = self.p4_rep_for_type(ot);
                let s = self.p4_r_value(self.own.son(node, 1), 0, rep);
                self.own.set_son(node, 1, s);
                let attr = Attr { prop: self.p4_v_prop(), rep: repr::BOTH };
                self.p4_v_pop();
                self.p4_type_exp(self.own.son(node, 2), false, false);
                if self.own.tn_attr2(node) || self.own.tn_attr3(node) {
                    self.p4_v_push(0, attr, MAX_REGS);
                    expr
                } else {
                    self.own.free_node(node);
                    self.p4_v_push(0, attr, 1);
                    self.p4.t_true
                }
            }
            nn::OPENX => {
                let type_ = self.p4_operand_type(self.own.son(node, 1));
                let mut prop = VOID_PROP;
                let val;
                if self.own.tn_attr1(node) {
                    prop.no_free_var = false;
                    val = self.own.son(node, 1);
                } else {
                    let s = self.p4_r_value(self.own.son(node, 1), 0, repr::NONE);
                    self.own.set_son(node, 1, s);
                    prop = self.p4_v_prop();
                    self.p4_v_pop();
                    if self.own.shared(s) {
                        // must generate an unshared node
                        let f = self.p4_force_type(s, type_);
                        self.own.set_son(node, 1, f);
                    }
                    let s = self.own.son(node, 1);
                    self.own.set_shared(s, true);
                    self.own.set_tn_attr1(node, true);
                    val = expr;
                }
                let regs = self.p4_regs_for_type(type_);
                self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, regs);
                val
            }
            nn::STRINGINIT => {
                self.p4_mark_string(true);
                let tc = self.data.type_cardinal;
                let s = self.p4_rhs(self.own.son(node, 2), tc, false);
                self.own.set_son(node, 2, s);
                let mut attr = Attr { prop: self.p4_v_prop(), rep: repr::UNSIGNED };
                self.p4_v_pop();
                attr.prop.no_free_var = false;
                self.p4_v_push(0, attr, MAX_REGS);
                expr
            }
            nn::SIZE | nn::FIRST | nn::LAST | nn::TYPECODE => self.p4_type_op(node),
            nn::APPLY => {
                self.p4_v_push(0, VOID_ATTR, 0);
                expr
            }
            _ => self.p4_addr_op(node),
        }
    }
}
