//! Pass3Xb: intermediate result bookkeeping, tree manipulation utilities,
//! type balancing, operators and expressions.

use super::*;
use super::super::log::ec;
use super::super::Compiler;

/// A catch phrase for UnresolvedTypes: SIGNAL RETURNS [CSEIndex]. Every
/// catch phrase resumes, so the innermost one answers. The values a catch
/// phrase reads from its frame are captured when it is enabled; BalanceTypes,
/// the only signaller, changes neither the tree nor the operand stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnresolvedHandler {
    /// {Log.ErrorTree[typeClash, t]; RESUME [typeANY]}
    LogTree(Link),
    /// ResolveTypes: {failed <- TRUE; RESUME [typeANY]}
    Failed(bool),
    /// {RESUME [ResolveTypes[type1, type2, target, t]]}
    Resolve { type1: CSEIndex, type2: CSEIndex, target: CSEIndex, t: Link },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AttrClass { Short, Long, Real }

/// The selection driver of SelectExp.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Driver { Case, Discrimination }

impl Compiler {
    pub fn p3_pass3xb_init(&mut self) {
        self.p3.implicit = ImplicitInfo { type_: TYPE_ANY, tree: TREE_NULL, attr: EMPTY_ATTR };
        self.p3.implicit_record = RECORD_SE_NULL;
        self.p3.long_unsigned = CSE_NULL;
        self.p3.text_type = [CSE_NULL; 3];
        self.p3.r_stack = vec![OperandDescriptor::default(); 32];
        self.p3.r_i = -1;
    }

    pub fn p3_exp_reset(&mut self) {
        self.p3.r_stack = Vec::new();
    }

    // intermediate result bookkeeping

    pub fn p3_r_push(&mut self, type_: CSEIndex, attr: Attr) {
        self.p3.r_i += 1;
        while self.p3.r_i as usize >= self.p3.r_stack.len() {
            let new_length = self.p3.r_stack.len() + 16;
            self.p3.r_stack.resize(new_length, OperandDescriptor::default());
        }
        self.p3.r_stack[self.p3.r_i as usize] = OperandDescriptor { type_, attr };
    }

    pub fn p3_r_pop(&mut self) {
        if self.p3.r_i < 0 { panic!("RPop: empty stack") }
        self.p3.r_i -= 1;
    }

    pub fn p3_r_type(&mut self) -> CSEIndex { self.p3.r_stack[self.p3.r_i as usize].type_ }

    pub fn p3_r_attr(&mut self) -> Attr { self.p3.r_stack[self.p3.r_i as usize].attr }

    /// rStack[rI + k]
    fn p3xb_rs(&mut self, k: i32) -> &mut OperandDescriptor {
        let i = (self.p3.r_i + k) as usize;
        &mut self.p3.r_stack[i]
    }

    // tree manipulation utilities

    fn p3xb_type_for_string(&mut self, sti: STIndex) -> CSEIndex {
        if self.data.switch('o') { return self.data.type_string }
        else if self.p3.current_body.level == LG { return self.data.type_long_string }
        else if self.own.st_info(self.own.master_string(sti)) != 0 { return self.data.type_long_string }
        self.data.type_string
    }

    pub fn p3_operand_type(&mut self, t: Link) -> CSEIndex {
        match t.kind() {
            L::Symbol(index) => self.own.under_type(self.own.id_type(index)),
            L::Str(index) => self.p3xb_type_for_string(index),
            L::Lit(_) => self.data.type_int,
            L::Subtree(index) => self.own.tn_info(index),
            _ => CSE_NULL,
        }
    }

    pub fn p3_long_path(&mut self, t: Link) -> bool {
        match t.kind() {
            L::Subtree(node) => {
                if node == 0 { false } else {
                    match self.own.tn_name(node) {
                        nn::LOOPHOLE | nn::CAST | nn::OPENX | nn::PAD | nn::CHOP => { let s = self.own.son(node, 1); self.p3_long_path(s) }
                        nn::CDOT => { let s = self.own.son(node, 2); self.p3_long_path(s) }
                        // dot, uparrow, dindex, reloc, seqindex, dollar, index
                        _ => self.own.tn_attr2(node),
                    }
                }
            }
            L::Symbol(index) => {
                // global identifier means long pointer
                let ctxi = self.own.id_ctx(index);
                if self.data.switch('o') { return false }
                self.own.ctx_level(ctxi) == LG
            }
            _ => false,
        }
    }

    // type manipulation

    fn p3xb_equal_types(&mut self, type1: CSEIndex, type2: CSEIndex) -> bool {
        self.types_equivalent(th(type1), th(type2))
    }

    /// SIGNAL UnresolvedTypes.
    fn p3xb_unresolved_types(&mut self) -> CSEIndex {
        let k = self.p3.unresolved_types.len();
        if k == 0 { panic!("UnresolvedTypes: uncaught signal") }
        match self.p3.unresolved_types[k - 1] {
            UnresolvedHandler::LogTree(t) => { self.log_error_tree(ec::TYPE_CLASH, t); TYPE_ANY }
            UnresolvedHandler::Failed(_) => { self.p3.unresolved_types[k - 1] = UnresolvedHandler::Failed(true); TYPE_ANY }
            UnresolvedHandler::Resolve { type1, type2, target, t } => self.p3xb_resolve_types(type1, type2, target, t),
        }
    }

    fn p3xb_balance_types(&mut self, type1: CSEIndex, type2: CSEIndex) -> CSEIndex {
        let (mut type1, mut type2) = (type1, type2);
        if type1 == type2 || type2 == TYPE_ANY { return type1 }
        if type1 == TYPE_ANY { return type2 }
        let mut n1 = self.p3_bundling(type1);
        let mut n2 = self.p3_bundling(type2);
        while n1 > n2 { type1 = self.p3_unbundle(type1); n1 -= 1 }
        while n2 > n1 { type2 = self.p3_unbundle(type2); n2 -= 1 }
        // check bundling
        loop {
            type1 = self.p3_target_type(type1);
            type2 = self.p3_target_type(type2);
            if self.types_assignable(th(type1), th(type2)) { return type1 }
            if self.types_assignable(th(type2), th(type1)) { return type2 }
            if n1 == 0 { return self.p3xb_unresolved_types() } // Fail
            n1 -= 1;
            type1 = self.p3_unbundle(type1);
            type2 = self.p3_unbundle(type2);
        }
    }

    /// BalanceTypes[type1, type2 ! UnresolvedTypes => handler].
    fn p3xb_balance_types_enabled(&mut self, type1: CSEIndex, type2: CSEIndex, handler: UnresolvedHandler) -> CSEIndex {
        self.p3.unresolved_types.push(handler);
        let type_ = self.p3xb_balance_types(type1, type2);
        self.p3.unresolved_types.pop();
        type_
    }

    pub fn p3_force_type(&mut self, t: Link, type_: CSEIndex) -> Link {
        self.own.push_tree(t);
        if t == TREE_NULL { self.own.push_node(nn::CAST, 1) }
        else {
            match t.kind() {
                L::Subtree(index) => match self.own.tn_name(index) {
                    nn::CONSTRUCT | nn::UNION | nn::ROWCONS => self.own.push_node(nn::CAST, 1),
                    nn::OPENX => self.own.push_node(nn::CAST, 1),
                    _ => {}
                },
                _ => self.own.push_node(nn::CAST, 1),
            }
        }
        self.own.set_info(type_);
        self.own.pop_tree()
    }

    // operators

    pub fn p3_up_arrow(&mut self, node: TreeIndex) {
        let s1 = self.p3_exp(self.own.son(node, 1), TYPE_ANY);
        self.own.set_son(node, 1, s1);
        let mut type_ = self.p3_r_type();
        let mut attr = self.p3_r_attr();
        self.p3_r_pop();
        attr.const_ = false;
        loop {
            let n_type = self.own.normal_type(type_);
            match self.own.cons_tag(n_type) {
                tc::REF => {
                    let r = self.own.under_type(self.own.ref_type(n_type));
                    self.p3_r_push(r, attr);
                    let long = self.own.type_tag(type_) == tc::LONG;
                    self.own.set_tn_attr2(node, long);
                    if self.p3.safety == safety::CHECKED && !self.own.ref_counted(n_type) {
                        self.log_error_node(ec::UNSAFE_OPERATION, node)
                    }
                    return;
                }
                tc::RECORD => {
                    if self.p3_bundling(n_type) == 0 { break }
                    type_ = self.p3_unbundle(n_type);
                }
                _ => break,
            }
        }
        // fail
        if type_ != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
        self.p3_r_push(TYPE_ANY, attr);
    }

    // arithmetic expression manipulation

    fn p3xb_make_numeric(&mut self, type_: CSEIndex) -> CSEIndex {
        match self.own.type_tag(type_) {
            tc::LONG => self.p3_make_long_type(self.data.type_int, type_),
            _ => self.data.type_int,
        }
    }

    fn p3xb_eval_numeric(&mut self, t: Link) -> Link {
        let val = self.p3_generic_rhs(t, self.data.type_int);
        let top = self.p3xb_rs(0).type_;
        let n = self.own.normal_type(top);
        if n == self.data.type_int {}
        else if n == TYPE_ANY { let m = self.p3xb_make_numeric(top); self.p3xb_rs(0).type_ = m }
        else { self.log_error_tree(ec::TYPE_CLASH, val) }
        val
    }

    fn p3xb_arith_op(&mut self, node: TreeIndex) {
        let s1 = self.p3xb_eval_numeric(self.own.son(node, 1));
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let s2 = self.p3xb_eval_numeric(self.own.son(node, 2));
        self.own.set_son(node, 2, s2);
        self.p3xb_balance_attributes(node);
        let a = self.p3xb_rs(0).attr;
        let l = self.p3xb_rs(-1);
        l.attr = and(l.attr, a);
        if self.own.tn_attr1(node) { self.p3xb_rs(-1).attr.const_ = false }
        self.p3_r_pop();
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
    }

    fn p3xb_arith_type(&mut self, type_: CSEIndex) -> CSEIndex {
        let type_ = self.own.normal_type(type_);
        if self.own.cons_tag(type_) == tc::RELATIVE {
            self.own.normal_type(self.own.under_type(self.own.rel_offset_type(type_)))
        } else { type_ }
    }

    fn p3xb_plus(&mut self, node: TreeIndex) {
        let lr: bool;
        let s1 = self.p3_generic_rhs(self.own.son(node, 1), TYPE_ANY);
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let top = self.p3xb_rs(0).type_;
        let mut type_ = self.p3xb_arith_type(top);
        if self.own.type_tag(type_) == tc::REF || type_ == self.data.type_char {
            if self.own.rc_type(type_) != ref_class::NONE { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
            lr = true;
            let s2 = self.p3xb_eval_numeric(self.own.son(node, 2));
            self.own.set_son(node, 2, s2);
        } else {
            if !(type_ == self.data.type_int || type_ == TYPE_ANY) { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
            let s2 = self.p3_generic_rhs(self.own.son(node, 2), TYPE_ANY);
            self.own.set_son(node, 2, s2);
            lr = false;
            let top = self.p3xb_rs(0).type_;
            type_ = self.p3xb_arith_type(top);
            if type_ == self.data.type_int || type_ == self.data.type_char {}
            else if self.own.type_tag(type_) == tc::REF {
                if self.own.rc_type(type_) != ref_class::NONE { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
            } else {
                if type_ != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
                let top = self.p3xb_rs(0).type_;
                let m = self.p3xb_make_numeric(top);
                self.p3xb_rs(0).type_ = m;
            }
        }
        if self.p3.safety == safety::CHECKED && self.own.type_tag(type_) == tc::REF {
            self.log_error_node(ec::UNSAFE_OPERATION, node)
        }
        self.p3xb_balance_attributes(node);
        let a = self.p3xb_rs(0).attr;
        let l = self.p3xb_rs(-1);
        l.attr = and(l.attr, a);
        if self.own.tn_attr1(node) { self.p3xb_rs(-1).attr.const_ = false }
        if !lr { let r = self.p3xb_rs(0).type_; self.p3xb_rs(-1).type_ = r }
        self.p3_r_pop();
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
    }

    fn p3xb_minus(&mut self, node: TreeIndex) {
        let s1 = self.p3_generic_rhs(self.own.son(node, 1), TYPE_ANY);
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let top = self.p3xb_rs(0).type_;
        let type_ = self.own.normal_type(top);
        let l_type = self.p3xb_arith_type(type_);
        let mut lr = true;
        if self.own.type_tag(l_type) == tc::REF || l_type == self.data.type_char {
            if self.own.rc_type(l_type) != ref_class::NONE { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
            let s2 = self.p3_generic_rhs(self.own.son(node, 2), TYPE_ANY);
            self.own.set_son(node, 2, s2);
            let top = self.p3xb_rs(0).type_;
            let r_type = self.p3xb_arith_type(top);
            if r_type == TYPE_ANY {}
            else if self.types_equivalent(th(l_type), th(r_type)) { lr = false }
            else if r_type == self.data.type_int {}
            else { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
        } else {
            if !(type_ == self.data.type_int || type_ == TYPE_ANY) {
                self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1));
                self.p3xb_rs(0).type_ = TYPE_ANY;
            }
            let s2 = self.p3xb_eval_numeric(self.own.son(node, 2));
            self.own.set_son(node, 2, s2);
        }
        if self.p3.safety == safety::CHECKED && self.own.type_tag(l_type) == tc::REF {
            self.log_error_node(ec::UNSAFE_OPERATION, node)
        }
        self.p3xb_balance_attributes(node);
        let a = self.p3xb_rs(0).attr;
        let l = self.p3xb_rs(-1);
        l.attr = and(l.attr, a);
        if self.own.tn_attr1(node) { self.p3xb_rs(-1).attr.const_ = false }
        if !lr {
            let t = if self.own.tn_attr2(node) {
                let r = self.p3xb_rs(0).type_;
                self.p3_make_long_type(self.data.type_int, r)
            } else { self.data.type_int };
            self.p3xb_rs(-1).type_ = t;
        }
        self.p3_r_pop();
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
    }

    fn p3xb_unary_op(&mut self, node: TreeIndex) {
        if self.p3xb_uni_operand(node) {
            let s1 = self.p3xb_eval_numeric(self.own.son(node, 1));
            self.own.set_son(node, 1, s1);
            self.p3xb_set_attributes(node);
            if self.own.tn_attr1(node) { self.p3xb_rs(0).attr.const_ = false }
        }
    }

    fn p3xb_enum_op(&mut self, node: TreeIndex, target: CSEIndex) {
        if self.p3xb_uni_operand(node) {
            let s1 = self.p3_generic_rhs(self.own.son(node, 1), target);
            self.own.set_son(node, 1, s1);
            self.p3xb_set_attributes(node);
            let r = self.p3_r_type();
            if !self.p3_index_type(r) { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
        }
    }

    fn p3xb_rel_op(&mut self, node: TreeIndex, ordered: bool) {
        let s1 = self.p3_generic_rhs(self.own.son(node, 1), TYPE_ANY);
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let r = self.p3_r_type();
        let mut type_ = self.own.normal_type(r);
        let mut attr = self.p3_r_attr();
        let implicit_op = self.own.son(node, 1) == TREE_NULL;
        let s2 = self.p3_generic_rhs(self.own.son(node, 2), type_);
        self.own.set_son(node, 2, s2);
        let r = self.p3_r_type();
        let n = self.own.normal_type(r);
        let h = UnresolvedHandler::LogTree(self.own.son(node, 2));
        type_ = self.p3xb_balance_types_enabled(type_, n, h);
        if (ordered && !self.p3_ordered_type(type_)) || (!ordered && !self.p3_identified_type(type_)) {
            self.log_error_node(ec::RELATION_TYPE, node)
        }
        self.p3xb_balance_attributes(node);
        attr = and(attr, self.p3_r_attr());
        if implicit_op && self.own.son(node, 1) != TREE_NULL { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
        match self.own.type_tag(type_) {
            tc::BASIC | tc::ENUMERATED => {}
            tc::TRANSFER => {
                if self.p3_operand_inline(self.own.son(node, 1)) { self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 1)) }
                if self.p3_operand_inline(self.own.son(node, 2)) { self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 2)) }
                attr.const_ = false;
            }
            tc::REAL => attr.const_ = false,
            _ => {}
        }
        self.p3_r_pop();
        self.p3_r_pop();
        self.p3_r_push(self.data.type_bool, attr);
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
    }

    fn p3xb_in(&mut self, node: TreeIndex) {
        let s1 = self.p3_generic_rhs(self.own.son(node, 1), TYPE_ANY);
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let type_ = self.p3_r_type();
        let ct = self.p3_canonical_type(type_);
        let s2 = self.p3_range(self.own.son(node, 2), ct);
        self.own.set_son(node, 2, s2);
        let n1 = self.own.normal_type(type_);
        let r = self.p3_r_type();
        let n2 = self.own.normal_type(r);
        let h = UnresolvedHandler::LogTree(self.own.son(node, 1));
        self.p3xb_balance_types_enabled(n1, n2, h);
        self.p3xb_balance_attributes(node);
        let a = self.p3xb_rs(0).attr;
        let l = self.p3xb_rs(-1);
        l.attr = and(l.attr, a);
        self.p3_r_pop();
        self.p3xb_rs(0).type_ = self.data.type_bool;
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
    }

    pub fn p3_interval(&mut self, t: Link, target: CSEIndex, constant: bool) {
        let node = self.own.get_node(t);
        let target = self.p3_target_type(target);
        let s1 = self.p3_balanced_rhs(self.own.son(node, 1), target);
        self.own.set_son(node, 1, s1);
        let save_np = self.p3.phrase_np;
        let top = self.p3xb_rs(0).type_;
        let ct = self.p3_canonical_type(top);
        self.p3xb_rs(0).type_ = ct;
        let type_ = ct;
        let mut attr = self.p3_r_attr();
        if constant && !attr.const_ { self.log_error_tree(ec::NON_CONSTANT, self.own.son(node, 1)) }
        let s2 = self.p3_balanced_rhs(self.own.son(node, 2), target);
        self.own.set_son(node, 2, s2);
        let top = self.p3xb_rs(0).type_;
        let ct = self.p3_canonical_type(top);
        self.p3xb_rs(0).type_ = ct;
        let n1 = self.own.normal_type(type_);
        let r = self.p3_r_type();
        let n2 = self.own.normal_type(r);
        let h = UnresolvedHandler::LogTree(self.own.son(node, 2));
        self.p3xb_balance_types_enabled(n1, n2, h);
        attr = and(attr, self.p3_r_attr());
        if constant && !self.p3_r_attr().const_ { self.log_error_tree(ec::NON_CONSTANT, self.own.son(node, 2)) }
        self.p3xb_balance_attributes(node);
        if self.own.tn_attr1(node) { attr.const_ = false }
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
        self.p3_r_pop();
        self.p3xb_rs(0).attr = attr;
    }

    fn p3xb_balanced_target(&mut self, target: CSEIndex, type_: CSEIndex) -> CSEIndex {
        if target == TYPE_ANY || (!self.p3xb_equal_types(type_, target) && self.own.normal_type(type_) == target) {
            self.p3_target_type(type_)
        } else { target }
    }

    fn p3xb_resolve_types(&mut self, type1: CSEIndex, type2: CSEIndex, target: CSEIndex, t: Link) -> CSEIndex {
        let failed;
        let mut type_ = TYPE_ANY;
        if target == TYPE_ANY { failed = true }
        else {
            self.p3.unresolved_types.push(UnresolvedHandler::Failed(false));
            let type1 = self.p3xb_balance_types(target, type1);
            let type2 = self.p3xb_balance_types(target, type2);
            type_ = self.p3xb_balance_types(type1, type2);
            failed = match self.p3.unresolved_types.pop() {
                Some(UnresolvedHandler::Failed(f)) => f,
                _ => panic!("ResolveTypes: catch phrase stack"),
            };
        }
        if failed { self.log_error_tree(ec::TYPE_CLASH, t); type_ = TYPE_ANY }
        type_
    }

    fn p3xb_if_exp(&mut self, node: TreeIndex, target: CSEIndex) {
        self.p3_seal_ref_stack();
        let s1 = self.p3_rhs(self.own.son(node, 1), self.data.type_bool);
        self.own.set_son(node, 1, s1);
        let mut attr = self.p3_r_attr();
        self.p3_r_pop();
        let entry_np = self.p3.phrase_np;
        self.p3_unseal_ref_stack();
        let s2 = self.p3_balanced_rhs(self.own.son(node, 2), target);
        self.own.set_son(node, 2, s2);
        attr = and(attr, self.p3_r_attr());
        let save_np = sequence_np(entry_np, self.p3.phrase_np);
        let mut type_ = self.p3_r_type();
        self.p3_r_pop();
        let target = self.p3xb_balanced_target(target, type_);
        let s3 = self.p3_balanced_rhs(self.own.son(node, 3), target);
        self.own.set_son(node, 3, s3);
        attr = and(attr, self.p3_r_attr());
        let r = self.p3_r_type();
        let h = UnresolvedHandler::Resolve { type1: type_, type2: r, target, t: self.own.son(node, 3) };
        type_ = self.p3xb_balance_types_enabled(type_, r, h);
        if self.own.type_tag(type_) == tc::TRANSFER {
            if self.p3_operand_inline(self.own.son(node, 2)) { self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 2)) }
            if self.p3_operand_inline(self.own.son(node, 3)) { self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 3)) }
            attr.const_ = false;
        }
        self.p3.phrase_np = bound_np(save_np, sequence_np(entry_np, self.p3.phrase_np));
        self.p3_r_pop();
        self.p3_r_push(type_, attr);
    }

    fn p3xb_select_exp(&mut self, node: TreeIndex, target: CSEIndex, driver: Driver, foldable: bool) {
        let mut target = target;
        let mut type_ = TYPE_ANY;
        let mut attr = FULL_ATTR;
        let mut started = false;
        let mut save_np = np_use::NONE;
        {
            let mut selection = |c: &mut Compiler, t: Link| -> Link {
                let entry_np = c.p3.phrase_np;
                let v = c.p3_balanced_rhs(t, target);
                let r = c.p3_r_type();
                let h = UnresolvedHandler::Resolve { type1: type_, type2: r, target, t: v };
                let sub_type = c.p3xb_balance_types_enabled(type_, r, h);
                if c.own.type_tag(sub_type) == tc::TRANSFER && c.p3_operand_inline(v) { c.log_error_tree(ec::MISUSED_INLINE, v) }
                save_np = bound_np(save_np, sequence_np(entry_np, c.p3.phrase_np));
                if sub_type != TYPE_ANY { type_ = sub_type }
                if !started { target = c.p3xb_balanced_target(target, type_) }
                attr = and(attr, c.p3_r_attr());
                c.p3_r_pop();
                started = true;
                v
            };
            match driver {
                Driver::Case => self.p3_case(node, &mut selection),
                Driver::Discrimination => self.p3_discrimination(node, &mut selection),
            }
        }
        attr = and(attr, self.p3_r_attr());
        self.p3_r_pop();
        attr.const_ = foldable && attr.const_ && self.own.tn_attr2(node);
        self.p3_r_push(type_, attr);
        self.p3.phrase_np = save_np;
    }

    fn p3xb_min_max(&mut self, node: TreeIndex, target: CSEIndex) {
        let mut target = target;
        let mut attr = FULL_ATTR;
        let mut save_np = np_use::NONE;
        let mut started = false;
        let mut type_ = TYPE_ANY;
        let s1 = self.own.son(node, 1);
        let v1 = self.update_list(s1, &mut |c, t| {
            // SubMinMax
            let v = c.p3_balanced_rhs(t, target);
            attr = and(attr, c.p3_r_attr());
            save_np = merge_np(save_np, c.p3.phrase_np);
            let r = c.p3_r_type();
            let mut sub_type = c.p3_canonical_type(r);
            let h = UnresolvedHandler::Resolve { type1: sub_type, type2: type_, target, t: v };
            sub_type = c.p3xb_balance_types_enabled(sub_type, type_, h);
            if type_ != sub_type && sub_type != TYPE_ANY {
                if !c.p3_ordered_type(sub_type) { c.log_error_node(ec::RELATION_TYPE, node) }
                type_ = sub_type;
                if !started { target = c.p3xb_balanced_target(target, type_) }
            }
            c.p3_r_pop();
            started = true;
            v
        });
        self.own.set_son(node, 1, v1);
        match self.own.type_tag(type_) {
            tc::LONG => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, true) }
            tc::REAL => { self.own.set_tn_attr1(node, true); self.own.set_tn_attr2(node, false); attr.const_ = false }
            _ => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, false) }
        }
        self.p3_r_push(type_, attr);
        self.p3.phrase_np = save_np;
    }

    fn p3xb_type_test(&mut self, node: TreeIndex, from: CSEIndex, to: CSEIndex) {
        let sub_type = self.p3_canonical_type(from);
        let op = self.p3_narrowing(sub_type, to);
        if op.error { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
        else if op.computed { self.log_error_tree(ec::MISSING_BINDING, self.own.son(node, 1)) }
        else if op.un_impl { self.log_warning(ec::UNIMPLEMENTED) }
        if sub_type != from {
            let v = self.p3_force_type(self.own.son(node, 1), sub_type);
            self.own.set_son(node, 1, v);
        }
        self.own.set_tn_attr1(node, op.indirect);
        self.own.set_tn_attr2(node, op.rt_test);
        if op.rt_test { let m = self.p3_marked_type(to); self.p3_enter_type(m, true) }
        self.own.set_tn_attr3(node, op.tag_test);
    }

    fn p3xb_end_point(&mut self, node: TreeIndex) {
        let s1 = self.p3_type_exp(self.own.son(node, 1));
        self.own.set_son(node, 1, s1);
        let tt = self.p3_type_for_tree(self.own.son(node, 1));
        let type_ = self.own.under_type(tt);
        let fail = match self.own.cons_tag(type_) {
            tc::BASIC => !matches!(self.own.basic_code(type_), CODE_INT | CODE_CHAR),
            tc::ENUMERATED => false,
            tc::RELATIVE => self.own.type_form(self.own.rel_offset_type(type_)) != tc::SUBRANGE,
            tc::SUBRANGE => false,
            tc::LONG => self.own.normal_type(self.own.under_type(self.own.long_range_type(type_))) != self.data.type_int,
            _ => true,
        };
        if fail { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
        self.p3_r_push(type_, FULL_ATTR);
    }

    fn p3xb_attr_class(&self, type_: CSEIndex) -> AttrClass {
        match self.own.cons_tag(type_) {
            tc::LONG => AttrClass::Long,
            tc::REAL => AttrClass::Real,
            tc::RELATIVE => self.p3xb_attr_class(self.own.under_type(self.own.rel_offset_type(type_))),
            _ => AttrClass::Short,
        }
    }

    fn p3xb_set_attributes(&mut self, node: TreeIndex) {
        let top = self.p3xb_rs(0).type_;
        match self.p3xb_attr_class(top) {
            AttrClass::Long => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, true) }
            AttrClass::Real => { self.own.set_tn_attr1(node, true); self.own.set_tn_attr2(node, false) }
            AttrClass::Short => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, false) }
        }
    }

    fn p3xb_balance_attributes(&mut self, node: TreeIndex) {
        let mut l_type = self.p3xb_rs(-1).type_;
        let mut r_type = self.p3xb_rs(0).type_;
        match self.p3xb_attr_class(l_type) {
            AttrClass::Long => match self.p3xb_attr_class(r_type) {
                AttrClass::Long => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, true) }
                AttrClass::Real => {
                    self.p3xb_rs(-1).type_ = r_type;
                    let v = self.p3_float(self.own.son(node, 1), l_type, r_type);
                    self.own.set_son(node, 1, v);
                    self.p3xb_rs(-1).attr.const_ = false;
                    self.own.set_tn_attr1(node, true);
                    self.own.set_tn_attr2(node, false);
                }
                AttrClass::Short => {
                    r_type = self.p3_make_long_type(r_type, l_type);
                    self.p3xb_rs(0).type_ = r_type;
                    let v = self.p3_lengthen(self.own.son(node, 2), r_type);
                    self.own.set_son(node, 2, v);
                    self.own.set_tn_attr1(node, false);
                    self.own.set_tn_attr2(node, true);
                }
            },
            AttrClass::Real => {
                self.own.set_tn_attr1(node, true);
                self.own.set_tn_attr2(node, false);
                match self.p3xb_attr_class(r_type) {
                    AttrClass::Real => {}
                    _ => {
                        self.p3xb_rs(0).type_ = l_type;
                        let v = self.p3_float(self.own.son(node, 2), r_type, l_type);
                        self.own.set_son(node, 2, v);
                        self.p3xb_rs(0).attr.const_ = false;
                    }
                }
            }
            AttrClass::Short => match self.p3xb_attr_class(r_type) {
                AttrClass::Long => {
                    l_type = self.p3_make_long_type(l_type, r_type);
                    self.p3xb_rs(-1).type_ = l_type;
                    let v = self.p3_lengthen(self.own.son(node, 1), l_type);
                    self.own.set_son(node, 1, v);
                    self.own.set_tn_attr1(node, false);
                    self.own.set_tn_attr2(node, true);
                }
                AttrClass::Real => {
                    self.p3xb_rs(-1).type_ = r_type;
                    let v = self.p3_float(self.own.son(node, 1), l_type, r_type);
                    self.own.set_son(node, 1, v);
                    self.p3xb_rs(-1).attr.const_ = false;
                    self.own.set_tn_attr1(node, true);
                    self.own.set_tn_attr2(node, false);
                }
                AttrClass::Short => { self.own.set_tn_attr1(node, false); self.own.set_tn_attr2(node, false) }
            },
        }
    }

    pub fn p3_lengthen(&mut self, t: Link, target: CSEIndex) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::LENGTHEN, 1);
        self.own.set_info(target);
        self.own.pop_tree()
    }

    pub fn p3_shorten(&mut self, t: Link, target: CSEIndex) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::SHORTEN, 1);
        self.own.set_info(target);
        self.own.pop_tree()
    }

    pub fn p3_float(&mut self, t: Link, type_: CSEIndex, target: CSEIndex) -> Link {
        let x = if self.own.type_tag(type_) == tc::LONG { t } else {
            let lt = self.p3_make_long_type(type_, TYPE_ANY);
            self.p3_lengthen(t, lt)
        };
        self.own.push_tree(x);
        let n = self.own.normal_type(type_);
        if n == self.data.type_int { self.own.push_node(nn::FLOAT, 1); self.own.set_info(target) }
        else if n == TYPE_ANY {}
        else { self.log_error_tree(ec::TYPE_CLASH, t) }
        self.own.pop_tree()
    }

    fn p3xb_llit(&mut self, node: TreeIndex) {
        let mut attr = FULL_ATTR;
        let _level = self.p3.current_body.level;
        attr.const_ = false;
        let ot = self.p3_operand_type(self.own.son(node, 1));
        self.p3_r_push(ot, attr);
    }

    // expressions

    pub fn p3_exp(&mut self, exp: Link, target: CSEIndex) -> Link {
        let type_: CSEIndex;
        let mut val: Link;
        self.p3.phrase_np = np_use::NONE;
        if exp == TREE_NULL {
            let imp = self.p3.implicit;
            self.p3_r_push(imp.type_, imp.attr);
            return TREE_NULL;
        }
        match exp.kind() {
            L::Symbol(sei) => {
                let mut attr = Attr { no_assign: true, no_xfer: true, const_: false };
                self.p3_record_mention(sei);
                type_ = self.own.under_type(self.own.id_type(sei));
                match self.own.ctx_tag(self.own.id_ctx(sei)) {
                    ctx_tag::INCLUDED => {
                        attr.const_ = self.own.constant_id(sei);
                        if !attr.const_ { self.log_error_sei(ec::UNIMPLEMENTED, sei) }
                    }
                    ctx_tag::IMPORTED => attr.const_ = self.own.constant_id(sei),
                    _ => attr.const_ = self.own.id_constant(sei),
                }
                self.p3_r_push(type_, attr);
                val = exp;
            }
            L::Hash(index) => {
                if self.own.cons_tag(target) == tc::ENUMERATED {
                    let (found, sei) = self.p3_search_ctx_list(index, self.own.enum_value_ctx(target));
                    if found { self.p3_r_push(target, FULL_ATTR); val = Link::symbol(sei) }
                    else { val = self.p3_id(index) }
                } else { val = self.p3_id(index) }
            }
            L::Lit(_) | L::Str(_) => {
                let mut attr = Attr { no_assign: true, no_xfer: true, const_: false };
                if let L::Str(_) = exp.kind() {
                    (val, type_) = self.p3xb_string_ref(exp, target);
                    attr.const_ = false;
                    if self.data.interface { self.log_error_tree(ec::UNIMPLEMENTED, exp) }
                } else { type_ = self.data.type_int; attr.const_ = true; val = exp }
                self.p3_r_push(type_, attr);
            }
            L::Subtree(n) => {
                let mut node = n;
                val = exp; // the default
                match self.own.tn_name(node) {
                    nn::DOT => { node = self.p3_dot(node, target); val = Link::subtree(node) }
                    nn::UPARROW => self.p3_up_arrow(node),
                    nn::APPLY => {
                        node = self.p3_apply(node, target, false);
                        val = Link::subtree(node);
                        self.p3xb_check_non_void(node, target);
                    }
                    nn::UMINUS | nn::ABS => self.p3xb_unary_op(node),
                    nn::PLUS => self.p3xb_plus(node),
                    nn::MINUS => self.p3xb_minus(node),
                    nn::TIMES | nn::DIV | nn::MOD => self.p3xb_arith_op(node),
                    nn::REL_E | nn::REL_N => self.p3xb_rel_op(node, false),
                    nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE => self.p3xb_rel_op(node, true),
                    nn::IN | nn::NOTIN => self.p3xb_in(node),
                    nn::NOT => {
                        let s1 = self.p3_rhs(self.own.son(node, 1), self.data.type_bool);
                        self.own.set_son(node, 1, s1);
                    }
                    nn::OR | nn::AND => self.p3_bool_op(node),
                    nn::IFX => self.p3xb_if_exp(node, target),
                    nn::CASEX => self.p3xb_select_exp(node, target, Driver::Case, true),
                    nn::BINDX => self.p3xb_select_exp(node, target, Driver::Discrimination, false),
                    nn::ASSIGNX => self.p3_assignment(node),
                    nn::EXTRACTX => { self.p3_extract(node); self.p3xb_check_non_void(node, target) }
                    nn::MIN | nn::MAX => self.p3xb_min_max(node, target),
                    nn::PRED | nn::SUCC => self.p3xb_enum_op(node, target),
                    nn::ADDR | nn::BASE | nn::LENGTH | nn::ARRAYDESC => self.p3_addr_op(node, target),
                    nn::ALL => self.p3_all(node, target, false),

                    nn::MWCONST => {
                        if self.own.tn_attr1(node) { self.p3_r_push(self.data.type_real, FULL_ATTR) }
                        else {
                            if self.p3.long_unsigned == CSE_NULL {
                                self.p3.long_unsigned = self.p3_make_long_type(self.data.id_cardinal, TYPE_ANY);
                            }
                            self.p3_r_push(self.p3.long_unsigned, FULL_ATTR);
                        }
                    }

                    nn::VOID => self.p3_r_push(target, VOID_ATTR),
                    nn::CLIT => self.p3_r_push(self.data.type_char, FULL_ATTR),

                    nn::LLIT => self.p3xb_llit(node),

                    nn::ATOM => {
                        let hti = self.own.get_hash(self.own.son(node, 1));
                        if self.own.cons_tag(target) == tc::ENUMERATED {
                            let (found, sei) = self.p3_search_ctx_list(hti, self.own.enum_value_ctx(target));
                            if !found { self.log_error_hti(ec::UNKNOWN_ID, hti) }
                            self.own.set_son(node, 1, TREE_NULL);
                            self.own.free_node(node);
                            node = 0;
                            val = Link::symbol(sei);
                            self.p3_r_push(target, FULL_ATTR);
                        } else { self.log_error(ec::UNIMPLEMENTED) }
                    }

                    nn::NIL => {
                        if self.own.son(node, 1) != TREE_NULL {
                            let s1 = self.p3_type_exp(self.own.son(node, 1));
                            self.own.set_son(node, 1, s1);
                            let tt = self.p3_type_for_tree(self.own.son(node, 1));
                            type_ = self.own.under_type(tt);
                        } else if target != TYPE_ANY { type_ = target }
                        else { type_ = self.p3_make_ref_type(TYPE_ANY, TYPE_ANY, false, false, false) }
                        if !self.p3_nullable_type(type_) { self.log_error_tree(ec::TYPE_CLASH, val) }
                        self.p3_r_push(type_, FULL_ATTR);
                    }

                    nn::NEW | nn::SIGNALX | nn::ERRORX | nn::FORK | nn::JOINX | nn::CREATE | nn::STARTX | nn::CONS | nn::LISTCONS => {
                        val = self.p3_misc_xfer(node, target);
                        node = self.own.get_node(val);
                        self.p3xb_check_non_void(node, target);
                    }

                    nn::SYSERRORX => {
                        self.p3_r_push(CSE_NULL, EMPTY_ATTR);
                        self.p3xb_check_non_void(node, target);
                    }

                    nn::LENGTHEN => {
                        let t = if self.own.cons_tag(target) == tc::LONG {
                            let u = self.own.under_type(self.own.long_range_type(target));
                            self.p3_target_type(u)
                        } else { target };
                        let s1 = self.p3_generic_rhs(self.own.son(node, 1), t);
                        self.own.set_son(node, 1, s1);
                        let top = self.p3xb_rs(0).type_;
                        let sub_type = self.p3_target_type(top);
                        if sub_type == self.data.type_int
                            || self.own.type_tag(sub_type) == tc::REF
                            || self.own.type_tag(sub_type) == tc::ARRAYDESC
                            || sub_type == TYPE_ANY {
                            let lt = self.p3_make_long_type(sub_type, target);
                            self.p3xb_rs(0).type_ = lt;
                        } else {
                            self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1));
                            self.p3xb_rs(0).type_ = TYPE_ANY;
                        }
                    }

                    nn::NARROW => {
                        if self.own.son(node, 2) == TREE_NULL {
                            if target == TYPE_ANY { self.log_error_node(ec::NO_TARGET, node) }
                            type_ = target;
                        } else {
                            let s2 = self.p3_type_exp(self.own.son(node, 2));
                            self.own.set_son(node, 2, s2);
                            let tt = self.p3_type_for_tree(self.own.son(node, 2));
                            type_ = self.own.under_type(tt);
                        }
                        let tt = self.p3_target_type(type_);
                        let s1 = self.p3_exp(self.own.son(node, 1), tt);
                        self.own.set_son(node, 1, s1);
                        let from = self.p3xb_rs(0).type_;
                        self.p3xb_type_test(node, from, type_);
                        if self.own.tn_attr3(node) && !self.own.tn_attr1(node) && self.own.son(node, 2) == TREE_NULL {
                            self.log_error_node(ec::NO_TARGET, node)
                        }
                        if self.own.rc_type(type_) == ref_class::SIMPLE {
                            let n_type = self.own.normal_type(type_);
                            if self.own.cons_tag(n_type) == tc::REF { let r = self.own.ref_type(n_type); self.p3_enter_type(r, false) }
                        }
                        if self.own.tn_n_sons(node) > 2 { self.p3_catch_phrase(self.own.son(node, 3)); }
                        let top = self.p3xb_rs(0);
                        top.type_ = type_;
                        top.attr.const_ = false;
                        top.attr.no_xfer = false;
                    }

                    nn::ISTYPE => {
                        let s1 = self.p3_exp(self.own.son(node, 1), TYPE_ANY);
                        self.own.set_son(node, 1, s1);
                        let s2 = self.p3_type_exp(self.own.son(node, 2));
                        self.own.set_son(node, 2, s2);
                        let tt = self.p3_type_for_tree(self.own.son(node, 2));
                        type_ = self.own.under_type(tt);
                        let from = self.p3_r_type();
                        self.p3xb_type_test(node, from, type_);
                        let tb = self.data.type_bool;
                        let top = self.p3xb_rs(0);
                        top.type_ = tb;
                        top.attr.const_ = false;
                    }

                    nn::SAFEN => {
                        let s1 = self.p3_exp(self.own.son(node, 1), target);
                        self.own.set_son(node, 1, s1);
                    }

                    nn::LOOPHOLE => {
                        let s1 = self.p3_exp(self.own.son(node, 1), TYPE_ANY);
                        self.own.set_son(node, 1, s1);
                        let sub_type = self.p3_r_type();
                        if self.own.type_tag(sub_type) == tc::TRANSFER && self.p3_operand_inline(self.own.son(node, 1)) {
                            self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 1))
                        }
                        if self.own.son(node, 2) == TREE_NULL {
                            if target == TYPE_ANY { self.log_error_node(ec::NO_TARGET, node) }
                            self.p3xb_rs(0).type_ = target;
                        } else {
                            let s2 = self.p3_type_exp(self.own.son(node, 2));
                            self.own.set_son(node, 2, s2);
                            let tt = self.p3_type_for_tree(self.own.son(node, 2));
                            let u = self.own.under_type(tt);
                            self.p3xb_rs(0).type_ = u;
                        }
                        let top = self.p3xb_rs(0).type_;
                        if self.own.rc_type(top) != ref_class::NONE {
                            self.p3xb_rs(0).attr.const_ = false;
                            if self.p3.safety == safety::CHECKED { self.log_error_node(ec::UNSAFE_OPERATION, node) }
                        }
                    }

                    nn::SIZE => {
                        let s1 = self.p3_type_appl(self.own.son(node, 1));
                        self.own.set_son(node, 1, s1);
                        let mut attr = self.p3_r_attr();
                        self.p3_r_pop();
                        if self.own.son(node, 2) != TREE_NULL {
                            let save_np = self.p3.phrase_np;
                            let s2 = self.p3_rhs(self.own.son(node, 2), self.data.type_int);
                            self.own.set_son(node, 2, s2);
                            attr = and(attr, self.p3_r_attr());
                            self.p3_r_pop();
                            self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
                        }
                        self.p3_r_push(self.data.type_int, attr);
                    }

                    nn::FIRST | nn::LAST => self.p3xb_end_point(node),

                    nn::TYPECODE => {
                        let s1 = self.p3_type_exp(self.own.son(node, 1));
                        self.own.set_son(node, 1, s1);
                        let tt = self.p3_type_for_tree(self.own.son(node, 1));
                        self.p3_enter_type(tt, false);
                        self.p3_r_push(TYPE_ANY, FULL_ATTR);
                    }

                    nn::SELF_ => {
                        val = self.p3.self_.tree;
                        self.p3.self_.tree = TREE_NULL;
                        self.p3.phrase_np = self.p3.self_.np;
                        self.p3_r_push(self.p3.self_.type_, self.p3.self_.attr);
                        self.own.free_node(node);
                        node = 0;
                    }

                    nn::VAL | nn::CAST => {
                        let s1 = self.p3_exp(self.own.son(node, 1), target);
                        self.own.set_son(node, 1, s1);
                        self.p3xb_rs(0).type_ = target;
                    }

                    nn::ORD => {
                        if self.p3xb_uni_operand(node) {
                            let s1 = self.p3_exp(self.own.son(node, 1), TYPE_ANY);
                            self.own.set_son(node, 1, s1);
                            self.p3xb_set_attributes(node);
                            let r = self.p3_r_type();
                            if !self.p3_index_type(r) { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1)) }
                            let r = self.p3_r_type();
                            let m = self.p3xb_make_numeric(r);
                            self.p3xb_rs(0).type_ = m;
                        }
                    }

                    // val => (commented out in Mesa)

                    nn::STRINGINIT => {
                        let s2 = self.p3_rhs(self.own.son(node, 2), self.data.type_int);
                        self.own.set_son(node, 2, s2);
                        if !self.p3_r_attr().const_ { self.log_error_tree(ec::NON_CONSTANT, self.own.son(node, 2)) }
                        self.p3_r_pop();
                        if !self.data.switch('o') && self.own.ctx_level(self.own.bb_local_ctx(self.data.body_index)) == LG {
                            self.p3_r_push(self.data.type_long_string, VOID_ATTR)
                        } else {
                            self.p3_r_push(self.data.type_string, VOID_ATTR)
                        }
                    }

                    _ => {
                        if self.own.tn_name(node) == nn::ITEM {
                            let s2 = self.p3_exp(self.own.son(node, 2), target);
                            self.own.set_son(node, 2, s2);
                        } else {
                            self.log_error(ec::UNIMPLEMENTED);
                            self.p3_r_push(TYPE_ANY, EMPTY_ATTR);
                        }
                    }
                }
                if node != 0 { let top = self.p3xb_rs(0).type_; self.own.set_tn_info(node, top) }
            }
        }
        val
    }

    fn p3xb_check_non_void(&mut self, node: TreeIndex, target: CSEIndex) {
        if self.p3xb_rs(0).type_ == CSE_NULL {
            match self.own.tn_name(node) {
                nn::ERROR => { self.own.set_tn_name(node, nn::ERRORX); self.p3xb_rs(0).type_ = target }
                nn::ERRORX | nn::SYSERRORX => self.p3xb_rs(0).type_ = target,
                _ => { self.log_error_node(ec::TYPE_CLASH, node); self.p3xb_rs(0).type_ = TYPE_ANY }
            }
        }
    }

    pub fn p3_void_exp(&mut self, t: Link) -> Link {
        let v = self.p3_exp(t, TYPE_ANY);
        self.p3_r_pop();
        v
    }

    fn p3xb_uni_operand(&mut self, node: TreeIndex) -> bool {
        let l = self.own.list_length(self.own.son(node, 1));
        let valid = l == 1;
        if !valid {
            if l > 1 { self.log_error_n(ec::LIST_LONG, (l - 1) as i32) } else { self.log_error_n(ec::LIST_SHORT, (l + 1) as i32) }
            let v = self.update_list(self.own.son(node, 1), &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(node, 1, v);
            self.p3_r_push(TYPE_ANY, EMPTY_ATTR);
        }
        valid
    }

    // overloaded string literals

    fn p3xb_string_ref(&mut self, t: Link, _target: CSEIndex) -> (Link, CSEIndex) {
        let type_ = match t.kind() {
            L::Str(index) => self.p3xb_type_for_string(index),
            _ => panic!("StringRef"),
        };
        (t, type_)
    }
}
