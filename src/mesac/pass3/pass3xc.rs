//! Pass3Xc: operand properties (lhs modes, levels), ranges, enumerated spans,
//! address operators, BoolOp and the right-hand-side coercions.

use super::*;
use super::super::log::ec;
use super::super::Compiler;

/// VarLhsMode: ARRAY LhsMode OF LhsMode = [none: none, uncounted: counted, counted: counted].
const VAR_LHS_MODE: [u32; 3] = [lhs_mode::NONE, lhs_mode::COUNTED, lhs_mode::COUNTED];

/// Desc's fixed: {none, range, both}.
mod fixed {
    pub const NONE: u32 = 0;
    pub const RANGE: u32 = 1;
    pub const BOTH: u32 = 2;
}

impl Compiler {
    pub fn p3_pass3xc_init(&mut self) {
        // syms <- h: the tables are self.own
    }

    // parameter reference bookkeeping: phraseNP is self.p3.phrase_np

    /// rStack[rI]
    fn p3xc_top(&mut self) -> &mut OperandDescriptor {
        let i = self.p3.r_i as usize;
        &mut self.p3.r_stack[i]
    }

    // tree manipulation utilities

    fn p3xc_interface_var(&self, t: Link) -> bool {
        match t.kind() {
            L::Symbol(index) => self.own.ctx_tag(self.own.id_ctx(index)) == ctx_tag::IMPORTED,
            _ => false,
        }
    }

    fn p3xc_writable_ref(&mut self, t: Link) -> u32 {
        self.p3.phrase_np = set_np(self.p3.phrase_np);
        let ot = self.p3_operand_type(t);
        let ct = self.p3_canonical_type(ot);
        self.p3_access_mode(ct)
    }

    pub fn p3_operand_lhs(&mut self, t: Link) -> u32 {
        match t.kind() {
            L::Symbol(sei) => {
                let ctx = self.own.id_ctx(sei);
                let level;
                if ctx == CTX_NULL { level = LZ } else {
                    self.own.set_ctx_var_updated(ctx, true);
                    level = self.own.ctx_level(ctx);
                    if level < self.p3.current_body.level { self.p3.phrase_np = set_np(self.p3.phrase_np) }
                }
                self.p3_record_lhs(sei);
                if self.own.id_immutable(sei) { lhs_mode::NONE }
                else if level == LG { lhs_mode::COUNTED }
                else { lhs_mode::UNCOUNTED }
            }
            L::Subtree(node) => {
                if t == TREE_NULL { return lhs_mode::NONE }
                let s1 = self.own.son(node, 1);
                match self.own.tn_name(node) {
                    nn::DOT => match self.own.son(node, 2).kind() {
                        L::Symbol(index) => {
                            if self.own.id_immutable(index) { lhs_mode::NONE }
                            else if self.own.ctx_level(self.own.id_ctx(index)) == LG {
                                VAR_LHS_MODE[self.p3xc_writable_ref(s1) as usize]
                            } else { self.p3xc_writable_ref(s1) }
                        }
                        _ => lhs_mode::NONE,
                    },
                    nn::UPARROW => {
                        if self.p3xc_interface_var(s1) { VAR_LHS_MODE[self.p3xc_writable_ref(s1) as usize] }
                        else { self.p3xc_writable_ref(s1) }
                    }
                    nn::DINDEX => self.p3xc_writable_ref(s1),
                    nn::RELOC => { let s2 = self.own.son(node, 2); self.p3xc_writable_ref(s2) }
                    nn::DOLLAR => match self.own.son(node, 2).kind() {
                        L::Symbol(index) => {
                            if !self.own.id_immutable(index) { self.p3_operand_lhs(s1) } else { lhs_mode::NONE }
                        }
                        _ => lhs_mode::NONE,
                    },
                    nn::INDEX | nn::SEQINDEX | nn::LOOPHOLE | nn::CAST | nn::OPENX | nn::PAD | nn::CHOP =>
                        self.p3_operand_lhs(s1),
                    nn::BASE | nn::LENGTH => {
                        if !self.own.tn_attr1(node) { lhs_mode::NONE } else { self.p3_operand_lhs(s1) }
                    }
                    nn::CDOT => { let s2 = self.own.son(node, 2); self.p3_operand_lhs(s2) }
                    nn::APPLY => if self.own.list_length(s1) == 1 { lhs_mode::UNCOUNTED } else { lhs_mode::NONE },
                    _ => lhs_mode::NONE,
                }
            }
            _ => lhs_mode::NONE,
        }
    }

    pub fn p3_operand_inline(&mut self, t: Link) -> bool {
        let ot = self.p3_operand_type(t);
        match self.own.xfer_mode(ot) {
            xm::PROC => {
                let bti = self.p3_body_for_tree(t);
                bti != CBT_NULL && self.own.bb_inline(bti)
            }
            _ => false,
        }
    }

    pub fn p3_operand_level(&mut self, t: Link) -> u32 {
        match self.own.op_name(t) {
            nn::CDOT | nn::NIL => op_level::GLOBAL,
            _ => {
                let bti = self.p3_body_for_tree(t);
                if bti == CBT_NULL { op_level::UNKNOWN }
                else if self.own.bb_level(bti) <= LG + 1 { op_level::GLOBAL }
                else { op_level::LOCAL }
            }
        }
    }

    pub fn p3_operand_internal(&mut self, t: Link) -> bool {
        match t.kind() {
            L::Symbol(_) => {
                let bti = self.p3_body_for_tree(t);
                bti != CBT_NULL && self.own.bb_internal(bti)
            }
            L::Subtree(_) => match self.own.op_name(t) {
                nn::DOT | nn::CDOT | nn::ASSIGNX => { let s = self.own.nth_son(t, 2); self.p3_operand_internal(s) }
                nn::IFX => {
                    let s2 = self.own.nth_son(t, 2);
                    if self.p3_operand_internal(s2) { return true }
                    let s3 = self.own.nth_son(t, 3);
                    self.p3_operand_internal(s3)
                }
                _ => false, // should check casex, bindx also
            },
            _ => false,
        }
    }

    // ranges

    pub fn p3_range(&mut self, t: Link, type_: CSEIndex) -> Link {
        let val;
        let op = self.own.op_name(t);
        if op == nn::SUBRANGE_TC {
            let node = self.own.get_node(t);
            val = self.p3xc_rewrite_subrange(node);
            let target = if type_ != TYPE_ANY { type_ } else { self.data.type_int };
            self.p3_interval(val, target, false);
        } else if (nn::INT_OO..=nn::INT_CC).contains(&op) {
            val = t;
            let target = if type_ != TYPE_ANY { type_ } else { self.data.type_int };
            self.p3_interval(val, target, false);
        } else if self.own.type_form(type_) != tc::LONG {
            val = self.p3_type_exp(t);
            let tft = self.p3_type_for_tree(val);
            let ut = self.own.under_type(tft);
            let tt = self.p3_target_type(ut);
            self.p3_r_push(tt, FULL_ATTR);
            self.p3.phrase_np = np_use::NONE;
        } else {
            val = self.p3xc_make_end_points(t);
            self.p3_interval(val, type_, false);
        }
        let sub_type = self.p3_r_type();
        if !self.p3_ordered_type(sub_type) && sub_type != TYPE_ANY { self.log_error(ec::NON_ORDERED_TYPE) }
        val
    }

    fn p3xc_rewrite_subrange(&mut self, node: TreeIndex) -> Link {
        let sub_node = self.own.get_node(self.own.son(node, 2));
        self.own.push_tree(self.own.son(sub_node, 1));
        let s1 = self.own.son(node, 1);
        let copy = self.identity_map(s1);
        self.own.push_tree(copy);
        self.own.push_node(nn::APPLY, -2);
        let v = self.own.pop_tree();
        self.own.set_son(sub_node, 1, v);
        self.own.push_tree(self.own.son(sub_node, 2));
        self.own.push_tree(self.own.son(node, 1));
        self.own.push_node(nn::APPLY, -2);
        let v = self.own.pop_tree();
        self.own.set_son(sub_node, 2, v);
        self.own.set_son(node, 1, TREE_NULL);
        self.own.set_son(node, 2, TREE_NULL);
        self.own.free_node(node);
        Link::subtree(sub_node)
    }

    fn p3xc_make_end_points(&mut self, t: Link) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::FIRST, 1);
        let copy = self.identity_map(t);
        self.own.push_tree(copy);
        self.own.push_node(nn::LAST, 1);
        self.own.push_node(nn::INT_CC, 2);
        self.own.pop_tree()
    }

    // operations on enumerated types

    pub fn p3_span(&mut self, type_: CSEIndex) -> (SEToken, SEToken) {
        let sub_type = self.p3_target_type(type_);
        let v_ctx = if self.own.cons_tag(sub_type) == tc::ENUMERATED { self.own.enum_value_ctx(sub_type) }
            else { panic!("Span: not an enumerated type") };
        match self.own.cons_tag(type_) {
            tc::ENUMERATED => {
                let first = self.p3xc_ctx_first(v_ctx);
                let last = self.p3xc_ctx_last(v_ctx);
                (first, last)
            }
            tc::SUBRANGE => {
                if self.own.se_mark4(type_) {
                    let origin = self.own.sub_origin(type_);
                    let range = self.own.sub_range(type_);
                    // FromInt[t.origin], FromInt[t.origin + t.range]: 16-bit words
                    let first = self.copier_ctx_value(v_ctx, origin);
                    let last = self.copier_ctx_value(v_ctx, (origin + range) & 0xFFFF);
                    (first, last)
                } else {
                    let node: TreeIndex = self.own.sub_range(type_);
                    let sub_node = self.own.get_node(self.own.son(node, 2));
                    let s1 = self.own.son(sub_node, 1);
                    let mut first = self.p3xc_enumerated_value(s1, v_ctx);
                    let s2 = self.own.son(sub_node, 2);
                    let mut last = self.p3xc_enumerated_value(s2, v_ctx);
                    match self.own.tn_name(sub_node) {
                        nn::INT_OO | nn::INT_OC => first = self.p3xc_ctx_succ(v_ctx, first),
                        _ => {}
                    }
                    match self.own.tn_name(sub_node) {
                        nn::INT_OO | nn::INT_CO => last = self.p3xc_ctx_pred(v_ctx, last),
                        _ => {}
                    }
                    (first, last)
                }
            }
            _ => (NULL_SE_TOKEN, NULL_SE_TOKEN),
        }
    }

    fn p3xc_enumerated_value(&mut self, t: Link, v_ctx: CTXIndex) -> SEToken {
        match t.kind() {
            L::Symbol(sei) => {
                if !self.own.id_constant(sei) { NULL_SE_TOKEN }
                else if self.own.id_ctx(sei) == v_ctx || self.own.se_mark4(sei) {
                    let v = self.own.id_value(sei);
                    self.copier_ctx_value(v_ctx, v)
                } else {
                    let it = self.p3xc_init_tree(sei);
                    self.p3xc_enumerated_value(it, v_ctx)
                }
            }
            L::Subtree(node) => {
                let s1 = self.own.son(node, 1);
                match self.own.tn_name(node) {
                    nn::FIRST => {
                        let tft = self.p3_type_for_tree(s1);
                        let ut = self.own.under_type(tft);
                        self.p3_span(ut).0
                    }
                    nn::LAST => {
                        let tft = self.p3_type_for_tree(s1);
                        let ut = self.own.under_type(tft);
                        self.p3_span(ut).1
                    }
                    nn::PRED => {
                        let v = self.p3xc_enumerated_value(s1, v_ctx);
                        self.p3xc_ctx_pred(v_ctx, v)
                    }
                    nn::SUCC => {
                        let v = self.p3xc_enumerated_value(s1, v_ctx);
                        self.p3xc_ctx_succ(v_ctx, v)
                    }
                    _ => NULL_SE_TOKEN,
                }
            }
            _ => NULL_SE_TOKEN,
        }
    }

    fn p3xc_ctx_first(&mut self, ctx: CTXIndex) -> SEToken { self.copier_ctx_first(ctx) }

    fn p3xc_ctx_last(&mut self, ctx: CTXIndex) -> SEToken {
        let mut last = NULL_SE_TOKEN;
        let mut t = self.copier_ctx_first(ctx);
        while t != NULL_SE_TOKEN {
            last = t;
            t = self.copier_ctx_next(ctx, t);
        }
        last
    }

    fn p3xc_ctx_succ(&mut self, ctx: CTXIndex, t: SEToken) -> SEToken { self.copier_ctx_next(ctx, t) }

    fn p3xc_ctx_pred(&mut self, ctx: CTXIndex, t: SEToken) -> SEToken {
        let mut pred = NULL_SE_TOKEN;
        if t != NULL_SE_TOKEN {
            let mut next = self.copier_ctx_first(ctx);
            while !(next == t || next == NULL_SE_TOKEN) {
                pred = next;
                next = self.copier_ctx_next(ctx, next);
            }
        }
        pred
    }

    fn p3xc_init_tree(&self, sei: ISEIndex) -> Link {
        self.own.son(self.own.id_value(sei), 3)
    }

    // operations on addresses

    pub fn p3_addr_op(&mut self, node: TreeIndex, target: CSEIndex) {
        match self.own.tn_name(node) {
            nn::ADDR => self.p3xc_addr(node, target),
            nn::BASE => self.p3xc_base(node, target),
            nn::LENGTH => self.p3xc_length(node),
            nn::ARRAYDESC => self.p3xc_desc(node, target),
            _ => panic!("AddrOp"),
        }
    }

    fn p3xc_addr(&mut self, node: TreeIndex, target: CSEIndex) {
        let sub_type = self.own.normal_type(target);
        let var = if self.own.cons_tag(sub_type) == tc::REF { self.own.ref_var(sub_type) } else { false };
        let mut counted = false;
        let mut read_only = false;
        if self.p3.safety == safety::CHECKED && !var { self.log_error_node(ec::UNSAFE_OPERATION, node) }
        let s1 = self.own.son(node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(node, 1, v);
        let mut t = self.own.son(node, 1);
        loop {
            match self.own.op_name(t) {
                nn::UPARROW => {
                    let s = self.own.nth_son(t, 1);
                    let ot = self.p3_operand_type(s);
                    let sub_type = self.own.normal_type(ot);
                    if self.own.cons_tag(sub_type) == tc::REF && self.own.ref_counted(sub_type) { counted = true }
                    break;
                }
                nn::CAST | nn::OPENX => {}
                _ => break,
            }
            t = self.own.nth_son(t, 1);
        }
        let s1 = self.own.son(node, 1);
        match self.p3_operand_lhs(s1) {
            lhs_mode::COUNTED => {
                if var {
                    let s1 = self.own.son(node, 1);
                    let v = self.p3xc_safen_ref(s1);
                    self.own.set_son(node, 1, v);
                    let rt = self.p3_r_type();
                    if self.own.rc_type(rt) != ref_class::NONE {
                        let s1 = self.own.son(node, 1);
                        self.log_error_tree(ec::UNIMPLEMENTED, s1)
                    }
                }
            }
            lhs_mode::NONE => read_only = true, // Pass4 will complain
            _ => {}
        }
        let rt = self.p3_r_type();
        let mut type_ = self.p3_make_ref_type(rt, sub_type, read_only, counted && !var, var);
        if var {
            self.log_error_node(ec::UNIMPLEMENTED, node);
            self.own.set_tn_attr2(node, false);
        } else {
            let s1 = self.own.son(node, 1);
            let long = self.p3_long_path(s1);
            self.own.set_tn_attr2(node, long);
            if long { type_ = self.p3_make_long_type(type_, target) }
        }
        let attr = self.p3_r_attr();
        self.p3_r_pop();
        self.p3_r_push(type_, attr);
    }

    fn p3xc_safen_ref(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::DOT | nn::UPARROW | nn::DINDEX | nn::RELOC => {
                    let s1 = self.own.son(node, 1);
                    self.own.push_tree(s1);
                    self.own.push_node(nn::SAFEN, 1);
                    let ot = self.p3_operand_type(s1);
                    self.own.set_info(ot);
                    let v = self.own.pop_tree();
                    self.own.set_son(node, 1, v);
                    t
                }
                nn::DOLLAR | nn::INDEX | nn::SEQINDEX | nn::LOOPHOLE | nn::CAST | nn::OPENX | nn::PAD | nn::CHOP => {
                    let s1 = self.own.son(node, 1);
                    let v = self.p3xc_safen_ref(s1);
                    self.own.set_son(node, 1, v);
                    t
                }
                nn::CDOT => {
                    let s2 = self.own.son(node, 2);
                    let v = self.p3xc_safen_ref(s2);
                    self.own.set_son(node, 2, v);
                    t
                }
                nn::APPLY | nn::SAFEN => t,
                _ => panic!("SafenRef"),
            },
            _ => t,
        }
    }

    fn p3xc_strip_relative(&self, r_type: CSEIndex) -> (CSEIndex, SEIndex) {
        if self.own.cons_tag(r_type) == tc::RELATIVE {
            (self.own.under_type(self.own.rel_offset_type(r_type)), self.own.rel_base_type(r_type))
        } else { (r_type, SE_NULL) }
    }

    fn p3xc_make_relative_type(&mut self, type_: CSEIndex, b_type: SEIndex, hint: CSEIndex) -> CSEIndex {
        let s = &self.own;
        if s.cons_tag(hint) == tc::RELATIVE
            && s.rel_offset_type(hint) == type_ && s.under_type(s.rel_base_type(hint)) == s.under_type(b_type) {
            return hint
        }
        let t_type = if self.own.type_form(b_type) == tc::LONG || self.own.type_form(type_) == tc::LONG {
            let nt = self.own.normal_type(type_);
            self.p3_make_long_type(nt, type_)
        } else { type_ };
        let r_type = self.own.make_non_ctx_se(SIZE_RELATIVE);
        let s = &mut self.own;
        s.set_cons_tag(r_type, tc::RELATIVE);
        s.set_rel_base_type(r_type, b_type);
        s.set_rel_offset_type(r_type, type_);
        s.set_rel_result_type(r_type, t_type);
        s.set_se_mark3(r_type, true); s.set_se_mark4(r_type, true);
        r_type
    }

    fn p3xc_base(&mut self, node: TreeIndex, target: CSEIndex) {
        // In Mesa nType, bType, attr and long are left unassigned on the
        // error paths (list too long, operand neither array nor descriptor);
        // here they start as typeANY, SENull, fullAttr and FALSE.
        let mut n_type: CSEIndex = TYPE_ANY;
        let mut b_type: SEIndex = SE_NULL;
        let mut attr = FULL_ATTR;
        let mut long = false;
        let (sub_target, _) = self.p3xc_strip_relative(target);
        if self.p3.safety == safety::CHECKED { self.log_error_node(ec::UNSAFE_OPERATION, node) }
        let s1 = self.own.son(node, 1);
        if self.own.list_length(s1) == 1 {
            let v = self.p3_exp(s1, TYPE_ANY);
            self.own.set_son(node, 1, v);
            let rt = self.p3_r_type();
            let ct = self.p3_canonical_type(rt);
            let (a_type, bt) = self.p3xc_strip_relative(ct);
            b_type = bt;
            attr = self.p3_r_attr();
            self.p3_r_pop();
            n_type = self.own.normal_type(a_type);
            let s1 = self.own.son(node, 1);
            match self.own.cons_tag(n_type) {
                tc::ARRAY => {
                    self.own.set_tn_name(node, nn::ADDR);
                    if self.p3_operand_lhs(s1) == lhs_mode::NONE { self.log_error_tree(ec::NON_ADDRESSABLE, s1) }
                    long = self.p3_long_path(s1);
                }
                tc::ARRAYDESC => {
                    long = self.own.cons_tag(a_type) == tc::LONG;
                    n_type = self.own.under_type(self.own.ad_described_type(n_type));
                    self.own.set_tn_attr1(node, true);
                }
                _ => if n_type != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, s1) },
            }
        } else {
            let n = self.own.list_length(s1) as i32 - 1;
            self.log_error_n(ec::LIST_LONG, n);
            let v = self.update_list(s1, &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(node, 1, v);
            long = false;
        }
        let nst = self.own.normal_type(sub_target);
        let mut type_ = self.p3_make_ref_type(n_type, nst, false, false, false);
        self.own.set_tn_attr2(node, long);
        if long { type_ = self.p3_make_long_type(type_, sub_target) }
        if b_type != SE_NULL { type_ = self.p3xc_make_relative_type(type_, b_type, target) }
        attr.const_ = false;
        self.p3_r_push(type_, attr);
    }

    fn p3xc_length(&mut self, node: TreeIndex) {
        // attr is unassigned in Mesa when the list is too long; fullAttr here
        let mut attr;
        let s1 = self.own.son(node, 1);
        if self.own.list_length(s1) == 1 {
            let v = self.p3_exp(s1, TYPE_ANY);
            self.own.set_son(node, 1, v);
            let type_ = self.p3_r_type();
            attr = self.p3_r_attr();
            self.p3_r_pop();
            let sub_type = if self.own.se_mark3(type_) {
                let ct = self.p3_canonical_type(type_);
                let (st, _) = self.p3xc_strip_relative(ct);
                self.own.normal_type(st)
            } else { TYPE_ANY };
            match self.own.cons_tag(sub_type) {
                tc::ARRAY => {
                    if sub_type != type_ {
                        let s1 = self.own.son(node, 1);
                        let v = self.p3_force_type(s1, sub_type);
                        self.own.set_son(node, 1, v);
                    }
                    attr.const_ = true;
                }
                tc::ARRAYDESC => { attr.const_ = false; self.own.set_tn_attr1(node, true) }
                _ => {
                    attr.const_ = true;
                    if type_ != TYPE_ANY { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
                }
            }
        } else {
            attr = FULL_ATTR;
            attr.const_ = true;
            let n = self.own.list_length(s1) as i32 - 1;
            self.log_error_n(ec::LIST_LONG, n);
            let v = self.update_list(s1, &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(node, 1, v);
        }
        let ti = self.data.type_int;
        self.p3_r_push(ti, attr);
    }

    fn p3xc_desc(&mut self, node: TreeIndex, target: CSEIndex) {
        // attr and long are unassigned in Mesa for a list of neither 1 nor 3
        // items; cType and iType are read only where assigned.
        let mut type_: CSEIndex;
        let mut sub_type: CSEIndex;
        let mut attr = FULL_ATTR;
        let mut a_type: SEIndex = SE_NULL;
        let mut b_type: SEIndex = SE_NULL;
        let mut c_type: SEIndex = SE_NULL;
        let mut i_type: SEIndex = SE_NULL;
        let mut fixed = fixed::NONE;
        let mut packed = false;
        let mut long = false;
        let (sub_target, _) = self.p3xc_strip_relative(target);
        let n_target = self.own.normal_type(sub_target);
        if self.p3.safety == safety::CHECKED { self.log_error_node(ec::UNSAFE_OPERATION, node) }
        let s1 = self.own.son(node, 1);
        match self.own.list_length(s1) {
            1 => {
                let r_type: SEIndex;
                let mut n_type: CSEIndex;
                let mut n_derefs: u32 = 0;
                let v = self.p3_exp(s1, TYPE_ANY);
                self.own.set_son(node, 1, v);
                if self.p3_operand_lhs(v) == lhs_mode::NONE { let s1 = self.own.son(node, 1); self.log_error_tree(ec::NON_ADDRESSABLE, s1) }
                let s1 = self.own.son(node, 1);
                long = self.p3_long_path(s1);
                let rt = self.p3_r_type();
                sub_type = self.p3_canonical_type(rt);
                attr = self.p3_r_attr();
                if sub_type != self.p3_r_type() {
                    let s1 = self.own.son(node, 1);
                    let v = self.p3_force_type(s1, sub_type);
                    self.own.set_son(node, 1, v);
                }
                self.p3_r_pop();
                n_type = self.own.normal_type(sub_type);
                while self.own.cons_tag(n_type) == tc::REF && { n_derefs += 1; n_derefs < 64 } {
                    long = self.own.cons_tag(sub_type) == tc::LONG;
                    let rt = self.own.referent_type(n_type);
                    sub_type = self.p3_canonical_type(rt);
                    let s1 = self.own.son(node, 1);
                    self.own.push_tree(s1);
                    self.own.push_node(nn::UPARROW, 1);
                    self.own.set_info(sub_type);
                    self.own.set_attr(2, long);
                    self.own.set_attr(3, false);
                    let v = self.own.pop_tree();
                    self.own.set_son(node, 1, v);
                    n_type = self.own.normal_type(sub_type);
                }
                let s1 = self.own.son(node, 1);
                self.own.push_tree(s1);
                if self.own.cons_tag(sub_type) == tc::RECORD {
                    let sei = self.p3_sequence_field(sub_type);
                    if sei != ISE_NULL {
                        sub_type = self.own.under_type(self.own.id_type(sei));
                        if self.own.cons_tag(sub_type) == tc::SEQUENCE {
                            self.own.push_se(sei);
                            self.own.push_node(nn::DOLLAR, 2);
                            self.own.set_info(sub_type);
                            self.own.set_attr(2, long);
                        } else { panic!("Desc: sequence field") }
                    } else if sub_type == self.data.type_string_body {
                        // fake sequence
                    } else {
                        let s1 = self.own.son(node, 1);
                        self.log_error_tree(ec::TYPE_CLASH, s1);
                        sub_type = TYPE_ANY;
                    }
                }
                match self.own.cons_tag(sub_type) {
                    tc::ARRAY => {
                        let s1 = self.own.son(node, 1);
                        a_type = self.p3_operand_type(s1);
                        r_type = a_type;
                        fixed = fixed::BOTH;
                    }
                    tc::SEQUENCE => {
                        c_type = self.own.seq_component_type(sub_type);
                        r_type = c_type;
                        packed = self.own.seq_packed(sub_type);
                        i_type = self.own.id_type(self.own.seq_tag_sei(sub_type));
                        fixed = fixed::BOTH;
                        if !self.own.seq_controlled(sub_type) { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
                    }
                    tc::RECORD => { // StringBody
                        c_type = self.data.type_char;
                        r_type = c_type;
                        packed = true;
                        i_type = self.data.id_cardinal;
                        fixed = fixed::BOTH;
                    }
                    _ => {
                        c_type = TYPE_ANY;
                        r_type = c_type;
                        if sub_type != TYPE_ANY { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
                    }
                }
                sub_type = self.p3_make_ref_type(r_type, TYPE_ANY, false, false, false);
                if long { sub_type = self.p3_make_long_type(sub_type, TYPE_ANY) }
                self.own.push_node(nn::ADDR, 1);
                self.own.set_info(sub_type);
                self.own.set_attr(2, long);
                let v = self.own.pop_tree();
                self.own.set_son(node, 1, v);
            }
            3 => {
                let sub_node = self.own.get_node(s1);
                let e = self.own.son(sub_node, 1);
                let v = self.p3_exp(e, TYPE_ANY);
                self.own.set_son(sub_node, 1, v);
                let rt = self.p3_r_type();
                let ct = self.p3_canonical_type(rt);
                let (st, bt) = self.p3xc_strip_relative(ct);
                sub_type = st;
                b_type = bt;
                attr = self.p3_r_attr();
                self.p3_r_pop();
                let save_np = self.p3.phrase_np;
                match self.own.cons_tag(self.own.normal_type(sub_type)) {
                    tc::BASIC | tc::REF => {}
                    _ => { let e = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, e) }
                }
                long = self.own.cons_tag(sub_type) == tc::LONG;
                let e = self.own.son(sub_node, 2);
                let ti = self.data.type_int;
                let v = self.p3_rhs(e, ti);
                self.own.set_son(sub_node, 2, v);
                let ra = self.p3_r_attr();
                attr = and(ra, attr);
                self.p3_r_pop();
                self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
                if self.own.son(sub_node, 3) != TREE_NULL {
                    let e = self.own.son(sub_node, 3);
                    let v = self.p3_type_exp(e);
                    self.own.set_son(sub_node, 3, v);
                    c_type = self.p3_type_for_tree(v);
                    fixed = fixed::RANGE;
                }
            }
            _ => {}
        }
        if a_type == SE_NULL {
            let mut old = false;
            if self.own.cons_tag(n_target) == tc::ARRAYDESC {
                let st = self.own.under_type(self.own.ad_described_type(n_target));
                if self.own.cons_tag(st) == tc::ARRAY
                    && (fixed == fixed::NONE
                        || (fixed == fixed::RANGE
                            && self.own.under_type(self.own.arr_component_type(st)) == self.own.under_type(c_type))) {
                    a_type = self.own.ad_described_type(n_target);
                    old = true;
                }
            }
            if !old {
                a_type = self.own.make_non_ctx_se(SIZE_ARRAY);
                let index_type = if fixed < fixed::BOTH { self.data.id_cardinal } else { i_type };
                let component_type = if fixed > fixed::NONE { c_type } else { TYPE_ANY };
                let s = &mut self.own;
                s.set_se_mark3(a_type, true); s.set_se_mark4(a_type, true);
                s.set_cons_tag(a_type, tc::ARRAY);
                s.set_arr_packed(a_type, packed);
                s.set_arr_index_type(a_type, index_type);
                s.set_arr_component_type(a_type, component_type);
            }
        }
        // make type description
        let old = if self.own.cons_tag(n_target) == tc::ARRAYDESC {
            self.own.under_type(self.own.ad_described_type(n_target)) == self.own.under_type(a_type)
        } else {
            if fixed == fixed::NONE && target == TYPE_ANY { self.log_error_node(ec::NO_TARGET, node) }
            false
        };
        if old { type_ = n_target } else {
            type_ = self.own.make_non_ctx_se(SIZE_ARRAYDESC);
            let s = &mut self.own;
            s.set_cons_tag(type_, tc::ARRAYDESC);
            s.set_ad_read_only(type_, false);
            s.set_ad_var(type_, false);
            s.set_ad_described_type(type_, a_type);
            s.set_se_mark3(type_, true); s.set_se_mark4(type_, true);
        }
        self.own.set_tn_attr2(node, long);
        if long { type_ = self.p3_make_long_type(type_, sub_target) }
        if b_type != SE_NULL { type_ = self.p3xc_make_relative_type(type_, b_type, target) }
        attr.const_ = false;
        self.p3_r_push(type_, attr);
    }

    pub fn p3_bool_op(&mut self, node: TreeIndex) {
        let tb = self.data.type_bool;
        self.p3_seal_ref_stack();
        let s1 = self.own.son(node, 1);
        let v = self.p3_rhs(s1, tb);
        self.own.set_son(node, 1, v);
        let mut attr = self.p3_r_attr();
        let save_np = self.p3.phrase_np;
        self.p3_clear_ref_stack();
        let s2 = self.own.son(node, 2);
        let v = self.p3_rhs(s2, tb);
        self.own.set_son(node, 2, v);
        self.p3_unseal_ref_stack();
        let ra = self.p3_r_attr();
        attr = and(attr, ra);
        self.p3_r_pop();
        self.p3_r_pop();
        self.p3_r_push(tb, attr);
        self.p3.phrase_np = sequence_np(save_np, self.p3.phrase_np);
    }

    fn p3xc_unspec(&self, type_: CSEIndex) -> bool {
        self.own.cons_tag(type_) == tc::BASIC && self.own.basic_code(type_) == CODE_ANY
    }

    fn p3xc_safe_for_unspec(&self, target: CSEIndex) -> bool {
        self.p3.safety != safety::CHECKED || self.own.rc_type(target) == ref_class::NONE
    }

    pub fn p3_rhs(&mut self, exp: Link, lhs_type: CSEIndex) -> Link {
        self.p3_rhs_prime(exp, lhs_type, false)
    }

    pub fn p3_rhs_prime(&mut self, exp: Link, lhs_type: CSEIndex, shorten_ok: bool) -> Link {
        let mut lhs_type = lhs_type;
        let mut val = self.p3_exp(exp, lhs_type);
        let mut rhs_type = self.p3xc_top().type_;
        if !(lhs_type == rhs_type || self.p3xc_unspec(lhs_type)) {
            // immediate matching is inconclusive
            let matched = loop {
                if self.types_assignable(th(lhs_type), th(rhs_type)) { break true }
                match self.own.cons_tag(rhs_type) {
                    tc::SUBRANGE => rhs_type = self.own.under_type(self.own.sub_range_type(rhs_type)),
                    tc::RECORD => {
                        if self.p3_bundling(rhs_type) == 0 { break false }
                        rhs_type = self.p3_unbundle(rhs_type);
                        let ft = if self.p3xc_unspec(rhs_type) { TYPE_ANY } else { rhs_type };
                        val = self.p3_force_type(val, ft);
                    }
                    tc::REF | tc::ARRAYDESC => {
                        match self.own.cons_tag(lhs_type) {
                            tc::LONG => {
                                let nl = self.own.normal_type(lhs_type);
                                if !self.types_assignable(th(nl), th(rhs_type)) { break false }
                                val = self.p3_lengthen(val, lhs_type);
                            }
                            _ => break false,
                        }
                        rhs_type = lhs_type;
                    }
                    tc::BASIC => {
                        if self.p3xc_unspec(rhs_type) && self.p3xc_safe_for_unspec(lhs_type) {
                            if self.own.cons_tag(lhs_type) == tc::LONG {
                                let lt = self.p3_make_long_type(TYPE_ANY, lhs_type);
                                val = self.p3_lengthen(val, lt);
                            }
                        } else {
                            match self.own.cons_tag(lhs_type) {
                                tc::LONG => {
                                    let nl = self.own.normal_type(lhs_type);
                                    if !self.types_assignable(th(nl), th(rhs_type)) { break false }
                                    val = self.p3_lengthen(val, lhs_type);
                                }
                                tc::REAL => {
                                    if rhs_type == self.data.type_int {
                                        val = self.p3_float(val, rhs_type, lhs_type);
                                        self.p3xc_top().attr.const_ = false;
                                    } else { break false }
                                }
                                _ => break false,
                            }
                        }
                        rhs_type = lhs_type;
                    }
                    tc::LONG => {
                        let sub_type = self.own.normal_type(rhs_type);
                        match self.own.cons_tag(lhs_type) {
                            tc::LONG => {
                                let nl = self.own.normal_type(lhs_type);
                                if self.p3xc_unspec(nl) { lhs_type = rhs_type }
                                else if self.p3xc_unspec(sub_type) && self.p3xc_safe_for_unspec(lhs_type) { rhs_type = lhs_type }
                                else { break false }
                            }
                            tc::REAL => {
                                if sub_type == self.data.type_int {
                                    val = self.p3_float(val, rhs_type, lhs_type);
                                    self.p3xc_top().attr.const_ = false;
                                    rhs_type = lhs_type;
                                } else { break false }
                            }
                            tc::BASIC | tc::SUBRANGE => {
                                if !self.types_assignable(th(sub_type), th(lhs_type)) { break false }
                                rhs_type = self.own.under_type(self.own.long_range_type(rhs_type));
                                if !shorten_ok { self.log_warning_tree(ec::AUTO_SHORTEN, val) }
                                val = self.p3_shorten(val, rhs_type);
                            }
                            tc::ENUMERATED => {
                                let ta = self.data.type_atom;
                                if self.types_equivalent(th(rhs_type), th(ta)) {
                                    self.log_error_tree(ec::MISSING_COERCION, val);
                                    rhs_type = lhs_type;
                                } else { break false }
                            }
                            _ => break false,
                        }
                    }
                    _ => break false,
                }
            };
            if !matched {
                // nomatch: no coercion is possible
                let t = if exp == TREE_NULL { self.p3.implicit.tree } else { val };
                self.log_error_tree(ec::TYPE_CLASH, t);
                rhs_type = lhs_type;
            }
            self.p3xc_top().type_ = rhs_type;
        }
        if self.own.cons_tag(rhs_type) == tc::TRANSFER && self.p3_operand_inline(val) {
            self.log_error_tree(ec::MISUSED_INLINE, val)
        }
        val
    }

    pub fn p3_generic_rhs(&mut self, exp: Link, target: CSEIndex) -> Link {
        let mut val = self.p3_exp(exp, target);
        let mut type_ = self.p3xc_top().type_;
        // put value in canonical form
        loop {
            match self.own.cons_tag(type_) {
                tc::SUBRANGE => type_ = self.own.under_type(self.own.sub_range_type(type_)),
                tc::RECORD => {
                    if self.p3_bundling(type_) == 0 { break }
                    type_ = self.p3_unbundle(type_);
                    val = self.p3_force_type(val, type_);
                }
                _ => break,
            }
            self.p3xc_top().type_ = type_;
        }
        if self.own.cons_tag(target) == tc::ENUMERATED {
            let ta = self.data.type_atom;
            if self.types_equivalent(th(type_), th(ta)) {
                self.log_error_tree(ec::MISSING_COERCION, val);
                self.p3xc_top().type_ = target;
            }
        }
        val
    }

    pub fn p3_balanced_rhs(&mut self, exp: Link, target: CSEIndex) -> Link {
        let mut val = self.p3_exp(exp, target);
        match self.own.cons_tag(target) {
            tc::LONG | tc::REAL => {
                let top = self.p3xc_top().type_;
                let type_ = self.p3_canonical_type(top);
                if type_ != TYPE_ANY && self.own.cons_tag(target) != self.own.cons_tag(type_) && {
                    let nt = self.own.normal_type(target);
                    self.types_equivalent(th(nt), th(type_))
                } {
                    match self.own.cons_tag(target) {
                        tc::LONG => if self.own.cons_tag(type_) != tc::REAL { val = self.p3_lengthen(val, target) },
                        tc::REAL => {
                            val = self.p3_float(val, type_, target);
                            self.p3xc_top().attr.const_ = false;
                        }
                        _ => {}
                    }
                    self.p3xc_top().type_ = target;
                }
            }
            tc::ENUMERATED => {
                let top = self.p3xc_top().type_;
                let ta = self.data.type_atom;
                if self.types_equivalent(th(top), th(ta)) {
                    self.log_error_tree(ec::MISSING_COERCION, val);
                    self.p3xc_top().type_ = target;
                }
            }
            _ => {}
        }
        val
    }
}
