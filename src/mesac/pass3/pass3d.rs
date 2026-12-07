//! Pass3D: declaration processing, forward reference resolution, type
//! expressions, record attribute collection, machine dependent layout and
//! variants.

use super::*;
use super::super::log::ec;
use super::super::Compiler;

// signals for type loop detection
//
// CheckTypeLoop: SIGNAL [loopNode: Tree.Index] RETURNS [BOOLEAN] and
// LogTypeLoop: SIGNAL [loopNode: Tree.Index] are raised against stacks of the
// catch phrases that are enabled, innermost last (State.check_type_loop,
// State.log_type_loop); FindLinkType: SIGNAL RETURNS [CSEIndex] against
// State.find_link_type, whose catch phrases all resume.

/// A catch phrase for CheckTypeLoop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeLoopHandler {
    /// DeclA: IF loopNode = node THEN RESUME [TRUE]
    Node(TreeIndex),
    /// RESUME [FALSE]
    False,
}

/// A catch phrase for LogTypeLoop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogTypeLoopHandler {
    /// DeclA: IF loopNode = node THEN RESUME
    Node(TreeIndex),
    /// TypeSymbol: log circularType at entryIndex, set circular, and reject.
    TypeSymbol { entry_index: u32, sei: ISEIndex, circular: bool },
}

// record attribute collection

const IMPLICIT: usize = 0;
const EXPLICIT: usize = 1;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct FieldAttrs {
    position_valid: bool,
    no_assign: bool,
    ref_field: bool,
    un_voidable: bool,
    default: bool,
    /// [implicit, explicit]
    positions: [bool; 2],
}

/// MergeAttrs: LOOPHOLE[Inline.BITOR].
fn merge_attrs(a: FieldAttrs, b: FieldAttrs) -> FieldAttrs {
    FieldAttrs {
        position_valid: a.position_valid || b.position_valid,
        no_assign: a.no_assign || b.no_assign,
        ref_field: a.ref_field || b.ref_field,
        un_voidable: a.un_voidable || b.un_voidable,
        default: a.default || b.default,
        positions: [a.positions[0] || b.positions[0], a.positions[1] || b.positions[1]],
    }
}

impl Compiler {
    pub fn p3_pass3d_init(&mut self) {}

    /// SIGNAL CheckTypeLoop[loopNode].
    fn p3d_check_type_loop(&mut self, loop_node: TreeIndex) -> bool {
        for h in self.p3.check_type_loop.iter().rev() {
            match *h {
                TypeLoopHandler::Node(n) => if n == loop_node { return true },
                TypeLoopHandler::False => return false,
            }
        }
        panic!("CheckTypeLoop: uncaught signal")
    }

    /// SIGNAL LogTypeLoop[loopNode].
    fn p3d_log_type_loop(&mut self, loop_node: TreeIndex) {
        let mut k = self.p3.log_type_loop.len();
        while k > 0 {
            k -= 1;
            match self.p3.log_type_loop[k] {
                LogTypeLoopHandler::Node(n) => if n == loop_node { return },
                LogTypeLoopHandler::TypeSymbol { entry_index, sei, .. } => {
                    let save_index = self.data.text_index;
                    self.data.text_index = entry_index;
                    self.log_error_sei(ec::CIRCULAR_TYPE, sei);
                    if let LogTypeLoopHandler::TypeSymbol { circular, .. } = &mut self.p3.log_type_loop[k] { *circular = true }
                    self.data.text_index = save_index;
                }
            }
        }
        panic!("LogTypeLoop: uncaught signal")
    }

    // declaration processing

    pub fn p3_item_id(&mut self, t: Link) -> ISEIndex {
        match t.kind() {
            L::Symbol(index) => index,
            L::Subtree(index) => { let s = self.own.son(index, 1); self.p3_item_id(s) }
            _ => panic!("ItemId"),
        }
    }

    pub fn p3_first_id(&mut self, node: TreeIndex) -> ISEIndex {
        let h = self.own.list_head(self.own.son(node, 1));
        self.p3_item_id(h)
    }

    pub fn p3_decl_list(&mut self, t: Link) {
        self.scan_list(t, &mut |c, t| c.p3d_decl_a(t));
        self.scan_list(t, &mut |c, t| c.p3d_decl_b_init(t));
    }

    fn p3d_decl_a(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        if self.own.tn_attr3(node) == MARK { return } // already processed
        self.own.set_tn_attr3(node, MARK);
        self.data.text_index = self.own.tn_info(node);
        self.p3.check_type_loop.push(TypeLoopHandler::Node(node));
        self.p3.log_type_loop.push(LogTypeLoopHandler::Node(node));
        let v = self.p3d_type_link(self.own.son(node, 2));
        self.p3.log_type_loop.pop();
        self.p3.check_type_loop.pop();
        self.own.set_son(node, 2, v);
        let type_ = self.p3_type_for_tree(self.own.son(node, 2));
        match self.own.tn_name(node) {
            nn::TYPEDECL => self.p3d_define_type_se(self.own.son(node, 1), type_),
            nn::DECL => self.p3d_define_se_type(self.own.son(node, 1), type_, self.own.tn_attr1(node)),
            _ => panic!("DeclA"),
        }
        self.p3_clear_ref_stack();
        self.data.text_index = save_index;
    }

    fn p3d_decl_b_field(&mut self, t: Link) { self.p3d_decl_b_default(t, false) }

    fn p3d_decl_b_var_field(&mut self, t: Link) { self.p3d_decl_b_default(t, true) }

    fn p3d_decl_b_default(&mut self, t: Link, var_ok: bool) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        if self.own.tn_attr2(node) == MARK { return } // already processed
        self.own.set_tn_attr2(node, MARK);
        self.data.text_index = self.own.tn_info(node);
        self.p3d_type_attr(self.own.son(node, 2), false, var_ok);
        match self.own.tn_name(node) {
            nn::TYPEDECL => {}
            nn::DECL => {
                let type_ = self.p3_type_for_tree(self.own.son(node, 2));
                if !self.p3_newable_type(type_) { self.log_error_tree(ec::TYPE_LENGTH, self.own.son(node, 2)) }
                if self.own.son(node, 3) != TREE_NULL {
                    self.scan_list(self.own.son(node, 1), &mut |c, t| c.p3d_record_decl_init(t));
                    let v = self.p3d_default_exp(self.own.son(node, 3), type_, self.own.son(node, 1));
                    self.own.set_son(node, 3, v);
                }
                self.p3d_define_se_value(self.own.son(node, 1), false);
            }
            _ => panic!("DeclBDefault"),
        }
        self.p3_clear_ref_stack();
        self.data.text_index = save_index;
    }

    fn p3d_decl_b_init(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        if self.own.tn_attr2(node) == MARK { return } // already processed
        self.own.set_tn_attr2(node, MARK);
        self.data.text_index = self.own.tn_info(node);
        self.p3d_check_positions(self.own.son(node, 1), FieldAttrs::default());
        match self.own.tn_name(node) {
            nn::TYPEDECL => {
                self.p3d_type_attr(self.own.son(node, 2), false, false);
                if self.own.son(node, 3) != TREE_NULL {
                    let type_ = self.p3_type_for_tree(self.own.son(node, 2));
                    let v = self.p3d_default_exp(self.own.son(node, 3), type_, self.own.son(node, 1));
                    self.own.set_son(node, 3, v);
                    self.p3d_process_default(node);
                }
            }
            nn::DECL => {
                let ctx = self.p3_top_ctx();
                let ic = self.p3d_interface_context(ctx);
                self.p3d_type_attr(self.own.son(node, 2), false, ic);
                let type_ = self.p3_type_for_tree(self.own.son(node, 2));
                if !self.p3_newable_type(type_) { self.log_error_tree(ec::TYPE_LENGTH, self.own.son(node, 2)) }
                let const_flag;
                if self.own.son(node, 3) == TREE_NULL {
                    if !self.p3d_interface_context(ctx) && !self.own.tn_attr1(node) {
                        let v = self.p3_default_init(type_);
                        self.own.set_son(node, 3, v);
                        self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                        self.p3_r_pop();
                    }
                    const_flag = false;
                } else {
                    let (v, ext_flag) = self.p3_initial_exp(self.own.son(node, 3), type_);
                    self.own.set_son(node, 3, v);
                    if ext_flag && !self.own.tn_attr1(node) { self.log_error_tree(ec::MISUSED_INLINE, self.own.son(node, 3)) }
                    self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    const_flag = self.own.tn_attr1(node) && self.p3_r_attr().const_;
                    self.p3_r_pop();
                    if self.own.son(node, 3) != TREE_NULL {
                        self.scan_list(self.own.son(node, 1), &mut |c, t| c.p3d_record_decl_init(t));
                    }
                }
                if self.own.son(node, 3) == TREE_NULL {
                    if !self.p3d_interface_context(ctx) && !self.p3_voidable(type_) {
                        let sei = self.p3_first_id(node);
                        self.log_error_sei(ec::MISSING_INIT, sei);
                    }
                } else if self.p3d_global_context(ctx) {
                    let u = self.own.under_type(type_);
                    if self.own.rc_type(u) == ref_class::COMPOSITE {
                        self.p3_enter_composite(u, self.own.son(node, 3), true);
                    }
                }
                self.p3d_define_se_value(self.own.son(node, 1), const_flag);
            }
            _ => panic!("DeclBInit"),
        }
        self.p3_clear_ref_stack();
        self.data.text_index = save_index;
    }

    fn p3d_record_decl_init(&mut self, t: Link) {
        let sei = self.p3_item_id(t);
        self.p3_record_mention(sei);
        self.p3_record_lhs(sei);
    }

    fn p3d_default_exp(&mut self, t: Link, type_: SEIndex, ids: Link) -> Link {
        let u = self.own.under_type(type_);
        let sub_type = self.p3_target_type(u);
        let v = self.update_list(t, &mut |c, t| { let v = c.p3_rhs(t, sub_type); c.p3_r_pop(); v });
        if self.p3_void_item(v) && !self.p3_voidable(type_) {
            let sei = self.p3_item_id(ids);
            self.log_error_sei(ec::DEFAULT_FORM, sei);
        }
        v
    }

    pub fn p3_initial_exp(&mut self, t: Link, type_: SEIndex) -> (Link, bool) {
        let sub_type = self.own.under_type(type_);
        let mut v = t;
        let mut extended = false;
        self.p3.phrase_np = np_use::NONE;
        match self.own.op_name(t) {
            nn::BODY => {
                // defer processing of bodies (see Body)
                let exp_node = self.own.get_node(t);
                let bti: CBTIndex = self.own.tn_info(exp_node);
                let mut attr = VOID_ATTR;
                match self.own.xfer_mode(type_) {
                    xm::PROC | xm::PROGRAM => {}
                    _ => if self.own.type_form(type_) == tc::DEFINITION { attr = FULL_ATTR } else { self.log_error(ec::BODY_TYPE) },
                }
                let io = if self.own.se_is_cons(type_) { sub_type } else { self.own.copy_xfer_type(sub_type) };
                self.own.set_bb_io_type(bti, io);
                self.p3_r_push(sub_type, attr);
                extended = self.own.tn_attr3(exp_node); // inline
                self.p3d_check_body_type(sub_type, exp_node);
            }
            nn::INLINE => {
                let exp_node = self.own.get_node(t);
                if self.own.xfer_mode(type_) != xm::PROC { self.log_error(ec::INLINE_TYPE) }
                if self.own.tn_attr1(exp_node) { self.log_error(ec::ATTR_CLASH) }
                let s1 = self.own.son(exp_node, 1);
                let v1 = self.update_list(s1, &mut |c, t| c.update_list(t, &mut |c, t| c.p3d_numeric_const(t)));
                self.own.set_son(exp_node, 1, v1);
                self.p3_r_push(sub_type, FULL_ATTR);
                extended = true;
                self.p3d_check_body_type(sub_type, exp_node);
            }
            nn::APPLY => {
                let exp_node = self.own.get_node(t);
                if self.own.son(exp_node, 1) == TREE_NULL
                    && self.own.referent_type(sub_type) == self.data.type_string_body
                    && self.own.list_length(self.own.son(exp_node, 2)) == 1 {
                    self.own.set_tn_name(exp_node, nn::STRINGINIT);
                }
                let target = self.p3_target_type(sub_type);
                v = self.p3_rhs(t, target);
            }
            nn::SIGNALINIT => self.p3_r_push(sub_type, VOID_ATTR),
            nn::VOID => { v = self.own.free_tree(t); self.p3_r_push(sub_type, VOID_ATTR) }
            _ => { let target = self.p3_target_type(sub_type); v = self.p3_rhs(t, target) }
        }
        (v, extended)
    }

    fn p3d_record_field(&self, ctx: CTXIndex) -> bool {
        ctx == CTX_NULL || (self.own.ctx_level(ctx) == LZ && ctx != self.data.module_ctx)
    }

    fn p3d_global_context(&self, ctx: CTXIndex) -> bool {
        !self.data.interface && self.own.ctx_level(ctx) == LG
    }

    fn p3d_interface_context(&self, ctx: CTXIndex) -> bool {
        self.data.interface && ctx == self.data.main_ctx
    }

    fn p3d_interface_se(&self, sei: ISEIndex) -> bool {
        self.p3d_interface_context(self.own.id_ctx(sei))
    }

    fn p3d_check_body_type(&mut self, type_: CSEIndex, node: TreeIndex) {
        if self.own.cons_tag(type_) == tc::TRANSFER {
            if self.own.type_form(self.own.xfer_type_in(type_)) == tc::ANY || self.own.type_form(self.own.xfer_type_out(type_)) == tc::ANY {
                self.log_error(ec::BODY_TYPE)
            }
            if self.own.xfer_safe(type_) && self.p3_safety_attr(node) == safety::NONE { self.log_error(ec::UNSAFE_BLOCK) }
        }
    }

    fn p3d_define_type_se(&mut self, t: Link, info: SEIndex) {
        let mut first = true;
        let mut info = info;
        self.scan_list(t, &mut |c, t| {
            let sei = c.p3_item_id(t);
            c.own.set_id_type(sei, TYPE_TYPE);
            c.own.set_id_info(sei, info);
            c.own.set_id_immutable(sei, true);
            c.own.set_id_constant(sei, true);
            if first { info = sei; first = false }
            c.own.set_se_mark3(sei, true);
        });
    }

    fn p3d_define_se_type(&mut self, t: Link, type_: SEIndex, fixed: bool) {
        self.scan_list(t, &mut |c, t| {
            let sei = c.p3_item_id(t);
            c.own.set_id_type(sei, type_);
            c.own.set_id_constant(sei, false);
            if c.p3d_interface_se(sei) { let v = c.own.id_immutable(sei) || fixed; c.own.set_id_immutable(sei, v) }
            else { c.own.set_id_immutable(sei, fixed) }
            c.own.set_se_mark3(sei, true);
        });
    }

    fn p3d_define_se_value(&mut self, t: Link, const_: bool) {
        self.scan_list(t, &mut |c, t| {
            let sei = c.p3_item_id(t);
            c.own.set_id_constant(sei, const_);
            if c.p3d_interface_se(sei) && c.own.link_mode(sei) == linkage::VAL { c.own.set_id_immutable(sei, true) }
        });
    }

    fn p3d_process_default(&mut self, node: TreeIndex) -> bool {
        let v = self.own.son(node, 3);
        // Divergence: Mesa leaves nonVoid unassigned in the stringinit and
        // lengthen arms; a default is present there, so TRUE is used.
        let non_void = match self.own.op_name(v) {
            nn::STRINGINIT => { let sei = self.p3_first_id(node); self.log_error_sei(ec::DEFAULT_FORM, sei); true }
            nn::LENGTHEN => {
                if self.own.op_name(self.own.nth_son(v, 1)) == nn::STRINGINIT {
                    let sei = self.p3_first_id(node);
                    self.log_error_sei(ec::DEFAULT_FORM, sei);
                }
                true
            }
            nn::VOID => false,
            _ => true,
        };
        let mut copy = false;
        self.scan_list(self.own.son(node, 1), &mut |c, t| {
            let sei = c.p3_item_id(t);
            let d = if copy { c.p3_copy_tree(v) } else { v };
            c.own.enter_extension(sei, ext_type::DEFAULT, d);
            copy = true;
        });
        self.own.set_son(node, 3, TREE_NULL);
        non_void
    }

    // forward reference resolution

    pub fn p3_resolve_type(&mut self, sei: ISEIndex) {
        let current_ctx = self.p3_top_ctx();
        if self.own.id_ctx(sei) != current_ctx {
            self.p3_pop_ctx(); self.p3_resolve_type(sei); self.p3_push_ctx(current_ctx);
        } else {
            self.p3_seal_ref_stack();
            self.p3d_decl_a(Link::subtree(self.own.id_value(sei)));
            self.p3_unseal_ref_stack();
        }
    }

    pub fn p3_resolve_value(&mut self, sei: ISEIndex) {
        let current_ctx = self.p3_top_ctx();
        if self.own.id_ctx(sei) != current_ctx {
            self.p3_pop_ctx(); self.p3_resolve_value(sei); self.p3_push_ctx(current_ctx);
        } else {
            self.p3_seal_ref_stack();
            if self.p3d_record_field(current_ctx) {
                self.p3d_decl_b_default(Link::subtree(self.own.id_value(sei)), false);
            } else {
                self.p3d_decl_b_init(Link::subtree(self.own.id_value(sei)));
            }
            self.p3_unseal_ref_stack();
        }
    }

    // type expressions

    fn p3d_check_type_id(&mut self, sei: ISEIndex) -> bool {
        if sei == ISE_NULL { return false }
        if self.own.se_mark3(sei) { return self.own.id_type(sei) == TYPE_TYPE }
        let node: TreeIndex = self.own.id_value(sei);
        node == 0 || self.own.tn_name(node) == nn::TYPEDECL
    }

    fn p3d_type_symbol(&mut self, sei: ISEIndex) -> Link {
        let entry_index = self.data.text_index;
        let mut circular = false;
        if !self.own.se_mark3(sei) {
            self.p3.log_type_loop.push(LogTypeLoopHandler::TypeSymbol { entry_index, sei, circular: false });
            let decl_node: TreeIndex = self.own.id_value(sei);
            if self.own.tn_attr3(decl_node) != MARK { self.p3_resolve_type(sei) }
            else if self.p3d_check_type_loop(decl_node) { self.p3d_log_type_loop(decl_node) }
            match self.p3.log_type_loop.pop() {
                Some(LogTypeLoopHandler::TypeSymbol { circular: c, .. }) => circular = c,
                _ => panic!("TypeSymbol: catch phrase stack"),
            }
        }
        if self.p3d_check_type_id(sei) && !circular { Link::symbol(sei) }
        else {
            if !circular && sei != self.data.se_anon { self.log_error_sei(ec::NON_TYPE_ID, sei) }
            Link::symbol(self.data.id_any)
        }
    }

    fn p3d_push_arg_ctx(&mut self, sei: CSEIndex) {
        let ctx = self.own.arg_ctx(sei);
        if ctx != CTX_NULL { self.p3_push_ctx(ctx) }
    }

    fn p3d_pop_arg_ctx(&mut self, sei: CSEIndex) {
        if self.own.arg_ctx(sei) != CTX_NULL { self.p3_pop_ctx() }
    }

    pub fn p3_type_exp(&mut self, t: Link) -> Link {
        let v = self.p3d_type_link(t);
        self.p3d_type_attr(v, false, false);
        v
    }

    pub fn p3_type_appl(&mut self, t: Link) -> Link {
        let attr: Attr;
        let v: Link;
        if self.own.op_name(t) == nn::APPLY {
            let node = self.own.get_node(t);
            let s1 = self.p3_type_exp(self.own.son(node, 1));
            self.own.set_son(node, 1, s1);
            let r_type = self.p3_type_for_tree(self.own.son(node, 1));
            self.own.set_tn_info(node, r_type);
            let c1 = self.own.under_type(r_type) == self.data.type_string_body
                || { let u = self.p3_variant_union_type(r_type); self.own.type_form(u) == tc::SEQUENCE };
            if c1 {
                let s2 = self.p3_rhs(self.own.son(node, 2), self.data.type_int);
                self.own.set_son(node, 2, s2);
                attr = self.p3_r_attr();
                self.p3_r_pop();
            } else if { let u = self.p3_variant_union_type(r_type); self.own.type_form(u) == tc::UNION } {
                self.p3d_type_discrim(r_type, node);
                self.p3.phrase_np = np_use::NONE;
                attr = FULL_ATTR;
            } else {
                self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 1));
                let s2 = self.p3_exp(self.own.son(node, 2), TYPE_ANY);
                self.own.set_son(node, 2, s2);
                attr = self.p3_r_attr();
                self.p3_r_pop();
            }
            v = t;
        } else {
            v = self.p3_type_exp(t);
            self.p3.phrase_np = np_use::NONE;
            attr = FULL_ATTR;
        }
        self.p3_r_push(TYPE_TYPE, attr);
        v
    }

    fn p3d_cluster_exp(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Hash(index) => {
                let sei = self.p3_find_se(index).0;
                if !self.p3d_check_type_id(sei) { // prevent duplicate error messages
                    let e = if sei == self.data.se_anon { Link::symbol(sei) } else { t };
                    self.p3_exp(e, TYPE_ANY)
                } else {
                    let val = self.p3d_type_symbol(sei);
                    self.p3_r_push(TYPE_TYPE, FULL_ATTR);
                    val
                }
            }
            L::Symbol(sei) => {
                if !self.p3d_check_type_id(sei) { self.p3_exp(t, TYPE_ANY) }
                else {
                    let val = self.p3d_type_symbol(sei);
                    self.p3_r_push(TYPE_TYPE, FULL_ATTR);
                    val
                }
            }
            _ => {
                let val = self.p3d_type_link(t);
                self.p3_r_push(TYPE_TYPE, FULL_ATTR);
                val
            }
        }
    }

    // TypeDot: PROC [rType: SEIndex, node: Tree.Index] = TypeDiscrim;
    //   -- for now, should do other possible cluster items

    fn p3d_type_discrim(&mut self, r_type: SEIndex, node: TreeIndex) {
        let t2 = self.own.son(node, 2);
        match t2.kind() {
            L::Hash(h) => {
                let i_sei = self.p3_select_variant_type(r_type, h);
                if i_sei != ISE_NULL {
                    self.own.set_tn_info(node, i_sei);
                    self.own.set_son(node, 2, Link::symbol(i_sei));
                    self.own.set_tn_name(node, nn::DISCRIM_TC);
                } else {
                    if r_type != TYPE_ANY { self.log_error_tree(ec::UNKNOWN_VARIANT, t2) }
                    self.own.set_tn_info(node, self.data.id_any);
                }
            }
            _ => {
                self.log_error_tree(ec::UNKNOWN_VARIANT, t2);
                let v = self.p3_void_exp(t2);
                self.own.set_son(node, 2, v);
            }
        }
    }

    /// N.B. assumes t evaluated by TypeLink or Exp
    pub fn p3_type_for_tree(&mut self, t: Link) -> SEIndex {
        match t.kind() {
            L::Symbol(index) => index,
            L::Subtree(index) => match self.own.tn_name(index) {
                nn::CDOT | nn::DISCRIM_TC => { let s = self.own.son(index, 2); self.p3_type_for_tree(s) }
                _ => self.own.tn_info(index),
            },
            _ => TYPE_ANY,
        }
    }

    /// SIGNAL FindLinkType: to find list link type.
    fn p3d_find_link_type(&mut self) -> CSEIndex {
        *self.p3.find_link_type.last().expect("FindLinkType: uncaught signal")
    }

    fn p3d_type_link(&mut self, type_exp: Link) -> Link {
        match type_exp.kind() {
            L::Hash(index) => {
                let sei = self.p3_find_se(index).0;
                if sei != SE_NULL { self.p3d_type_symbol(sei) }
                else { self.log_error_hti(ec::NON_TYPE_ID, index); Link::symbol(self.data.id_any) }
            }
            L::Symbol(index) => self.p3d_type_symbol(index),
            L::Subtree(node) => {
                match self.own.tn_name(node) {
                    nn::DISCRIM_TC => {
                        let s1 = self.p3d_type_link(self.own.son(node, 1));
                        self.own.set_son(node, 1, s1);
                        let r = self.p3_type_for_tree(self.own.son(node, 1));
                        self.p3d_type_discrim(r, node);
                    }
                    nn::APPLY => {
                        let s1 = self.p3d_type_link(self.own.son(node, 1));
                        self.own.set_son(node, 1, s1);
                        let r_type = self.p3_type_for_tree(self.own.son(node, 1));
                        self.own.set_tn_info(node, r_type);
                        let u = self.p3_variant_union_type(r_type);
                        if self.own.type_form(u) == tc::UNION { self.p3d_type_discrim(r_type, node) }
                        else { self.log_error_tree(ec::NO_APPLICATION, self.own.son(node, 1)) }
                    }
                    nn::DOT => {
                        enum Exit { Discrim, Dot }
                        let hti = self.own.get_hash(self.own.son(node, 2));
                        let mut n_derefs = 0;
                        let mut ctx = CTX_NULL;
                        let s1 = self.p3d_cluster_exp(self.own.son(node, 1));
                        self.own.set_son(node, 1, s1);
                        let mut sub_type = self.p3_r_type();
                        let exit = loop {
                            let next: SEIndex = match self.own.cons_tag(sub_type) {
                                tc::MODE => break Exit::Discrim,
                                tc::DEFINITION | tc::TRANSFER => {
                                    ctx = self.p3_interface_ctx(sub_type, self.own.son(node, 1));
                                    break Exit::Dot;
                                }
                                tc::RECORD => { ctx = self.own.rec_field_ctx(sub_type); break Exit::Dot }
                                tc::REF => {
                                    n_derefs += 1;
                                    if n_derefs > 63 { break Exit::Dot }
                                    self.own.ref_type(sub_type)
                                }
                                tc::LONG => self.own.long_range_type(sub_type),
                                tc::SUBRANGE => self.own.sub_range_type(sub_type),
                                _ => break Exit::Dot,
                            };
                            sub_type = self.own.under_type(next);
                        };
                        match exit {
                            Exit::Discrim => {
                                let r = self.p3_type_for_tree(self.own.son(node, 1));
                                self.p3d_type_discrim(r, node);
                            }
                            Exit::Dot => {
                                let (found, mut i_sei) = self.p3_search_ctx_list(hti, ctx);
                                if !found { i_sei = self.data.id_any; self.log_error_hti(ec::UNKNOWN_FIELD, hti) }
                                self.own.set_tn_name(node, nn::CDOT);
                                self.own.set_tn_info(node, i_sei);
                                let ts = self.p3d_type_symbol(i_sei);
                                self.own.set_son(node, 2, ts);
                            }
                        }
                        self.p3_r_pop();
                    }
                    nn::LINK_TC => { let ty = self.p3d_find_link_type(); self.own.set_tn_info(node, ty) }
                    nn::IMPLICIT_TC => {}
                    nn::FRAME_TC => {
                        let s1 = self.p3_exp(self.own.son(node, 1), TYPE_ANY);
                        self.own.set_son(node, 1, s1);
                        self.p3_r_pop();
                        let f = self.p3_make_frame_record(self.own.son(node, 1));
                        self.own.set_tn_info(node, f);
                    }
                    _ => self.p3d_type_link_cons(node),
                }
                type_exp
            }
            _ => panic!("TypeLink"),
        }
    }

    /// TypeLink, ENDCASE arm: the type constructors.
    fn p3d_type_link_cons(&mut self, node: TreeIndex) {
        let type_: CSEIndex = self.own.tn_info(node);
        let son = |c: &Compiler, n: u32| c.own.son(node, n);
        match self.own.cons_tag(type_) {
            tc::ENUMERATED => {}
            tc::RECORD => {
                self.p3_push_ctx(self.own.rec_field_ctx(type_));
                self.scan_list(son(self, 1), &mut |c, t| c.p3d_decl_a(t));
                self.p3_pop_ctx();
            }
            tc::REF => {
                self.p3.check_type_loop.push(TypeLoopHandler::False);
                let s1 = self.p3d_type_link(son(self, 1));
                self.p3.check_type_loop.pop();
                self.own.set_son(node, 1, s1);
                let r = self.p3_type_for_tree(son(self, 1));
                self.own.set_ref_type(type_, r);
            }
            tc::ARRAY => {
                if son(self, 1) == TREE_NULL { self.own.set_arr_index_type(type_, self.data.id_cardinal) }
                else {
                    let s1 = self.p3d_type_link(son(self, 1));
                    self.own.set_son(node, 1, s1);
                    let r = self.p3_type_for_tree(son(self, 1));
                    self.own.set_arr_index_type(type_, r);
                }
                let s2 = self.p3d_type_link(son(self, 2));
                self.own.set_son(node, 2, s2);
                let r = self.p3_type_for_tree(son(self, 2));
                self.own.set_arr_component_type(type_, r);
            }
            tc::ARRAYDESC => {
                self.p3.check_type_loop.push(TypeLoopHandler::False);
                let s1 = self.p3d_type_link(son(self, 1));
                self.p3.check_type_loop.pop();
                self.own.set_son(node, 1, s1);
                let r = self.p3_type_for_tree(son(self, 1));
                self.own.set_ad_described_type(type_, r);
            }
            tc::TRANSFER => {
                self.p3.check_type_loop.push(TypeLoopHandler::False);
                let (type_in, type_out) = (self.own.xfer_type_in(type_), self.own.xfer_type_out(type_));
                let (c_in, c_out) = (self.own.arg_ctx(type_in), self.own.arg_ctx(type_out));
                self.p3_check_disjoint(c_in, c_out);
                self.p3d_push_arg_ctx(type_in);
                if self.own.op_name(son(self, 1)) != nn::ANY_TC { self.scan_list(son(self, 1), &mut |c, t| c.p3d_decl_a(t)) }
                self.p3d_push_arg_ctx(type_out);
                if self.own.op_name(son(self, 2)) != nn::ANY_TC { self.scan_list(son(self, 2), &mut |c, t| c.p3d_decl_a(t)) }
                self.p3d_pop_arg_ctx(type_out);
                self.p3d_pop_arg_ctx(type_in);
                self.p3.check_type_loop.pop();
            }
            tc::DEFINITION => self.own.set_def_ctx(type_, self.data.main_ctx),
            tc::UNION => {
                self.p3d_decl_a(son(self, 1));
                self.scan_list(son(self, 2), &mut |c, t| c.p3d_decl_a(t));
            }
            tc::SEQUENCE => {
                self.p3d_decl_a(son(self, 1));
                let s2 = self.p3d_type_link(son(self, 2));
                self.own.set_son(node, 2, s2);
                let r = self.p3_type_for_tree(son(self, 2));
                self.own.set_seq_component_type(type_, r);
            }
            tc::RELATIVE => {
                self.p3.check_type_loop.push(TypeLoopHandler::False);
                let s1 = self.p3d_type_link(son(self, 1));
                self.p3.check_type_loop.pop();
                self.own.set_son(node, 1, s1);
                let r = self.p3_type_for_tree(son(self, 1));
                self.own.set_rel_base_type(type_, r);
                let s2 = self.p3d_type_link(son(self, 2));
                self.own.set_son(node, 2, s2);
                let r = self.p3_type_for_tree(son(self, 2));
                self.own.set_rel_offset_type(type_, r);
                self.own.set_rel_result_type(type_, r);
            }
            tc::OPAQUE => {
                let id = self.own.opq_id(type_);
                if id == SE_NULL || !self.p3d_interface_se(id) { self.log_error(ec::MISPLACED_TYPE) }
            }
            tc::ZONE => {}
            tc::SUBRANGE => {
                self.own.set_sub_range(type_, node); // to allow symbolic evaluation
                let s1 = self.p3d_type_link(son(self, 1));
                self.own.set_son(node, 1, s1);
                let r = self.p3_type_for_tree(son(self, 1));
                self.own.set_sub_range_type(type_, r);
            }
            tc::LONG => {
                self.p3.find_link_type.push(type_);
                let s1 = self.p3d_type_link(son(self, 1));
                self.p3.find_link_type.pop();
                self.own.set_son(node, 1, s1);
                let r = self.p3_type_for_tree(son(self, 1));
                self.own.set_long_range_type(type_, r);
            }
            tc::ANY => {}
            _ => panic!("TypeLink: type constructor"),
        }
        self.own.set_se_mark3(type_, true);
    }

    fn p3d_type_attr(&mut self, type_exp: Link, indirect: bool, var_ok: bool) {
        match type_exp.kind() {
            L::Symbol(sei) => {
                if !indirect && self.own.se_mark3(sei) && !self.own.se_mark4(sei) {
                    let decl_node: TreeIndex = self.own.id_value(sei);
                    if self.own.tn_attr2(decl_node) != MARK { self.p3_resolve_value(sei) }
                }
            }
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::DISCRIM_TC => { let s = self.own.son(node, 1); self.p3d_type_attr(s, indirect, false) }
                nn::CDOT => { let s = self.own.son(node, 2); self.p3d_type_attr(s, indirect, false) }
                nn::IMPLICIT_TC | nn::LINK_TC => {}
                nn::FRAME_TC => {}
                nn::APPLY => { let v = self.p3_void_exp(self.own.son(node, 2)); self.own.set_son(node, 2, v) }
                nn::DOT => {}
                _ => self.p3d_type_attr_cons(node, indirect, var_ok),
            },
            _ => panic!("TypeAttr"),
        }
    }

    /// TypeAttr, ENDCASE arm: the type constructors.
    fn p3d_type_attr_cons(&mut self, node: TreeIndex, indirect: bool, var_ok: bool) {
        let type_: CSEIndex = self.own.tn_info(node);
        let son = |c: &Compiler, n: u32| c.own.son(node, n);
        match self.own.cons_tag(type_) {
            tc::ENUMERATED => {
                if self.p3d_assigned_enumeration(son(self, 1)) && !self.own.enum_machine_dep(type_) { self.log_error(ec::MACH_DEP) }
            }
            tc::RECORD => {
                let save_np = self.p3.path_np;
                self.p3_push_ctx(self.own.rec_field_ctx(type_));
                self.p3.path_np = np_use::NONE;
                self.scan_list(son(self, 1), &mut |c, t| c.p3d_decl_b_field(t));
                if self.own.rec_linked(type_) {
                    self.p3d_check_disjoint_prefix(self.own.rec_field_ctx(type_), self.own.rec_link_type(type_));
                } else {
                    let init = FieldAttrs { position_valid: self.own.rec_machine_dep(type_), ..FieldAttrs::default() };
                    let attrs = self.p3d_collect_attrs(son(self, 1), init);
                    self.p3d_update_hints(type_, attrs);
                    let ap = self.p3d_assigned_positions(attrs);
                    self.own.set_tn_attr1(node, ap);
                }
                self.p3_pop_ctx();
                self.p3.path_np = save_np;
            }
            tc::REF => {
                if self.own.ref_var(type_) && !var_ok { self.log_error(ec::VAR) }
                self.p3d_type_attr(son(self, 1), true, false);
            }
            tc::ARRAY => {
                if son(self, 1) != TREE_NULL { self.p3d_type_attr(son(self, 1), false, false) }
                if !self.p3_index_type(self.own.arr_index_type(type_)) {
                    self.own.set_arr_index_type(type_, TYPE_ANY);
                    self.log_error(ec::NON_ORDERED_TYPE);
                } else if self.own.type_form(self.own.arr_index_type(type_)) == tc::LONG {
                    self.log_error(ec::SUBRANGE_NESTING);
                }
                self.p3d_type_attr(son(self, 2), indirect, false);
                if !self.p3_newable_type(self.own.arr_component_type(type_)) { self.log_error_tree(ec::TYPE_LENGTH, son(self, 2)) }
            }
            tc::ARRAYDESC => {
                self.p3d_type_attr(son(self, 1), true, false);
                if self.own.type_form(self.own.ad_described_type(type_)) != tc::ARRAY { self.log_error(ec::DESCRIPTOR) }
            }
            tc::TRANSFER => {
                let save_np = self.p3.path_np;
                let mode = self.own.xfer_mode_of(type_);
                if mode == xm::ERROR { self.own.set_xfer_safe(type_, false) }
                let (type_in, type_out) = (self.own.xfer_type_in(type_), self.own.xfer_type_out(type_));
                self.p3d_push_arg_ctx(type_in);
                self.p3d_arg_attr(type_in, son(self, 1), mode == xm::PROC || mode == xm::SIGNAL);
                self.p3d_push_arg_ctx(type_out);
                self.p3d_arg_attr(type_out, son(self, 2), false);
                self.p3d_pop_arg_ctx(type_out);
                self.p3d_pop_arg_ctx(type_in);
                self.p3.path_np = save_np;
            }
            tc::DEFINITION => {}
            tc::UNION => {
                self.p3d_decl_b_default(son(self, 1), false);
                let tag_sei = self.own.union_tag_sei(type_);
                self.own.set_id_immutable(tag_sei, true);
                let u = self.own.under_type(self.own.id_type(tag_sei));
                let mut tag_type = self.p3_target_type(u);
                if self.own.type_tag(tag_type) != tc::ENUMERATED {
                    self.log_error_sei(ec::NON_TAG_TYPE, tag_sei);
                    tag_type = TYPE_ANY;
                }
                self.p3d_variant_list(son(self, 2), tag_type);
            }
            tc::SEQUENCE => {
                self.p3d_decl_b_default(son(self, 1), false);
                let tag_sei = self.own.seq_tag_sei(type_);
                self.own.set_id_immutable(tag_sei, true);
                if !self.p3_index_type(self.own.id_type(tag_sei)) { self.log_error_sei(ec::NON_TAG_TYPE, tag_sei) }
                else if self.own.type_form(self.own.id_type(tag_sei)) == tc::LONG { self.log_error(ec::UNIMPLEMENTED) }
                self.p3d_type_attr(son(self, 2), indirect, false);
            }
            tc::RELATIVE => {
                self.p3d_type_attr(son(self, 1), true, false);
                let base = self.own.under_type(self.own.rel_base_type(type_));
                if self.own.type_tag(self.own.normal_type(base)) != tc::REF { self.log_error(ec::RELATIVE) }
                self.p3d_type_attr(son(self, 2), false, false);
                let v_type = self.own.under_type(self.own.rel_offset_type(type_));
                let mut sub_type = self.own.normal_type(v_type);
                match self.own.type_tag(sub_type) {
                    tc::REF | tc::ARRAYDESC => {}
                    _ => { self.log_error(ec::RELATIVE); sub_type = TYPE_ANY }
                }
                let base = self.own.under_type(self.own.rel_base_type(type_));
                if self.own.type_tag(base) == tc::LONG || self.own.type_tag(v_type) == tc::LONG {
                    sub_type = self.p3_make_long_type(sub_type, v_type);
                }
                self.own.set_rel_result_type(type_, sub_type);
            }
            tc::ZONE => {}
            tc::OPAQUE => {
                if son(self, 1) != TREE_NULL {
                    let v = self.p3_rhs(son(self, 1), self.data.type_int);
                    self.own.set_son(node, 1, v);
                    if !self.p3_r_attr().const_ { self.log_error_tree(ec::NON_CONSTANT, son(self, 1)) }
                    self.p3_r_pop();
                }
            }
            tc::SUBRANGE => {
                let target: CSEIndex;
                let sub_node = self.own.get_node(son(self, 2));
                self.p3d_type_attr(son(self, 1), indirect, false);
                let mut sub_type = self.own.under_type(self.own.sub_range_type(type_));
                if self.own.type_form(sub_type) == tc::REF { target = self.data.type_int }
                else if self.p3_ordered_type(sub_type) {
                    match self.own.cons_tag(sub_type) {
                        tc::LONG => {
                            let r = self.own.long_range_type(sub_type);
                            self.own.set_sub_range_type(type_, r);
                            sub_type = self.own.under_type(r);
                        }
                        tc::REAL => self.log_error(ec::SUBRANGE_NESTING),
                        _ => {}
                    }
                    target = self.p3_target_type(sub_type);
                } else { self.log_error(ec::NON_ORDERED_TYPE); target = TYPE_ANY }
                let e1 = self.p3d_end_point(self.own.son(sub_node, 1), target);
                self.own.set_son(sub_node, 1, e1);
                let e2 = self.p3d_end_point(self.own.son(sub_node, 2), target);
                self.own.set_son(sub_node, 2, e2);
            }
            tc::LONG => {
                self.p3d_type_attr(son(self, 1), indirect, var_ok);
                let sub_type = self.own.under_type(self.own.long_range_type(type_));
                match self.own.cons_tag(sub_type) {
                    tc::BASIC => match self.own.basic_code(sub_type) {
                        CODE_INT | CODE_ANY => {}
                        _ => self.log_error(ec::LONG),
                    },
                    tc::REF | tc::ARRAYDESC => {}
                    tc::SUBRANGE => if self.own.long_range_type(type_) != self.data.id_cardinal { self.log_error(ec::LONG) },
                    _ => self.log_error(ec::LONG),
                }
            }
            tc::ANY => {}
            _ => panic!("TypeAttr: type constructor"),
        }
    }

    fn p3d_end_point(&mut self, t: Link, target: CSEIndex) -> Link {
        let v = self.p3_rhs(t, target);
        if !self.p3_r_attr().const_ { self.log_error_tree(ec::NON_CONSTANT, v) }
        self.p3_r_pop();
        v
    }

    // record attribute collection

    fn p3d_update_hints(&mut self, r_sei: RecordSEIndex, attrs: FieldAttrs) {
        self.own.set_rec_assignable(r_sei, !attrs.no_assign);
        self.own.set_rec_ref_field(r_sei, attrs.ref_field);
        self.own.set_rec_voidable(r_sei, !attrs.un_voidable);
        self.own.set_rec_default(r_sei, attrs.default);
    }

    fn p3d_assigned_positions(&mut self, attrs: FieldAttrs) -> bool {
        if attrs.position_valid {
            if attrs.positions == [true, true] { self.log_error(ec::MIXED_POSITIONS) }
            attrs.positions[EXPLICIT]
        } else { false }
    }

    fn p3d_collect_attrs(&mut self, t: Link, attrs: FieldAttrs) -> FieldAttrs {
        let mut attrs = attrs;
        self.scan_list(t, &mut |c, t| c.p3d_process_field(t, &mut attrs));
        attrs
    }

    /// CollectAttrs.ProcessField.
    fn p3d_process_field(&mut self, t: Link, attrs: &mut FieldAttrs) {
        let node = self.own.get_node(t);
        let type_ = self.p3_type_for_tree(self.own.son(node, 2));
        let sub_type = self.own.under_type(type_);
        *attrs = self.p3d_check_positions(self.own.son(node, 1), *attrs);
        let has_default = if self.own.son(node, 3) == TREE_NULL { self.p3_default(type_) == default_form::NON_VOID }
            else { self.p3d_process_default(node) };
        if has_default { attrs.default = true }
        match self.own.cons_tag(sub_type) {
            tc::UNION => {
                let sub_node = self.own.get_node(self.own.son(node, 2));
                if self.own.union_controlled(sub_type) { let s = self.own.son(sub_node, 1); self.p3d_process_field(s, attrs) }
                *attrs = self.p3d_merge_variant_attrs(self.own.son(sub_node, 2), *attrs);
                self.own.set_union_ref_field(sub_type, attrs.ref_field);
                self.own.set_union_voidable(sub_type, !attrs.un_voidable);
                self.own.set_union_default(sub_type, attrs.default);
                self.own.set_tn_attr1(sub_node, attrs.positions[EXPLICIT]);
            }
            tc::SEQUENCE => {
                let sub_node = self.own.get_node(self.own.son(node, 2));
                let controlled = self.own.seq_controlled(sub_type);
                if controlled { let s = self.own.son(sub_node, 1); self.p3d_process_field(s, attrs) }
                if self.own.rc_type(self.own.under_type(self.own.seq_component_type(sub_type))) != ref_class::NONE {
                    if !controlled { self.log_error(ec::ATTR_CLASH) }
                    attrs.ref_field = true; // --attrs.unVoidable <- -- TRUE
                }
                attrs.no_assign = true;
                self.own.set_tn_attr1(sub_node, attrs.positions[EXPLICIT]);
            }
            _ => {
                if !attrs.ref_field && self.own.rc_type(sub_type) != ref_class::NONE {
                    attrs.ref_field = true;
                    attrs.un_voidable = true;
                }
                if !attrs.un_voidable && !self.p3_voidable(type_) { attrs.un_voidable = true }
                if !self.p3_assignable_type(sub_type, false) { attrs.no_assign = true }
            }
        }
    }

    fn p3d_arg_attr(&mut self, r_sei: CSEIndex, t: Link, var_ok: bool) {
        if r_sei != SE_NULL && self.own.cons_tag(r_sei) == tc::RECORD {
            if var_ok { self.scan_list(t, &mut |c, t| c.p3d_decl_b_var_field(t)) }
            else { self.scan_list(t, &mut |c, t| c.p3d_decl_b_field(t)) }
            let attrs = self.p3d_collect_attrs(t, FieldAttrs::default());
            self.p3d_update_hints(r_sei, attrs);
        }
    }

    // machine dependent layout

    fn p3d_numeric_const(&mut self, t: Link) -> Link {
        let v = self.p3_rhs(t, self.data.type_int);
        self.p3_r_pop();
        v
    }

    fn p3d_assigned_enumeration(&mut self, t: Link) -> bool {
        let mut assigned = false;
        self.scan_list(t, &mut |c, t| {
            if let L::Subtree(node) = t.kind() {
                let v = c.p3d_numeric_const(c.own.son(node, 2));
                c.own.set_son(node, 2, v);
                assigned = true;
            }
        });
        assigned
    }

    fn p3d_check_positions(&mut self, t: Link, attrs: FieldAttrs) -> FieldAttrs {
        let mut attrs = attrs;
        self.scan_list(t, &mut |c, t| {
            match t.kind() {
                L::Subtree(index) => {
                    let node = c.own.get_node(c.own.son(index, 2));
                    if !attrs.position_valid {
                        let sei = c.p3_item_id(c.own.son(index, 1));
                        c.log_error_sei(ec::POSITION, sei);
                    }
                    let v = c.p3d_numeric_const(c.own.son(node, 1));
                    c.own.set_son(node, 1, v);
                    if c.own.son(node, 2) != TREE_NULL {
                        let sub_node = c.own.get_node(c.own.son(node, 2));
                        let v1 = c.p3d_numeric_const(c.own.son(sub_node, 1));
                        c.own.set_son(sub_node, 1, v1);
                        let v2 = c.p3d_numeric_const(c.own.son(sub_node, 2));
                        c.own.set_son(sub_node, 2, v2);
                    }
                    attrs.positions[EXPLICIT] = true;
                }
                _ => attrs.positions[IMPLICIT] = true,
            }
        });
        attrs
    }

    // variants

    fn p3d_check_disjoint_prefix(&mut self, ctx: CTXIndex, link: SEIndex) {
        let mut sei = link;
        while sei != SE_NULL {
            let type_ = self.own.under_type(sei);
            if self.own.cons_tag(type_) == tc::RECORD { let f = self.own.rec_field_ctx(type_); self.p3_check_disjoint(ctx, f) }
            sei = self.own.type_link(sei);
        }
    }

    fn p3d_variant_list(&mut self, t: Link, tag_type: CSEIndex) {
        self.scan_list(t, &mut |c, t| {
            // VariantItem
            let node = c.own.get_node(t);
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            c.scan_list(c.own.son(node, 1), &mut |c, t| {
                // DefineTag
                let sei = c.own.get_se(t);
                let v = c.p3d_tag_value(c.own.id_hash(sei), tag_type);
                c.own.set_id_value(sei, v);
            });
            c.p3d_decl_b_default(t, false);
            c.data.text_index = save_index;
        });
    }

    fn p3d_tag_value(&mut self, tag: HTIndex, tag_type: CSEIndex) -> u32 {
        if self.own.cons_tag(tag_type) == tc::ENUMERATED {
            let (matched, sei) = self.p3_search_ctx_list(tag, self.own.enum_value_ctx(tag_type));
            if matched { return self.own.id_value(sei) }
        }
        self.log_error_hti(ec::UNKNOWN_TAG, tag);
        0
    }

    fn p3d_merge_variant_attrs(&mut self, list: Link, prefix_attrs: FieldAttrs) -> FieldAttrs {
        let mut merged_attrs = prefix_attrs;
        self.scan_list(list, &mut |c, t| {
            // ProcessVariant
            let node = c.own.get_node(t);
            c.scan_list(c.own.son(node, 1), &mut |c, t| {
                // ProcessLabel
                let sei = c.own.get_se(t);
                let type_: SEIndex = c.own.id_info(sei);
                if c.own.se_is_cons(type_) && c.own.cons_tag(type_) == tc::RECORD {
                    let sub_node = c.own.get_node(c.own.son(node, 2));
                    let attrs = c.p3d_collect_attrs(c.own.son(sub_node, 1), prefix_attrs);
                    c.p3d_update_hints(type_, attrs);
                    c.own.set_rec_default(type_, true);
                    c.own.set_tn_attr1(sub_node, attrs.positions[EXPLICIT]);
                    merged_attrs = merge_attrs(merged_attrs, attrs);
                }
            });
        });
        merged_attrs.default = prefix_attrs.default;
        merged_attrs
    }
}
