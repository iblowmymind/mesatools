//! Pass3Xa: expression lists and field matching, Initialization, Assignment,
//! Extract, Dot, Apply (with constructors, row constructors and inline
//! threading), All and InterfaceCtx.

use std::cell::Cell;

use super::*;
use super::super::log::ec;
use super::super::Compiler;

/// The node name of an application, by transfer mode
/// [proc, port, signal, error, process, program, none].
const XFER_OP_NAME: [super::super::treeops::NodeName; 7] =
    [nn::CALLX, nn::PORTCALLX, nn::SIGNALX, nn::ERRORX, nn::JOINX, nn::STARTX, nn::APPLY];

/// How DotExpr's loop ends: EXIT, or its REPEAT's nomatch or ambiguous.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DotExit { Exit, NoMatch, Ambiguous }

/// How Apply's loop ends: EXIT, or its REPEAT's fail.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ApplyExit { Exit, Fail }

impl Compiler {
    pub fn p3_pass3xa_init(&mut self) {
        // syms <- h: the tables are self.own
    }

    // expression list manipulation

    fn p3xa_keyed_list(&self, t: Link) -> bool {
        self.own.op_name(self.own.list_head(t)) == nn::ITEM
    }

    fn p3xa_pop_key_list(&mut self, n_items: u32) -> Link {
        let mut t = self.own.make_list(n_items as i32);
        if t == TREE_NULL && n_items != 0 {
            self.own.push_tree(t);
            self.own.push_proper_list(1);
            t = self.own.pop_tree();
        }
        t
    }

    fn p3xa_check_length(&mut self, t: Link, length: i32) {
        let n = self.own.list_length(t) as i32;
        if n > length { self.log_error_n(ec::LIST_LONG, n - length) }
        else if n < length { self.log_error_n(ec::LIST_SHORT, length - n) }
    }

    fn p3xa_context_complete(&self, ctx: CTXIndex) -> bool {
        match self.own.ctx_tag(ctx) {
            ctx_tag::SIMPLE => true,
            ctx_tag::INCLUDED => self.own.ctx_complete(ctx),
            _ => false,
        }
    }

    pub fn p3_check_scope(&mut self, t: Link, type_: CSEIndex) -> Link {
        match self.own.xfer_mode(type_) {
            xm::PROC | xm::SIGNAL | xm::ERROR => match self.p3_operand_level(t) {
                op_level::GLOBAL => t,
                op_level::LOCAL => { self.log_error_tree(ec::SCOPE_FAULT, t); t }
                _ => {
                    self.own.push_tree(t);
                    self.own.push_node(nn::PROCCHECK, 1);
                    self.own.set_info(type_);
                    self.own.pop_tree()
                }
            },
            _ => t,
        }
    }

    fn p3xa_key_for_hash(&self, hti: HTIndex) -> HTIndex {
        if hti == HT_NULL { self.own.id_hash(self.data.se_anon) } else { hti }
    }

    fn p3xa_hash_for_se(&self, sei: ISEIndex) -> HTIndex {
        if sei == ISE_NULL { HT_NULL } else { self.p3xa_key_for_hash(self.own.id_hash(sei)) }
    }

    fn p3xa_pad_list(&mut self, record: RecordSEIndex, exp_list: Link) -> Link {
        let ctx = self.own.rec_field_ctx(record);
        let mut sei = self.own.first_visible_se(ctx);
        let mut added = false;
        let mut n_fields: i32 = 0;
        let v = self.update_list(exp_list, &mut |c, t| {
            c.own.push_tree(t);
            n_fields += 1;
            sei = c.own.next_se(sei);
            TREE_NULL
        });
        self.own.free_tree(v);
        while sei != ISE_NULL {
            if !self.own.id_extended(sei)
                && (self.own.rec_argument(record) || self.p3_default(self.own.id_type(sei)) == default_form::NONE) {
                break
            }
            self.own.push_tree(TREE_NULL);
            added = true;
            n_fields += 1;
            sei = self.own.next_se(sei);
        }
        if added { self.own.push_proper_list(n_fields) } else { self.own.push_list(n_fields) }
        self.own.pop_tree()
    }

    pub fn p3_field_default(&mut self, sei: ISEIndex) -> Link {
        let mut v = TREE_NULL;
        let (_, ext) = self.own.find_extension(sei);
        self.scan_list(ext, &mut |c, t| { if c.own.op_name(t) != nn::VOID { v = c.p3_copy_tree(t) } });
        let ut = self.own.under_type(self.own.id_type(sei));
        let attr = if v == TREE_NULL { VOID_ATTR } else { self.p3_update_tree_attr(v) };
        self.p3_r_push(ut, attr);
        v
    }

    fn p3xa_field_void(&mut self, t: Link) -> Link {
        self.own.free_tree(t);
        self.p3.phrase_np = np_use::NONE;
        self.p3_r_push(TYPE_ANY, VOID_ATTR);
        TREE_NULL
    }

    pub fn p3_match_fields(&mut self, record: RecordSEIndex, exp_list: Link, init: bool, scope_check: bool) -> Link {
        let mut exp_list = exp_list;
        // ctx is unassigned in Mesa when the record is null or its fields are inaccessible
        let mut ctx: CTXIndex = CTX_NULL;
        let mut sei: ISEIndex;
        let mut attr = FULL_ATTR;
        let mut exit_np = np_use::NONE;
        if record == CSE_NULL {
            self.p3xa_check_length(exp_list, 0);
            sei = ISE_NULL;
        } else {
            self.p3_complete_record(record, closure::UNIT);
            if !self.p3xa_context_complete(self.own.rec_field_ctx(record)) {
                if self.own.rec_private_fields(record) { self.log_error(ec::NO_ACCESS) }
                sei = ISE_NULL;
            } else {
                ctx = self.own.rec_field_ctx(record);
                if self.p3xa_keyed_list(exp_list) {
                    let key_sei = Cell::new(ISE_NULL);
                    let mut started = false;
                    let n_fields = self.p3_arrange_keys(
                        exp_list,
                        &mut |c| {
                            if !started { key_sei.set(c.own.first_visible_se(ctx)); started = true }
                            else if key_sei.get() != ISE_NULL { key_sei.set(c.own.next_visible_se(key_sei.get())) }
                            c.p3xa_hash_for_se(key_sei.get())
                        },
                        &mut |c| {
                            let sei = key_sei.get();
                            if !c.own.id_extended(sei)
                                && (c.own.rec_argument(record) || c.p3_default(c.own.id_type(sei)) == default_form::NONE) {
                                let h = c.own.id_hash(sei);
                                c.log_error_hti(ec::OMITTED_KEY, h);
                                Link::symbol(c.data.se_anon)
                            } else { TREE_NULL }
                        },
                    );
                    exp_list = self.p3xa_pop_key_list(n_fields);
                } else {
                    let n_fields = self.own.visible_ctx_entries(ctx);
                    if self.own.list_length(exp_list) < n_fields { exp_list = self.p3xa_pad_list(record, exp_list) }
                    self.p3xa_check_length(exp_list, n_fields as i32);
                }
                sei = self.own.first_visible_se(ctx);
            }
        }
        let val = self.update_list(exp_list, &mut |c, t| {
            // EvaluateField
            let mut v;
            if sei != ISE_NULL && !(c.own.id_public(sei) || init || c.p3_shared(ctx)) {
                c.log_error_sei(ec::NO_ACCESS, sei)
            }
            if t == TREE_NULL {
                v = if sei == ISE_NULL { c.p3xa_field_void(t) }
                    else if c.own.id_extended(sei) { c.p3_field_default(sei) }
                    else if c.own.rec_argument(record) { c.p3xa_field_void(t) }
                    else { let it = c.own.id_type(sei); c.p3_default_init(it) };
            } else if c.own.op_name(t) == nn::VOID {
                v = c.p3xa_field_void(t);
            } else {
                let ft = if sei == ISE_NULL { TYPE_ANY } else { c.own.under_type(c.own.id_type(sei)) };
                let target = c.p3_target_type(ft);
                v = if init { c.p3_initialization(target, t) } else { c.p3_rhs(t, target) };
            }
            let sub_attr = c.p3_r_attr();
            let type_ = c.p3_r_type();
            c.p3_r_pop();
            if v == TREE_NULL {
                let ok = if c.own.id_extended(sei) {
                    let (_, ext) = c.own.find_extension(sei);
                    c.p3_void_item(ext)
                } else { let it = c.own.id_type(sei); c.p3_voidable(it) };
                if !ok { c.log_error_sei(ec::ELISION, sei) }
            }
            if scope_check && c.p3.safety == safety::CHECKED && c.own.type_form(type_) == tc::TRANSFER {
                v = c.p3_check_scope(v, type_);
            }
            attr = and(attr, sub_attr);
            exit_np = merge_np(exit_np, c.p3.phrase_np);
            sei = c.own.next_se(sei);
            v
        });
        self.p3_r_push(record, attr);
        self.p3.phrase_np = exit_np;
        val
    }

    fn p3xa_dereference(&mut self, t: Link, type_: CSEIndex, long: bool) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::UPARROW, 1);
        self.own.set_info(type_);
        self.own.set_attr(2, long);
        self.own.pop_tree()
    }

    fn p3xa_cluster_for_type(&mut self, type_: CSEIndex) -> CTXIndex {
        let mut ctx = CTX_NULL;
        match self.own.cons_tag(type_) {
            tc::OPAQUE => ctx = self.own.id_ctx(self.own.opq_id(type_)),
            tc::RECORD => {
                if !self.own.rec_argument(type_) {
                    let r_ctx = self.own.rec_field_ctx(type_);
                    match self.own.ctx_tag(r_ctx) {
                        ctx_tag::SIMPLE => if self.data.interface { ctx = self.data.main_ctx },
                        ctx_tag::INCLUDED => { let m = self.own.ctx_module(r_ctx); ctx = self.p3_main_included_ctx(m) }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        ctx
    }

    // operators

    pub fn p3_initialization(&mut self, type_: CSEIndex, t: Link) -> Link {
        match self.own.cons_tag(type_) {
            tc::RECORD => {
                if self.own.op_name(t) == nn::APPLY {
                    let node = self.own.get_node(t);
                    self.p3xa_construct(node, type_, true);
                    t
                } else { self.p3_rhs(t, type_) }
            }
            tc::UNION => {
                if self.own.op_name(t) == nn::APPLY {
                    let s = self.own.nth_son(t, 1);
                    let tft = self.p3_type_for_tree(s);
                    let sub_type = self.own.under_type(tft);
                    if self.own.cons_tag(sub_type) == tc::RECORD {
                        let node = self.own.get_node(t);
                        self.p3xa_construct(node, sub_type, true);
                        t
                    } else { self.p3_rhs(t, type_) }
                } else { self.p3_rhs(t, type_) }
            }
            tc::ARRAY => {
                if self.own.op_name(t) == nn::ALL {
                    let node = self.own.get_node(t);
                    self.p3_all(node, type_, true);
                    t
                } else { self.p3_rhs(t, type_) }
            }
            _ => self.p3_rhs(t, type_),
        }
    }

    pub fn p3_assignment(&mut self, node: TreeIndex) {
        let s1 = self.own.son(node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(node, 1, v);
        let save_np = self.p3.phrase_np;
        let lhs_type = self.p3_r_type();
        let mut attr = self.p3_r_attr();
        self.p3_r_pop();
        let tt = self.p3_target_type(lhs_type);
        let s2 = self.own.son(node, 2);
        let v = self.p3_rhs(s2, tt);
        self.own.set_son(node, 2, v);
        let rhs_type = self.p3_r_type();
        let ra = self.p3_r_attr();
        attr = and(ra, attr);
        self.p3_r_pop();
        attr.no_assign = false;
        self.p3.phrase_np = merge_np(self.p3.phrase_np, save_np);
        self.p3_r_push(rhs_type, attr);
        let checked = self.p3.safety == safety::CHECKED;
        if !self.p3_assignable_type(lhs_type, checked) {
            let s1 = self.own.son(node, 1);
            self.log_error_tree(ec::NON_LHS, s1)
        }
        match self.own.cons_tag(lhs_type) {
            tc::TRANSFER => {
                if self.p3.safety == safety::CHECKED {
                    let s2 = self.own.son(node, 2);
                    let v = self.p3_check_scope(s2, rhs_type);
                    self.own.set_son(node, 2, v);
                }
            }
            tc::UNION => {
                let s1 = self.own.son(node, 1);
                let d1 = self.p3_discriminated_type(TYPE_ANY, s1);
                let s2 = self.own.son(node, 2);
                let d2 = self.p3_discriminated_type(TYPE_ANY, s2);
                if !self.types_assignable(th(d1), th(d2)) { self.log_error_tree(ec::TYPE_CLASH, s2) }
            }
            tc::SEQUENCE => { let s2 = self.own.son(node, 2); self.log_error_tree(ec::TYPE_CLASH, s2) }
            _ => {}
        }
        self.own.set_tn_attr1(node, false);
        let s1 = self.own.son(node, 1);
        match self.p3_operand_lhs(s1) {
            lhs_mode::COUNTED => match self.own.rc_type(lhs_type) {
                ref_class::SIMPLE => { self.own.set_tn_attr2(node, true); self.own.set_tn_attr3(node, false) }
                ref_class::COMPOSITE => {
                    self.own.set_tn_attr3(node, true);
                    self.own.set_tn_attr2(node, true);
                    let s2 = self.own.son(node, 2);
                    self.p3_enter_composite(lhs_type, s2, false);
                }
                _ => self.own.set_tn_attr2(node, false),
            },
            lhs_mode::NONE => { let s1 = self.own.son(node, 1); self.log_error_tree(ec::NON_LHS, s1) }
            _ => self.own.set_tn_attr2(node, false),
        }
    }

    // implicitRecord: self.p3.implicit_record

    pub fn p3_extract(&mut self, node: TreeIndex) {
        let mut type_: CSEIndex;
        let attr: Attr;
        // ctx is unassigned in Mesa when no fields are visible
        let mut ctx: CTXIndex = CTX_NULL;
        let mut sei: ISEIndex;
        let n_r: u32;
        let save_implicit = self.p3.implicit;
        let save_record = self.p3.implicit_record;
        let mut save_np: u32;

        let s2 = self.own.son(node, 2);
        let v = self.p3xa_extractor_rhs(s2);
        self.own.set_son(node, 2, v);
        self.p3.implicit.tree = v;
        type_ = self.p3_r_type();
        let mut attr_ = self.p3_r_attr();
        self.p3.implicit.attr = attr_;
        self.p3_r_pop();
        save_np = self.p3.phrase_np;
        if type_ == CSE_NULL {
            n_r = 0;
            sei = ISE_NULL;
        } else {
            type_ = self.own.under_type(self.own.type_root(type_));
            if self.own.cons_tag(type_) == tc::RECORD {
                self.p3_complete_record(type_, closure::UNIT);
                let field_ctx = self.own.rec_field_ctx(type_);
                if self.p3xa_context_complete(field_ctx) {
                    self.p3.implicit_record = type_;
                    ctx = field_ctx;
                    sei = self.own.first_visible_se(ctx);
                    n_r = self.own.visible_ctx_entries(ctx);
                } else {
                    self.log_error(ec::NO_ACCESS);
                    type_ = TYPE_ANY;
                    n_r = 0;
                    sei = ISE_NULL;
                }
            } else {
                let s2 = self.own.son(node, 2);
                self.log_error_tree(ec::TYPE_CLASH, s2);
                type_ = TYPE_ANY;
                n_r = 0;
                sei = ISE_NULL;
            }
        }
        let s1 = self.own.son(node, 1);
        if self.p3xa_keyed_list(s1) && n_r != 0 {
            let key_sei = Cell::new(ISE_NULL);
            let mut started = false;
            let _n_l = self.p3_arrange_keys(
                s1,
                &mut |c| {
                    if !started { key_sei.set(c.own.first_visible_se(ctx)); started = true }
                    else if key_sei.get() != ISE_NULL { key_sei.set(c.own.next_visible_se(key_sei.get())) }
                    c.p3xa_hash_for_se(key_sei.get())
                },
                &mut |_c| TREE_NULL, // FillNull
            );
        } else {
            let n_l = self.own.list_length(s1);
            let v = self.update_list(s1, &mut |c, t| { c.own.push_tree(t); TREE_NULL });
            let v = self.own.free_tree(v);
            self.own.set_son(node, 1, v);
            if n_l > n_r && type_ != TYPE_ANY { self.log_error_n(ec::LIST_LONG, (n_l - n_r) as i32) }
            for _ in n_l..n_r { self.own.push_tree(TREE_NULL) }
            let _n_l = n_l.max(n_r);
        }
        let l = self.own.make_list(n_r as i32);
        let v = self.update_list(l, &mut |c, t| {
            // AssignItem
            let save_type = c.p3.implicit.type_;
            let v;
            if sei != ISE_NULL && !c.own.id_public(sei) && !c.p3_shared(ctx) { c.log_error_sei(ec::NO_ACCESS, sei) }
            if t == TREE_NULL { v = TREE_NULL } else {
                c.p3.implicit.type_ = if sei == ISE_NULL { TYPE_ANY } else { c.own.under_type(c.own.id_type(sei)) };
                if c.own.op_name(t) == nn::APPLY && c.own.nth_son(t, 1) == TREE_NULL {
                    // Extractor[t]
                    let sub_node = c.own.get_node(t);
                    c.own.push_tree(c.own.son(sub_node, 2));
                    c.own.set_son(sub_node, 2, TREE_NULL);
                    c.own.free_node(sub_node);
                    c.own.push_tree(TREE_NULL);
                    v = c.own.make_node(nn::EXTRACT, 2);
                    let n = c.own.get_node(v);
                    c.p3_extract(n);
                } else {
                    c.own.push_tree(t);
                    c.own.push_tree(TREE_NULL);
                    v = c.own.make_node(nn::ASSIGN, 2);
                    let n = c.own.get_node(v);
                    c.p3_assignment(n);
                }
                let ra = c.p3_r_attr();
                attr_ = and(ra, attr_);
                save_np = merge_np(save_np, c.p3.phrase_np);
                c.p3_r_pop();
            }
            sei = c.own.next_se(sei);
            c.p3.implicit.type_ = save_type;
            v
        });
        attr = attr_;
        self.own.push_tree(v);
        self.own.push_node(nn::EXLIST, 1);
        self.own.set_info(type_);
        let v = self.own.pop_tree();
        self.own.set_son(node, 1, v);
        self.p3_r_push(type_, attr);
        self.p3.phrase_np = save_np;
        self.p3.implicit = save_implicit;
        self.p3.implicit_record = save_record;
    }

    fn p3xa_extractor_rhs(&mut self, t: Link) -> Link {
        match self.own.op_name(t) {
            nn::APPLY => {
                let n = self.own.get_node(t);
                let node = self.p3_apply(n, TYPE_ANY, false);
                let rt = self.p3_r_type();
                self.own.set_tn_info(node, rt);
                Link::subtree(node)
            }
            nn::SIGNALX | nn::ERRORX | nn::JOINX | nn::STARTX => {
                let n = self.own.get_node(t);
                let v = self.p3_misc_xfer(n, TYPE_ANY);
                self.own.push_tree(v);
                let rt = self.p3_r_type();
                self.own.set_info(rt);
                self.own.pop_tree()
            }
            _ => self.p3_exp(t, TYPE_ANY),
        }
    }

    // self: self.p3.self_

    pub fn p3_dot(&mut self, node: TreeIndex, target: CSEIndex) -> TreeIndex {
        let mut node = node;
        if self.p3xa_dot_expr(node) {
            let save_self = self.p3.self_;
            let v = self.own.son(node, 2);
            self.p3.self_ = SelfInfo {
                tree: self.own.son(node, 1), type_: self.p3_r_type(), attr: self.p3_r_attr(), np: self.p3.phrase_np,
            };
            self.p3_r_pop();
            self.own.set_son(node, 1, TREE_NULL);
            self.own.set_son(node, 2, TREE_NULL);
            self.own.free_node(node);
            let a = self.p3xa_apply_to_self(v, TREE_NULL, TREE_NULL);
            let e = self.p3_exp(a, target);
            node = self.own.get_node(e);
            self.p3.self_ = save_self;
        }
        node
    }

    fn p3xa_dot_expr(&mut self, node: TreeIndex) -> bool {
        let mut self_appl = false;
        let mut type_: CSEIndex;
        let mut l_type: CSEIndex;
        let mut r_type: CSEIndex = TYPE_ANY;
        let mut sei: ISEIndex;
        let field_hti = self.own.get_hash(self.own.son(node, 2));
        let mut attr: Attr;
        let mut n_derefs: u32 = 0;
        let s1 = self.own.son(node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(node, 1, v);
        type_ = self.p3_r_type();
        l_type = type_;
        attr = self.p3_r_attr();
        self.p3_r_pop();
        // N.B. failure is avoided only by EXITing the following loop
        let exit = loop {
            let n_type = self.own.normal_type(type_);
            match self.own.cons_tag(n_type) {
                tc::RECORD => {
                    let (n_hits, s) = self.p3_field_id(field_hti, n_type);
                    sei = s;
                    match n_hits {
                        0 => {
                            let cctx = self.p3xa_cluster_for_type(n_type);
                            let (matched, s) = self.p3_cluster_id(field_hti, cctx);
                            sei = s;
                            if matched && self.own.xfer_mode(self.own.id_type(sei)) != xm::NONE {
                                self.own.set_tn_name(node, nn::CDOT);
                                self_appl = true;
                                self.own.set_tn_attr2(node, false);
                                self.own.set_son(node, 2, Link::symbol(sei));
                                r_type = l_type;
                                attr.const_ = self.own.constant_id(sei);
                                break DotExit::Exit;
                            }
                            if self.p3_bundling(n_type) == 0 { break DotExit::NoMatch }
                        }
                        1 => {
                            let s1 = self.own.son(node, 1);
                            let mut long = self.p3_long_path(s1);
                            let mut counted = true;
                            while l_type != type_ { // rederive path, update tree
                                let sub_type = self.own.normal_type(l_type);
                                match self.own.cons_tag(sub_type) {
                                    tc::REF => {
                                        long = self.own.cons_tag(l_type) == tc::LONG;
                                        l_type = self.own.under_type(self.own.ref_type(sub_type));
                                        if !self.own.ref_counted(sub_type) { counted = false }
                                        if n_derefs > 1 || l_type != type_ {
                                            let s1 = self.own.son(node, 1);
                                            let v = self.p3xa_dereference(s1, l_type, long);
                                            self.own.set_son(node, 1, v);
                                            n_derefs = n_derefs.wrapping_sub(1);
                                        }
                                    }
                                    tc::RECORD => {
                                        l_type = self.p3_unbundle(sub_type);
                                        let s1 = self.own.son(node, 1);
                                        let v = self.p3_force_type(s1, l_type);
                                        self.own.set_son(node, 1, v);
                                    }
                                    _ => {}
                                }
                            }
                            if n_derefs == 0 { self.own.set_tn_name(node, nn::DOLLAR) }
                            self.own.set_tn_attr2(node, long);
                            if !attr.const_ && self.own.constant_id(sei) {
                                self.own.set_tn_name(node, nn::CDOT);
                                attr.const_ = true;
                            }
                            if self.p3.safety == safety::CHECKED && !counted {
                                self.log_error_node(ec::UNSAFE_OPERATION, node)
                            }
                            self.own.set_son(node, 2, Link::symbol(sei));
                            r_type = self.own.under_type(self.own.id_type(sei));
                            break DotExit::Exit;
                        }
                        _ => break DotExit::Ambiguous,
                    }
                    type_ = self.p3_unbundle(n_type);
                }
                tc::OPAQUE => {
                    let cctx = self.p3xa_cluster_for_type(n_type);
                    let (matched, s) = self.p3_cluster_id(field_hti, cctx);
                    sei = s;
                    if matched && self.own.xfer_mode(self.own.id_type(sei)) != xm::NONE {
                        self.own.set_tn_name(node, nn::CDOT);
                        self_appl = true;
                        self.own.set_tn_attr2(node, false);
                        self.own.set_son(node, 2, Link::symbol(sei));
                        r_type = l_type;
                        attr.const_ = self.own.constant_id(sei);
                        break DotExit::Exit;
                    }
                    break DotExit::NoMatch;
                }
                tc::REF => {
                    n_derefs += 1;
                    if n_derefs > 63 { break DotExit::NoMatch }
                    type_ = self.own.under_type(self.own.ref_type(n_type));
                    attr.const_ = false;
                }
                tc::DEFINITION | tc::TRANSFER => {
                    let s1 = self.own.son(node, 1);
                    let ictx = self.p3_interface_ctx(n_type, s1);
                    let (found, s) = self.p3_interface_id(field_hti, ictx);
                    sei = s;
                    if found {
                        self.own.set_tn_name(node, nn::CDOT);
                        self.own.set_son(node, 2, Link::symbol(sei));
                        self.own.set_tn_attr2(node, false);
                        type_ = self.own.under_type(self.own.id_type(sei));
                        r_type = type_;
                        attr.const_ = self.own.constant_id(sei);
                        if self.p3xa_var_type(type_)
                            || (self.own.ctx_tag(self.own.id_ctx(sei)) == ctx_tag::IMPORTED
                                && !self.data.interface
                                && self.own.type_form(self.own.normal_type(type_)) == tc::REF) {
                            r_type = self.own.under_type(self.own.referent_type(type_));
                            let s2 = self.own.son(node, 2);
                            let v = self.p3xa_dereference(s2, r_type, true);
                            self.own.set_son(node, 2, v);
                        }
                        break DotExit::Exit;
                    } else { break DotExit::NoMatch }
                }
                tc::MODE => {
                    let s1 = self.own.son(node, 1);
                    let tft = self.p3_type_for_tree(s1);
                    r_type = self.own.normal_type(self.own.under_type(tft));
                    match self.own.cons_tag(r_type) {
                        tc::ENUMERATED => {
                            let vctx = self.own.enum_value_ctx(r_type);
                            let (found, s) = self.p3_search_ctx_list(field_hti, vctx);
                            sei = s;
                            if found { self.own.set_tn_name(node, nn::CDOT) } else { break DotExit::NoMatch }
                        }
                        tc::RECORD => {
                            sei = self.p3_select_variant_type(r_type, field_hti);
                            r_type = TYPE_TYPE;
                            self.own.set_tn_name(node, nn::DISCRIM_TC);
                        }
                        _ => break DotExit::NoMatch,
                    }
                    self.own.set_son(node, 2, Link::symbol(sei));
                    self.own.set_tn_attr2(node, false);
                    attr.const_ = true;
                    break DotExit::Exit;
                }
                _ => break DotExit::NoMatch,
            }
        };
        match exit {
            DotExit::NoMatch => {
                self.own.set_son(node, 2, Link::symbol(self.data.se_anon));
                if self.own.son(node, 1) != self.own.son(node, 2) && field_hti != HT_NULL {
                    self.log_error_hti(ec::UNKNOWN_FIELD, field_hti)
                }
                r_type = TYPE_ANY;
                attr = EMPTY_ATTR;
            }
            DotExit::Ambiguous => {
                self.log_error_hti(ec::AMBIGUOUS_ID, field_hti);
                self.own.set_son(node, 2, Link::symbol(self.data.se_anon));
                r_type = TYPE_ANY;
                attr = EMPTY_ATTR;
            }
            DotExit::Exit => {}
        }
        self.own.set_tn_info(node, r_type);
        self.p3_r_push(r_type, attr);
        self_appl
    }

    // copied from Pass3I, should move to P3 if room
    fn p3xa_var_type(&self, type_: CSEIndex) -> bool {
        let sub_type = self.own.normal_type(type_);
        self.own.cons_tag(sub_type) == tc::REF && self.own.ref_var(sub_type)
    }

    /// Apply's ForceDirect.
    fn p3xa_force_direct(&mut self, node: TreeIndex, indirect: &mut bool, op_type: CSEIndex, long: bool, attr: &mut Attr) {
        if *indirect {
            let s1 = self.own.son(node, 1);
            let v = self.p3xa_dereference(s1, op_type, long);
            self.own.set_son(node, 1, v);
            attr.const_ = false;
        }
        *indirect = false;
    }

    pub fn p3_apply(&mut self, node: TreeIndex, target: CSEIndex, must_xfer: bool) -> TreeIndex {
        let mut node = node;
        let mut must_xfer = must_xfer;
        let mut op_type: CSEIndex;
        // type, attr and leftNP are unassigned in Mesa on some paths that do not read them
        let mut type_: CSEIndex = CSE_NULL;
        let mut attr: Attr = EMPTY_ATTR;
        let mut left_np: u32 = np_use::NONE;
        let mut long: bool;
        let mut n_derefs: u32 = 0;
        let mut indirect = false;
        let mut string = false;
        let mut desc = false;
        let save_self = self.p3.self_;

        if self.own.son(node, 1) != TREE_NULL {
            let s1 = self.own.son(node, 1);
            if self.own.op_name(s1) == nn::DOT && !self.own.tn_attr1(node) {
                node = self.p3xa_dot_apply(node);
            } else if self.own.cons_tag(target) == tc::UNION {
                let cc = self.own.union_case_ctx(target);
                self.p3_push_ctx(cc);
                let v = self.p3_exp(s1, TYPE_ANY);
                self.own.set_son(node, 1, v);
                self.p3_pop_ctx();
            } else {
                let v = self.p3_exp(s1, TYPE_ANY);
                self.own.set_son(node, 1, v);
            }
            op_type = self.p3_r_type();
            attr = self.p3_r_attr();
            left_np = self.p3.phrase_np;
            self.p3_r_pop();
            if op_type == TYPE_TYPE {
                let s1 = self.own.son(node, 1);
                let tft = self.p3_type_for_tree(s1);
                type_ = self.own.under_type(tft);
            }
        } else {
            op_type = TYPE_TYPE;
            match self.own.cons_tag(target) {
                tc::RECORD => type_ = self.own.under_type(self.own.type_root(target)),
                tc::ARRAY => type_ = target,
                _ => { type_ = CSE_NULL; self.log_error_node(ec::NO_TARGET, node) }
            }
        }
        let s1 = self.own.son(node, 1);
        long = self.p3_long_path(s1);
        // dereferencing/deproceduring loop
        let exit = loop {
            let n_type = self.own.normal_type(op_type);
            match self.own.cons_tag(n_type) {
                tc::MODE => {
                    self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                    match self.own.type_form(self.own.normal_type(type_)) {
                        tc::RECORD => self.p3xa_construct(node, type_, false),
                        tc::ARRAY => self.p3xa_row_cons(node, type_),
                        tc::ENUMERATED | tc::BASIC => {
                            let temp = self.own.son(node, 1);
                            if self.p3xa_uni_operand(node) {
                                let tt = self.p3_target_type(type_);
                                let s2 = self.own.son(node, 2);
                                let v = self.p3_rhs_prime(s2, tt, true);
                                self.own.set_son(node, 2, v);
                            }
                            let ra = self.p3_r_attr();
                            attr = and(ra, attr);
                            self.p3.phrase_np = merge_np(left_np, self.p3.phrase_np);
                            self.p3_r_pop();
                            let s2 = self.own.son(node, 2);
                            self.own.set_son(node, 1, s2);
                            self.own.set_son(node, 2, temp);
                            self.own.set_tn_name(node, nn::CHECK);
                            self.p3_r_push(type_, attr);
                        }
                        _ => self.p3xa_apply_error(node, type_ != CSE_NULL),
                    }
                    break ApplyExit::Exit;
                }
                tc::TRANSFER => {
                    let mode = self.own.xfer_mode_of(n_type);
                    self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                    let s1 = self.own.son(node, 1);
                    match mode {
                        xm::PROC => {
                            if !self.p3.current_body.lock_held && self.p3_operand_internal(s1) {
                                self.log_error_tree(ec::INTERNAL_CALL, s1)
                            }
                        }
                        xm::PROGRAM => if self.p3_body_for_tree(s1) != CBT_NULL { self.log_error_tree(ec::TYPE_CLASH, s1) },
                        xm::PORT => if long { self.log_error_tree(ec::LONG, s1) },
                        _ => {}
                    }
                    let type_in = self.own.xfer_type_in(n_type);
                    let s2 = self.own.son(node, 2);
                    let v = if type_in == CSE_NULL {
                        self.p3_match_fields(RECORD_SE_NULL, s2, false, false)
                    } else if self.own.cons_tag(type_in) == tc::RECORD {
                        if self.own.tn_attr1(node) { self.p3_rhs(s2, type_in) }
                        else { self.p3_match_fields(type_in, s2, false, mode == xm::PROGRAM) }
                    } else {
                        let s1 = self.own.son(node, 1);
                        self.log_error_tree(ec::TYPE_CLASH, s1);
                        self.p3_match_fields(RECORD_SE_NULL, s2, false, false)
                    };
                    self.own.set_son(node, 2, v);
                    self.own.set_tn_name(node, XFER_OP_NAME[mode as usize]);
                    let ra = self.p3_r_attr();
                    attr = and(ra, attr);
                    self.p3.phrase_np = merge_np(left_np, self.p3.phrase_np);
                    self.p3_r_pop();
                    if self.p3.safety == safety::CHECKED
                        && (!(self.own.xfer_safe(n_type) || mode == xm::ERROR) || mode == xm::PORT || mode == xm::PROCESS) {
                        self.log_error_node(ec::UNSAFE_OPERATION, node)
                    }
                    if mode == xm::PROC { attr = self.p3xa_check_inline(node, attr) } else {
                        attr.no_xfer = false;
                        attr.no_assign = false;
                        self.p3.phrase_np = set_np(self.p3.phrase_np);
                    }
                    attr.const_ = false;
                    let out = self.own.xfer_type_out(n_type);
                    self.p3_r_push(out, attr);
                    break ApplyExit::Exit;
                }
                tc::ARRAY => {
                    self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                    if self.p3xa_uni_operand(node) {
                        let it = self.own.under_type(self.own.arr_index_type(n_type));
                        let tt = self.p3_target_type(it);
                        let s2 = self.own.son(node, 2);
                        let v = self.p3_rhs(s2, tt);
                        self.own.set_son(node, 2, v);
                    }
                    let ra = self.p3_r_attr();
                    attr = and(ra, attr);
                    self.p3.phrase_np = merge_np(left_np, self.p3.phrase_np);
                    self.p3_r_pop();
                    let ct = self.own.under_type(self.own.arr_component_type(n_type));
                    self.p3_r_push(ct, attr);
                    let name = if string { nn::SEQINDEX } else if desc { nn::DINDEX } else { nn::INDEX };
                    self.own.set_tn_name(node, name);
                    self.own.set_tn_attr2(node, long);
                    if must_xfer {
                        op_type = self.p3xa_force_xfer(node);
                        must_xfer = false; // to avoid looping
                    } else { break ApplyExit::Exit }
                }
                tc::SEQUENCE => {
                    self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                    if self.p3xa_uni_operand(node) {
                        let it = self.own.under_type(self.own.id_type(self.own.seq_tag_sei(n_type)));
                        let tt = self.p3_target_type(it);
                        let s2 = self.own.son(node, 2);
                        let v = self.p3_rhs(s2, tt);
                        self.own.set_son(node, 2, v);
                    }
                    let ra = self.p3_r_attr();
                    attr = and(ra, attr);
                    self.p3.phrase_np = merge_np(left_np, self.p3.phrase_np);
                    self.p3_r_pop();
                    let ct = self.own.under_type(self.own.seq_component_type(n_type));
                    self.p3_r_push(ct, attr);
                    self.own.set_tn_name(node, nn::SEQINDEX);
                    self.own.set_tn_attr2(node, long);
                    if must_xfer {
                        op_type = self.p3xa_force_xfer(node);
                        must_xfer = false; // to avoid looping
                    } else { break ApplyExit::Exit }
                }
                tc::ARRAYDESC => {
                    self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                    long = self.own.cons_tag(op_type) == tc::LONG;
                    op_type = self.own.under_type(self.own.ad_described_type(n_type));
                    attr.const_ = false;
                    desc = true;
                    if self.p3.safety == safety::CHECKED { self.log_error_node(ec::UNSAFE_OPERATION, node) }
                }
                tc::REF => {
                    if self.own.ref_basing(n_type) {
                        self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                        if self.p3xa_uni_operand(node) {
                            let s2 = self.own.son(node, 2);
                            let v = self.p3_rhs(s2, TYPE_ANY);
                            self.own.set_son(node, 2, v);
                        }
                        let ra = self.p3_r_attr();
                        attr = and(ra, attr);
                        self.p3.phrase_np = merge_np(left_np, self.p3.phrase_np);
                        let rt = self.p3_r_type();
                        let mut sub_type = self.p3_canonical_type(rt);
                        self.p3_r_pop();
                        if self.own.cons_tag(sub_type) == tc::RELATIVE {
                            let bt = self.own.under_type(self.own.rel_base_type(sub_type));
                            if !self.types_assignable(th(bt), th(op_type)) {
                                let s1 = self.own.son(node, 1);
                                self.log_error_tree(ec::TYPE_CLASH, s1)
                            }
                            type_ = self.own.under_type(self.own.rel_result_type(sub_type));
                        } else {
                            type_ = TYPE_ANY;
                            if sub_type != TYPE_ANY { let s2 = self.own.son(node, 2); self.log_error_tree(ec::TYPE_CLASH, s2) }
                        }
                        sub_type = self.own.normal_type(type_);
                        let a1 = self.own.type_form(sub_type) == tc::ARRAYDESC;
                        self.own.set_tn_attr1(node, a1);
                        let a2 = self.own.type_form(op_type) == tc::LONG || self.own.type_form(type_) == tc::LONG;
                        self.own.set_tn_attr2(node, a2);
                        match self.own.cons_tag(sub_type) {
                            tc::REF => type_ = self.own.under_type(self.own.ref_type(sub_type)),
                            tc::ARRAYDESC => type_ = self.own.under_type(self.own.ad_described_type(sub_type)),
                            _ => {}
                        }
                        attr.const_ = false;
                        self.p3_r_push(type_, attr);
                        self.own.set_tn_name(node, nn::RELOC);
                        if self.p3.safety == safety::CHECKED { self.log_error_node(ec::UNSAFE_OPERATION, node) }
                        if must_xfer {
                            op_type = self.p3xa_force_xfer(node);
                            must_xfer = false; // to avoid looping
                        } else { break ApplyExit::Exit }
                    } else {
                        let sub_type = self.own.under_type(self.own.ref_type(n_type));
                        attr.const_ = false;
                        let de_ref = !(self.own.cons_tag(sub_type) == tc::RECORD
                            && self.own.ctx_level(self.own.rec_field_ctx(sub_type)) == LG);
                        if !de_ref {
                            self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                            let fc = self.own.rec_field_ctx(sub_type);
                            op_type = self.p3_xfer_for_frame(fc);
                            if op_type == CSE_NULL { break ApplyExit::Fail }
                            let s1 = self.own.son(node, 1);
                            let v = self.p3_force_type(s1, op_type);
                            self.own.set_son(node, 1, v);
                        } else {
                            n_derefs += 1;
                            if n_derefs > 63 { break ApplyExit::Fail }
                            if indirect { self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr) }
                            if self.p3.safety == safety::CHECKED && !self.own.ref_counted(n_type) {
                                self.log_error_node(ec::UNSAFE_OPERATION, node)
                            }
                            indirect = true;
                            long = self.own.cons_tag(op_type) == tc::LONG;
                            op_type = sub_type;
                        }
                    }
                }
                tc::RECORD => {
                    let r_sei: RecordSEIndex = n_type;
                    let sei = self.p3_sequence_field(r_sei);
                    if sei != ISE_NULL {
                        self.own.push_se(sei);
                        op_type = self.own.under_type(self.own.id_type(sei));
                        let s1 = self.own.son(node, 1);
                        self.own.push_tree(s1);
                        self.own.push_node(if indirect { nn::DOT } else { nn::DOLLAR }, -2);
                        self.own.set_info(op_type);
                        self.own.set_attr(2, long);
                        let v = self.own.pop_tree();
                        self.own.set_son(node, 1, v);
                        indirect = false;
                    } else if r_sei == self.data.type_string_body {
                        let fc = self.own.rec_field_ctx(r_sei);
                        let text_sei = self.own.next_se(self.own.next_se(self.own.first_visible_se(fc)));
                        self.own.push_se(text_sei);
                        attr.const_ = false;
                        string = true;
                        op_type = self.own.under_type(self.own.id_type(text_sei));
                        let s1 = self.own.son(node, 1);
                        self.own.push_tree(s1);
                        self.own.push_node(if indirect { nn::DOT } else { nn::DOLLAR }, -2);
                        self.own.set_info(op_type);
                        self.own.set_attr(2, long);
                        let v = self.own.pop_tree();
                        self.own.set_son(node, 1, v);
                        indirect = false;
                    } else if r_sei == self.data.type_condition {
                        self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                        let s2 = self.own.son(node, 2);
                        if s2 != TREE_NULL { let n = self.own.list_length(s2) as i32; self.log_error_n(ec::LIST_LONG, n) }
                        self.p3_r_push(CSE_NULL, attr);
                        self.own.set_tn_name(node, nn::WAIT);
                        self.p3.phrase_np = set_np(self.p3.phrase_np);
                        break ApplyExit::Exit;
                    } else if self.p3_bundling(r_sei) != 0 {
                        self.p3xa_force_direct(node, &mut indirect, op_type, long, &mut attr);
                        op_type = self.p3_unbundle(r_sei);
                        let s1 = self.own.son(node, 1);
                        let v = self.p3_force_type(s1, op_type);
                        self.own.set_son(node, 1, v);
                    } else { break ApplyExit::Fail }
                }
                _ => break ApplyExit::Fail,
            }
        };
        if exit == ApplyExit::Fail { self.p3xa_apply_error(node, op_type != TYPE_ANY || n_derefs != 0) }
        if self.own.tn_n_sons(node) > 2 {
            let save_np = self.p3.phrase_np;
            match self.own.tn_name(node) {
                nn::CALLX | nn::PORTCALLX | nn::SIGNALX | nn::ERRORX | nn::STARTX | nn::FORK | nn::JOINX
                | nn::WAIT | nn::APPLY => {}
                _ => self.log_error(ec::MISPLACED_CATCH),
            }
            let s3 = self.own.son(node, 3);
            self.p3_catch_phrase(s3);
            self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
        }
        if self.own.tn_attr1(node) {
            match self.own.tn_name(node) {
                nn::CALLX | nn::PORTCALLX | nn::SIGNALX | nn::ERRORX | nn::STARTX | nn::FORK | nn::JOINX
                | nn::APPLY => {}
                nn::RELOC => {}
                _ => { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
            }
        }
        if self.p3_r_type() == CSE_NULL {
            let name = match self.own.tn_name(node) {
                nn::CALLX => nn::CALL,
                nn::PORTCALLX => nn::PORTCALL,
                nn::SIGNALX => nn::SIGNAL,
                nn::ERRORX => nn::ERROR,
                nn::STARTX => nn::START,
                nn::JOINX => nn::JOIN,
                n => n,
            };
            self.own.set_tn_name(node, name);
        }
        self.p3.self_ = save_self;
        node
    }

    fn p3xa_uni_operand(&mut self, node: TreeIndex) -> bool {
        let s2 = self.own.son(node, 2);
        let unit = self.own.list_length(s2) == 1;
        if !unit {
            self.p3xa_check_length(s2, 1);
            let v = self.update_list(s2, &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(node, 2, v);
            self.p3_r_push(TYPE_ANY, EMPTY_ATTR);
        } else if self.p3xa_keyed_list(s2) { self.log_error(ec::KEYS) }
        unit
    }

    fn p3xa_apply_error(&mut self, node: TreeIndex, warn: bool) {
        if warn { let s1 = self.own.son(node, 1); self.log_error_tree(ec::NO_APPLICATION, s1) }
        let s2 = self.own.son(node, 2);
        let v = self.update_list(s2, &mut |c, t| c.p3_void_exp(t));
        self.own.set_son(node, 2, v);
        self.p3_r_push(TYPE_ANY, EMPTY_ATTR);
    }

    fn p3xa_force_xfer(&mut self, node: TreeIndex) -> CSEIndex {
        let op_type = self.p3_r_type();
        self.p3_r_pop();
        if self.own.tn_n_sons(node) > 2 { self.log_error(ec::MISPLACED_CATCH) }
        self.own.push_tree(self.own.son(node, 1));
        self.own.push_tree(self.own.son(node, 2));
        self.own.push_node(self.own.tn_name(node), 2);
        self.own.set_info(op_type);
        self.own.set_attr(2, self.own.tn_attr2(node));
        self.own.set_attr(1, self.own.tn_attr1(node));
        self.own.set_tn_attr1(node, false);
        let v = self.own.pop_tree();
        self.own.set_son(node, 1, v);
        self.own.set_son(node, 2, TREE_NULL);
        self.own.set_tn_name(node, nn::APPLY);
        op_type
    }

    fn p3xa_dot_apply(&mut self, node: TreeIndex) -> TreeIndex {
        let mut node = node;
        let sub_node = self.own.get_node(self.own.son(node, 1));
        if self.p3xa_dot_expr(sub_node) {
            let op = self.own.son(sub_node, 2);
            let args = self.own.son(node, 2);
            let catch;
            self.own.set_son(node, 2, TREE_NULL);
            if self.own.tn_n_sons(node) > 2 {
                catch = self.own.son(node, 3);
                self.own.set_son(node, 3, TREE_NULL);
            } else { catch = TREE_NULL }
            self.p3.self_ = SelfInfo {
                tree: self.own.son(sub_node, 1), type_: self.p3_r_type(), attr: self.p3_r_attr(), np: self.p3.phrase_np,
            };
            self.own.set_son(sub_node, 1, TREE_NULL);
            self.own.set_son(sub_node, 2, TREE_NULL);
            self.p3_r_pop();
            self.own.free_node(node);
            let a = self.p3xa_apply_to_self(op, args, catch);
            node = self.own.get_node(a);
            let s1 = self.own.son(node, 1);
            let v = self.p3_exp(s1, TYPE_ANY);
            self.own.set_son(node, 1, v);
        }
        node
    }

    fn p3xa_apply_to_self(&mut self, op: Link, args: Link, catch: Link) -> Link {
        let mut n: i32 = 1;
        self.own.push_tree(op);
        if self.p3xa_keyed_list(args) {
            let ot = self.p3_operand_type(op);
            let (type_in, _) = self.own.transfer_types(ot);
            let sei = self.own.first_ctx_se(self.own.arg_ctx(type_in));
            let h = if sei != ISE_NULL { self.own.id_hash(sei) } else { HT_NULL };
            self.own.push_hash(h);
            self.own.push_node(nn::SELF_, 0);
            self.own.push_node(nn::ITEM, 2);
        } else { self.own.push_node(nn::SELF_, 0) }
        let v = self.update_list(args, &mut |c, t| { c.own.push_tree(t); n += 1; TREE_NULL });
        self.own.free_tree(v);
        self.own.push_list(n);
        if catch == TREE_NULL { self.own.push_node(nn::APPLY, 2) } else {
            self.own.push_tree(catch);
            self.own.push_node(nn::APPLY, 3);
        }
        self.own.set_info(self.data.text_index);
        self.own.set_attr(1, false);
        self.own.pop_tree()
    }

    fn p3xa_construct(&mut self, node: TreeIndex, type_: RecordSEIndex, init: bool) {
        let mut c_type: CSEIndex = type_;
        let s2 = self.own.son(node, 2);
        let v = self.p3_match_fields(type_, s2, init, true);
        self.own.set_son(node, 2, v);
        let attr = self.p3_r_attr();
        self.p3_r_pop();
        if self.own.rec_link_tag(type_) != 0 { // linked
            self.own.set_tn_name(node, nn::UNION);
            let lt = self.own.rec_link_type(type_);
            c_type = self.p3_variant_union_type(lt);
        } else {
            self.own.set_tn_name(node, nn::CONSTRUCT);
            if self.own.rec_variant(type_) {
                let t = self.own.list_tail(self.own.son(node, 2));
                if t != TREE_NULL { c_type = self.p3_discriminated_type(type_, t) }
            }
        }
        self.own.set_tn_info(node, c_type);
        self.p3_r_push(c_type, attr);
    }

    fn p3xa_row_cons(&mut self, node: TreeIndex, a_type: CSEIndex) {
        let component_type: SEIndex = self.own.arr_component_type(a_type);
        let i_type = self.own.under_type(self.own.arr_index_type(a_type));
        let ct = self.own.under_type(component_type);
        let c_type = self.p3_target_type(ct);
        let mut attr = FULL_ATTR;
        let mut exit_np = np_use::NONE;

        let s2 = self.own.son(node, 2);
        let keyed = self.p3xa_keyed_list(s2) || (s2 == TREE_NULL && {
            let tt = self.p3_target_type(i_type);
            self.own.type_form(tt) == tc::ENUMERATED
        });
        if keyed {
            let key_type = self.p3_target_type(i_type);
            if self.own.cons_tag(key_type) == tc::ENUMERATED {
                let v_ctx = self.own.enum_value_ctx(key_type);
                let (first, last) = self.p3_span(i_type);
                if first != NULL_SE_TOKEN && last != NULL_SE_TOKEN
                    && self.copier_token_value(v_ctx, first) <= self.copier_token_value(v_ctx, last) {
                    let i = Cell::new(NULL_SE_TOKEN);
                    let hti = Cell::new(HT_NULL);
                    let n = self.p3_arrange_keys(
                        s2,
                        &mut |c| {
                            if i.get() == last { hti.set(HT_NULL) } else {
                                let next = if i.get() == NULL_SE_TOKEN { first } else { c.copier_ctx_next(v_ctx, i.get()) };
                                i.set(next);
                                let h = c.copier_token_hash(v_ctx, next);
                                hti.set(c.p3xa_key_for_hash(h));
                            }
                            hti.get()
                        },
                        &mut |c| {
                            if c.p3_default(component_type) != default_form::NONE { TREE_NULL } else {
                                c.log_error_hti(ec::OMITTED_KEY, hti.get());
                                Link::symbol(c.data.se_anon)
                            }
                        },
                    );
                    let v = self.p3xa_pop_key_list(n);
                    self.own.set_son(node, 2, v);
                } else { self.log_error(ec::KEYS) }
            } else { self.log_error(ec::KEYS) }
        }
        let s2 = self.own.son(node, 2);
        let v = self.update_list(s2, &mut |c, t| {
            // MapValue
            let mut v = if t == TREE_NULL { c.p3_default_init(component_type) }
                else if c.own.op_name(t) == nn::VOID { c.p3xa_field_void(t) }
                else { c.p3_rhs(t, c_type) };
            let sub_attr = c.p3_r_attr();
            let type_ = c.p3_r_type();
            c.p3_r_pop();
            if v == TREE_NULL { c.p3xa_void_component(component_type) }
            if c.p3.safety == safety::CHECKED && c.own.type_form(type_) == tc::TRANSFER {
                v = c.p3_check_scope(v, type_);
            }
            exit_np = merge_np(exit_np, c.p3.phrase_np);
            attr = and(attr, sub_attr);
            v
        });
        self.own.set_son(node, 2, v);
        self.own.set_tn_name(node, nn::ROWCONS);
        self.own.set_tn_info(node, a_type);
        self.p3_r_push(a_type, attr);
        self.p3.phrase_np = exit_np;
    }

    pub fn p3_all(&mut self, node: TreeIndex, target: CSEIndex, _init: bool) {
        let t = self.own.son(node, 1);
        let l = self.own.list_length(t);
        let mut attr: Attr;
        match l {
            0 | 1 => {
                if self.own.cons_tag(target) == tc::ARRAY {
                    let component_type: SEIndex = self.own.arr_component_type(target);
                    let ct = self.own.under_type(component_type);
                    let c_type = self.p3_target_type(ct);
                    let v = if t == TREE_NULL { /* IF init THEN */ self.p3_default_init(component_type) }
                        else if self.own.op_name(t) == nn::VOID { self.p3xa_field_void(t) }
                        else { self.p3_rhs(t, c_type) };
                    self.own.set_son(node, 1, v);
                    let type_ = self.p3_r_type();
                    attr = self.p3_r_attr();
                    self.p3_r_pop();
                    if self.own.son(node, 1) == TREE_NULL { self.p3xa_void_component(component_type) }
                    if self.p3.safety == safety::CHECKED && self.own.type_form(type_) == tc::TRANSFER {
                        let s1 = self.own.son(node, 1);
                        let v = self.p3_check_scope(s1, type_);
                        self.own.set_son(node, 1, v);
                    }
                    attr.const_ = false;
                } else {
                    self.log_error_node(ec::NO_TARGET, node);
                    let s1 = self.own.son(node, 1);
                    let v = self.p3_void_exp(s1);
                    self.own.set_son(node, 1, v);
                    attr = EMPTY_ATTR;
                }
            }
            _ => {
                self.log_error_n(ec::LIST_LONG, l as i32 - 1);
                let s1 = self.own.son(node, 1);
                let v = self.update_list(s1, &mut |c, t| c.p3_void_exp(t));
                self.own.set_son(node, 1, v);
                attr = EMPTY_ATTR;
            }
        }
        self.own.set_tn_info(node, target);
        self.p3_r_push(target, attr);
    }

    fn p3xa_void_component(&mut self, type_: SEIndex) {
        if !self.p3_voidable(type_) {
            let sei = if !self.own.se_is_cons(type_) { type_ } else { self.data.se_anon };
            self.log_error_sei(ec::ELISION, sei)
        }
    }

    fn p3xa_check_inline(&mut self, node: TreeIndex, attr: Attr) -> Attr {
        let mut attr = attr;
        let s1 = self.own.son(node, 1);
        let bti = self.p3_body_for_tree(s1);
        if bti == CBT_NULL {
            self.p3.current_body.no_xfers = false;
            attr.no_xfer = false;
            attr.no_assign = false;
            self.p3.phrase_np = set_np(self.p3.phrase_np);
        } else {
            if !self.own.bb_inline(bti) {
                self.p3.current_body.no_xfers = false;
                attr.no_xfer = false;
            } else if self.own.bb_info_mark(bti) == body::INTERNAL {
                match self.own.op_name(s1) {
                    nn::DOT | nn::DOLLAR => self.log_error_tree(ec::MISUSED_INLINE, s1),
                    _ => {}
                }
                self.own.push_tree(s1);
                self.own.push_tree(Link::subtree(self.own.bb_thread(bti)));
                self.own.push_node(nn::THREAD, 2);
                self.own.set_attr(1, false);
                self.own.set_info(self.p3.current_scope);
                let v = self.own.pop_tree();
                self.own.set_son(node, 1, v);
                self.own.set_bb_thread(bti, node);
                self.own.set_shared(Link::subtree(node), true);
                self.own.set_tn_attr3(node, /* attr.noXfer AND */ attr.no_assign);
                if !self.own.bb_no_xfers(bti) {
                    self.p3.current_body.no_xfers = false;
                    attr.no_xfer = false;
                }
            } else { panic!("CheckInline: external inline body") }
            if !self.own.bb_safe(bti) {
                attr.no_assign = false;
                self.p3.phrase_np = set_np(self.p3.phrase_np);
            }
        }
        attr
    }

    pub fn p3_interface_ctx(&mut self, type_: CSEIndex, v: Link) -> CTXIndex {
        match self.own.cons_tag(type_) {
            tc::DEFINITION => self.own.def_ctx(type_),
            tc::TRANSFER => {
                let bti = self.p3_body_for_tree(v);
                if bti == CBT_NULL || self.own.xfer_mode_of(type_) != xm::PROGRAM { CTX_NULL }
                else { self.own.bb_local_ctx(bti) }
            }
            _ => CTX_NULL,
        }
    }
}
