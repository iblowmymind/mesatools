//! Pass3V: union and discriminated types, and the binding of variant
//! records (Discrimination, BindTest).

use super::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3v_init(&mut self) {
        // syms <- h: the tables are self.own
    }

    // finding union and discriminated types
    // N. B. the following two entries cannot assume well-formed type links

    pub fn p3_variant_union_type(&mut self, type_: SEIndex) -> CSEIndex {
        let r_type = self.p3v_cons_type(type_);
        if self.own.cons_tag(r_type) == tc::RECORD {
            if self.own.rec_variant(r_type) {
                let uf = self.p3v_union_field(r_type);
                let t = self.p3v_type_for_se(uf);
                self.p3v_cons_type(t)
            } else { TYPE_ANY }
        } else { TYPE_ANY }
    }

    pub fn p3_select_variant_type(&mut self, type_: SEIndex, tag: HTIndex) -> ISEIndex {
        let v_type = self.p3_variant_union_type(type_);
        let (matched, sei) = if self.own.cons_tag(v_type) == tc::UNION {
            let cc = self.own.union_case_ctx(v_type);
            self.p3_search_ctx_list(tag, cc)
        } else { (false, ISE_NULL) };
        if !matched { ISE_NULL } else { sei }
    }

    pub fn p3_sequence_field(&mut self, r_sei: RecordSEIndex) -> ISEIndex {
        let sei = self.p3v_union_field(r_sei);
        if self.own.type_form(self.own.id_type(sei)) == tc::SEQUENCE { sei } else { ISE_NULL }
    }

    // auxiliary procedures (for avoiding UnderType when potentially unsafe)

    fn p3v_union_field(&mut self, r_sei: RecordSEIndex) -> ISEIndex {
        let ctx = self.own.rec_field_ctx(r_sei);
        if self.own.ctx_tag(ctx) == ctx_tag::SIMPLE {
            let mut sei = self.own.ctx_se_list(ctx);
            while sei != ISE_NULL {
                let next = self.own.next_se(sei);
                if next == ISE_NULL { return sei }
                sei = next;
            }
        } else { // defined in another module, UnderType is safe
            let mut repeated = false;
            loop {
                let root = self.own.ctx_se_list(ctx);
                let mut sei = root;
                loop {
                    if sei == ISE_NULL { break }
                    match self.own.type_form(self.own.id_type(sei)) {
                        tc::UNION | tc::SEQUENCE => return sei,
                        _ => {}
                    }
                    sei = self.own.next_se(sei);
                    if sei == root { break }
                }
                if repeated { break }
                let fc = self.own.rec_field_ctx(r_sei);
                self.copier_copy_union(fc, closure::NONE);
                repeated = true;
            }
        }
        self.data.se_anon
    }

    fn p3v_resolve_id(&mut self, hti: HTIndex, ctx: CTXIndex) -> ISEIndex {
        let current_ctx = self.p3_top_ctx();
        if ctx == current_ctx { self.p3_find_se(hti).0 } else {
            self.p3_pop_ctx();
            let sei = self.p3v_resolve_id(hti, ctx);
            self.p3_push_ctx(current_ctx);
            sei
        }
    }

    fn p3v_type_for_se(&mut self, sei: ISEIndex) -> SEIndex {
        if self.own.se_mark3(sei) { return self.own.id_type(sei) }
        let node: TreeIndex = self.own.id_value(sei);
        if self.own.tn_name(node) != nn::DECL { return TYPE_TYPE }
        let t = self.own.son(node, 2);
        match t.kind() {
            L::Hash(index) => { let ctx = self.own.id_ctx(sei); self.p3v_resolve_id(index, ctx) }
            L::Symbol(index) => index,
            L::Subtree(index) => self.own.tn_info(index),
            _ => TYPE_ANY,
        }
    }

    fn p3v_cons_type(&mut self, type_: SEIndex) -> CSEIndex {
        if !self.own.se_is_cons(type_) {
            if self.own.se_mark3(type_) {
                if self.own.id_type(type_) != TYPE_TYPE { TYPE_ANY } else {
                    let info = self.own.id_info(type_);
                    self.p3v_cons_type(info)
                }
            } else {
                let node: TreeIndex = self.own.id_value(type_);
                if self.own.tn_name(node) != nn::TYPEDECL { TYPE_ANY } else {
                    let s2 = self.own.son(node, 2);
                    let ctx = self.own.id_ctx(type_);
                    let t = self.p3v_resolve_tree_type(s2, ctx);
                    self.p3v_cons_type(t)
                }
            }
        } else { type_ }
    }

    fn p3v_resolve_tree_type(&mut self, t: Link, ctx: CTXIndex) -> SEIndex {
        match t.kind() {
            L::Hash(index) => self.p3v_resolve_id(index, ctx),
            L::Symbol(index) => index,
            L::Subtree(node) => {
                if self.own.tn_info(node) != SE_NULL { self.own.tn_info(node) } else {
                    match self.own.tn_name(node) {
                        nn::DISCRIM_TC => match self.own.son(node, 2).kind() {
                            L::Hash(index) => {
                                let s1 = self.own.son(node, 1);
                                let rt = self.p3v_resolve_tree_type(s1, ctx);
                                self.p3_select_variant_type(rt, index)
                            }
                            _ => panic!("ResolveTreeType: discrimTC"),
                        },
                        _ => panic!("ResolveTreeType"),
                    }
                }
            }
            _ => panic!("ResolveTreeType"),
        }
    }

    // type discrimination

    pub fn p3_discriminated_type(&mut self, base_type: CSEIndex, t: Link) -> CSEIndex {
        if t == TREE_NULL { return self.p3.implicit_record }
        match t.kind() {
            L::Subtree(node) => {
                let s1 = self.own.son(node, 1);
                match self.own.tn_name(node) {
                    nn::UNION => {
                        let mut type_ = match s1.kind() {
                            L::Symbol(index) => self.own.under_type(index),
                            _ => panic!("DiscriminatedType: union"),
                        };
                        if self.own.cons_tag(type_) == tc::RECORD {
                            let s2 = self.own.son(node, 2);
                            if self.own.rec_variant(type_) && s2 != TREE_NULL {
                                let temp = self.own.list_tail(s2);
                                if temp != TREE_NULL { type_ = self.p3_discriminated_type(type_, temp) }
                            }
                        } else { panic!("DiscriminatedType: union type") }
                        type_
                    }
                    nn::DOLLAR => self.p3_operand_type(s1),
                    nn::DOT => {
                        let ot = self.p3_operand_type(s1);
                        let sub_type = self.own.normal_type(ot);
                        if self.own.cons_tag(sub_type) == tc::REF { self.own.under_type(self.own.ref_type(sub_type)) }
                        else { panic!("DiscriminatedType: dot") }
                    }
                    nn::ASSIGNX => { let s2 = self.own.son(node, 2); self.p3_discriminated_type(base_type, s2) }
                    _ => base_type,
                }
            }
            _ => base_type,
        }
    }

    // binding of variant records

    /// Discrimination's PushCommonCtx, given the values of its frame.
    fn p3v_push_common_ctx(&mut self, copy: bool, type_: CSEIndex, base_id: HTIndex, base: Link, indirect: bool) {
        if copy || self.own.cons_tag(type_) != tc::RECORD { self.p3_push_ctx(CTX_NULL) }
        else if base_id == HT_NULL { self.p3_push_record_ctx(type_, base, indirect) }
        else { self.p3_push_ht_ctx(base_id, base, indirect) }
    }

    pub fn p3_discrimination(&mut self, node: TreeIndex, selection: Map) {
        let copy = self.own.op_name(self.own.list_head(self.own.son(node, 3))) == nn::DITEM;
        let mut type_: CSEIndex;
        let mut sub_type: CSEIndex;
        // vCtx is unassigned in Mesa on the copy path
        let mut v_ctx: CTXIndex = CTX_NULL;
        let mut base: Link;
        let mut disc_base: Link = TREE_NULL;
        let attr: Attr;
        let mut entry_np = np_use::NONE;
        let mut unreachable = false;

        let save_implicit = self.p3.implicit;
        let id_node = self.own.get_node(self.own.son(node, 1));
        let base_id = self.own.get_hash(self.own.son(id_node, 1));
        let indirect: bool;
        self.p3_seal_ref_stack();
        let s = self.own.son(id_node, 2);
        base = self.p3_exp(s, TYPE_ANY);
        self.own.set_son(id_node, 2, base);
        type_ = self.p3_r_type();
        attr = self.p3_r_attr();
        self.p3_r_pop();
        self.p3_unseal_ref_stack();
        sub_type = self.p3_canonical_type(type_);
        if sub_type != type_ {
            let s = self.own.son(id_node, 2);
            let v = self.p3_force_type(s, sub_type);
            self.own.set_son(id_node, 2, v);
        }
        type_ = self.own.normal_type(sub_type);
        self.p3.implicit = ImplicitInfo { tree: base, type_: sub_type, attr };
        self.own.set_tn_attr3(node, copy);
        if copy {
            self.p3.implicit.attr.no_xfer = true;
            self.p3.implicit.attr.no_assign = true;
            match self.own.type_form(type_) {
                tc::REF => {
                    let rt = self.own.referent_type(type_);
                    let a2 = self.own.type_form(rt) == tc::ANY;
                    self.own.set_tn_attr2(node, a2);
                    indirect = true;
                }
                tc::TRANSFER => { self.own.set_tn_attr2(node, true); indirect = false }
                _ => { self.own.set_tn_attr2(node, false); indirect = false }
            }
            if base_id != HT_NULL { self.log_error(ec::DISCRIM_FORM) }
        } else {
            let long: bool;
            if self.own.cons_tag(type_) == tc::REF {
                indirect = true;
                let (b, t) = self.p3_open_pointer(base, sub_type);
                base = b;
                type_ = t;
                sub_type = self.p3_operand_type(base);
                long = self.own.cons_tag(sub_type) == tc::LONG;
            } else {
                indirect = false;
                long = self.p3_long_path(base);
            }
            if self.p3.safety == safety::CHECKED && self.own.rc_type(type_) != ref_class::NONE {
                self.log_error_tree(ec::UNSAFE_SELECTION, base)
            }
            if self.own.cons_tag(type_) == tc::RECORD {
                base = self.p3_base_tree(base, sub_type);
                self.own.set_son(id_node, 2, base);
                let mut bind_error = false;
                if self.own.rec_variant(type_) {
                    let u_type = self.p3_variant_union_type(type_);
                    if self.own.cons_tag(u_type) == tc::UNION {
                        let tag_sei = self.own.union_tag_sei(u_type);
                        let tag_type = self.own.under_type(self.own.id_type(tag_sei));
                        v_ctx = self.own.union_case_ctx(u_type);
                        if self.own.son(node, 2) == TREE_NULL {
                            if !self.own.union_controlled(u_type) { self.log_error_tree(ec::MISSING_BINDING, base) }
                            self.p3_update_tree_attr(base);
                            entry_np = self.p3.phrase_np;
                            self.own.push_tree(base);
                            self.own.push_se(tag_sei);
                            self.own.push_node(if indirect { nn::DOT } else { nn::DOLLAR }, 2);
                            self.own.set_info(tag_type);
                            self.own.set_attr(2, long);
                            let v = self.own.pop_tree();
                            self.own.set_son(node, 2, v);
                        } else {
                            if self.own.union_controlled(u_type) {
                                let s2 = self.own.son(node, 2);
                                self.log_error_tree(ec::SPURIOUS_BINDING, s2)
                            }
                            self.p3v_push_common_ctx(copy, type_, base_id, base, indirect);
                            let tt = self.p3_target_type(tag_type);
                            let s2 = self.own.son(node, 2);
                            let v = self.p3_rhs(s2, tt);
                            self.own.set_son(node, 2, v);
                            entry_np = self.p3.phrase_np;
                            self.p3_r_pop();
                            self.p3_pop_ctx();
                        }
                    } else { self.log_error(ec::NO_ACCESS); bind_error = true }
                } else {
                    let s = self.own.son(id_node, 2);
                    self.log_error_tree(ec::NO_VARIANTS, s);
                    bind_error = true;
                }
                if bind_error { self.p3v_bind_error(node); v_ctx = CTX_NULL }
                self.own.push_tree(base);
                if indirect {
                    self.own.push_node(nn::UPARROW, 1);
                    self.own.set_attr(2, long);
                } else { self.own.push_node(nn::CAST, 1) }
                disc_base = self.own.pop_tree();
            } else {
                let s = self.own.son(id_node, 2);
                self.log_error_tree(ec::NO_VARIANTS, s);
                self.p3v_bind_error(node);
                v_ctx = CTX_NULL;
                disc_base = TREE_NULL;
            }
        }
        self.own.set_tn_attr1(node, indirect);
        let s3 = self.own.son(node, 3);
        self.scan_list(s3, &mut |c, t| {
            // BindItem
            let sub_node = c.own.get_node(t);
            let save_index = c.data.text_index;
            if c.own.tn_name(sub_node) == nn::DITEM {
                let decl_node = c.own.get_node(c.own.son(sub_node, 1));
                c.data.text_index = c.own.tn_info(decl_node);
                if unreachable { c.log_warning(ec::UNREACHABLE); unreachable = false }
                c.p3_scope(sub_node, &mut |c, t| { c.p3.phrase_np = entry_np; selection(c, t) });
                let d2 = c.own.son(decl_node, 2);
                let tft = c.p3_type_for_tree(d2);
                let decl_type = c.own.under_type(tft);
                let op = c.p3_narrowing(sub_type, decl_type);
                if !copy { c.log_error(ec::DISCRIM_FORM) }
                else if op.error { let id = c.p3_first_id(decl_node); c.log_error_sei(ec::TYPE_CLASH, id) }
                else if op.computed { c.log_error_tree(ec::MISSING_BINDING, base) }
                else if op.un_impl { c.log_warning(ec::UNIMPLEMENTED) }
                else if !(op.rt_test || op.tag_test) { unreachable = true }
                c.own.set_tn_attr1(sub_node, op.indirect);
                c.own.set_tn_attr2(sub_node, op.rt_test);
                if op.rt_test { let mt = c.p3_marked_type(decl_type); c.p3_enter_type(mt, true) }
                c.own.set_tn_attr3(sub_node, op.tag_test);
            } else {
                c.data.text_index = c.own.tn_info(sub_node);
                if copy { c.log_error(ec::DISCRIM_FORM); c.own.set_tn_attr3(node, false) }
                let s1 = c.own.son(sub_node, 1);
                let (v, v_type) = c.p3v_bind_test(s1, v_ctx);
                c.own.set_son(sub_node, 1, v);
                if v_type == TYPE_ANY { c.p3v_push_common_ctx(copy, type_, base_id, base, indirect) } else {
                    match disc_base.kind() {
                        L::Subtree(index) => c.own.set_tn_info(index, v_type),
                        _ => panic!("Discrimination: discBase"),
                    }
                    if base_id == HT_NULL { c.p3_push_record_ctx(v_type, disc_base, false) }
                    else { c.p3_push_ht_ctx(base_id, disc_base, false) }
                }
                c.p3.phrase_np = entry_np;
                let s2 = c.own.son(sub_node, 2);
                let v = selection(c, s2);
                c.own.set_son(sub_node, 2, v);
                c.p3_pop_ctx();
                c.own.set_tn_attr1(sub_node, true);
            }
            c.data.text_index = save_index;
        });
        self.p3v_push_common_ctx(copy, type_, base_id, base, indirect);
        self.p3.phrase_np = entry_np;
        let s4 = self.own.son(node, 4);
        let v = selection(self, s4);
        self.own.set_son(node, 4, v);
        self.p3_pop_ctx();
        self.p3_r_push(CSE_NULL, attr);
        self.p3.implicit = save_implicit;
    }

    /// Discrimination's BindError (but for vCtx <- CTXNull, done by the caller).
    fn p3v_bind_error(&mut self, node: TreeIndex) {
        let s2 = self.own.son(node, 2);
        if s2 != TREE_NULL {
            let v = self.p3_void_exp(s2);
            self.own.set_son(node, 2, v);
        }
    }

    fn p3v_bind_test(&mut self, t: Link, v_ctx: CTXIndex) -> (Link, CSEIndex) {
        let mut mixed = false;
        let mut v_type = TYPE_ANY;
        let val = self.update_list(t, &mut |c, t| {
            // TestItem
            match t.kind() {
                L::Subtree(sub_node) => {
                    let rel_hash = if c.own.tn_name(sub_node) == nn::REL_E {
                        match c.own.son(sub_node, 2).kind() { L::Hash(index) => Some(index), _ => None }
                    } else { None };
                    match rel_hash {
                        Some(index) => {
                            let (found, i_type) = c.p3_search_ctx_list(index, v_ctx);
                            if found {
                                let u_type = c.own.under_type(i_type);
                                c.own.set_son(sub_node, 2, Link::symbol(i_type));
                                if v_type == u_type {}
                                else if v_type == TYPE_ANY { v_type = u_type }
                                else { mixed = true }
                            } else if v_ctx != CTX_NULL { c.log_error_hti(ec::UNKNOWN_VARIANT, index) }
                            let tb = c.data.type_bool;
                            c.own.set_tn_info(sub_node, tb);
                            c.own.set_tn_attr2(sub_node, false);
                            c.own.set_tn_attr1(sub_node, false);
                            t
                        }
                        None => {
                            let tb = c.data.type_bool;
                            let v = c.p3_rhs(t, tb);
                            c.p3_r_pop();
                            c.log_error_tree(ec::NON_VARIANT_LABEL, t);
                            v
                        }
                    }
                }
                _ => panic!("BindTest"),
            }
        });
        if mixed { v_type = TYPE_ANY }
        (val, v_type)
    }
}
