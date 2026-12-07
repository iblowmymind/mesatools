//! Pass3I: uninitialized variable processing, identifier look-up, keyed-list
//! matching, tree copying/binding, attribute updating, the context stack,
//! imports, record searching, restricted contexts and basing.

use super::*;
use super::super::log::ec;
use super::super::treeops::H;
use super::super::Compiler;

// uninitialized variable processing

/// RefItem.kind: {seal, rhs, lhs}.
pub mod ref_kind {
    pub const SEAL: u32 = 0;
    pub const RHS: u32 = 1;
    pub const LHS: u32 = 2;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefItem { pub kind: u32, pub sei: ISEIndex }

pub const REF_SEAL: RefItem = RefItem { kind: ref_kind::SEAL, sei: ISE_NULL };

// context stack management

/// ContextEntry.info: a single context, a group of contexts or a single
/// identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CtxInfo { List(CTXIndex), Record(RecordSEIndex), Hash(HTIndex) }

impl Default for CtxInfo { fn default() -> Self { CtxInfo::List(CTX_NULL) } }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ContextEntry {
    /// the basing expr (empty if none)
    pub base: Link,
    /// true iff basing expr is pointer
    pub indirect: bool,
    pub info: CtxInfo,
}

const CONTEXT_INCR: usize = 16;

// management of restricted contexts

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CtxRestriction { pub ctx: CTXIndex, pub list: Link }

impl Compiler {
    // uninitialized variable processing

    fn p3i_adjust_ref_stack(&mut self, n: usize) {
        let old = std::mem::take(&mut self.p3.ref_stack);
        self.p3.ref_stack = vec![RefItem::default(); n];
        for i in 0..self.p3.ref_index as usize { self.p3.ref_stack[i] = old[i] }
    }

    pub fn p3_record_mention(&mut self, sei: ISEIndex) {
        if self.data.switch('u') && (self.own.id_info(sei) == 0 && !self.own.se_mark4(sei)) {
            if self.p3.ref_index as usize >= self.p3.ref_stack.len() { let n = self.p3.ref_stack.len() + 8; self.p3i_adjust_ref_stack(n) }
            self.p3.ref_stack[self.p3.ref_index as usize] = RefItem { kind: ref_kind::RHS, sei };
            self.p3.ref_index += 1;
        } else { self.p3_bump_count(sei) }
    }

    pub fn p3_record_lhs(&mut self, sei: ISEIndex) {
        // an appearance of sei in a catchphrase can cause idInfo to be non-zero
        // here when it was 0 when the lhs was entered on the refStack!
        // (Mesa: <<syms.seb[sei].idInfo = 0 AND>> is commented out)
        if self.data.switch('u') && !self.own.se_mark4(sei) {
            let key = RefItem { kind: ref_kind::RHS, sei };
            for i in (0..self.p3.ref_index as usize).rev() {
                let item = self.p3.ref_stack[i];
                if item == key { self.p3.ref_stack[i].kind = ref_kind::LHS; break }
                if item == REF_SEAL { break }
                // note absense of error if you don't find it, as it might not be there
            }
        }
    }

    pub fn p3_seal_ref_stack(&mut self) {
        if self.p3.ref_index as usize >= self.p3.ref_stack.len() { let n = self.p3.ref_stack.len() + 8; self.p3i_adjust_ref_stack(n) }
        self.p3.ref_stack[self.p3.ref_index as usize] = REF_SEAL;
        self.p3.ref_index += 1;
    }

    pub fn p3_unseal_ref_stack(&mut self) {
        self.p3_clear_ref_stack();
        self.p3.ref_index -= 1;
        if self.p3.ref_stack[self.p3.ref_index as usize] != REF_SEAL { panic!("UnsealRefStack: no seal") }
    }

    pub fn p3_clear_ref_stack(&mut self) {
        let mut i = self.p3.ref_index as usize;
        while i > 0 {
            i -= 1;
            let item = self.p3.ref_stack[i];
            if item == REF_SEAL { break }
            let sei = item.sei;
            if item.kind == ref_kind::RHS
                && !self.p3i_constant_init(sei)
                && (!self.data.interface || self.own.ctx_level(self.own.id_ctx(sei)) != LG) {
                self.log_warning_sei(ec::UNINITIALIZED, sei)
            }
            self.p3_bump_count(sei);
            self.p3.ref_index -= 1;
        }
        if self.p3.ref_stack.len() > 16 && self.p3.ref_index <= 16 { self.p3i_adjust_ref_stack(16) }
    }

    fn p3i_constant_init(&mut self, sei: ISEIndex) -> bool {
        if self.own.id_constant(sei) { return true }
        let node: TreeIndex = self.own.id_value(sei);
        self.own.id_immutable(sei) && node != 0 && self.own.op_name(self.own.son(node, 3)) == nn::BODY
    }

    // type table management

    pub fn p3_enter_type(&mut self, _type_: SEIndex, _canonical: bool) {
        panic!("EnterType")
    }

    #[allow(dead_code)]
    fn p3i_complete_rc_type(&mut self, type_: SEIndex) {
        let sub_type = self.own.under_type(self.own.type_root(type_));
        if self.own.rc_type(sub_type) != ref_class::NONE { panic!("CompleteRCType") }
    }

    pub fn p3_enter_composite(&mut self, _type_: CSEIndex, _t: Link, _init: bool) {
        panic!("EnterComposite")
    }

    /// guarantee that union is copied
    fn p3i_enter_discriminator(&mut self, t: Link) {
        let ot = self.p3_operand_type(t);
        let ty = self.p3i_opened_type(ot);
        self.p3_variant_union_type(ty);
    }

    fn p3i_enter_tags(&mut self, type_: SEIndex) {
        let u = self.own.under_type(type_);
        let mut sub_type = self.p3i_opened_type(u);
        loop {
            let next = self.own.under_type(self.own.type_link(sub_type));
            if next == SE_NULL { break }
            self.p3_variant_union_type(next); // guarantee that union is copied
            sub_type = next;
        }
    }

    // identifier look-up

    pub fn p3_id(&mut self, hti: HTIndex) -> Link {
        let mut val: Link;
        let mut type_: CSEIndex;
        let mut attr = VOID_ATTR;
        let (sei, base_v, indirect) = self.p3_find_se(hti);
        if sei != ISE_NULL {
            if base_v == TREE_NULL { self.p3_record_mention(sei) } else { self.p3_bump_count(sei) }
            if !self.own.se_mark3(sei) { self.p3i_resolve_id_type(sei) }
            val = Link::symbol(sei);
            type_ = self.own.under_type(self.own.id_type(sei));
            let ctx = self.own.id_ctx(sei);
            match self.own.ctx_tag(ctx) {
                ctx_tag::INCLUDED => {
                    attr.const_ = self.own.constant_id(sei);
                    if base_v == TREE_NULL && (!attr.const_ || !self.p3i_interface_const(sei)) {
                        self.log_error_sei(ec::NOT_IMPORTED, sei)
                    }
                }
                ctx_tag::IMPORTED => {
                    if !self.data.interface && self.own.type_form(self.own.normal_type(type_)) == tc::REF {
                        (val, type_) = self.p3i_de_ref(val, type_, false);
                    }
                    attr.const_ = false;
                }
                _ => {
                    if !self.p3i_const_resolved(sei) { self.p3i_resolve_id_value(sei) }
                    attr.const_ = self.own.id_constant(sei);
                }
            }
            if base_v == TREE_NULL {
                if ctx == self.p3.current_body.arg_ctx { self.p3.phrase_np = np_use::REF }
                if self.own.ctx_level(ctx) == LZ && !attr.const_ {
                    if !(standard_context(ctx) || ctx == self.data.module_ctx) {
                        self.log_error_sei(ec::MISSING_BASE, sei)
                    }
                }
            } else if !attr.const_ && self.own.ctx_tag(ctx) != ctx_tag::IMPORTED {
                let a = self.p3_update_tree_attr(base_v);
                attr = and(a, attr);
                let c = self.p3_copy_tree(base_v);
                self.own.push_tree(c);
                self.own.push_tree(val);
                if indirect {
                    self.own.push_node(nn::DOT, 2);
                    let ot = self.p3_operand_type(base_v);
                    let long = self.own.type_tag(ot) == tc::LONG;
                    self.own.set_attr(2, long);
                } else {
                    self.own.push_node(nn::DOLLAR, 2);
                    let lp = self.p3_long_path(base_v);
                    self.own.set_attr(2, lp);
                }
                self.own.set_info(type_);
                val = self.own.pop_tree();
            }
            if self.p3i_var_type(type_) { // imported ones already dereferenced
                (val, type_) = self.p3i_de_ref(val, type_, true);
            }
            if self.own.id_extended(sei) { let a = self.p3i_update_extension(sei); attr = and(a, attr) }
        } else {
            let a = self.p3_update_tree_attr(base_v);
            attr = and(a, attr);
            type_ = self.p3_operand_type(base_v);
            if indirect {
                let c = self.p3_copy_tree(base_v);
                (val, type_) = self.p3i_de_ref(c, type_, false);
            } else { val = self.p3_copy_tree(base_v) }
        }
        self.p3_r_push(type_, attr);
        val
    }

    fn p3i_de_ref(&mut self, t: Link, type_: CSEIndex, var: bool) -> (Link, CSEIndex) {
        let r_type = self.own.referent_type(type_);
        self.own.push_tree(t);
        self.own.push_node(nn::UPARROW, 1);
        self.own.set_info(r_type);
        let long = self.own.type_tag(type_) == tc::LONG;
        self.own.set_attr(2, long);
        self.own.set_attr(3, var);
        (self.own.pop_tree(), r_type)
    }

    fn p3i_update_extension(&mut self, sei: ISEIndex) -> Attr {
        let (tag, t) = self.own.find_extension(sei);
        if tag != ext_type::VALUE { FULL_ATTR } else {
            let mut attr = self.p3_update_tree_attr(t);
            attr.const_ = true;
            attr
        }
    }

    pub fn p3_field_id(&mut self, hti: HTIndex, type_: RecordSEIndex) -> (u32, ISEIndex) {
        let (n, sei) = self.p3i_search_record(hti, type_);
        if n != 0 {
            if !self.own.se_mark3(sei) { self.p3i_resolve_id_type(sei) }
            if !self.p3i_const_resolved(sei) { self.p3i_resolve_id_value(sei) }
            self.p3_bump_count(sei);
        }
        (n, sei)
    }

    pub fn p3_interface_id(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) {
        let (found, sei) = self.p3_search_ctx_list(hti, ctx);
        if found {
            match self.own.ctx_tag(self.own.id_ctx(sei)) {
                ctx_tag::IMPORTED => {}
                ctx_tag::INCLUDED => {
                    if !self.own.constant_id(sei) || !self.p3i_interface_const(sei) { self.log_error_sei(ec::NOT_IMPORTED, sei) }
                }
                _ => {
                    if !self.own.se_mark3(sei) { self.p3i_resolve_id_type(sei) }
                    if !self.p3i_const_resolved(sei) { self.p3i_resolve_id_value(sei) }
                }
            }
            self.p3_bump_count(sei);
        }
        (found, sei)
    }

    pub fn p3_cluster_id(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) {
        let (found, sei) = match self.own.ctx_tag(ctx) {
            ctx_tag::SIMPLE => self.p3_search_ctx_list(hti, ctx),
            ctx_tag::INCLUDED => {
                let mdi = self.own.ctx_module(ctx);
                if self.own.md_default_import(mdi) == CTX_NULL { // avoid creating spurious principal imports
                    if self.p3_search_ctx_list(hti, ctx).0 {
                        let di = self.p3i_default_import(ctx, false);
                        self.p3_search_ctx_list(hti, di)
                    } else { (false, ISE_NULL) }
                } else {
                    let di = self.own.md_default_import(mdi);
                    self.p3_search_ctx_list(hti, di)
                }
            }
            _ => (false, ISE_NULL),
        };
        if found {
            if !self.own.se_mark3(sei) { self.p3i_resolve_id_type(sei) }
            self.p3_bump_count(sei);
        }
        (found, sei)
    }

    // service routines for above

    fn p3i_interface_const(&self, sei: ISEIndex) -> bool {
        !matches!(self.own.link_mode(sei), linkage::VAL | linkage::REF)
    }

    fn p3i_const_resolved(&self, sei: ISEIndex) -> bool {
        let s = &self.own;
        (s.se_mark4(sei) || s.id_value(sei) == 0) || !s.id_immutable(sei)
            || (s.id_constant(sei) && !self.p3i_root_type(sei))
    }

    fn p3i_var_type(&self, type_: CSEIndex) -> bool {
        let sub_type = self.own.normal_type(type_);
        self.own.cons_tag(sub_type) == tc::REF && self.own.ref_var(sub_type)
    }

    fn p3i_root_type(&self, sei: ISEIndex) -> bool {
        self.own.id_type(sei) == TYPE_TYPE && self.own.type_link(sei) == SE_NULL
    }

    fn p3i_resolve_id_type(&mut self, sei: ISEIndex) {
        let decl_node: TreeIndex = self.own.id_value(sei);
        if self.own.tn_attr3(decl_node) != MARK { self.p3_resolve_type(sei) }
    }

    fn p3i_resolve_id_value(&mut self, sei: ISEIndex) {
        let decl_node: TreeIndex = self.own.id_value(sei);
        if self.own.se_mark3(sei) && self.own.tn_attr2(decl_node) != MARK { self.p3_resolve_value(sei) }
    }

    pub fn p3_bump_count(&mut self, sei: ISEIndex) {
        let s = &mut self.own;
        if s.id_type(sei) != TYPE_TYPE
            && (!s.se_mark4(sei) || (s.ctx_tag(s.id_ctx(sei)) == ctx_tag::IMPORTED && !s.id_constant(sei))) {
            let n = s.id_info(sei).wrapping_add(1);
            s.set_id_info(sei, n);
        }
    }

    // keyed-list matching

    pub fn p3_complete_record(&mut self, r_sei: RecordSEIndex, depth: u32) {
        let ctx = self.own.rec_field_ctx(r_sei);
        match self.own.ctx_tag(ctx) {
            ctx_tag::SIMPLE => {}
            ctx_tag::INCLUDED => if self.own.ctx_level(ctx) == LZ { self.copier_complete_context(ctx, depth) },
            _ => {}
        }
    }

    pub fn p3_arrange_keys(
        &mut self,
        exp_list: Link,
        next_key: &mut dyn FnMut(&mut Compiler) -> HTIndex,
        omitted_value: &mut dyn FnMut(&mut Compiler) -> Link,
    ) -> u32 {
        // a: the (key, val) pairs; a key is cleared to HTNull when it is used
        let mut n = self.own.list_length(exp_list) as usize;
        let mut n_items = 0;
        let mut a: Vec<(HTIndex, Link)> = Vec::with_capacity(n);
        let mut duplicate = false;
        let exp_list = self.update_list(exp_list, &mut |c, t| {
            let node = c.own.get_node(t);
            let hti = c.own.get_hash(c.own.son(node, 1));
            if a.iter().any(|p| p.0 == hti) { duplicate = true; t }
            else {
                a.push((hti, c.own.son(node, 2)));
                c.own.set_son(node, 2, TREE_NULL);
                c.own.free_tree(t)
            }
        });
        n = a.len();
        let mut m = n;
        loop {
            let key = next_key(self);
            if key == HT_NULL { break }
            match (0..n).find(|&i| key == a[i].0) {
                Some(i) => { self.own.push_tree(a[i].1); a[i].0 = HT_NULL; m -= 1 }
                None => { let v = omitted_value(self); self.own.push_tree(v) }
            }
            n_items += 1;
        }
        if duplicate {
            self.scan_list(exp_list, &mut |c, t| {
                if t != TREE_NULL {
                    let node = c.own.get_node(t);
                    c.log_error_tree(ec::DUPLICATE_KEY, c.own.son(node, 1));
                    let v = c.p3_void_exp(c.own.son(node, 2));
                    c.own.set_son(node, 2, v);
                }
            });
        }
        if m != 0 {
            for i in 0..n {
                if a[i].0 != HT_NULL {
                    self.log_error_hti(ec::UNKNOWN_KEY, a[i].0);
                    let v = self.p3_void_exp(a[i].1);
                    self.own.free_tree(v);
                }
            }
        }
        self.own.free_tree(exp_list);
        n_items
    }

    // service routines for copying/mapping list structure

    pub fn p3_bind_tree(&mut self, t: Link, binding: &mut dyn FnMut(&mut Compiler, ISEIndex) -> Link) -> Link {
        self.p3i_map_tree(t, binding)
    }

    fn p3i_map_tree(&mut self, t: Link, binding: &mut dyn FnMut(&mut Compiler, ISEIndex) -> Link) -> Link {
        if t == TREE_NULL { return TREE_NULL }
        match t.kind() {
            L::Symbol(index) => binding(self, index),
            L::Subtree(node) => {
                if self.own.tn_shared(node) {
                    match self.own.tn_name(node) {
                        nn::CALL | nn::CALLX => self.p3i_map_threaded_tree(t, binding),
                        _ => t,
                    }
                } else {
                    self.copy_tree(H::Own, t, &mut |c, s| c.p3i_map_tree(s, &mut *binding))
                }
            }
            _ => t,
        }
    }

    fn p3i_map_thread(&mut self, t: Link, binding: &mut dyn FnMut(&mut Compiler, ISEIndex) -> Link) -> Link {
        if self.own.op_name(t) == nn::THREAD {
            let node = self.own.get_node(t);
            let v1 = self.p3i_map_tree(self.own.son(node, 1), binding);
            self.own.push_tree(v1);
            self.own.push_tree(TREE_NULL);
            self.own.push_node(nn::THREAD, 2);
            self.own.set_attr(1, false);
            self.own.set_info(self.p3.current_scope);
            self.own.pop_tree()
        } else { self.p3i_map_tree(t, binding) }
    }

    fn p3i_map_threaded_tree(&mut self, t: Link, binding: &mut dyn FnMut(&mut Compiler, ISEIndex) -> Link) -> Link {
        let s_thread = self.own.get_node(self.own.nth_son(t, 1));
        let v = self.copy_tree(H::Own, t, &mut |c, s| c.p3i_map_thread(s, &mut *binding));
        let d_thread = self.own.get_node(self.own.nth_son(v, 1));
        let s2 = self.own.son(s_thread, 2);
        self.own.set_son(d_thread, 2, s2);
        self.own.set_son(s_thread, 2, v);
        self.own.set_shared(v, true);
        v
    }

    /// CopyTree: BindTree with IdentityBinding.
    pub fn p3_copy_tree(&mut self, t: Link) -> Link {
        self.p3_bind_tree(t, &mut |_, sei| Link::symbol(sei))
    }

    // attribute completion/updating

    fn p3i_enter_ref_lits(&mut self, node: TreeIndex) {
        if node == 0 { return }
        let (a2, a3) = (self.own.tn_attr2(node), self.own.tn_attr3(node));
        match self.own.tn_name(node) {
            nn::ASSIGN | nn::ASSIGNX => if a2 && a3 { panic!("EnterRefLits: assign") },
            nn::NEW => if a3 { panic!("EnterRefLits: new") },
            nn::DITEM => {
                let n1 = self.own.get_node(self.own.son(node, 1));
                let sei = self.p3_first_id(n1);
                self.p3i_update_narrowing(self.own.id_type(sei), a2, a3);
            }
            nn::NARROW => {
                if self.own.rc_type(self.own.tn_info(node)) == ref_class::SIMPLE { panic!("EnterRefLits: narrow") }
                self.p3i_update_narrowing(self.own.tn_info(node), a2, a3);
            }
            nn::ISTYPE => {
                let ty = self.p3_type_for_tree(self.own.son(node, 2));
                self.p3i_update_narrowing(ty, a2, a3);
            }
            nn::ATOM => panic!("EnterRefLits: atom"),
            nn::BIND | nn::BINDX => {
                if !a3 { let t = self.own.nth_son(self.own.son(node, 1), 2); self.p3i_enter_discriminator(t) }
            }
            _ => {}
        }
    }

    fn p3i_update_narrowing(&mut self, type_: SEIndex, rt_test: bool, tag_test: bool) {
        if rt_test { panic!("UpdateNarrowing") }
        if tag_test { self.p3i_enter_tags(type_) }
    }

    /// traverses the tree, incrementing reference counts for ids
    pub fn p3_update_tree_attr(&mut self, t: Link) -> Attr {
        let mut attr = FULL_ATTR;
        self.p3.phrase_np = np_use::NONE;
        self.p3i_update_attr(t, &mut attr);
        attr.const_ = false;
        attr
    }

    fn p3i_update_attr(&mut self, t: Link, attr: &mut Attr) {
        match t.kind() {
            L::Symbol(index) => {
                if self.own.id_ctx(index) == self.p3.current_body.arg_ctx {
                    self.p3.phrase_np = merge_np(self.p3.phrase_np, np_use::REF);
                }
                self.p3_bump_count(index);
            }
            L::Subtree(node) => {
                self.scan_sons(t, &mut |c, s| c.p3i_update_attr(s, &mut *attr));
                self.p3i_enter_ref_lits(node);
                match self.own.tn_name(node) {
                    nn::ASSIGN | nn::ASSIGNX => {
                        attr.no_assign = false;
                        self.p3.phrase_np = merge_np(self.p3.phrase_np, np_use::SET);
                    }
                    n if (nn::CALL..=nn::JOIN).contains(&n) || (nn::CALLX..=nn::JOINX).contains(&n) => { // conservative
                        self.p3.current_body.no_xfers = false;
                        attr.no_xfer = false;
                        attr.no_assign = false;
                        self.p3.phrase_np = merge_np(self.p3.phrase_np, np_use::SET);
                    }
                    nn::NEW => { self.p3.current_body.no_xfers = false; attr.no_xfer = false }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    // context stack management

    fn p3i_expand_stack(&mut self) {
        let n = self.p3.ctx_stack.len() + CONTEXT_INCR;
        self.p3.ctx_stack.resize(n, ContextEntry::default());
    }

    pub fn p3_push_ctx(&mut self, ctx: CTXIndex) {
        self.p3.ctx_index += 1;
        if self.p3.ctx_index as usize >= self.p3.ctx_stack.len() { self.p3i_expand_stack() }
        self.p3.ctx_stack[self.p3.ctx_index as usize] = ContextEntry { base: TREE_NULL, indirect: false, info: CtxInfo::List(ctx) };
    }

    #[allow(dead_code)]
    fn p3i_set_ctx_base(&mut self, base: Link, indirect: bool) {
        let e = &mut self.p3.ctx_stack[self.p3.ctx_index as usize];
        e.base = base;
        e.indirect = indirect;
    }

    pub fn p3_push_record_ctx(&mut self, r_sei: RecordSEIndex, base: Link, indirect: bool) {
        self.p3.ctx_index += 1;
        if self.p3.ctx_index as usize >= self.p3.ctx_stack.len() { self.p3i_expand_stack() }
        self.p3.ctx_stack[self.p3.ctx_index as usize] = ContextEntry { base, indirect, info: CtxInfo::Record(r_sei) };
    }

    pub fn p3_update_record_ctx(&mut self, type_: RecordSEIndex) {
        match &mut self.p3.ctx_stack[self.p3.ctx_index as usize].info {
            CtxInfo::Record(r_sei) => *r_sei = type_,
            _ => panic!("UpdateRecordCtx"),
        }
    }

    pub fn p3_push_ht_ctx(&mut self, hti: HTIndex, base: Link, indirect: bool) {
        self.p3.ctx_index += 1;
        if self.p3.ctx_index as usize >= self.p3.ctx_stack.len() { self.p3i_expand_stack() }
        self.p3.ctx_stack[self.p3.ctx_index as usize] = ContextEntry { base, indirect, info: CtxInfo::Hash(hti) };
    }

    pub fn p3_pop_ctx(&mut self) { self.p3.ctx_index -= 1 }

    pub fn p3_top_ctx(&mut self) -> CTXIndex {
        match self.p3.ctx_stack[self.p3.ctx_index as usize].info {
            CtxInfo::List(ctx) => ctx,
            _ => panic!("TopCtx"),
        }
    }

    // primary lookup

    pub fn p3_find_se(&mut self, hti: HTIndex) -> (ISEIndex, Link, bool) {
        let mut i = self.p3.ctx_index;
        while i >= 0 {
            let found_sei = match self.p3.ctx_stack[i as usize].info {
                CtxInfo::List(ctx) => {
                    let (found, sei) = self.p3_search_ctx_list(hti, ctx);
                    if found { Some(sei) } else { None }
                }
                CtxInfo::Record(r_sei) => {
                    let (n_hits, sei) = self.p3i_search_record(hti, r_sei);
                    match n_hits {
                        1 => Some(sei),
                        0 => None,
                        _ => { // Ambiguous
                            self.log_error_hti(ec::AMBIGUOUS_ID, hti);
                            return (self.data.se_anon, TREE_NULL, false);
                        }
                    }
                }
                CtxInfo::Hash(ctx_hti) => if hti == ctx_hti { Some(ISE_NULL) } else { None },
            };
            if let Some(sei) = found_sei {
                let e = self.p3.ctx_stack[i as usize];
                return (sei, e.base, e.indirect);
            }
            i -= 1;
        }
        if hti != HT_NULL { self.log_error_hti(ec::UNKNOWN_ID, hti) }
        (self.data.se_anon, TREE_NULL, false)
    }

    pub fn p3_search_ctx_list(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) {
        if ctx == CTX_NULL { return (false, ISE_NULL) }
        let found: bool;
        let mut sei: ISEIndex;
        match self.own.ctx_tag(ctx) {
            ctx_tag::INCLUDED => {
                if self.own.ctx_restricted(ctx) {
                    sei = self.p3i_search_restricted_ctx(hti, ctx);
                    found = sei != ISE_NULL;
                } else {
                    sei = self.own.search_context(hti, ctx);
                    if sei != ISE_NULL { found = true }
                    else if !self.own.ctx_closed(ctx) && !self.own.ctx_reset(ctx) {
                        (found, sei) = self.copier_search_file_ctx(hti, ctx);
                    } else { found = false }
                }
                if found && !self.own.id_public(sei) && !self.p3_shared(ctx) && sei != self.data.se_anon {
                    self.log_error_hti(ec::NO_ACCESS, hti)
                }
            }
            ctx_tag::IMPORTED => {
                let i_ctx = self.own.ctx_include_link(ctx);
                sei = self.own.search_context(hti, ctx);
                if sei != ISE_NULL {
                    found = !self.own.ctx_restricted(i_ctx) || self.p3i_check_restricted_ctx(hti, i_ctx) != ISE_NULL;
                } else {
                    (found, sei) = self.p3_search_ctx_list(hti, i_ctx);
                    if found && sei != self.data.se_anon {
                        match self.own.link_mode(sei) {
                            linkage::VAL => { self.p3i_move_se(sei, ctx); self.p3i_import_se(sei, ctx) }
                            linkage::REF => {
                                self.p3i_move_se(sei, ctx);
                                if !self.data.interface && !self.p3i_var_type(self.own.under_type(self.own.id_type(sei))) {
                                    let c_type = self.own.id_type(sei);
                                    let read_only = self.own.id_immutable(sei);
                                    let r = self.p3_make_ref_type(c_type, TYPE_ANY, read_only, false, false);
                                    let l = self.p3_make_long_type(r, TYPE_ANY);
                                    self.own.set_id_type(sei, l);
                                    self.own.set_id_immutable(sei, true);
                                }
                                self.p3i_import_se(sei, ctx);
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => { sei = self.own.search_context(hti, ctx); found = sei != ISE_NULL }
        }
        (found, sei)
    }

    fn p3i_move_se(&mut self, sei: ISEIndex, ctx: CTXIndex) {
        self.copier_delink(sei);
        self.own.set_id_ctx(sei, ctx);
        let head = self.own.ctx_se_list(ctx);
        self.own.set_se_link(sei, head);
        self.own.set_ctx_se_list(ctx, sei);
    }

    // import handling

    pub fn p3_main_included_ctx(&mut self, mdi: MDIndex) -> CTXIndex {
        let mut ctx = self.own.md_ctx(mdi);
        while ctx != CTX_NULL {
            if self.own.ctx_level(ctx) == LG { break }
            ctx = self.own.ctx_chain(ctx);
        }
        ctx
    }

    fn p3i_default_import(&mut self, i_ctx: CTXIndex, new: bool) -> CTXIndex {
        let mdi = self.own.ctx_module(i_ctx);
        if self.own.md_default_import(mdi) == CTX_NULL { self.p3_set_default_import(i_ctx, new) }
        self.own.md_default_import(mdi)
    }

    fn p3i_import_tree(&mut self, t: Link, import_ctx: CTXIndex) -> Link {
        let i_ctx = match self.own.ctx_tag(import_ctx) {
            ctx_tag::IMPORTED => self.own.ctx_include_link(import_ctx),
            _ => panic!("ImportTree"),
        };
        self.p3i_update_binding(t, import_ctx, i_ctx)
    }

    /// ImportTree.UpdateBinding.
    fn p3i_update_binding(&mut self, t: Link, import_ctx: CTXIndex, i_ctx: CTXIndex) -> Link {
        match t.kind() {
            L::Symbol(old_sei) => {
                let old_ctx = self.own.id_ctx(old_sei);
                let new_sei = match self.own.ctx_tag(old_ctx) {
                    ctx_tag::INCLUDED => {
                        if self.own.ctx_level(old_ctx) != LG || self.p3i_interface_const(old_sei) { old_sei } else {
                            let mdi = self.own.ctx_module(old_ctx);
                            let save_restricted = self.own.ctx_restricted(old_ctx);
                            let save_shared = self.own.md_shared(mdi);
                            self.own.set_ctx_restricted(old_ctx, false);
                            self.own.set_md_shared(mdi, true);
                            let target_ctx = if old_ctx == i_ctx { import_ctx } else { self.p3i_default_import(old_ctx, true) };
                            let n = self.p3_search_ctx_list(self.own.id_hash(old_sei), target_ctx).1;
                            self.own.set_md_shared(mdi, save_shared);
                            self.own.set_ctx_restricted(old_ctx, save_restricted);
                            n
                        }
                    }
                    _ => old_sei,
                };
                let mut v = Link::symbol(new_sei);
                if !self.data.interface && self.own.ctx_tag(self.own.id_ctx(new_sei)) == ctx_tag::IMPORTED {
                    let type_ = self.own.under_type(self.own.id_type(new_sei));
                    let n_type = self.own.normal_type(type_);
                    if self.own.cons_tag(n_type) == tc::REF && !self.own.ref_var(n_type) {
                        v = self.p3i_de_ref(v, n_type, false).0;
                    }
                }
                self.p3_bump_count(new_sei);
                v
            }
            L::Subtree(node) => {
                self.p3i_enter_ref_lits(node);
                self.update_leaves(t, &mut |c, s| c.p3i_update_binding(s, import_ctx, i_ctx))
            }
            _ => t,
        }
    }

    fn p3i_import_ctx(&mut self, ctx: CTXIndex, import_ctx: CTXIndex) {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL { self.p3i_import_se(sei, import_ctx); sei = self.own.next_se(sei) }
    }

    fn p3i_import_se(&mut self, sei: ISEIndex, import_ctx: CTXIndex) {
        let type_ = self.own.under_type(self.own.id_type(sei));
        if self.own.cons_tag(type_) == tc::TRANSFER {
            let c_in = self.own.arg_ctx(self.own.xfer_type_in(type_));
            self.p3i_import_ctx(c_in, import_ctx);
            let c_out = self.own.arg_ctx(self.own.xfer_type_out(type_));
            self.p3i_import_ctx(c_out, import_ctx);
        }
        if self.own.id_extended(sei) {
            let (tag, t) = self.own.find_extension(sei);
            let v = self.p3i_import_tree(t, import_ctx);
            self.own.enter_extension(sei, tag, v);
        }
    }

    // searching records

    fn p3i_search_record_segment(&mut self, hti: HTIndex, r_sei: RecordSEIndex, suffixed: bool) -> (u32, ISEIndex) {
        let (found, mut sei) = self.p3_search_ctx_list(hti, self.own.rec_field_ctx(r_sei));
        let mut n_hits = if found { 1 } else { 0 };
        if self.own.rec_variant(r_sei) {
            let t_sei = self.p3_variant_union_type(r_sei);
            match self.own.cons_tag(t_sei) {
                tc::UNION => {
                    let controlled = self.own.union_controlled(t_sei);
                    if !suffixed && !controlled && self.own.union_overlaid(t_sei) {
                        let (n, m) = self.p3i_search_overlays(hti, self.own.union_case_ctx(t_sei));
                        if !found { sei = m }
                        n_hits += n;
                    }
                    let tag_sei = self.own.union_tag_sei(t_sei);
                    if controlled && self.own.id_hash(tag_sei) == hti { sei = tag_sei; n_hits += 1 }
                }
                tc::SEQUENCE => {
                    let tag_sei = self.own.seq_tag_sei(t_sei);
                    if self.own.seq_controlled(t_sei) && self.own.id_hash(tag_sei) == hti { sei = tag_sei; n_hits += 1 }
                }
                _ => {}
            }
        }
        (n_hits, sei)
    }

    fn p3i_search_overlays(&mut self, hti: HTIndex, ctx: CTXIndex) -> (u32, ISEIndex) {
        if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED { self.copier_complete_context(ctx, closure::UNIT) }
        let mut n_hits = 0;
        let mut sei = ISE_NULL;
        let mut v_sei = self.own.first_ctx_se(ctx);
        while v_sei != ISE_NULL {
            if self.own.id_public(v_sei) || self.p3_shared(ctx) {
                let r_sei: SEIndex = self.own.id_info(v_sei);
                if self.own.se_is_cons(r_sei) {
                    match self.own.cons_tag(r_sei) {
                        tc::RECORD => {
                            let (n, m) = self.p3i_search_record_segment(hti, r_sei, false);
                            if n_hits == 0 { sei = m }
                            n_hits += n;
                        }
                        _ => panic!("SearchOverlays"),
                    }
                }
            }
            v_sei = self.own.next_se(v_sei);
        }
        (n_hits, sei)
    }

    fn p3i_search_record(&mut self, hti: HTIndex, type_: RecordSEIndex) -> (u32, ISEIndex) {
        let mut r_sei = type_;
        let mut suffixed = false;
        while r_sei != RECORD_SE_NULL {
            let (n_hits, sei) = self.p3i_search_record_segment(hti, r_sei, suffixed);
            if n_hits != 0 { return (n_hits, sei) }
            r_sei = if self.own.rec_linked(r_sei) { self.own.under_type(self.own.rec_link_type(r_sei)) } else { RECORD_SE_NULL };
            suffixed = true;
        }
        (0, ISE_NULL)
    }

    // management of restricted contexts

    pub fn p3_shared(&mut self, ctx: CTXIndex) -> bool {
        match self.own.ctx_tag(ctx) {
            ctx_tag::INCLUDED => self.own.md_shared(self.own.ctx_module(ctx)),
            ctx_tag::IMPORTED => { let i = self.own.ctx_include_link(ctx); self.p3_shared(i) }
            _ => true,
        }
    }

    fn p3i_ctx_hash(&self, ctx: CTXIndex) -> usize {
        ((ctx / SIZE_CTX_INCLUDED) as usize) % self.p3.ctx_id_table.len()
    }

    pub fn p3_make_id_table(&mut self, n_id_lists: u32) {
        self.p3.ctx_id_table = vec![CtxRestriction { ctx: CTX_NULL, list: TREE_NULL }; n_id_lists as usize];
    }

    pub fn p3_enter_id_list(&mut self, ctx: CTXIndex, list: Link) {
        let mut i = self.p3i_ctx_hash(ctx);
        loop {
            if self.p3.ctx_id_table[i].ctx == CTX_NULL { self.p3.ctx_id_table[i] = CtxRestriction { ctx, list }; break }
            i += 1;
            if i == self.p3.ctx_id_table.len() { i = 0 }
        }
    }

    fn p3i_check_restricted_ctx(&mut self, hti: HTIndex, ctx: CTXIndex) -> ISEIndex {
        let mut i = self.p3i_ctx_hash(ctx);
        loop {
            if self.p3.ctx_id_table[i].ctx == ctx { break }
            i += 1;
            if i == self.p3.ctx_id_table.len() { i = 0 }
        }
        let mut sei = ISE_NULL;
        let list = self.p3.ctx_id_table[i].list;
        self.search_list(list, &mut |c, t| {
            match t.kind() {
                L::Hash(index) => if index == hti { sei = c.data.se_anon },
                L::Symbol(index) => if c.own.id_hash(index) == hti { sei = index },
                _ => {}
            }
            sei != ISE_NULL
        });
        if sei != ISE_NULL && self.own.id_ctx(sei) == CTX_NULL { self.own.set_id_ctx(sei, ctx) }
        sei
    }

    fn p3i_search_restricted_ctx(&mut self, hti: HTIndex, ctx: CTXIndex) -> ISEIndex {
        let mut sei = self.p3i_check_restricted_ctx(hti, ctx);
        if sei != ISE_NULL && sei != self.data.se_anon && self.own.id_ctx(sei) != ctx {
            sei = self.copier_search_file_ctx(hti, ctx).1;
            self.own.set_id_public(sei, true); // second copy, access already checked
        }
        sei
    }

    fn p3i_check_directory_ids(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        self.scan_list(self.own.son(node, 3), &mut |c, t| {
            if let L::Symbol(index) = t.kind() {
                if c.own.id_ctx(index) == CTX_NULL { c.log_warning_sei(ec::UNUSED_ID, index) }
            }
        });
        self.data.text_index = save_index;
    }

    pub fn p3_check_disjoint(&mut self, ctx1: CTXIndex, ctx2: CTXIndex) {
        let save_index = self.data.text_index;
        if ctx1 != CTX_NULL && ctx2 != CTX_NULL {
            let mut sei = self.own.first_ctx_se(ctx2);
            while sei != ISE_NULL {
                let hti = self.own.id_hash(sei);
                if hti != HT_NULL && self.own.search_context(hti, ctx1) != ISE_NULL {
                    if !self.own.se_mark3(sei) {
                        self.data.text_index = self.own.tn_info(self.own.id_value(sei));
                    }
                    self.log_error_hti(ec::DUPLICATE_ID, hti);
                }
                sei = self.own.next_se(sei);
            }
        }
        self.data.text_index = save_index;
    }

    // basing management

    fn p3i_opened_type(&self, type_: CSEIndex) -> CSEIndex {
        let sub_type = self.own.normal_type(type_);
        if self.own.cons_tag(sub_type) == tc::REF { self.own.under_type(self.own.ref_type(sub_type)) } else { type_ }
    }

    pub fn p3_open_pointer(&mut self, t: Link, type_: CSEIndex) -> (Link, CSEIndex) {
        let (mut t, mut type_) = (t, type_);
        let mut r_type: CSEIndex;
        let mut n_derefs = 0;
        loop {
            let n_type = self.own.normal_type(type_);
            if self.own.cons_tag(n_type) == tc::REF {
                r_type = self.own.under_type(self.own.ref_type(n_type));
                if self.p3.safety == safety::CHECKED && !self.own.ref_counted(n_type) {
                    self.log_error_tree(ec::UNSAFE_OPERATION, t)
                }
                if self.own.type_tag(self.own.normal_type(r_type)) != tc::REF { break }
                n_derefs += 1;
                if n_derefs > 63 { break }
            }
            (t, type_) = self.p3i_de_ref(t, type_, false);
        }
        (t, r_type)
    }

    pub fn p3_base_tree(&mut self, t: Link, type_: CSEIndex) -> Link {
        self.own.push_tree(t);
        self.own.push_node(nn::OPENX, 1);
        self.own.set_info(type_);
        self.own.set_attr(1, false);
        let val = self.own.pop_tree();
        self.own.set_shared(val, true);
        val
    }

    pub fn p3_open_base(&mut self, t: Link, hti: HTIndex) -> Link {
        let mut v = self.p3_exp(t, TYPE_ANY);
        let mut v_type = self.p3_r_type();
        let mut type_ = v_type;
        let n_type = self.own.normal_type(v_type);
        self.p3_r_pop();
        match self.own.cons_tag(n_type) {
            tc::DEFINITION | tc::TRANSFER => {
                let ctx = self.p3_interface_ctx(n_type, v);
                if ctx == CTX_NULL { self.p3i_open_record(&mut v, type_, v_type, hti, false) }
                else if hti != HT_NULL { self.p3_push_ht_ctx(hti, v, false) }
                else { self.p3_push_ctx(ctx) }
            }
            tc::REF => {
                (v, type_) = self.p3_open_pointer(v, v_type);
                v_type = self.p3_operand_type(v);
                self.p3i_open_record(&mut v, type_, v_type, hti, true);
            }
            _ => self.p3i_open_record(&mut v, type_, v_type, hti, false),
        }
        v
    }

    /// OpenBase.OpenRecord.
    fn p3i_open_record(&mut self, v: &mut Link, type_: CSEIndex, v_type: CSEIndex, hti: HTIndex, indirect: bool) {
        if self.own.cons_tag(type_) == tc::RECORD {
            *v = self.p3_base_tree(*v, v_type);
            if hti != HT_NULL { self.p3_push_ht_ctx(hti, *v, indirect) }
            else { self.p3_push_record_ctx(type_, *v, indirect) }
        } else if type_ != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, *v) }
    }

    pub fn p3_close_base(&mut self, t: Link, _hti: HTIndex) {
        let ot = self.p3_operand_type(t);
        let mut type_ = self.own.normal_type(ot);
        match self.own.cons_tag(type_) {
            tc::DEFINITION => self.p3_pop_ctx(),
            tc::REF => {
                type_ = self.own.under_type(self.own.ref_type(type_));
                if self.own.cons_tag(type_) == tc::RECORD { self.p3_pop_ctx() }
            }
            _ => if self.own.cons_tag(type_) == tc::RECORD { self.p3_pop_ctx() },
        }
    }

    // initialization/finalization

    pub fn p3_pass3i_init(&mut self) {
        self.p3.ref_stack = vec![RefItem::default(); 16];
        self.p3.ref_index = 0;
        self.p3.ctx_stack = vec![ContextEntry::default(); 2 * CONTEXT_INCR];
        self.p3.ctx_index = -1;
    }

    pub fn p3_id_reset(&mut self, t: Link) {
        self.scan_list(t, &mut |c, t| c.p3i_check_directory_ids(t));
        self.p3.ctx_id_table = Vec::new();
        self.p3.ctx_stack = Vec::new();
        self.p3.ref_stack = Vec::new();
    }
}
