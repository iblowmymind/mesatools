//! Pass3P: included body copying and inline expansion (P3Postlude).
//!
//! Its state (currentMaster, masterBody, copyCtx, copying, substSafe,
//! currentEnclosing, bodyNesting, sharingMap) is in `Compiler::p3`.
//!
//! Body records built with constructors whose fields are void in Mesa
//! (`link: ,`, `sourceIndex: ,`, `frameSize: ,`, `relOffset: ,`, the closure
//! index) are cleared first, so those fields are zero here.

use super::*;
use super::super::alloc;
use super::super::log::ec;
use super::super::treeops::H;
use super::super::Compiler;

/// Pass3P.SharingItem; the SharingList is `State::sharing_map`, its head
/// last.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SharingItem { pub old: Link, pub new: Link }

/// UnmapIds[decl].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decl { Implicit, Explicit }

/// The words of BodyRecord.info.
const BODY_INFO_OFFSET: u32 = 5;
const SIZE_BODY_INFO: u32 = 3;

impl Compiler {
    // driver

    pub fn p3_postlude(&mut self, expand: bool) {
        // syms <- dataPtr.ownSymbols
        self.p3_init_pass3_pops();
        if expand { self.p3p_link_imported_bodies(); self.p3p_expand_inlines(ROOT_BTI) }
    }

    // included body copying

    fn p3p_link_imported_bodies(&mut self) {
        let bt_limit = self.own.a.top(alloc::BODY);
        let mut bti: BTIndex = self.data.def_body_limit;
        while bti != bt_limit {
            let next;
            if self.own.bb_kind(bti) == body::CALLABLE {
                if self.own.bb_inline(bti) {
                    let (w, i) = (self.own.bb_link_which(ROOT_BTI), self.own.bb_link_index(ROOT_BTI));
                    self.own.set_bb_link_which(bti, w);
                    self.own.set_bb_link_index(bti, i);
                    self.own.set_bb_link_which(ROOT_BTI, body::SIBLING);
                    self.own.set_bb_link_index(ROOT_BTI, bti);
                }
                next = bti + match self.own.bb_nesting(bti) {
                    body::INNER => SIZE_BODY_INNER,
                    body::CATCH => SIZE_BODY_CATCH,
                    _ => SIZE_BODY_OUTER,
                };
            } else { next = bti + SIZE_BODY_OTHER }
            bti = next;
        }
    }

    // inline expansion

    // overall control

    fn p3p_expand_inlines(&mut self, root_bti: BTIndex) {
        let mut bti = root_bti;
        self.p3.a_stack.clear();
        self.p3.sharing_map.clear();
        while bti != BT_NULL {
            let first_son = self.own.bb_first_son(bti);
            self.p3p_expand_inlines(first_son);
            if self.own.bb_kind(bti) == body::CALLABLE && self.own.bb_inline(bti) { self.p3p_expand_calls(bti) }
            bti = if self.own.bb_link_which(bti) == body::PARENT { BT_NULL } else { self.own.bb_link_index(bti) };
        }
    }

    fn p3p_expand_calls(&mut self, bti: CBTIndex) {
        let save_index = self.data.text_index;
        let sei = self.own.bb_id(bti);
        self.data.text_index = self.own.bb_source_index(bti);
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            self.p3.current_master = bti;
            if self.own.se_mark4(sei) {
                let t = self.own.find_extension(sei).1;
                let io_type = self.own.bb_io_type(bti);
                self.p3_compute_arg_counts(io_type, t);
                self.p3.master_body = self.own.get_node(t);
            } else { self.p3.master_body = self.own.bb_body_tree(bti) }
            self.p3.copying = true;
            loop {
                let current: TreeIndex = self.own.bb_thread(bti);
                if current == 0 { break }
                // process the thread (son[1])
                let sub_node = self.own.get_node(self.own.son(current, 1));
                let discard = self.own.tn_attr1(sub_node);
                let s = self.own.son(sub_node, 1);
                self.own.set_son(current, 1, s);
                self.p3.current_enclosing = self.own.tn_info(sub_node);
                let next = self.own.get_node(self.own.son(sub_node, 2));
                self.own.set_bb_thread(bti, next);
                self.own.set_son(sub_node, 1, TREE_NULL);
                self.own.set_son(sub_node, 2, TREE_NULL);
                self.own.free_node(sub_node);
                self.own.set_tn_shared(current, false);
                if self.own.bb_thread(bti) == 0 && (!self.data.interface || self.own.bb_level(bti) > LL) {
                    self.p3.copying = false
                }
                let enclosing = self.p3.current_enclosing;
                if discard { self.p3p_discard_call(current) }
                else if !self.p3p_recursive_subst(bti, enclosing) { self.p3p_expand_call(current) }
                else { let id = self.own.bb_id(bti); self.log_error_sei(ec::RECURSIVE_INLINE, id) }
            }
        } else { panic!("ExpandCalls: external body") }
        self.data.text_index = save_index;
    }

    /// DiscardCall (INLINE): orphan subtree.
    fn p3p_discard_call(&mut self, node: TreeIndex) {
        self.p3p_discard_tree(Link::subtree(node));
    }

    fn p3p_expand_call(&mut self, node: TreeIndex) {
        let master_ctx = self.own.bb_local_ctx(self.p3.current_master);
        let mut save_chain: ISEIndex = ISE_NULL;
        let mut n_vars: u32 = 0;
        let extended_scope: bool;
        let mut new_bti: BTIndex = BT_NULL;
        let mut t: Link;
        if self.own.tn_name(node) == nn::CALL { self.data.text_index = self.own.tn_info(node) }
        self.p3.body_nesting = 0;
        if self.p3.copying || master_ctx == CTX_NULL { self.p3.copy_ctx = CTX_NULL } else {
            save_chain = self.own.ctx_se_list(master_ctx);
            self.own.set_ctx_se_list(master_ctx, ISE_NULL);
            let level = self.own.bb_level(self.p3.current_enclosing);
            self.own.set_ctx_level(master_ctx, level);
            self.p3.copy_ctx = master_ctx;
        }
        let (type_in, type_out) = self.own.transfer_types(self.own.bb_io_type(self.p3.current_master));
        self.p3.subst_safe = self.own.tn_attr3(node) && self.own.bb_name_safe(self.p3.current_master);
        let n_assigns = if type_in == RECORD_SE_NULL { 0 }
            else if self.own.tn_attr1(node) { let fc = self.own.rec_field_ctx(type_in); self.p3p_extract_args(type_in, fc, node) }
            else { let fc = self.own.rec_field_ctx(type_in); self.p3p_map_args(fc, node) };
        let s2 = self.own.son(node, 2);
        let v = self.own.free_tree(s2);
        self.own.set_son(node, 2, v);
        if type_out != RECORD_SE_NULL && self.p3p_required_fields(self.own.rec_field_ctx(type_out)) {
            let formal_ctx = self.own.rec_field_ctx(type_out);
            if self.p3.copy_ctx == CTX_NULL {
                let level = self.own.bb_level(self.p3.current_enclosing);
                self.p3.copy_ctx = self.own.new_ctx(level);
            }
            let n = self.p3p_ctx_vars(formal_ctx);
            let copy_ctx = self.p3.copy_ctx;
            let se_chain = self.own.make_se_chain(copy_ctx, n, true);
            self.p3p_append_se_chain(copy_ctx, se_chain);
            self.p3p_map_ids(formal_ctx, se_chain, 0);
        }
        let master_body = self.p3.master_body;
        if self.own.son(master_body, 1) != TREE_NULL {
            let s1 = self.own.son(master_body, 1);
            let v = self.p3p_expand_opens(s1);
            self.own.push_tree(v);
        }
        if master_ctx != CTX_NULL {
            if !self.p3.copying { let copy_ctx = self.p3.copy_ctx; self.p3p_append_se_chain(copy_ctx, save_chain) }
            else {
                n_vars = self.p3p_ctx_vars(master_ctx);
                if n_vars != 0 {
                    if self.p3.copy_ctx == CTX_NULL {
                        let level = self.own.bb_level(self.p3.current_enclosing);
                        self.p3.copy_ctx = self.own.new_ctx(level);
                    }
                    let copy_ctx = self.p3.copy_ctx;
                    let se_chain = self.own.make_se_chain(copy_ctx, n_vars, false);
                    self.p3p_map_ids(master_ctx, se_chain, 0);
                    self.p3p_append_se_chain(copy_ctx, se_chain);
                }
            }
        }
        // expand the body
        if self.p3.copy_ctx != CTX_NULL { let copy_ctx = self.p3.copy_ctx; new_bti = self.p3p_make_enclosing_body(BT_NULL, copy_ctx) }
        let s2 = self.own.son(master_body, 2);
        t = self.p3p_expand_decls(s2);
        let s3 = self.own.son(master_body, 3);
        let v = self.p3_expand_tree(s3);
        self.own.push_tree(v);
        if self.p3.copy_ctx == CTX_NULL { extended_scope = false } else {
            extended_scope = n_assigns != 0 || self.own.son(master_body, 1) != TREE_NULL
                || self.own.son(master_body, 4) != TREE_NULL;
            self.own.push_tree(t);
            self.own.push_node(nn::BLOCK, -2);
            self.own.set_info(new_bti);
            self.own.set_attr(3, extended_scope);
            let (a1, a2) = (self.own.tn_attr1(master_body), self.own.tn_attr2(master_body));
            self.own.set_attr(1, a1);
            self.own.set_attr(2, a2);
            if self.own.bb_info_mark(new_bti) == body::INTERNAL {
                t = self.own.pop_tree();
                let bt = self.own.get_node(t);
                self.own.set_bb_body_tree(new_bti, bt);
                self.own.push_tree(t);
            } else { panic!("ExpandCall: external body") }
        }
        if self.own.son(master_body, 1) != TREE_NULL {
            self.own.push_node(nn::OPEN, 2);
            self.own.set_info(self.data.text_index);
        }
        if self.own.son(master_body, 4) != TREE_NULL {
            let s4 = self.own.son(master_body, 4);
            let v = self.p3_expand_tree(s4);
            self.own.push_tree(v);
            self.own.push_node(nn::LOCK, 2);
            self.own.set_info(self.data.text_index);
        }
        if master_ctx != CTX_NULL && self.p3.copying && n_vars != 0 { self.p3p_unmap_ids(Decl::Explicit) }
        if self.p3.copy_ctx != CTX_NULL { self.p3.current_enclosing = self.own.parent_bti(self.p3.current_enclosing) }
        if !self.p3.copying { self.p3p_prune_body(master_body) }
        // complete the setup
        if self.own.tn_n_sons(node) > 2 {
            self.own.push_tree(self.own.son(node, 3));
            self.own.set_son(node, 3, TREE_NULL);
            self.own.push_node(nn::ENABLE, -2);
            self.own.set_info(self.data.text_index);
            self.own.set_attr(3, true);
        }
        if type_out != RECORD_SE_NULL && self.p3p_required_fields(self.own.rec_field_ctx(type_out)) { self.p3p_unmap_ids(Decl::Implicit) }
        if type_in != RECORD_SE_NULL { self.p3p_unmap_ids(Decl::Implicit) }
        let v = self.own.make_list(n_assigns as i32 + 1);
        self.own.set_son(node, 2, v);
        if self.p3.copy_ctx != CTX_NULL && n_assigns != 0 { let s2 = self.own.son(node, 2); self.p3p_update_body_nesting(s2, new_bti) }
        let name = if self.own.tn_name(node) == nn::CALLX { nn::SUBSTX } else { nn::SUBST };
        self.own.set_tn_name(node, name);
        let (a1, a2) = (self.own.tn_attr1(master_body), self.own.tn_attr2(master_body));
        self.own.set_tn_attr1(node, a1);
        self.own.set_tn_attr2(node, a2);
        self.own.set_tn_attr3(node, extended_scope);
        self.p3p_reset_sharing();
    }

    fn p3p_recursive_subst(&mut self, bti: BTIndex, parent: BTIndex) -> bool {
        let mut parent = parent;
        while parent != BT_NULL {
            if bti == parent { return true }
            parent = self.own.parent_bti(parent);
        }
        false
    }

    fn p3p_prune_body(&mut self, node: TreeIndex) {
        for i in 1..=4 { self.own.set_son(node, i, TREE_NULL) }
        self.own.set_tn_name(node, nn::PROCINIT);
    }

    // argument list testing/processing

    fn p3p_name_safe(&mut self, t: Link) -> bool {
        !self.own.bb_arg_updated(self.p3.current_master)
            && (self.p3.subst_safe || match t.kind() {
                L::Symbol(index) => self.own.id_immutable(index),
                L::Lit(_) | L::Str(_) => true,
                L::Subtree(_) => match self.own.op_name(t) {
                    nn::CLIT | nn::LLIT | nn::MWCONST | nn::NIL => true,
                    nn::UMINUS | nn::LOOPHOLE | nn::CAST | nn::CHECK => { let s = self.own.nth_son(t, 1); self.p3p_name_safe(s) }
                    nn::CDOT => { let s = self.own.nth_son(t, 2); self.p3p_name_safe(s) }
                    _ => false,
                },
                _ => false,
            })
    }

    /// VarRefs (INLINE).
    fn p3p_var_refs(&mut self, sei: ISEIndex) -> u32 {
        if self.own.se_mark4(sei) { 2 } else { self.own.id_info(sei) }
    }

    fn p3p_cheap_eval(&mut self, t: Link, top: bool) -> bool {
        match t.kind() {
            L::Subtree(_) => {
                let name = self.own.op_name(t);
                match name {
                    nn::CLIT | nn::LLIT | nn::MWCONST | nn::NIL | nn::CDOT => true,
                    nn::LOOPHOLE | nn::CAST | nn::OPENX => { let s = self.own.nth_son(t, 1); self.p3p_cheap_eval(s, top) }
                    nn::ADDR | nn::UPARROW | nn::DOT | nn::DOLLAR => { let s = self.own.nth_son(t, 1); self.p3p_cheap_eval(s, top) }
                    _ if (nn::INDEX..=nn::RELOC).contains(&name) => {
                        let (s1, s2) = (self.own.nth_son(t, 1), self.own.nth_son(t, 2));
                        self.p3p_cheap_eval(s1, false) && self.p3p_cheap_eval(s2, false)
                    }
                    _ if (nn::OR..=nn::MOD).contains(&name) => {
                        top && { let s1 = self.own.nth_son(t, 1); self.p3p_cheap_eval(s1, false) }
                            && { let s2 = self.own.nth_son(t, 2); self.p3p_cheap_eval(s2, false) }
                    }
                    nn::NOT | nn::UMINUS | nn::PRED | nn::SUCC => {
                        top && { let s1 = self.own.nth_son(t, 1); self.p3p_cheap_eval(s1, false) }
                    }
                    _ => false,
                }
            }
            _ => true,
        }
    }

    fn p3p_map_by_name(&mut self, sei: ISEIndex, t: Link) -> bool {
        let n = self.p3p_var_refs(sei);
        self.p3p_name_safe(t) && (n <= 2 || self.p3p_cheap_eval(t, true))
    }

    fn p3p_count_vars(&mut self, ctx: CTXIndex, t: Link) -> u32 {
        let mut n = 0;
        let mut sei = self.own.first_ctx_se(ctx);
        self.scan_list(t, &mut |c, t| {
            // CountVar
            if sei != ISE_NULL {
                if !c.p3p_map_by_name(sei, t) { n += 1 }
                sei = c.own.next_se(sei);
            }
        });
        n
    }

    fn p3p_required_fields(&mut self, ctx: CTXIndex) -> bool {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            // IF syms.seb[sei].hash = HTNull THEN RETURN [FALSE];
            if self.own.id_info(sei) != 0 { return true }
            sei = self.own.next_se(sei);
        }
        false
    }

    // tree manipulation

    fn p3p_discard_tree(&mut self, t: Link) -> Link {
        if t != TREE_NULL {
            if let L::Subtree(index) = t.kind() {
                let node = index;
                match self.own.tn_name(node) {
                    nn::CALL | nn::CALLX => {
                        if self.own.op_name(self.own.son(node, 1)) == nn::THREAD {
                            // mark for later discard (see DiscardCall)
                            let sub_node = self.own.get_node(self.own.son(node, 1));
                            self.own.set_tn_attr1(sub_node, true);
                        } else {
                            self.update_leaves(t, &mut |c, t| c.p3p_discard_tree(t));
                            self.own.free_node(node);
                        }
                    }
                    _ => if !self.own.tn_shared(node) {
                        self.update_leaves(t, &mut |c, t| c.p3p_discard_tree(t));
                        self.own.free_node(node);
                    },
                }
            }
        }
        TREE_NULL
    }

    pub fn p3_expand_tree(&mut self, t: Link) -> Link {
        let v;
        match t.kind() {
            L::Symbol(index) => v = self.p3_expand_sei(index),
            L::Subtree(index) => {
                let s_node = index;
                if self.own.tn_shared(s_node) {
                    v = match self.own.tn_name(s_node) {
                        nn::CALL | nn::CALLX => self.p3p_expand_threaded_call(s_node),
                        _ => self.p3p_expand_shared(s_node),
                    }
                } else {
                    match self.own.tn_name(s_node) {
                        nn::BODY => v = self.p3p_expand_body(s_node),
                        nn::BLOCK => { let a3 = self.own.tn_attr3(s_node); v = self.p3p_expand_block(s_node, a3) }
                        nn::CATCH => v = self.p3p_expand_catch(s_node),
                        nn::DITEM => v = self.p3p_expand_block(s_node, false),
                        nn::DO => v = self.p3p_expand_do(s_node),
                        nn::OPEN | nn::BIND | nn::BINDX => v = self.p3p_expand_binding(s_node),
                        nn::SUBST | nn::SUBSTX => v = self.p3p_expand_subst(s_node),
                        nn::LOCK => v = self.p3p_expand_lock(s_node),
                        nn::THREAD => v = self.p3p_expand_thread(s_node),
                        _ => {
                            v = if self.p3.copying { self.copy_tree(H::Own, t, &mut |c, t| c.p3_expand_tree(t)) }
                                else { self.update_leaves(t, &mut |c, t| c.p3_expand_tree(t)) };
                            if let L::Subtree(index) = v.kind() {
                                let d_node = index;
                                match self.own.tn_name(d_node) {
                                    nn::RETURN => if self.p3.body_nesting == 0 { self.p3p_update_return(d_node) },
                                    nn::XERROR => if self.p3.body_nesting == 0 { self.own.set_tn_attr3(d_node, true) },
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
            _ => v = t,
        }
        v
    }

    fn p3p_rewrite_node(&mut self, node: TreeIndex, n_sons: u32) -> Link {
        for i in (1..=n_sons).rev() { let s = self.own.pop_tree(); self.own.set_son(node, i, s) }
        Link::subtree(node)
    }

    fn p3p_copy_node(&mut self, node: TreeIndex, n_sons: u32) -> Link {
        let name = self.own.tn_name(node);
        self.own.push_node(name, n_sons as i32);
        self.own.set_info(self.own.tn_info(node));
        let (a1, a2, a3) = (self.own.tn_attr1(node), self.own.tn_attr2(node), self.own.tn_attr3(node));
        self.own.set_attr(1, a1);
        self.own.set_attr(2, a2);
        self.own.set_attr(3, a3);
        self.own.pop_tree()
    }

    fn p3p_expand_block(&mut self, node: TreeIndex, extended_scope: bool) -> Link {
        self.p3p_enter_block(node, extended_scope);
        let s1 = self.own.son(node, 1);
        let v = self.p3p_expand_decls(s1);
        self.own.push_tree(v);
        let s2 = self.own.son(node, 2);
        let v = self.p3_expand_tree(s2);
        self.own.push_tree(v);
        let v = if self.p3.copying { self.p3p_copy_node(node, 2) } else { self.p3p_rewrite_node(node, 2) };
        let n = self.own.get_node(v);
        self.p3p_exit_block(n, 0);
        v
    }

    fn p3p_expand_body(&mut self, node: TreeIndex) -> Link {
        self.p3p_enter_body(node);
        let s1 = self.own.son(node, 1);
        let v = self.p3p_expand_opens(s1);
        self.own.push_tree(v);
        let s2 = self.own.son(node, 2);
        let v = self.p3p_expand_decls(s2);
        self.own.push_tree(v);
        let s3 = self.own.son(node, 3);
        let v = self.p3_expand_tree(s3);
        self.own.push_tree(v);
        let s4 = self.own.son(node, 4);
        let v = self.p3_expand_tree(s4);
        self.own.push_tree(v);
        let v = if self.p3.copying { self.p3p_copy_node(node, 4) } else { self.p3p_rewrite_node(node, 4) };
        let n = self.own.get_node(v);
        self.p3p_exit_body(n);
        v
    }

    fn p3p_expand_catch(&mut self, node: TreeIndex) -> Link {
        self.p3p_enter_catch(node);
        let s1 = self.own.son(node, 1);
        let v = self.p3_expand_tree(s1);
        self.own.push_tree(v);
        let s2 = self.own.son(node, 2);
        let v = self.p3_expand_tree(s2);
        self.own.push_tree(v);
        let v = if self.p3.copying { self.p3p_copy_node(node, 2) } else { self.p3p_rewrite_node(node, 2) };
        let n = self.own.get_node(v);
        self.p3p_exit_catch(n);
        v
    }

    fn p3p_expand_do(&mut self, node: TreeIndex) -> Link {
        let decl: bool;
        let mut sub_node: TreeIndex = 0;
        if self.own.son(node, 1) == TREE_NULL { decl = false } else {
            sub_node = self.own.get_node(self.own.son(node, 1));
            decl = self.own.op_name(self.own.son(sub_node, 1)) == nn::DECL;
        }
        if decl {
            let n_sons = self.own.tn_n_sons(sub_node);
            self.p3p_enter_block(sub_node, false);
            let s1 = self.own.son(sub_node, 1);
            let v = self.p3p_expand_decls(s1);
            self.own.push_tree(v);
            for i in 2..=n_sons {
                let s = self.own.son(sub_node, i);
                let v = self.p3_expand_tree(s);
                self.own.push_tree(v);
            }
            if self.p3.copying {
                let name = self.own.tn_name(sub_node);
                self.own.push_node(name, n_sons as i32);
                self.own.set_info(self.own.tn_info(sub_node));
            } else {
                let v = self.p3p_rewrite_node(sub_node, n_sons);
                self.own.push_tree(v);
            }
        } else {
            let s1 = self.own.son(node, 1);
            let v = self.p3_expand_tree(s1);
            self.own.push_tree(v);
        }
        let s2 = self.own.son(node, 2);
        let v = self.p3_expand_tree(s2);
        self.own.push_tree(v);
        let s3 = self.own.son(node, 3);
        let v = self.p3p_expand_opens(s3);
        self.own.push_tree(v);
        for i in 4..=6 {
            let s = self.own.son(node, i);
            let v = self.p3_expand_tree(s);
            self.own.push_tree(v);
        }
        let v = if self.p3.copying { self.p3p_copy_node(node, 6) } else { self.p3p_rewrite_node(node, 6) };
        if decl {
            let new_node = self.own.get_node(v);
            let n = self.own.get_node(self.own.son(new_node, 1));
            self.p3p_exit_block(n, new_node);
        }
        v
    }

    fn p3p_expand_binding(&mut self, node: TreeIndex) -> Link {
        let n_sons = self.own.tn_n_sons(node);
        let s1 = self.own.son(node, 1);
        let v = self.p3p_expand_opens(s1);
        self.own.push_tree(v);
        for i in 2..=n_sons {
            let s = self.own.son(node, i);
            let v = self.p3_expand_tree(s);
            self.own.push_tree(v);
        }
        if self.p3.copying { self.p3p_copy_node(node, n_sons) } else { self.p3p_rewrite_node(node, n_sons) }
    }

    fn p3p_expand_subst(&mut self, node: TreeIndex) -> Link {
        let extended_scope = self.own.tn_attr3(node);
        let s1 = self.own.son(node, 1);
        let v = self.p3_expand_tree(s1);
        self.own.push_tree(v);
        if extended_scope {
            let s2 = self.own.son(node, 2);
            let b = self.p3p_find_block(s2);
            self.p3p_map_block(b);
        }
        let s2 = self.own.son(node, 2);
        let v = self.p3_expand_tree(s2);
        self.own.push_tree(v);
        if self.p3.copying { self.p3p_copy_node(node, 2) } else { self.p3p_rewrite_node(node, 2) }
    }

    fn p3p_expand_threaded_call(&mut self, node: TreeIndex) -> Link {
        let n_sons = self.own.tn_n_sons(node);
        for i in 1..=n_sons {
            let s = self.own.son(node, i);
            let v = self.p3_expand_tree(s);
            self.own.push_tree(v);
        }
        let v = if self.p3.copying { self.p3p_copy_node(node, n_sons) } else { self.p3p_rewrite_node(node, n_sons) };
        self.p3p_thread_subst(node, v);
        v
    }

    fn p3p_expand_thread(&mut self, node: TreeIndex) -> Link {
        if !self.p3.copying {
            let s1 = self.own.son(node, 1);
            let v = self.p3_expand_tree(s1);
            self.own.set_son(node, 1, v);
            Link::subtree(node)
        } else {
            let s1 = self.own.son(node, 1);
            let v = self.p3_expand_tree(s1);
            self.own.push_tree(v);
            self.own.push_tree(TREE_NULL);
            self.own.push_node(nn::THREAD, 2);
            self.own.set_info(self.own.tn_info(node));
            self.own.pop_tree()
        }
    }

    fn p3p_expand_lock(&mut self, node: TreeIndex) -> Link {
        let s2 = self.own.son(node, 2);
        let v = self.p3_expand_tree(s2);
        self.own.push_tree(v);
        let s1 = self.own.son(node, 1);
        let v = self.p3_expand_tree(s1);
        self.own.push_tree(v);
        if self.p3.copying {
            self.own.push_node(nn::LOCK, -2);
            self.own.set_info(self.own.tn_info(node));
            self.own.pop_tree()
        } else {
            let v = self.own.pop_tree();
            self.own.set_son(node, 1, v);
            let v = self.own.pop_tree();
            self.own.set_son(node, 2, v);
            Link::subtree(node)
        }
    }

    fn p3p_update_return(&mut self, node: TreeIndex) {
        if self.own.son(node, 1) == TREE_NULL {
            let type_out = self.own.transfer_types(self.own.bb_io_type(self.p3.current_master)).1;
            if type_out != RECORD_SE_NULL {
                let mut n: i32 = 0;
                let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(type_out));
                while sei != ISE_NULL {
                    let v = self.p3_expand_sei(sei);
                    self.own.push_tree(v);
                    n += 1;
                    sei = self.own.next_se(sei);
                }
                let v = self.own.make_list(n);
                self.own.set_son(node, 1, v);
            }
        }
        self.own.set_tn_name(node, nn::RESULT);
    }

    fn p3p_expand_decls(&mut self, t: Link) -> Link {
        let v;
        if self.own.op_name(t) == nn::INITLIST {
            let node = self.own.get_node(t);
            let s1 = self.own.son(node, 1);
            let x = self.p3_expand_tree(s1);
            self.own.push_tree(x);
            let s2 = self.own.son(node, 2);
            let x = self.p3p_expand_decls(s2);
            self.own.push_tree(x);
            if self.p3.copying {
                self.own.push_node(nn::INITLIST, 2);
                self.own.set_info(self.own.tn_info(node));
                v = self.own.pop_tree();
            } else { v = self.p3p_rewrite_node(node, 2) }
        } else if self.p3.copying {
            let mut n: i32 = 0;
            self.scan_list(t, &mut |c, t| {
                // ExpandDecl
                if c.own.op_name(t) != nn::TYPEDECL {
                    let copy = c.p3_expand_tree(t);
                    c.own.push_tree(copy);
                    n += 1;
                    let node = c.own.get_node(copy);
                    let s1 = c.own.son(node, 1);
                    c.scan_list(s1, &mut |c, t| {
                        // LinkDecl
                        if let L::Symbol(index) = t.kind() {
                            let sei = index;
                            c.own.set_id_value(sei, node);
                            if !c.own.se_mark4(sei) && c.own.son(node, 3) == TREE_NULL && !c.own.id_immutable(sei) {
                                let k = c.own.id_info(sei);
                                c.own.set_id_info(sei, k.wrapping_sub(1) & 0xFFFF);
                            }
                        }
                    });
                }
            });
            v = self.own.make_list(n);
        } else { v = self.p3_expand_tree(t) }
        v
    }

    fn p3p_map_shared(&mut self, t: Link, v: Link) {
        self.p3.sharing_map.push(SharingItem { old: t, new: v });
        self.own.set_shared(v, true);
    }

    fn p3p_expand_shared(&mut self, node: TreeIndex) -> Link {
        let target = Link::subtree(node);
        let v = match self.p3.sharing_map.iter().rev().find(|p| p.old == target) {
            Some(p) => p.new,
            None => target,
        };
        if self.p3.copying { self.p3p_update_count(v) }
        v
    }

    /// ExpandShared.UpdateCount.
    fn p3p_update_count(&mut self, t: Link) {
        match t.kind() {
            L::Symbol(index) => self.p3_incr_count(index),
            L::Subtree(_) => self.scan_sons(t, &mut |c, t| c.p3p_update_count(t)),
            _ => {}
        }
    }

    fn p3p_reset_sharing(&mut self) {
        self.p3.sharing_map.clear();
    }

    fn p3p_expand_opens(&mut self, t: Link) -> Link {
        if !self.p3.copying {
            self.scan_list(t, &mut |c, t| {
                // UpdateOpen
                let node = c.own.get_node(t);
                let s1 = c.own.son(node, 1);
                let v = c.p3_expand_tree(s1);
                c.own.set_son(node, 1, v);
                let mut base = c.own.son(node, 2);
                if !c.own.shared(base) {
                    let v = c.p3_expand_tree(base);
                    c.own.set_son(node, 2, v);
                } else {
                    c.own.set_shared(base, false);
                    base = c.p3_expand_tree(base);
                    c.own.set_shared(base, true);
                    c.own.set_son(node, 2, base);
                }
            });
            t
        } else {
            let mut n: i32 = 0;
            self.scan_list(t, &mut |c, t| {
                // ExpandOpen
                let node = c.own.get_node(t);
                let base = c.own.son(node, 2);
                let s1 = c.own.son(node, 1);
                let v = c.p3_expand_tree(s1);
                c.own.push_tree(v);
                if !c.own.shared(base) {
                    let v = c.p3_expand_tree(base);
                    c.own.push_tree(v);
                } else {
                    c.own.set_shared(base, false);
                    let copy = c.p3_expand_tree(base);
                    c.own.push_tree(copy);
                    c.own.set_shared(base, true);
                    c.p3p_map_shared(base, copy);
                }
                c.own.push_node(nn::ITEM, 2);
                c.own.set_info(c.own.tn_info(node));
                n += 1;
            });
            self.own.make_list(n)
        }
    }

    // blocks and bodies

    fn p3p_find_block(&mut self, t: Link) -> TreeIndex {
        let mut t = t;
        let mut node;
        loop {
            node = self.own.get_node(t);
            match self.own.tn_name(node) {
                nn::LIST => t = self.own.list_tail(t),
                nn::BLOCK => break,
                nn::OPEN | nn::ENABLE => t = self.own.son(node, 2),
                nn::LOCK => t = self.own.son(node, 1),
                _ => panic!("FindBlock"),
            }
        }
        node
    }

    /// EnterBlock (INLINE).
    fn p3p_enter_block(&mut self, node: TreeIndex, extended_scope: bool) {
        if !extended_scope { self.p3p_map_block(node) }
    }

    fn p3p_map_block(&mut self, node: TreeIndex) {
        let old_bti: BTIndex = self.own.tn_info(node);
        let old_ctx = self.own.bb_local_ctx(old_bti);
        let new_ctx;
        if old_ctx == CTX_NULL { new_ctx = CTX_NULL }
        else if !self.p3.copying {
            new_ctx = old_ctx;
            let level = self.own.bb_level(self.p3.current_enclosing);
            self.own.set_ctx_level(new_ctx, level);
        } else {
            let level = self.own.bb_level(self.p3.current_enclosing);
            new_ctx = self.own.new_ctx(level);
            let n = self.p3p_ctx_vars(old_ctx);
            let se_chain = self.own.make_se_chain(new_ctx, n, false);
            self.p3p_append_se_chain(new_ctx, se_chain);
            self.p3p_map_ids(old_ctx, se_chain, 0);
        }
        let b = if self.p3.copying { BT_NULL } else { old_bti };
        self.p3p_make_enclosing_body(b, new_ctx);
    }

    /// ExitBlock[node, bodyNode]; a bodyNode of 0 is Tree.NullIndex.
    fn p3p_exit_block(&mut self, node: TreeIndex, body_node: TreeIndex) {
        let old_bti: BTIndex = self.own.tn_info(node);
        let new_bti = self.p3.current_enclosing;
        self.own.set_tn_info(node, new_bti);
        if self.own.bb_info_mark(new_bti) == body::INTERNAL {
            self.own.set_bb_body_tree(new_bti, if body_node == 0 { node } else { body_node });
        }
        if self.p3.copying && self.own.bb_local_ctx(old_bti) != CTX_NULL { self.p3p_unmap_ids(Decl::Explicit) }
        self.p3.current_enclosing = self.own.parent_bti(self.p3.current_enclosing);
    }

    fn p3p_make_enclosing_body(&mut self, old_bti: BTIndex, ctx: CTXIndex) -> BTIndex {
        let new_bti;
        let new_son;
        if old_bti == BT_NULL {
            new_bti = self.own.a.words(alloc::BODY, SIZE_BODY_OTHER);
            new_son = BT_NULL;
        } else {
            new_son = self.own.bb_first_son(old_bti);
            self.own.delink_bti(old_bti);
            new_bti = old_bti;
        }
        let type_ = self.p3p_body_type(ctx);
        let level = self.own.bb_level(self.p3.current_enclosing);
        let s = &mut self.own;
        s.zero(alloc::BODY, new_bti, SIZE_BODY_OTHER);
        s.set_bb_first_son(new_bti, new_son);
        s.set_bb_type(new_bti, type_);
        s.set_bb_local_ctx(new_bti, ctx);
        s.set_bb_level(new_bti, level);
        s.set_bb_info_mark(new_bti, body::INTERNAL);
        s.set_bb_body_tree(new_bti, 0);
        s.set_bb_thread(new_bti, 0);
        s.set_bb_kind(new_bti, body::OTHER);
        let enclosing = self.p3.current_enclosing;
        self.own.link_bti(new_bti, enclosing);
        self.p3.current_enclosing = new_bti;
        new_bti
    }

    fn p3p_enter_body(&mut self, node: TreeIndex) {
        let old_bti: CBTIndex = self.own.tn_info(node);
        let new_bti: CBTIndex;
        let io_type: CSEIndex;
        let type_: RecordSEIndex;
        // NextLevel[...] ! StaticNestError => {Log.Error[staticNesting]; RESUME}
        let (level, nest_error) = self.own.next_level(self.own.bb_level(self.p3.current_enclosing));
        if nest_error { self.log_error(ec::STATIC_NESTING) }
        let ctx: CTXIndex;
        self.p3.body_nesting += 1;
        if !self.p3.copying { self.own.delink_bti(old_bti) }
        if !self.p3.copying && (self.own.bb_level(old_bti) > LL) == (level > LL) {
            ctx = self.own.bb_local_ctx(old_bti);
            if ctx != CTX_NULL { self.own.set_ctx_level(ctx, level) }
            io_type = self.own.bb_io_type(old_bti);
            type_ = self.own.bb_type(old_bti);
            let _ = type_;
            new_bti = old_bti;
        } else {
            let mut id: ISEIndex;
            if level > LL {
                new_bti = self.own.a.words(alloc::BODY, SIZE_BODY_INNER);
                self.own.zero(alloc::BODY, new_bti, SIZE_BODY_INNER);
                self.own.set_bb_kind(new_bti, body::CALLABLE);
                self.own.set_bb_nesting(new_bti, body::INNER);
            } else {
                new_bti = self.own.a.words(alloc::BODY, SIZE_BODY_OUTER);
                self.own.zero(alloc::BODY, new_bti, SIZE_BODY_OUTER);
                self.own.set_bb_kind(new_bti, body::CALLABLE);
                self.own.set_bb_nesting(new_bti, body::OUTER);
            }
            if !self.p3.copying {
                ctx = self.own.bb_local_ctx(old_bti);
                if ctx != CTX_NULL { self.own.set_ctx_level(ctx, level) }
                id = self.own.bb_id(old_bti);
                io_type = self.own.bb_io_type(old_bti);
                type_ = self.own.bb_type(old_bti);
                let fs = self.own.bb_first_son(old_bti);
                self.own.set_bb_first_son(new_bti, fs);
            } else {
                id = self.own.bb_id(old_bti);
                if id != ISE_NULL {
                    let hash = self.own.id_hash(id);
                    let lc = self.own.bb_local_ctx(self.p3.current_enclosing);
                    id = self.own.search_context(hash, lc);
                }
                let old_io = self.own.bb_io_type(old_bti);
                io_type = self.own.copy_xfer_type(old_io);
                self.p3p_map_formals(old_io, io_type);
                let old_ctx = self.own.bb_local_ctx(old_bti);
                if old_ctx == CTX_NULL { ctx = CTX_NULL } else {
                    ctx = self.own.new_ctx(level);
                    let n = self.p3p_ctx_vars(old_ctx);
                    let chain = self.own.make_se_chain(ctx, n, false);
                    self.own.set_ctx_se_list(ctx, chain);
                    let se_list = self.own.ctx_se_list(ctx);
                    self.p3p_map_ids(old_ctx, se_list, 0);
                }
                type_ = self.p3p_body_type(ctx);
                self.own.set_bb_first_son(new_bti, BT_NULL);
                self.data.n_bodies += 1;
                if level > LL { self.data.n_inner_bodies += 1 }
            }
            let s = &mut self.own;
            s.set_bb_type(new_bti, type_);
            s.set_bb_local_ctx(new_bti, ctx);
            s.copy_words(alloc::BODY, new_bti + BODY_INFO_OFFSET, old_bti + BODY_INFO_OFFSET, SIZE_BODY_INFO);
            let v = s.bb_inline(old_bti); s.set_bb_inline(new_bti, v);
            let v = s.bb_resident(old_bti); s.set_bb_resident(new_bti, v);
            s.set_bb_id(new_bti, id);
            s.set_bb_io_type(new_bti, io_type);
            let v = s.bb_monitored(old_bti); s.set_bb_monitored(new_bti, v);
            let v = s.bb_entry(old_bti); s.set_bb_entry(new_bti, v);
            let v = s.bb_internal(old_bti); s.set_bb_internal(new_bti, v);
            let v = s.bb_no_xfers(old_bti); s.set_bb_no_xfers(new_bti, v);
            let v = s.bb_hints(old_bti); s.set_bb_hints(new_bti, v);
        }
        self.own.set_bb_level(new_bti, level);
        if self.own.cons_tag(io_type) == tc::TRANSFER {
            // SetArgLevel
            for sei in [self.own.xfer_type_in(io_type), self.own.xfer_type_out(io_type)] {
                let ctx = self.own.arg_ctx(sei);
                if ctx != CTX_NULL { self.own.set_ctx_level(ctx, level) }
            }
        }
        let enclosing = self.p3.current_enclosing;
        self.own.link_bti(new_bti, enclosing);
        self.p3.current_enclosing = new_bti;
    }

    fn p3p_exit_body(&mut self, node: TreeIndex) {
        let new_bti: CBTIndex = self.p3.current_enclosing;
        self.p3p_exit_block(node, 0);
        if self.p3.copying { let io = self.own.bb_io_type(new_bti); self.p3p_unmap_formals(io) }
        self.p3.body_nesting -= 1;
    }

    fn p3p_enter_catch(&mut self, node: TreeIndex) {
        let old_bti: CBTIndex = self.own.tn_info(node);
        let new_bti: CBTIndex;
        // NextLevel[...] ! StaticNestError => {Log.Error[staticNesting]; RESUME}
        let (level, nest_error) = self.own.next_level(self.own.bb_level(self.p3.current_enclosing));
        if nest_error { self.log_error(ec::STATIC_NESTING) }
        self.p3.body_nesting += 1;
        if !self.p3.copying {
            self.own.delink_bti(old_bti);
            new_bti = old_bti;
            self.own.set_bb_level(new_bti, level);
        } else {
            new_bti = self.own.a.words(alloc::BODY, SIZE_BODY_CATCH);
            let s = &mut self.own;
            let (source_index, no_xfers, resident, hints) =
                (s.bb_source_index(old_bti), s.bb_no_xfers(old_bti), s.bb_resident(old_bti), s.bb_hints(old_bti));
            s.zero(alloc::BODY, new_bti, SIZE_BODY_CATCH);
            s.set_bb_first_son(new_bti, BT_NULL);
            s.set_bb_type(new_bti, RECORD_SE_NULL);
            s.set_bb_local_ctx(new_bti, CTX_NULL);
            s.set_bb_level(new_bti, level);
            s.set_bb_source_index(new_bti, source_index);
            s.copy_words(alloc::BODY, new_bti + BODY_INFO_OFFSET, old_bti + BODY_INFO_OFFSET, SIZE_BODY_INFO);
            s.set_bb_kind(new_bti, body::CALLABLE);
            s.set_bb_inline(new_bti, false);
            s.set_bb_id(new_bti, ISE_NULL);
            s.set_bb_io_type(new_bti, CSE_NULL);
            s.set_bb_monitored(new_bti, false);
            s.set_bb_no_xfers(new_bti, no_xfers);
            s.set_bb_resident(new_bti, resident);
            s.set_bb_entry(new_bti, false);
            s.set_bb_internal(new_bti, false);
            s.set_bb_entry_index(new_bti, 0);
            s.set_bb_hints(new_bti, hints);
            s.set_bb_nesting(new_bti, body::CATCH);
        }
        let mut bti = self.p3.current_enclosing;
        while bti != BT_NULL {
            if self.own.bb_kind(bti) == body::CALLABLE {
                let id = self.own.bb_id(bti);
                self.own.set_bb_id(new_bti, id);
                break;
            }
            bti = self.own.parent_bti(bti);
        }
        let enclosing = self.p3.current_enclosing;
        self.own.link_bti(new_bti, enclosing);
        self.p3.current_enclosing = new_bti;
    }

    fn p3p_exit_catch(&mut self, node: TreeIndex) {
        // newBti: CBTIndex = LOOPHOLE[currentEnclosing] (not used)
        self.p3p_exit_block(node, 0);
        self.p3.body_nesting -= 1;
    }

    fn p3p_update_body_nesting(&mut self, list: Link, new_bti: BTIndex) {
        let old_bti = self.own.parent_bti(new_bti);
        self.scan_list(list, &mut |c, t| {
            // UpdateItem
            if let L::Subtree(index) = t.kind() {
                let node = index;
                match c.own.tn_name(node) {
                    nn::ASSIGN | nn::EXTRACT => {
                        let s2 = c.own.son(node, 2);
                        let v = c.update_leaves(s2, &mut |c, t| c.p3p_update_links(t, old_bti, new_bti));
                        c.own.set_son(node, 2, v);
                    }
                    _ => {}
                }
            }
        });
    }

    /// UpdateBodyNesting.UpdateLinks.
    fn p3p_update_links(&mut self, t: Link, old_bti: BTIndex, new_bti: BTIndex) -> Link {
        match t.kind() {
            L::Subtree(index) => {
                let node = index;
                match self.own.tn_name(node) {
                    nn::BLOCK => {
                        let bti: BTIndex = self.own.tn_info(node);
                        if self.own.parent_bti(bti) == old_bti {
                            self.own.delink_bti(bti);
                            self.own.link_bti(bti, new_bti);
                        }
                        t
                    }
                    nn::THREAD => {
                        if self.own.tn_info(node) == old_bti { self.own.set_tn_info(node, new_bti) }
                        let s1 = self.own.son(node, 1);
                        let v = self.update_leaves(s1, &mut |c, t| c.p3p_update_links(t, old_bti, new_bti));
                        self.own.set_son(node, 1, v);
                        t
                    }
                    _ => self.update_leaves(t, &mut |c, t| c.p3p_update_links(t, old_bti, new_bti)),
                }
            }
            _ => t,
        }
    }

    fn p3p_body_type(&mut self, ctx: CTXIndex) -> RecordSEIndex {
        let r_sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
        let s = &mut self.own;
        s.set_cons_tag(r_sei, tc::RECORD);
        s.set_rec_machine_dep(r_sei, false);
        s.set_rec_painted(r_sei, true); s.set_rec_argument(r_sei, false);
        s.set_rec_unifield(r_sei, false); s.set_rec_variant(r_sei, false);
        s.set_rec_assignable(r_sei, false); s.set_rec_comparable(r_sei, false); s.set_rec_private_fields(r_sei, true);
        s.set_rec_ref_field(r_sei, false); s.set_rec_default(r_sei, false); s.set_rec_voidable(r_sei, false);
        s.set_rec_length(r_sei, 0);
        s.set_rec_field_ctx(r_sei, CTX_NULL);
        s.set_rec_monitored(r_sei, false);
        s.set_rec_link_tag(r_sei, 0); // notLinked
        s.set_rec_field_ctx(r_sei, ctx);
        s.set_se_mark3(r_sei, true);
        r_sei
    }

    // id translation

    fn p3p_append_se_chain(&mut self, ctx: CTXIndex, chain: ISEIndex) {
        if chain == ISE_NULL {}
        else {
            let mut last = self.own.ctx_se_list(ctx);
            if last == ISE_NULL { self.own.set_ctx_se_list(ctx, chain) } else {
                loop { let next = self.own.next_se(last); if next == ISE_NULL { break } last = next }
                self.own.set_se_link(last, chain);
            }
        }
    }

    fn p3p_ctx_vars(&mut self, ctx: CTXIndex) -> u32 {
        let mut n = 0;
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if self.own.id_type(sei) != TYPE_TYPE { n += 1 }
            sei = self.own.next_se(sei);
        }
        n
    }

    fn p3p_allocate_a_list(&mut self, ctx: CTXIndex) -> ANode {
        let max_items = self.own.ctx_entries(ctx);
        ANode { ctx, map: Vec::with_capacity(max_items as usize) }
    }

    // mapping

    fn p3p_allocate_copy_entries(&mut self, n_vars: u32) -> ISEIndex {
        if n_vars == 0 { ISE_NULL } else {
            if self.p3.copy_ctx == CTX_NULL {
                let level = self.own.bb_level(self.p3.current_enclosing);
                self.p3.copy_ctx = self.own.new_ctx(level);
            }
            let copy_ctx = self.p3.copy_ctx;
            let se_chain = self.own.make_se_chain(copy_ctx, n_vars, true);
            self.p3p_append_se_chain(copy_ctx, se_chain);
            se_chain
        }
    }

    fn p3p_fill_arg_se(&mut self, copy: ISEIndex, master: ISEIndex) {
        self.own.copy_arg_se(copy, master);
        if self.own.se_mark4(copy) { self.own.set_id_value(copy, 0) } // FromTreeIndex[Tree.NullIndex]
        self.own.set_se_mark4(copy, false);
        self.own.set_id_info(copy, 0);
    }

    fn p3p_extract_args(&mut self, arg_type: RecordSEIndex, formal_ctx: CTXIndex, node: TreeIndex) -> u32 {
        let mut a_link = self.p3p_allocate_a_list(formal_ctx);
        let n_vars = self.own.ctx_entries(formal_ctx);
        let se_chain = self.p3p_allocate_copy_entries(n_vars);
        let n_assigns;
        let mut sei2 = se_chain;
        let mut sei1 = self.own.first_ctx_se(formal_ctx);
        while sei1 != ISE_NULL {
            let val = Link::symbol(sei2);
            self.p3p_fill_arg_se(sei2, sei1);
            self.own.push_tree(val);
            self.own.push_tree(TREE_NULL);
            self.own.push_node(nn::ASSIGN, 2);
            self.own.set_info(self.data.text_index);
            self.p3_incr_count(sei2);
            a_link.map.push(AItem { id: sei1, name: false, val });
            sei2 = self.own.next_se(sei2);
            sei1 = self.own.next_se(sei1);
        }
        if n_vars == 0 { n_assigns = 0 } else {
            self.own.push_list(n_vars as i32);
            self.own.push_node(nn::EXLIST, 1);
            self.own.set_info(arg_type);
            self.own.push_tree(self.own.son(node, 2));
            self.own.set_son(node, 2, TREE_NULL);
            self.own.push_node(nn::EXTRACT, 2);
            self.own.set_info(self.data.text_index);
            n_assigns = 1;
        }
        self.p3_push_a_list(a_link);
        n_assigns
    }

    fn p3p_map_args(&mut self, formal_ctx: CTXIndex, node: TreeIndex) -> u32 {
        let mut n_assigns = 0;
        let mut a_link = self.p3p_allocate_a_list(formal_ctx);
        let s2 = self.own.son(node, 2);
        let n_vars = self.p3p_count_vars(formal_ctx, s2);
        let se_chain = self.p3p_allocate_copy_entries(n_vars);
        let mut sei1 = self.own.first_ctx_se(formal_ctx);
        let mut sei2 = se_chain;
        let s2 = self.own.son(node, 2);
        let v = self.update_list(s2, &mut |c, t| {
            // MapArg
            let name: bool;
            let val: Link;
            if sei1 == ISE_NULL { t } else {
                if c.p3p_map_by_name(sei1, t) {
                    name = true;
                    c.p3_adjust_for_name(t);
                    val = t;
                } else {
                    c.p3p_fill_arg_se(sei2, sei1);
                    name = false;
                    val = Link::symbol(sei2);
                    if t != TREE_NULL {
                        c.own.push_tree(val);
                        c.own.push_tree(t);
                        c.own.push_node(nn::ASSIGN, 2);
                        c.own.set_info(c.data.text_index);
                        c.p3_incr_count(sei2);
                        n_assigns += 1;
                    }
                    sei2 = c.own.next_se(sei2);
                }
                a_link.map.push(AItem { id: sei1, name, val });
                sei1 = c.own.next_se(sei1);
                TREE_NULL
            }
        });
        self.own.set_son(node, 2, v);
        self.p3_push_a_list(a_link);
        n_assigns
    }

    fn p3p_map_ids(&mut self, ctx: CTXIndex, chain: ISEIndex, n_refs: u32) {
        let mut a_link = self.p3p_allocate_a_list(ctx);
        let mut sei1 = self.own.first_ctx_se(ctx);
        let mut sei2 = chain;
        while sei1 != ISE_NULL {
            if self.own.id_type(sei1) != TYPE_TYPE {
                self.own.copy_arg_se(sei2, sei1);
                if self.own.se_mark4(sei2) { self.own.set_id_value(sei2, 0) } // FromTreeIndex[Tree.NullIndex]
                self.own.set_id_info(sei2, n_refs);
                a_link.map.push(AItem { id: sei1, name: false, val: Link::symbol(sei2) });
                sei2 = self.own.next_se(sei2);
            }
            sei1 = self.own.next_se(sei1);
        }
        self.p3_push_a_list(a_link);
    }

    fn p3p_unmap_ids(&mut self, decl: Decl) {
        let mut a_link = self.p3_pop_a_list();
        for i in 0..a_link.map.len() {
            if let L::Symbol(index) = a_link.map[i].val.kind() {
                if decl == Decl::Implicit && !a_link.map[i].name { self.own.set_se_mark4(index, true) }
            }
            let v = a_link.map[i].val;
            a_link.map[i].val = self.p3p_discard_tree(v);
        }
        // (dataPtr.zone).FREE[@aLink]
    }

    fn p3p_map_fields(&mut self, old_record: CSEIndex, new_record: CSEIndex, n_refs: u32) {
        let old_ctx = self.own.arg_ctx(old_record);
        if old_ctx != CTX_NULL {
            let mut a_link = self.p3p_allocate_a_list(old_ctx);
            let mut sei1 = self.own.first_ctx_se(old_ctx);
            let mut sei2 = self.own.first_ctx_se(self.own.arg_ctx(new_record));
            while sei1 != ISE_NULL {
                self.own.set_id_info(sei2, n_refs);
                a_link.map.push(AItem { id: sei1, name: false, val: Link::symbol(sei2) });
                sei1 = self.own.next_se(sei1);
                sei2 = self.own.next_se(sei2);
            }
            self.p3_push_a_list(a_link);
        }
    }

    fn p3p_map_formals(&mut self, old_type: CSEIndex, new_type: CSEIndex) {
        if self.own.cons_tag(new_type) == tc::TRANSFER {
            if self.own.cons_tag(old_type) == tc::TRANSFER {
                let (oi, ni) = (self.own.xfer_type_in(old_type), self.own.xfer_type_in(new_type));
                self.p3p_map_fields(oi, ni, 1);
                let (oo, no) = (self.own.xfer_type_out(old_type), self.own.xfer_type_out(new_type));
                self.p3p_map_fields(oo, no, 0);
            } else { panic!("MapFormals") }
        }
    }

    fn p3p_unmap_formals(&mut self, type_: CSEIndex) {
        if self.own.cons_tag(type_) == tc::TRANSFER {
            if self.own.arg_ctx(self.own.xfer_type_out(type_)) != CTX_NULL { self.p3p_unmap_ids(Decl::Implicit) }
            if self.own.arg_ctx(self.own.xfer_type_in(type_)) != CTX_NULL { self.p3p_unmap_ids(Decl::Implicit) }
        }
    }

    // nested calls

    fn p3p_thread_subst(&mut self, node: TreeIndex, dest: Link) {
        let mut node = node;
        let d_thread = self.own.get_node(self.own.nth_son(dest, 1));
        if self.p3.copying {
            let mut s_thread;
            loop {
                s_thread = self.own.get_node(self.own.son(node, 1));
                if self.own.tn_name(s_thread) != nn::THREAD { panic!("ThreadSubst") }
                if self.own.son(s_thread, 2) == TREE_NULL { break }
                node = self.own.get_node(self.own.son(s_thread, 2));
            }
            self.own.set_son(d_thread, 2, TREE_NULL);
            self.own.set_son(s_thread, 2, dest);
            self.own.set_shared(dest, true);
        }
        let ce = self.p3.current_enclosing;
        self.own.set_tn_info(d_thread, ce);
    }
}
