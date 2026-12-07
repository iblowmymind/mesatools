//! Pass2: contexts and symbol entries for declarations, and the body table.
//!
//! OWNER: agent A.

use super::alloc::BODY;
use super::log::ec;
use super::nn;
use super::symtab::*;
use super::Compiler;

/// Pass2.ContextInfo.
#[derive(Clone, Copy, Debug, Default)]
pub struct ContextInfo {
    pub ctx: CTXIndex,
    pub static_level: u32,
    pub se_chain: ISEIndex,
}

/// The handler a NameClash signal reaches (the ENABLEs of P2Unit, Union and MakeTagType).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ClashHandler {
    #[default]
    DuplicateId,
    DuplicateTag,
    Silent,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub current: ContextInfo,
    pub lock_lambda: TreeIndex,
    /// btLink: which (sibling 0, parent 1) and index.
    pub bt_link: (u32, BTIndex),
    pub catch_parent: ISEIndex,
    pub clash: ClashHandler,
}

impl Compiler {
    fn p2_new_context(&mut self, level: u32, entries: u32, unique: bool) {
        self.p2.current.static_level = level;
        if entries == 0 && !unique {
            self.p2.current.ctx = CTX_NULL;
            self.p2.current.se_chain = ISE_NULL;
        } else {
            let ctx = self.own.new_ctx(level);
            self.p2.current.ctx = ctx;
            let chain = self.own.make_se_chain(ctx, entries, level == LG);
            self.own.set_ctx_se_list(ctx, chain);
            self.p2.current.se_chain = chain;
        }
    }

    /// NextLevel with the default StaticNestError handler (log, resume).
    fn p2_next_level(&mut self, cl: u32) -> u32 {
        let (l, err) = self.own.next_level(cl);
        if err { self.log_error(ec::STATIC_NESTING) }
        l
    }

    /// FillCtxSe with the NameClash handler in force.
    fn p2_fill_ctx_se(&mut self, sei: ISEIndex, hti: HTIndex, public: bool) {
        if self.own.fill_ctx_se(sei, hti, public) {
            match self.p2.clash {
                ClashHandler::DuplicateId => self.log_error_hti(ec::DUPLICATE_ID, hti),
                ClashHandler::DuplicateTag => self.log_error_hti(ec::DUPLICATE_TAG, hti),
                ClashHandler::Silent => {}
            }
        }
    }

    // main driver

    pub fn p2_unit(&mut self, t: Link) -> Link {
        let node = self.own.get_node(t);
        self.p2.clash = ClashHandler::DuplicateId;
        self.data.text_index = self.own.tn_info(node);
        self.data.body_index = CBT_NULL;
        self.data.n_bodies = 0; self.data.n_inner_bodies = 0; self.data.n_sig_codes = 0;
        self.data.catch_index = 0;
        self.p2.bt_link = (body::PARENT, BT_NULL);
        self.p2.catch_parent = ISE_NULL;
        let entries = self.own.list_length(self.own.son(node, 1)) + self.p2_count_ids(self.own.son(node, 6));
        self.p2_new_context(LZ, entries, false);
        self.data.module_ctx = self.p2.current.ctx;
        let s1 = self.own.son(node, 1);
        self.scan_list(s1, &mut |c, t| c.p2_id_item(t));
        self.p2_import_list(self.own.son(node, 2));
        // process LOCKS clause
        self.data.monitored = self.own.son(node, 5) != TREE_NULL;
        self.p2.lock_lambda = self.p2_lambda(self.own.son(node, 5), LL);
        self.p2_main_body(self.own.son(node, 6));
        self.data.def_body_limit = self.own.a.top(BODY);
        t
    }

    fn p2_import_list(&mut self, t: Link) {
        let saved = self.p2.current;
        self.p2_new_context(LG, self.own.list_length(t), false);
        self.data.import_ctx = self.p2.current.ctx;
        self.scan_list(t, &mut |c, t| c.p2_id_item(t));
        self.p2.current = saved;
    }

    fn p2_main_body(&mut self, t: Link) {
        let s2 = self.own.nth_son(t, 2);
        self.data.interface = self.own.op_name(s2) == nn::DEFINITION_TC;
        self.p2_decl_list(t, SE_NULL);
        self.p2_body_list(ROOT_BTI);
    }

    // monitor lock processing

    fn p2_lambda(&mut self, item: Link, level: u32) -> TreeIndex {
        let node = self.own.get_node(item);
        if node != 0 {
            let saved = self.p2.current;
            let n = self.p2_count_ids(self.own.son(node, 1));
            self.p2_new_context(level, n, false);
            self.own.set_tn_info(node, self.p2.current.ctx);
            self.p2_decl_list(self.own.son(node, 1), SE_NULL);
            self.p2_exp(self.own.son(node, 2));
            self.p2.current = saved;
        }
        node
    }

    fn p2_implicit_lock(&mut self) {
        let sei = self.p2.current.se_chain;
        let ll = self.p2.lock_lambda;
        let list = self.own.son(ll, 2);
        let public = self.own.tn_attr2(ll);
        let v = self.p2_ids(list, public, false, 0);
        self.own.set_son(ll, 2, v);
        self.own.set_id_type(sei, self.data.id_lock);
        self.own.set_id_info(sei, 1);
        self.own.set_se_mark3(sei, true);
    }

    // body processing

    fn p2_allocate_body(&mut self, node: TreeIndex, id: ISEIndex) -> CBTIndex {
        // queue body for later processing; force nesting message here
        let bti;
        match self.p2_next_level(self.p2.current.static_level) {
            LG | LL => {
                bti = self.own.a.words(BODY, SIZE_BODY_OUTER);
                self.own.zero(BODY, bti, SIZE_BODY_OUTER);
                self.own.set_bb_kind(bti, body::CALLABLE);
                self.own.set_bb_nesting(bti, body::OUTER);
            }
            _ => {
                bti = self.own.a.words(BODY, SIZE_BODY_INNER);
                self.own.zero(BODY, bti, SIZE_BODY_INNER);
                self.own.set_bb_kind(bti, body::CALLABLE);
                self.own.set_bb_nesting(bti, body::INNER);
            }
        }
        self.own.set_bb_first_son(bti, BT_NULL);
        self.own.set_bb_source_index(bti, self.data.text_index);
        self.own.set_bb_info_mark(bti, body::INTERNAL);
        self.own.set_bb_body_tree(bti, node);
        self.own.set_bb_thread(bti, 0);
        self.own.set_bb_id(bti, id);
        self.own.set_bb_entry(bti, false);
        self.own.set_bb_internal(bti, false);
        // conservative initial approximations
        self.own.set_bb_io_type(bti, TYPE_ANY);
        self.own.set_bb_no_xfers(bti, false);
        self.own.set_bb_safe(bti, false); self.own.set_bb_arg_updated(bti, true);
        self.own.set_bb_name_safe(bti, false); self.own.set_bb_needs_fixup(bti, false);
        self.p2_link_body(bti);
        bti
    }

    fn p2_link_body(&mut self, bti: BTIndex) {
        let (which, index) = self.p2.bt_link;
        if which == body::PARENT {
            self.own.set_bb_link_which(bti, which);
            self.own.set_bb_link_index(bti, index);
            if index != BT_NULL { self.own.set_bb_first_son(index, bti) }
            else if bti != ROOT_BTI { panic!("Pass2.LinkBody") }
        } else {
            let (w, i) = (self.own.bb_link_which(index), self.own.bb_link_index(index));
            self.own.set_bb_link_which(bti, w);
            self.own.set_bb_link_index(bti, i);
            self.own.set_bb_link_which(index, body::SIBLING);
            self.own.set_bb_link_index(index, bti);
        }
    }

    fn p2_set_entry_attr(&mut self, t: Link, attr: u32) {
        if self.own.op_name(t) != nn::BODY || !self.data.monitored { self.log_error(ec::MISPLACED_ENTRY) }
        else {
            let node = self.own.get_node(t);
            let bti = self.own.tn_info(node);
            match attr {
                nn::ENTRY => self.own.set_bb_entry(bti, true),
                nn::INTERNAL => self.own.set_bb_internal(bti, true),
                _ => {}
            }
        }
    }

    fn p2_body_list(&mut self, first_bti: BTIndex) {
        let mut bti = first_bti;
        while bti != BT_NULL {
            if self.own.bb_kind(bti) == body::CALLABLE && self.own.bb_nesting(bti) != body::CATCH { self.p2_body(bti) }
            if self.own.bb_link_which(bti) == body::PARENT { break }
            bti = self.own.bb_link_index(bti);
        }
    }

    fn p2_body(&mut self, bti: CBTIndex) {
        if self.own.bb_info_mark(bti) != body::INTERNAL { panic!("Pass2.Body") }
        let node = self.own.bb_body_tree(bti);
        let old_body_index = self.data.body_index;
        let old_bt_link = self.p2.bt_link;
        let old_catch_parent = self.p2.catch_parent;
        let saved = self.p2.current;
        self.data.body_index = bti;
        self.p2.bt_link = (body::PARENT, bti);
        self.p2.catch_parent = self.own.bb_id(bti);
        let (level, _) = self.own.next_level(saved.static_level); // StaticNestError => RESUME
        let n_locks = if level == LG && self.data.monitored && self.own.tn_attr1(self.p2.lock_lambda) { 1 } else { 0 };
        let n = n_locks + self.p2_count_ids(self.own.son(node, 2));
        self.p2_new_context(level, n, level == LG);
        let ctx = self.p2.current.ctx;
        self.own.set_bb_local_ctx(bti, ctx);
        self.own.set_bb_level(bti, SymTab::block_level(level));
        self.own.set_bb_monitored(bti, n_locks != 0);
        self.own.set_bb_inline(bti, self.own.tn_attr3(node));
        let typ = if ctx == CTX_NULL || self.own.bb_inline(bti) { RECORD_SE_NULL }
            else { let m = self.own.bb_monitored(bti); self.p2_body_type(ctx, m) };
        self.own.set_bb_type(bti, typ);
        if level == LG {
            if bti != ROOT_BTI { panic!("Pass2.Body: main body") }
            self.data.main_ctx = ctx;
            self.own.set_main_ctx(ctx);
        }
        self.p2_exp_list(self.own.son(node, 1));
        if n_locks != 0 { self.p2_implicit_lock() }
        self.p2_decl_list(self.own.son(node, 2), SE_NULL);
        self.p2_stmt(self.own.son(node, 3));
        self.p2_body_list(self.own.bb_first_son(bti));
        self.p2.current = saved;
        self.data.body_index = old_body_index;
        self.p2.catch_parent = old_catch_parent;
        self.p2.bt_link = old_bt_link;
    }

    fn p2_new_scope(&mut self, node: TreeIndex, decls: Link) -> BTIndex {
        let level = SymTab::block_level(self.p2.current.static_level);
        let n = self.p2_count_ids(decls);
        self.p2_new_context(level, n, false);
        let bti = self.own.a.words(BODY, SIZE_BODY_OTHER);
        let typ = if self.own.bb_inline(self.data.body_index) { RECORD_SE_NULL }
            else { let ctx = self.p2.current.ctx; self.p2_body_type(ctx, false) };
        self.own.zero(BODY, bti, SIZE_BODY_OTHER);
        self.own.set_bb_first_son(bti, BT_NULL);
        self.own.set_bb_type(bti, typ);
        self.own.set_bb_local_ctx(bti, self.p2.current.ctx);
        self.own.set_bb_level(bti, level);
        self.own.set_bb_source_index(bti, self.own.tn_info(node));
        self.own.set_bb_info_mark(bti, body::INTERNAL);
        self.own.set_bb_body_tree(bti, node);
        self.own.set_bb_thread(bti, 0);
        self.own.set_bb_kind(bti, body::OTHER);
        self.p2_link_body(bti);
        self.p2.bt_link = (body::PARENT, bti);
        self.p2_decl_list(decls, SE_NULL);
        bti
    }

    fn p2_new_catch_scope(&mut self, node: TreeIndex) -> CBTIndex {
        // force nesting message here
        let level = self.p2_next_level(SymTab::block_level(self.p2.current.static_level));
        self.p2_new_context(level, 0, false);
        let bti = self.own.a.words(BODY, SIZE_BODY_CATCH);
        self.own.zero(BODY, bti, SIZE_BODY_CATCH);
        self.own.set_bb_first_son(bti, BT_NULL);
        self.own.set_bb_type(bti, RECORD_SE_NULL);
        self.own.set_bb_local_ctx(bti, CTX_NULL);
        self.own.set_bb_level(bti, level);
        self.own.set_bb_source_index(bti, self.own.tn_info(node));
        self.own.set_bb_info_mark(bti, body::INTERNAL);
        self.own.set_bb_body_tree(bti, node);
        self.own.set_bb_thread(bti, 0);
        self.own.set_bb_kind(bti, body::CALLABLE);
        self.own.set_bb_inline(bti, false);
        self.own.set_bb_id(bti, self.p2.catch_parent);
        self.own.set_bb_io_type(bti, CSE_NULL);
        self.own.set_bb_entry_index(bti, 0);
        self.own.set_bb_nesting(bti, body::CATCH);
        self.p2_link_body(bti);
        self.p2.bt_link = (body::PARENT, bti);
        bti
    }

    fn p2_body_type(&mut self, ctx: CTXIndex, monitored: bool) -> RecordSEIndex {
        let r_sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
        self.own.set_cons_tag(r_sei, tc::RECORD);
        self.own.set_rec_machine_dep(r_sei, false);
        self.own.set_rec_painted(r_sei, true);
        self.own.set_rec_argument(r_sei, false);
        self.own.set_rec_private_fields(r_sei, true);
        self.own.set_rec_length(r_sei, 0);
        self.own.set_rec_field_ctx(r_sei, ctx);
        self.own.set_rec_monitored(r_sei, monitored);
        self.own.set_rec_link_tag(r_sei, 0);
        r_sei
    }

    fn p2_code_body(&mut self, node: TreeIndex) {
        let s1 = self.own.son(node, 1);
        self.scan_list(s1, &mut |c, t| c.p2_exp_list(t));
    }

    // declarations

    fn p2_decl_list(&mut self, t: Link, link_id: SEIndex) {
        self.scan_list(t, &mut |c, t| c.p2_decl_item(t, link_id));
    }

    fn p2_decl_item(&mut self, t: Link, link_id: SEIndex) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        let name = self.own.tn_name(node);
        let v = self.p2_ids(self.own.son(node, 1), self.own.tn_attr2(node), name == nn::TYPEDECL, node);
        self.own.set_son(node, 1, v);
        self.own.set_tn_attr2(node, false);
        self.own.set_tn_attr3(node, false);
        match name {
            nn::TYPEDECL => {
                let first = self.p2_first_id(self.own.son(node, 1));
                self.p2_type_exp(self.own.son(node, 2), first, link_id);
                self.p2_exp_list(self.own.son(node, 3));
            }
            nn::DECL => {
                self.p2_type_exp(self.own.son(node, 2), SE_NULL, link_id);
                let id = if self.own.tn_attr1(node) { self.p2_first_id(self.own.son(node, 1)) } else { ISE_NULL };
                let v = self.p2_initial_value(self.own.son(node, 3), id);
                self.own.set_son(node, 3, v);
            }
            _ => self.log_error(ec::UNIMPLEMENTED),
        }
        self.data.text_index = save_index;
    }

    fn p2_count_ids(&mut self, decl_list: Link) -> u32 {
        let mut n = 0;
        self.scan_list(decl_list, &mut |c, t| { let s = c.own.nth_son(t, 1); n += c.own.list_length(s) });
        n
    }

    fn p2_initial_value(&mut self, t: Link, id: ISEIndex) -> Link {
        let mut v = t; // the default
        if t != TREE_NULL {
            match t.kind() {
                L::Subtree(node) => match self.own.tn_name(node) {
                    nn::BODY => {
                        let bti = self.p2_allocate_body(node, id);
                        self.own.set_tn_info(node, bti);
                        if !self.own.tn_attr3(node) {
                            self.data.n_bodies += 1;
                            if self.p2.current.static_level >= LL { self.data.n_inner_bodies += 1 }
                        }
                        self.p2.bt_link = (body::SIBLING, bti);
                    }
                    nn::ENTRY | nn::INTERNAL => {
                        v = self.p2_initial_value(self.own.son(node, 1), id);
                        let name = self.own.tn_name(node);
                        self.p2_set_entry_attr(v, name);
                        self.own.set_son(node, 1, TREE_NULL);
                        self.own.free_node(node);
                    }
                    nn::SIGNALINIT => {
                        self.own.set_tn_info(node, self.data.n_sig_codes);
                        self.data.n_sig_codes += 1;
                    }
                    nn::INLINE => self.p2_code_body(node),
                    _ => self.p2_exp_list(t),
                },
                _ => self.p2_exp_list(t),
            }
        }
        v
    }

    fn p2_id_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        let v = self.p2_ids(self.own.son(node, 1), false, false, node);
        self.own.set_son(node, 1, v);
        self.data.text_index = save_index;
    }

    // id list manipulation

    fn p2_ids(&mut self, list: Link, public: bool, typ: bool, link: TreeIndex) -> Link {
        self.update_list(list, &mut |c, t| c.p2_id(t, public, typ, link))
    }

    fn p2_id(&mut self, t: Link, public: bool, typ: bool, link: TreeIndex) -> Link {
        match t.kind() {
            L::Hash(_) | L::Symbol(_) => {
                let hti = match t.kind() { L::Hash(h) => h, L::Symbol(s) => self.own.id_hash(s), _ => unreachable!() };
                let sei = self.p2.current.se_chain;
                self.p2.current.se_chain = self.own.next_se(sei);
                self.p2_fill_ctx_se(sei, hti, public);
                self.own.set_id_type(sei, if typ { TYPE_TYPE } else { TYPE_ANY });
                self.own.set_id_public(sei, public);
                self.own.set_id_immutable(sei, false); self.own.set_id_constant(sei, false);
                self.own.set_id_value(sei, link);
                self.own.set_id_info(sei, 0);
                self.own.set_id_extended(sei, false); self.own.set_id_link_space(sei, false);
                Link::symbol(sei)
            }
            L::Subtree(node) => {
                let v = self.p2_id(self.own.son(node, 1), public, typ, link);
                self.own.set_son(node, 1, v);
                self.p2_position(self.own.son(node, 2));
                t
            }
            _ => panic!("Pass2.Id"),
        }
    }

    fn p2_first_id(&self, t: Link) -> ISEIndex {
        let head = self.own.list_head(t);
        match head.kind() {
            L::Symbol(sei) => sei,
            L::Subtree(node) => self.p2_first_id(self.own.son(node, 1)),
            _ => panic!("Pass2.FirstId"),
        }
    }

    // type manipulation

    fn p2_type_exp(&mut self, t: Link, type_id: SEIndex, link_id: SEIndex) {
        let node = match t.kind() { L::Subtree(n) => n, _ => return };
        let sei: CSEIndex;
        let s = |c: &Compiler, n: u32| c.own.son(node, n);
        match self.own.tn_name(node) {
            nn::ENUMERATED_TC => {
                sei = self.own.make_non_ctx_se(SIZE_ENUMERATED);
                let ctx = self.p2_enumeration(node);
                self.own.set_cons_tag(sei, tc::ENUMERATED);
                self.own.set_enum_ordered(sei, true); self.own.set_enum_sparse(sei, false);
                self.own.set_enum_machine_dep(sei, self.own.tn_attr2(node));
                self.own.set_enum_unpainted(sei, false);
                self.own.set_enum_value_ctx(sei, ctx);
                self.p2_assign_values(sei, if type_id != SE_NULL { type_id } else { sei });
            }
            nn::RECORD_TC | nn::MONITORED_TC => {
                sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
                let (t_ctx, n_fields) = self.p2_field_list(s(self, 1), LZ, if type_id != SE_NULL { type_id } else { sei });
                let (a1, a2) = (self.own.tn_attr1(node), self.own.tn_attr2(node));
                let monitored = self.own.tn_name(node) == nn::MONITORED_TC;
                self.p2_record_info(sei, a1, true, false, n_fields == 1 && !a2, a2, t_ctx, monitored);
                if monitored && a1 { self.log_error(ec::ATTR_CLASH) }
            }
            nn::VARIANT_TC => {
                sei = self.own.make_non_ctx_se(SIZE_RECORD_LINKED);
                let (a1, a2) = (self.own.tn_attr1(node), self.own.tn_attr2(node));
                let (ctx, _) = self.p2_field_list(s(self, 1), LZ, type_id);
                self.p2_record_info(sei, a1, true, false, false, a2, ctx, false);
                self.own.set_rec_link_tag(sei, 1);
                self.own.set_rec_link_type(sei, link_id);
            }
            nn::POINTER_TC | nn::VAR_TC => {
                sei = self.own.make_non_ctx_se(SIZE_REF);
                self.own.set_cons_tag(sei, tc::REF);
                self.own.set_ref_counted(sei, false);
                self.own.set_ref_var(sei, self.own.tn_name(node) == nn::VAR_TC);
                self.own.set_ref_ordered(sei, self.own.tn_attr1(node));
                self.own.set_ref_basing(sei, self.own.tn_attr2(node));
                self.own.set_ref_list(sei, false);
                self.own.set_ref_read_only(sei, self.own.tn_attr3(node));
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
            }
            nn::ARRAY_TC => {
                sei = self.own.make_non_ctx_se(SIZE_ARRAY);
                self.own.set_cons_tag(sei, tc::ARRAY);
                self.own.set_arr_packed(sei, self.own.tn_attr3(node));
                self.p2_opt_type_exp(s(self, 1));
                self.p2_type_exp(s(self, 2), SE_NULL, SE_NULL);
            }
            nn::ARRAYDESC_TC => {
                sei = self.own.make_non_ctx_se(SIZE_ARRAYDESC);
                self.own.set_cons_tag(sei, tc::ARRAYDESC);
                self.own.set_ad_read_only(sei, self.own.tn_attr3(node));
                self.own.set_ad_var(sei, false);
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
            }
            nn::PROC_TC | nn::PROCESS_TC | nn::PORT_TC | nn::SIGNAL_TC | nn::ERROR_TC | nn::PROGRAM_TC => {
                let mode = match self.own.tn_name(node) {
                    nn::PROC_TC => xm::PROC, nn::PROCESS_TC => xm::PROCESS, nn::PORT_TC => xm::PORT,
                    nn::SIGNAL_TC => xm::SIGNAL, nn::ERROR_TC => xm::ERROR, _ => xm::PROGRAM,
                };
                sei = self.own.make_non_ctx_se(SIZE_TRANSFER);
                let safe = self.own.tn_attr3(node);
                let type_in = self.p2_arg_list(s(self, 1));
                let type_out = self.p2_arg_list(s(self, 2));
                self.own.set_cons_tag(sei, tc::TRANSFER);
                self.own.set_xfer_mode_of(sei, mode);
                self.own.set_xfer_safe(sei, safe);
                self.own.set_xfer_type_in(sei, type_in);
                self.own.set_xfer_type_out(sei, type_out);
            }
            nn::DEFINITION_TC => {
                sei = self.own.make_non_ctx_se(SIZE_DEFINITION);
                self.own.set_cons_tag(sei, tc::DEFINITION);
                self.own.set_def_named(sei, false);
            }
            nn::UNION_TC => sei = self.p2_union(node, link_id),
            nn::SEQUENCE_TC => sei = self.p2_sequence(node),
            nn::RELATIVE_TC => {
                sei = self.own.make_non_ctx_se(SIZE_RELATIVE);
                self.own.set_cons_tag(sei, tc::RELATIVE);
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
                self.p2_type_exp(s(self, 2), SE_NULL, SE_NULL);
            }
            nn::SUBRANGE_TC => {
                sei = self.own.make_non_ctx_se(SIZE_SUBRANGE);
                self.own.set_cons_tag(sei, tc::SUBRANGE);
                self.own.set_sub_filled(sei, false); self.own.set_sub_empty(sei, false);
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
                self.p2_exp(s(self, 2));
            }
            nn::LONG_TC => {
                sei = self.own.make_non_ctx_se(SIZE_LONG);
                self.own.set_cons_tag(sei, tc::LONG);
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
            }
            nn::OPAQUE_TC => {
                sei = self.own.make_non_ctx_se(SIZE_OPAQUE);
                self.own.set_cons_tag(sei, tc::OPAQUE);
                self.own.set_opq_length_known(sei, s(self, 1) != TREE_NULL);
                self.own.set_opq_length(sei, 0);
                let id = if type_id != SE_NULL && !self.own.se_is_cons(type_id) { type_id } else { ISE_NULL };
                self.own.set_opq_id(sei, id);
                self.p2_exp(s(self, 1));
            }
            nn::ZONE_TC => {
                sei = self.own.make_non_ctx_se(SIZE_ZONE);
                self.own.set_cons_tag(sei, tc::ZONE);
                self.own.set_zone_counted(sei, !self.own.tn_attr1(node));
                self.own.set_zone_mds(sei, self.own.tn_attr2(node));
            }
            nn::IMPLICIT_TC | nn::LINK_TC | nn::FRAME_TC => sei = CSE_NULL,
            nn::DOT | nn::DISCRIM_TC => { self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL); sei = CSE_NULL }
            nn::APPLY => {
                self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL);
                self.p2_exp(s(self, 2));
                sei = CSE_NULL;
            }
            _ => { sei = CSE_NULL; self.log_error(ec::NON_TYPE_CONS) }
        }
        self.own.set_tn_info(node, sei);
    }

    /// syms.seb[sei].typeInfo _ record[...] (length and linkPart left to the caller).
    #[allow(clippy::too_many_arguments)]
    fn p2_record_info(&mut self, sei: CSEIndex, machine_dep: bool, assignable: bool, argument: bool, unifield: bool,
            variant: bool, field_ctx: CTXIndex, monitored: bool) {
        self.own.set_cons_tag(sei, tc::RECORD);
        self.own.set_rec_machine_dep(sei, machine_dep);
        self.own.set_rec_painted(sei, !argument);
        self.own.set_rec_argument(sei, argument);
        self.own.set_rec_unifield(sei, unifield);
        self.own.set_rec_variant(sei, variant);
        self.own.set_rec_assignable(sei, assignable);
        self.own.set_rec_comparable(sei, false);
        self.own.set_rec_private_fields(sei, false);
        self.own.set_rec_ref_field(sei, false);
        self.own.set_rec_default(sei, false);
        self.own.set_rec_voidable(sei, true);
        self.own.set_rec_field_ctx(sei, field_ctx);
        self.own.set_rec_monitored(sei, monitored);
    }

    fn p2_opt_type_exp(&mut self, t: Link) { if t != TREE_NULL { self.p2_type_exp(t, SE_NULL, SE_NULL) } }

    fn p2_enumeration(&mut self, node: TreeIndex) -> CTXIndex {
        let saved = self.p2.current;
        let n = self.own.list_length(self.own.son(node, 1));
        self.p2_new_context(LZ, n, true);
        let ctx = self.p2.current.ctx;
        let v = self.p2_ids(self.own.son(node, 1), self.own.tn_attr1(node), false, 0);
        self.own.set_son(node, 1, v);
        self.p2.current = saved;
        ctx
    }

    fn p2_assign_values(&mut self, typ: CSEIndex, value_type: SEIndex) {
        if self.own.cons_tag(typ) != tc::ENUMERATED { panic!("Pass2.AssignValues") }
        let mut i = 0;
        let mut sei = self.own.first_ctx_se(self.own.enum_value_ctx(typ));
        while sei != SE_NULL {
            self.own.set_id_type(sei, value_type);
            self.own.set_id_info(sei, 0);
            self.own.set_id_value(sei, i);
            i += 1;
            self.own.set_id_immutable(sei, true); self.own.set_id_constant(sei, true);
            self.own.set_se_mark3(sei, true); self.own.set_se_mark4(sei, true);
            sei = self.own.next_se(sei);
        }
        self.own.set_enum_n_values(typ, i);
    }

    fn p2_field_list(&mut self, t: Link, level: u32, type_id: SEIndex) -> (CTXIndex, u32) {
        let saved = self.p2.current;
        let n_fields = self.p2_count_ids(t);
        self.p2_new_context(level, n_fields, true);
        let ctx = self.p2.current.ctx;
        self.p2_decl_list(t, type_id);
        self.p2.current = saved;
        (ctx, n_fields)
    }

    fn p2_arg_list(&mut self, t: Link) -> CSEIndex {
        if t == TREE_NULL { return RECORD_SE_NULL }
        let sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
        let (t_ctx, n_fields) = self.p2_field_list(t, LZ, sei);
        self.p2_record_info(sei, false, true, true, n_fields == 1, false, t_ctx, false);
        sei
    }

    /// TagField; `make_tag_type` is the union's node when the tag type may be made (Union's MakeTagType).
    fn p2_tag_field(&mut self, t: Link, make_tag_type: Option<TreeIndex>) -> ISEIndex {
        let saved = self.p2.current;
        self.p2.current.ctx = CTX_NULL;
        self.p2.current.se_chain = self.own.make_se_chain(CTX_NULL, 1, false);
        self.p2_decl_list(t, SE_NULL);
        let node = self.own.get_node(t);
        let tag_id = self.p2_first_id(self.own.son(node, 1));
        if self.own.op_name(self.own.son(node, 2)) == nn::IMPLICIT_TC {
            let sub_node = self.own.get_node(self.own.son(node, 2));
            match make_tag_type {
                Some(u) => { let ty = self.p2_make_tag_type(u); self.own.set_tn_info(sub_node, ty) }
                None => { self.log_error(ec::ATTR_CLASH); self.own.set_tn_info(sub_node, TYPE_ANY) }
            }
        }
        self.p2.current = saved;
        tag_id
    }

    /// Union's MakeTagType: an enumeration of the variants' names.
    fn p2_make_tag_type(&mut self, node: TreeIndex) -> CSEIndex {
        let saved = self.p2.current;
        let n = self.p2_count_ids(self.own.son(node, 2));
        self.p2_new_context(LZ, n, true);
        let typ = self.own.make_non_ctx_se(SIZE_ENUMERATED);
        self.own.set_cons_tag(typ, tc::ENUMERATED);
        self.own.set_enum_ordered(typ, false); self.own.set_enum_sparse(typ, false);
        self.own.set_enum_machine_dep(typ, false); self.own.set_enum_unpainted(typ, false);
        self.own.set_enum_value_ctx(typ, self.p2.current.ctx);
        let s2 = self.own.son(node, 2);
        self.scan_list(s2, &mut |c, t| {
            // CollectTags: NameClash => RESUME
            let node = c.own.get_node(t);
            let saved = c.p2.clash;
            c.p2.clash = ClashHandler::Silent;
            let v = c.p2_ids(c.own.son(node, 1), c.own.tn_attr2(node), false, 0);
            c.p2.clash = saved;
            c.own.set_son(node, 1, v);
        });
        self.p2_assign_values(typ, typ);
        self.p2.current = saved;
        typ
    }

    fn p2_union(&mut self, node: TreeIndex, link_id: SEIndex) -> CSEIndex {
        let saved = self.p2.current;
        let tag_id = self.p2_tag_field(self.own.son(node, 1), Some(node));
        let n = self.p2_count_ids(self.own.son(node, 2));
        self.p2_new_context(LZ, n, true);
        let saved_clash = self.p2.clash;
        self.p2.clash = ClashHandler::DuplicateTag;
        self.p2_decl_list(self.own.son(node, 2), link_id);
        self.p2.clash = saved_clash;
        let sei = self.own.make_non_ctx_se(SIZE_UNION);
        self.own.set_cons_tag(sei, tc::UNION);
        self.own.set_union_case_ctx(sei, self.p2.current.ctx);
        self.own.set_union_machine_dep(sei, self.own.tn_attr1(node));
        self.own.set_union_overlaid(sei, self.own.tn_attr2(node));
        self.own.set_union_controlled(sei, self.own.id_hash(tag_id) != HT_NULL);
        self.own.set_union_tag_sei(sei, tag_id);
        self.own.set_union_equal_lengths(sei, false);
        self.own.set_union_ref_field(sei, false); self.own.set_union_default(sei, false);
        self.own.set_union_voidable(sei, true);
        self.p2.current = saved;
        sei
    }

    fn p2_sequence(&mut self, node: TreeIndex) -> CSEIndex {
        let tag_id = self.p2_tag_field(self.own.son(node, 1), None);
        if self.own.tn_attr2(node) { self.log_error(ec::ATTR_CLASH) }
        self.p2_type_exp(self.own.son(node, 2), SE_NULL, SE_NULL);
        let sei = self.own.make_non_ctx_se(SIZE_SEQUENCE);
        self.own.set_cons_tag(sei, tc::SEQUENCE);
        self.own.set_seq_packed(sei, self.own.tn_attr3(node));
        self.own.set_seq_controlled(sei, self.own.id_hash(tag_id) != HT_NULL);
        self.own.set_seq_machine_dep(sei, self.own.tn_attr1(node));
        self.own.set_seq_tag_sei(sei, tag_id);
        sei
    }

    // statements

    fn p2_stmt(&mut self, t: Link) {
        let save_index = self.data.text_index;
        if t == TREE_NULL { return }
        if let L::Subtree(node) = t.kind() {
            self.data.text_index = self.own.tn_info(node);
            let s = |c: &Compiler, n: u32| c.own.son(node, n);
            match self.own.tn_name(node) {
                nn::ASSIGN => { self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2)) }
                nn::EXTRACT => { self.p2_exp_list(s(self, 1)); self.p2_exp(s(self, 2)) }
                nn::APPLY => {
                    self.p2_exp(s(self, 1)); self.p2_exp_list(s(self, 2));
                    if self.own.tn_n_sons(node) > 2 { self.p2_catch_phrase(s(self, 3)) }
                }
                nn::BLOCK => self.p2_block(node),
                nn::IF => { self.p2_exp(s(self, 1)); self.p2_stmt(s(self, 2)); self.p2_stmt(s(self, 3)) }
                nn::CASE => {
                    self.p2_exp(s(self, 1));
                    self.p2_selection_list(s(self, 2), false);
                    self.p2_stmt(s(self, 3));
                }
                nn::BIND => {
                    self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2));
                    self.p2_selection_list(s(self, 3), false);
                    self.p2_stmt(s(self, 4));
                }
                nn::DO => self.p2_do_stmt(node),
                nn::RETURN | nn::RESUME => self.p2_exp_list(s(self, 1)),
                nn::LABEL => { self.p2_stmt(s(self, 1)); self.p2_stmt(s(self, 2)) }
                nn::GOTO | nn::EXIT | nn::LOOP | nn::REJECT | nn::CONTINUE | nn::RETRY | nn::SYSERROR | nn::STOP | nn::NULL => {}
                nn::FREE => {
                    self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2));
                    if self.own.tn_n_sons(node) > 3 { self.p2_catch_phrase(s(self, 4)) }
                }
                nn::SIGNAL | nn::ERROR | nn::XERROR | nn::START | nn::RESTART | nn::JOIN | nn::WAIT | nn::NOTIFY
                    | nn::BROADCAST | nn::DSK | nn::LSK | nn::XE | nn::XF => self.p2_exp(s(self, 1)),
                nn::OPEN => { self.p2_exp_list(s(self, 1)); self.p2_stmt(s(self, 2)) }
                nn::ENABLE => { self.p2_catch_phrase(s(self, 1)); self.p2_stmt(s(self, 2)) }
                nn::CHECKED => self.p2_stmt(s(self, 1)),
                nn::LIST => self.scan_list(t, &mut |c, t| c.p2_stmt(t)),
                nn::ITEM => self.p2_stmt(s(self, 2)),
                _ => self.log_error(ec::UNIMPLEMENTED),
            }
        }
        self.data.text_index = save_index;
    }

    fn p2_block(&mut self, node: TreeIndex) {
        let saved = self.p2.current;
        let bti = self.p2_new_scope(node, self.own.son(node, 1));
        self.own.set_tn_info(node, bti);
        self.p2_stmt(self.own.son(node, 2));
        self.p2_body_list(self.own.bb_first_son(bti));
        self.p2.current = saved;
        self.p2.bt_link = (body::SIBLING, bti);
    }

    /// SelectionList; the selection is Exp when `exp`, else Stmt.
    fn p2_selection_list(&mut self, t: Link, exp: bool) {
        self.scan_list(t, &mut |c, t| {
            let node = c.own.get_node(t);
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            if c.own.op_name(c.own.son(node, 1)) != nn::DECL {
                c.p2_exp_list(c.own.son(node, 1));
                if exp { c.p2_exp(c.own.son(node, 2)) } else { c.p2_stmt(c.own.son(node, 2)) }
            } else {
                let saved = c.p2.current;
                let bti = c.p2_new_scope(node, c.own.son(node, 1));
                c.own.set_tn_name(node, nn::DITEM);
                c.own.set_tn_info(node, bti);
                c.own.set_tn_attr3(node, false);
                if exp { c.p2_exp(c.own.son(node, 2)) } else { c.p2_stmt(c.own.son(node, 2)) }
                c.p2.current = saved;
                c.p2.bt_link = (body::SIBLING, bti);
            }
            c.data.text_index = save_index;
        });
    }

    fn p2_do_stmt(&mut self, node: TreeIndex) {
        let saved = self.p2.current;
        let mut bti = BT_NULL;
        if self.own.son(node, 1) != TREE_NULL {
            let sub_node = self.own.get_node(self.own.son(node, 1));
            if self.own.op_name(self.own.son(sub_node, 1)) != nn::DECL { self.p2_exp(self.own.son(sub_node, 1)) }
            else { bti = self.p2_new_scope(node, self.own.son(sub_node, 1)) }
            self.own.set_tn_info(sub_node, bti);
            match self.own.tn_name(sub_node) {
                nn::FORSEQ => { self.p2_exp(self.own.son(sub_node, 2)); self.p2_exp(self.own.son(sub_node, 3)) }
                nn::UPTHRU | nn::DOWNTHRU => self.p2_range(self.own.son(sub_node, 2)),
                _ => panic!("Pass2.DoStmt"),
            }
        }
        self.p2_exp(self.own.son(node, 2));
        self.p2_exp_list(self.own.son(node, 3));
        self.p2_stmt(self.own.son(node, 4));
        self.p2_stmt(self.own.son(node, 5));
        self.p2_stmt(self.own.son(node, 6));
        self.p2.current = saved;
        if bti != BT_NULL { self.p2.bt_link = (body::SIBLING, bti) }
    }

    fn p2_catch_phrase(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let old_body_index = self.data.body_index;
        let saved = self.p2.current;
        let bti = self.p2_new_catch_scope(node);
        self.data.body_index = bti;
        self.own.set_tn_info(node, bti);
        self.p2_selection_list(self.own.son(node, 1), false);
        self.p2_stmt(self.own.son(node, 2));
        self.p2_body_list(self.own.bb_first_son(bti));
        self.p2.current = saved;
        self.data.body_index = old_body_index;
        self.p2.bt_link = (body::SIBLING, bti);
    }

    // expressions

    fn p2_exp(&mut self, t: Link) {
        if t == TREE_NULL { return }
        match t.kind() {
            L::Str(sti) => { let m = self.own.master_string(sti); self.own.string_reference(m) }
            L::Subtree(node) => {
                let s = |c: &Compiler, n: u32| c.own.son(node, n);
                match self.own.tn_name(node) {
                    nn::APPLY => {
                        self.p2_exp(s(self, 1)); self.p2_exp_list(s(self, 2));
                        if self.own.tn_n_sons(node) > 2 { self.p2_catch_phrase(s(self, 3)) }
                    }
                    nn::SIGNALX | nn::ERRORX | nn::STARTX | nn::FORK | nn::JOINX | nn::DOT | nn::UPARROW | nn::UMINUS
                        | nn::NOT | nn::ADDR | nn::CREATE | nn::CAST => self.p2_exp(s(self, 1)),
                    nn::PLUS | nn::MINUS | nn::TIMES | nn::DIV | nn::MOD | nn::REL_E | nn::REL_N | nn::REL_L
                        | nn::REL_GE | nn::REL_G | nn::REL_LE | nn::INT_OO | nn::INT_OC | nn::INT_CO | nn::INT_CC
                        | nn::OR | nn::AND | nn::ASSIGNX => { self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2)) }
                    nn::IN | nn::NOTIN => { self.p2_exp(s(self, 1)); self.p2_range(s(self, 2)) }
                    nn::IFX => { self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2)); self.p2_exp(s(self, 3)) }
                    nn::CASEX => {
                        self.p2_exp(s(self, 1));
                        self.p2_selection_list(s(self, 2), true);
                        self.p2_exp(s(self, 3));
                    }
                    nn::BINDX => {
                        self.p2_exp(s(self, 1)); self.p2_exp(s(self, 2));
                        self.p2_selection_list(s(self, 3), true);
                        self.p2_exp(s(self, 4));
                    }
                    nn::EXTRACTX => { self.p2_exp_list(s(self, 1)); self.p2_exp(s(self, 2)) }
                    nn::PRED | nn::SUCC | nn::ORD | nn::LENGTHEN | nn::FLOAT | nn::ABS | nn::MIN | nn::MAX | nn::BASE
                        | nn::LENGTH | nn::ALL | nn::VAL => self.p2_exp_list(s(self, 1)),
                    nn::ARRAYDESC => {
                        match self.own.list_length(s(self, 1)) {
                            1 => self.p2_exp(s(self, 1)),
                            3 => {
                                let sub_node = self.own.get_node(s(self, 1));
                                self.p2_exp(self.own.son(sub_node, 1)); self.p2_exp(self.own.son(sub_node, 2));
                                self.p2_opt_type_exp(self.own.son(sub_node, 3));
                            }
                            _ => panic!("Pass2.Exp: arraydesc"),
                        }
                    }
                    nn::VOID | nn::CLIT | nn::ATOM | nn::MWCONST | nn::SYSERRORX => {}
                    nn::LLIT => if self.p2.current.static_level == LG { self.p2_exp(s(self, 1)) },
                    nn::LOOPHOLE => { self.p2_exp(s(self, 1)); self.p2_opt_type_exp(s(self, 2)) }
                    nn::NARROW | nn::ISTYPE => {
                        self.p2_exp(s(self, 1)); self.p2_opt_type_exp(s(self, 2));
                        if self.own.tn_n_sons(node) > 2 { self.p2_catch_phrase(s(self, 3)) }
                    }
                    nn::NEW => {
                        self.p2_exp(s(self, 1));
                        self.p2_type_exp(s(self, 2), SE_NULL, SE_NULL);
                        let v = self.p2_initial_value(s(self, 3), ISE_NULL);
                        self.own.set_son(node, 3, v);
                        if self.own.tn_n_sons(node) > 3 { self.p2_catch_phrase(s(self, 4)) }
                    }
                    nn::FIRST | nn::LAST | nn::TYPECODE => self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL),
                    nn::SIZE => { self.p2_type_exp(s(self, 1), SE_NULL, SE_NULL); self.p2_exp(s(self, 2)) }
                    nn::NIL => self.p2_opt_type_exp(s(self, 1)),
                    nn::ITEM => self.p2_exp(s(self, 2)),
                    _ => self.log_error(ec::UNIMPLEMENTED),
                }
            }
            _ => {}
        }
    }

    fn p2_exp_list(&mut self, list: Link) { self.scan_list(list, &mut |c, t| c.p2_exp(t)) }

    fn p2_position(&mut self, t: Link) {
        if self.own.op_name(t) == nn::ITEM {
            let node = self.own.get_node(t);
            self.p2_exp(self.own.son(node, 1)); self.p2_exp(self.own.son(node, 2));
        } else {
            self.p2_exp(t)
        }
    }

    fn p2_range(&mut self, t: Link) {
        match t.kind() {
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::SUBRANGE_TC => { self.p2_type_exp(self.own.son(node, 1), SE_NULL, SE_NULL); self.p2_exp(self.own.son(node, 2)) }
                nn::INT_OO..=nn::INT_CC => self.p2_exp(t),
                _ => self.p2_type_exp(t, SE_NULL, SE_NULL),
            },
            _ => self.p2_type_exp(t, SE_NULL, SE_NULL),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::adapter::tests::prefilled;
    use super::super::Compiler;

    /// Passes 1 and 2 over `src`; the debug print after pass 2, or None after parse errors.
    pub(crate) fn through_pass2(src: &[u8]) -> (Compiler, Option<String>) {
        let mut c = prefilled(src);
        if !c.p1_unit().unwrap() || c.data.n_errors != 0 { return (c, None) }
        let root = c.own.pop_tree();
        c.own.tree_reset();
        let root = c.p2_unit(root);
        c.print_tree_root(root);
        c.print_symbols(true);
        c.print_bodies();
        let t = std::mem::take(&mut c.debug);
        (c, Some(t))
    }

    #[test]
    fn pass2_small() {
        let src = b"DIRECTORY Foo USING [Bar];\rTest: MONITOR = BEGIN\r  Color: TYPE = {red, green, blue};\r  R: TYPE = RECORD [a, b: INTEGER, c: SELECT tag: * FROM x => [p: CARDINAL], y => NULL ENDCASE];\r  x: INTEGER _ 3;\r  s: STRING _ \"abc\";\r  P: ENTRY PROC [a: CARDINAL] RETURNS [CARDINAL] = {\r    FOR i: CARDINAL IN [0..a) DO x _ x + i ENDLOOP;\r    BEGIN y: INTEGER _ 1; x _ y END;\r    RETURN [a+1]};\rEND.\r";
        let (c, t) = through_pass2(src);
        let t = t.unwrap_or_else(|| panic!("{}", c.log.text));
        if std::env::var("SHOW").is_ok() { println!("{t}\n{}", c.log.text) }
        assert_eq!(c.data.n_errors, 0, "{}", c.log.text);
        assert!(t.contains("red"), "{t}");
    }

    /// Passes 1 and 2 over the sources in $MESA_DIR (default: the compiler's own sources).
    #[test]
    #[ignore]
    fn pass2_archive() {
        let dir = std::env::var("MESA_DIR").unwrap_or("/home/claude/yokwe/mesa-archive/Source/AMesa/14.0/Compiler/Friends".into());
        fn walk(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for e in std::fs::read_dir(d).unwrap().filter_map(|e| e.ok()) {
                let p = e.path();
                if p.is_dir() { walk(&p, out) }
                else if p.extension().map_or(false, |x| x.eq_ignore_ascii_case("mesa")) { out.push(p) }
            }
        }
        let mut names = Vec::new();
        walk(std::path::Path::new(&dir), &mut names);
        names.sort();
        let (mut ok, mut bad, mut skipped) = (0, 0, 0);
        for p in names {
            let src = std::fs::read(&p).unwrap();
            let r = std::panic::catch_unwind(|| { let (c, t) = through_pass2(&src); (c.data.n_errors, t.map(|t| t.len()), c.log.text.clone()) });
            match r {
                Ok((0, Some(n), _)) => { ok += 1; if std::env::var("SHOW").is_ok() { println!("{}: {n} bytes", p.display()) } }
                Ok((e, None, _)) => { skipped += 1; if std::env::var("SHOW").is_ok() { println!("{}: {e} parse errors", p.display()) } }
                Ok((e, _, log)) => { bad += 1; println!("{}: {e} errors\n{log}", p.display()) }
                Err(_) => { bad += 1; println!("{}: panic", p.display()) }
            }
        }
        println!("pass2: {ok} ok, {bad} failed, {skipped} not parsed");
        assert_eq!(bad, 0);
    }
}
