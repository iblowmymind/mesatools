//! Pass3B: the module header: directory, sharing, imports and exports.

use super::*;
use super::super::alloc;
use super::super::log::ec;
use super::super::Compiler;

/// Pass3B.HashTest.
type HashTest<'a> = &'a mut dyn FnMut(&mut Compiler, HTIndex) -> bool;

impl Compiler {
    pub fn p3_pass3b_init(&mut self) {}

    fn p3b_get_se(&self, t: Link) -> ISEIndex {
        match t.kind() {
            L::Symbol(index) => index,
            L::Subtree(index) => self.p3b_get_se(self.own.son(index, 1)),
            _ => panic!("Pass3B.GetSe"),
        }
    }

    fn p3b_item_label(&self, node: TreeIndex) -> ISEIndex { self.p3b_get_se(self.own.son(node, 1)) }

    fn p3b_member_id(&mut self, hti: HTIndex, list: Link) -> bool {
        fn test_item(s: &SymTab, t: Link, hti: HTIndex, found: &mut bool) -> bool {
            match t.kind() {
                L::Hash(index) => if index == hti { *found = true; true } else { false },
                L::Subtree(index) => test_item(s, s.son(index, 1), hti, found),
                _ => false,
            }
        }
        let mut found = false;
        self.search_list(list, &mut |c, t| test_item(&c.own, t, hti, &mut found));
        found
    }

    // module header

    pub fn p3_header(&mut self, node: TreeIndex) {
        let mut test_shared = |c: &mut Compiler, hti: HTIndex| {
            let (s3, s4) = (c.own.son(node, 3), c.own.son(node, 4));
            c.p3b_member_id(hti, s3) || c.p3b_member_id(hti, s4)
        };
        self.p3b_directory(self.own.son(node, 1), &mut test_shared);
        self.scan_list(self.own.son(node, 4), &mut |c, t| c.p3b_sharing(t));
        self.p3_push_ctx(self.data.outer_ctx); self.p3_push_ctx(self.data.module_ctx);
        self.p3b_interfaces(self.own.son(node, 2), self.own.son(node, 3));
        self.p3_pop_ctx(); self.p3_pop_ctx();
    }

    // directory processing

    fn p3b_directory(&mut self, directory: Link, shared: HashTest) {
        let id = self.own.id_hash(self.own.bb_id(ROOT_BTI));
        self.own.set_md_module_id(OWN_MDI, id);
        let n_id_lists = self.p3b_directory_scan(directory);
        self.p3_make_id_table(n_id_lists);
        self.p3b_directory_decls(directory, shared);
    }

    fn p3b_directory_scan(&mut self, t: Link) -> u32 {
        let mut n_lists = 0u32;
        let mut i = 0usize;
        let n = self.own.list_length(t);
        let mut n_args = self.data.file_map.len() as u32;
        self.copier_create_file_table(n);
        self.p3.mdi_map = vec![0; n as usize];
        self.scan_list(t, &mut |c, t| {
            // FileEntry
            let node = c.own.get_node(t);
            let id = c.own.id_hash(c.p3b_item_label(node));
            let s = if n_args != 0 { c.p3b_find_arg(id) } else { None };
            let s: Vec<u8> = match s {
                Some(s) => { n_args -= 1; s }
                None if c.own.son(node, 2).tag() == 3 => c.p3b_tree_string_value(c.own.son(node, 2)),
                None => c.own.ht_bytes(id),
            };
            c.p3.mdi_map[i] = c.copier_enter_file(id, &s);
            i += 1;
            if c.own.son(node, 3) != TREE_NULL { n_lists += 1 }
        });
        // see if files are there
        for i in 0..n as usize {
            // `! Copier.FileProblem => logged ← TRUE` (to let Pass3 report
            // missing files): the Copier logs FileProblem itself, so a new
            // error during the call means it was raised and logged.
            let errors = self.data.n_errors;
            let h = self.copier_get_symbol_table(self.p3.mdi_map[i]);
            let logged = self.data.n_errors != errors;
            match h {
                None => if !logged { let f = self.own.md_file_id(self.p3.mdi_map[i]); self.log_error_hti(ec::FILE_NAME, f) },
                Some(h) => self.copier_free_symbol_table(h),
            }
        }
        n_lists
    }

    /// FindArg: the file map's value for the key `id` (CommandUtil.KeyValue,
    /// which compares keys ignoring case), or NIL.
    fn p3b_find_arg(&self, id: HTIndex) -> Option<Vec<u8>> {
        let key = self.own.ht_bytes(id);
        self.data.file_map.iter().find(|(k, _)| k.as_bytes().eq_ignore_ascii_case(&key)).map(|(_, v)| v.as_bytes().to_vec())
    }

    fn p3b_tree_string_value(&self, t: Link) -> Vec<u8> {
        match t.kind() {
            L::Str(index) => self.own.string_value(index),
            _ => panic!("Pass3B.TreeStringValue"),
        }
    }

    fn p3b_directory_decls(&mut self, directory: Link, shared: HashTest) {
        let mut i = 0usize;
        self.scan_list(directory, &mut |c, t| {
            // DirectoryItem
            let node = c.own.get_node(t);
            let sei = c.p3b_item_label(node);
            let key = match c.own.son(node, 2).kind() { L::Hash(index) => index, _ => c.own.id_hash(sei) };
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            c.own.set_tn_attr2(node, MARK); c.own.set_tn_attr3(node, MARK);
            // Copier.UnknownModule is logged (moduleId) and resumed by the Copier.
            c.copier_fill_module(sei, key, c.p3.mdi_map[i]);
            let type_ = c.own.under_type(c.own.id_type(sei));
            let ctx = match c.own.cons_tag(type_) {
                tc::DEFINITION => c.own.def_ctx(type_),
                tc::TRANSFER => {
                    let bti = c.own.id_info(sei);
                    if bti != BT_NULL { c.own.bb_local_ctx(bti) } else { CTX_NULL }
                }
                _ => CTX_NULL,
            };
            if ctx != CTX_NULL {
                if c.own.ctx_tag(ctx) == ctx_tag::INCLUDED {
                    let m = c.own.ctx_module(ctx);
                    let h = c.own.id_hash(sei);
                    let v = shared(c, h);
                    c.own.set_md_shared(m, v);
                }
                let s3 = c.own.son(node, 3);
                let v = c.p3b_included_ids(ctx, s3);
                c.own.set_son(node, 3, v);
            }
            i += 1;
            c.data.text_index = save_index;
        });
        self.p3.mdi_map = Vec::new();
    }

    fn p3b_included_ids(&mut self, ctx: CTXIndex, list: Link) -> Link {
        if self.own.ctx_tag(ctx) != ctx_tag::INCLUDED { panic!("Pass3B.IncludedIds") }
        if list == TREE_NULL { return TREE_NULL }
        let included_ctx = ctx;
        self.own.set_ctx_restricted(ctx, true);
        let val = self.update_list(list, &mut |c, t| {
            // IncludedId
            let hti = match t.kind() { L::Hash(index) => index, _ => panic!("Pass3B.IncludedId") };
            let (found, sei, update);
            let s = c.own.search_context(hti, ctx);
            if s == ISE_NULL {
                let (f, s) = c.copier_search_file_ctx(hti, included_ctx);
                found = f; sei = s; update = found;
            } else {
                sei = s;
                found = true; update = c.own.link_mode(sei) == linkage::MANIFEST;
                let mut duplicate = false;
                c.search_list(list, &mut |_, t| match t.kind() {
                    L::Symbol(index) => if index == sei { duplicate = true; true } else { false },
                    _ => true,
                });
                if duplicate { c.log_error_hti(ec::DUPLICATE_ID, hti) }
            }
            if found {
                if !c.own.id_public(sei) && !c.p3_shared(included_ctx) {
                    c.log_error_hti(ec::NO_ACCESS, hti); c.own.set_id_public(sei, true);
                }
                if update { c.own.set_id_ctx(sei, CTX_NULL) }
                Link::symbol(sei)
            } else { c.log_error_hti(ec::UNKNOWN_ID, hti); t }
        });
        self.p3_enter_id_list(included_ctx, val);
        val
    }

    fn p3b_sharing(&mut self, t: Link) {
        let hti = self.own.get_hash(t);
        let sei = self.own.search_context(hti, self.data.module_ctx);
        if sei == ISE_NULL { self.log_error_hti(ec::UNKNOWN_ID, hti) }
        else {
            let type_ = self.own.under_type(self.own.id_type(sei));
            let mut ctx = CTX_NULL;
            match self.own.cons_tag(type_) {
                tc::DEFINITION => ctx = self.own.def_ctx(type_),
                tc::TRANSFER => {
                    if self.own.se_mark4(sei) && self.own.id_constant(sei) && self.own.xfer_mode_of(type_) == xm::PROGRAM {
                        ctx = self.own.bb_local_ctx(self.own.id_info(sei));
                    }
                }
                _ => {}
            }
            if ctx == CTX_NULL && type_ != TYPE_ANY { self.log_error_hti(ec::TYPE_CLASH, hti) }
        }
    }

    fn p3b_import_type(&mut self, mdi: MDIndex) -> CSEIndex {
        let mut sei = self.own.first_ctx_se(self.data.module_ctx);
        let mut found = false;
        while sei != ISE_NULL {
            let type_ = self.own.under_type(self.own.id_type(sei));
            if self.own.cons_tag(type_) == tc::DEFINITION {
                let c = self.own.def_ctx(type_);
                if self.own.ctx_tag(c) == ctx_tag::IMPORTED && self.own.ctx_module(self.own.ctx_include_link(c)) == mdi { found = true; break }
            }
            sei = self.own.next_se(sei);
        }
        if !found {
            sei = self.own.make_ctx_se(self.own.md_module_id(mdi), CTX_NULL);
            let h = self.own.id_hash(sei);
            self.copier_fill_module(sei, h, mdi);
        }
        self.own.under_type(self.own.id_type(sei))
    }

    // import/export processing

    fn p3b_interfaces(&mut self, imports: Link, exports: Link) {
        self.scan_list(imports, &mut |c, t| c.p3b_import_item(t));
        self.scan_list(exports, &mut |c, t| c.p3b_export_item(t));
    }

    fn p3b_import_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let sei = self.p3b_item_label(node);
        let type_;
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        self.own.set_tn_attr2(node, MARK); self.own.set_tn_attr3(node, MARK);
        let v = self.p3_exp(self.own.son(node, 2), TYPE_ANY);
        self.own.set_son(node, 2, v);
        let v_type = self.p3_r_type(); let mut const_ = self.p3_r_attr().const_; self.p3_r_pop();
        match self.own.cons_tag(v_type) {
            tc::DEFINITION => {
                if self.own.ctx_tag(self.own.def_ctx(v_type)) == ctx_tag::INCLUDED {
                    type_ = self.p3b_import_instance(v_type, self.own.tn_attr1(node));
                    if self.own.tn_attr1(node) && self.data.interface { self.log_error_sei(ec::NON_DEFINITION, sei) }
                } else {
                    type_ = TYPE_ANY; self.log_error_tree(ec::NOT_PORTABLE, self.own.son(node, 2));
                }
            }
            tc::TRANSFER => {
                if self.own.xfer_mode_of(v_type) != xm::PROGRAM || self.data.interface {
                    self.log_error_tree(ec::NOT_PORTABLE, self.own.son(node, 2));
                }
                self.own.set_id_immutable(sei, true);
                let r = self.p3_make_frame_record(self.own.son(node, 2));
                let r = self.p3_make_ref_type(r, TYPE_ANY, false, false, false);
                type_ = self.p3_make_long_type(r, TYPE_ANY);
                const_ = false;
            }
            _ => {
                if v_type != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
                type_ = TYPE_ANY;
            }
        }
        self.own.set_id_type(sei, type_);
        self.own.set_id_immutable(sei, true);
        self.own.set_id_constant(sei, const_);
        self.own.set_id_info(sei, 1);
        self.own.set_se_mark3(sei, true);
        self.data.text_index = save_index;
    }

    fn p3b_import_instance(&mut self, i_type: CSEIndex, named: bool) -> CSEIndex {
        if self.own.cons_tag(i_type) != tc::DEFINITION { return TYPE_ANY }
        let def_ctx = self.own.def_ctx(i_type);
        if self.own.ctx_tag(def_ctx) != ctx_tag::INCLUDED { panic!("Pass3B.ImportInstance") }
        let ctx = self.p3b_new_imported_ctx(def_ctx);
        let type_ = self.own.make_non_ctx_se(SIZE_DEFINITION);
        self.own.set_se_mark3(type_, true); self.own.set_se_mark4(type_, true);
        self.own.set_cons_tag(type_, tc::DEFINITION);
        self.own.set_def_named(type_, named);
        self.own.set_def_ctx(type_, ctx);
        if !named { let m = self.own.ctx_module(def_ctx); self.own.set_md_default_import(m, ctx) }
        type_
    }

    fn p3b_new_imported_ctx(&mut self, link: CTXIndex) -> CTXIndex {
        let ctx = self.own.a.words(alloc::CTX, SIZE_CTX_IMPORTED);
        self.own.zero(alloc::CTX, ctx, SIZE_CTX_IMPORTED);
        self.own.set_ctx_se_list(ctx, ISE_NULL);
        let level = self.own.ctx_level(link);
        self.own.set_ctx_level(ctx, level);
        self.own.set_ctx_tag(ctx, ctx_tag::IMPORTED);
        self.own.set_ctx_include_link(ctx, link);
        ctx
    }

    fn p3b_export_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        let v = self.p3_exp(self.own.son(node, 2), TYPE_ANY);
        self.own.set_son(node, 2, v);
        let type_ = self.p3_r_type(); self.p3_r_pop();
        if self.own.cons_tag(type_) == tc::DEFINITION {
            let d = self.own.def_ctx(type_);
            if self.own.ctx_tag(d) == ctx_tag::INCLUDED { let m = self.own.ctx_module(d); self.own.set_md_exported(m, true) }
            else { self.log_error_tree(ec::NOT_PORTABLE, self.own.son(node, 2)) }
        } else if type_ != TYPE_ANY { self.log_error_tree(ec::TYPE_CLASH, self.own.son(node, 2)) }
        self.data.text_index = save_index;
    }

    pub fn p3_set_default_import(&mut self, i_ctx: CTXIndex, implicit_ok: bool) {
        let mdi = self.own.ctx_module(i_ctx);
        if self.own.md_default_import(mdi) == CTX_NULL {
            let mut n = 0u32;
            if self.data.import_ctx == CTX_NULL { self.data.import_ctx = self.own.new_ctx(LG) }
            let mut sei = self.own.first_ctx_se(self.data.import_ctx);
            while sei != ISE_NULL {
                let type_ = self.own.under_type(self.own.id_type(sei));
                if self.own.cons_tag(type_) == tc::DEFINITION {
                    let c = self.own.def_ctx(type_);
                    if self.own.ctx_tag(c) == ctx_tag::IMPORTED && self.own.ctx_module(self.own.ctx_include_link(c)) == mdi {
                        self.own.set_md_default_import(mdi, c); n += 1;
                    }
                }
                sei = self.own.next_se(sei);
            }
            match n {
                0 => {
                    if !implicit_ok { let m = self.own.md_module_id(mdi); self.log_error_hti(ec::MISSING_IMPORT, m) }
                    let sei = self.own.make_ctx_se(HT_NULL, self.data.import_ctx);
                    let hti = self.own.md_module_id(mdi);
                    if self.own.fill_ctx_se(sei, hti, false) { self.log_error_hti(ec::MISSING_IMPORT, hti) }
                    self.own.set_id_immutable(sei, true); self.own.set_id_constant(sei, true);
                    self.own.set_id_link_space(sei, false); self.own.set_id_extended(sei, false);
                    let it = self.p3b_import_type(mdi);
                    let t = self.p3b_import_instance(it, false);
                    self.own.set_id_type(sei, t);
                    self.own.set_id_info(sei, 1);
                    self.own.set_id_value(sei, 0);
                    self.own.set_se_mark3(sei, true); self.own.set_se_mark4(sei, false);
                }
                1 => {}
                _ => { let m = self.own.md_module_id(mdi); self.log_error_hti(ec::MISSING_IMPORT, m) }
            }
            if self.own.md_default_import(mdi) == CTX_NULL {
                let c = self.p3b_new_imported_ctx(i_ctx);
                self.own.set_md_default_import(mdi, c);
            }
        }
    }
}
