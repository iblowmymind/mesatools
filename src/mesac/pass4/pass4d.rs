//! Pass4D: declarations and types (Pass4D.mesa).

use super::super::log::ec;
use super::super::symops::BitAddress;
use super::super::symtab::*;
use super::super::treeops::H;
use super::super::Compiler;
use super::*;

const WORD_LENGTH: u32 = 16;
/// PrincOps.globalbase and PrincOps.localbase.
const GLOBAL_BASE: u32 = 0;
const LOCAL_BASE: u32 = 0;

impl Compiler {
    fn p4d_item_id(&self, t: Link) -> ISEIndex {
        match t.kind() {
            L::Symbol(index) => index,
            L::Subtree(index) => self.p4d_item_id(self.own.son(index, 1)),
            k => panic!("ItemId: {k:?}"),
        }
    }

    fn p4d_first_id(&self, node: TreeIndex) -> ISEIndex {
        self.p4d_item_id(self.own.list_head(self.own.son(node, 1)))
    }

    pub fn p4_decl_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        if self.own.tn_attr3(node) == MARK {
            return; // already processed
        }
        self.own.set_tn_attr3(node, MARK);
        self.data.text_index = self.own.tn_info(node);
        let init_flag = self.own.son(node, 3) != TREE_NULL;
        if self.own.tn_name(node) == nn::TYPEDECL {
            self.p4.var_init.push(false);
            self.p4_type_exp(self.own.son(node, 2), false, false);
            self.p4d_check_defaults(t);
            self.p4.var_init.pop();
        } else {
            let op = self.own.op_name(self.own.son(node, 3));
            if self.own.son(node, 2) != TREE_NULL {
                self.p4_type_exp(self.own.son(node, 2), op == nn::BODY, false);
            }
            if init_flag {
                let eq_flag = self.own.tn_attr1(node);
                match op {
                    nn::BODY | nn::PROCINIT => self.p4d_body_init(node, eq_flag),
                    nn::SIGNALINIT => {
                        if eq_flag {
                            let exp_node = self.own.get_node(self.own.son(node, 3));
                            let value = dummy_link(self.own.tn_info(exp_node), OWN_GFI);
                            self.p4d_define_se_value(self.own.son(node, 1), value, ROOT_BTI);
                            let s3 = self.own.free_tree(self.own.son(node, 3));
                            self.own.set_son(node, 3, s3);
                        }
                    }
                    nn::INLINE => {
                        let exp_node = self.own.get_node(self.own.son(node, 3));
                        let s1 = self.update_list(self.own.son(exp_node, 1), &mut |c, t| c.p4d_inline_op(t));
                        self.own.set_son(exp_node, 1, s1);
                        self.p4d_define_se_value(self.own.son(node, 1), 0, CBT_NULL);
                        self.p4d_augment_se_value(self.own.son(node, 1), ext_type::VALUE, self.own.son(node, 3), false);
                        self.own.set_son(node, 3, TREE_NULL);
                    }
                    _ => self.p4d_exp_init(node, eq_flag),
                }
            }
        }
        self.p4d_mark_and_check_se(self.own.son(node, 1), init_flag);
        self.data.text_index = save_index;
    }

    /// DeclItem's ExpInit.
    fn p4d_exp_init(&mut self, node: TreeIndex, eq_flag: bool) {
        let tt = self.p4d_type_for_decl(node);
        let type_ = self.own.under_type(tt);
        let s3 = self.p4_rhs(self.own.son(node, 3), type_, false);
        self.own.set_son(node, 3, s3);
        if eq_flag {
            let mut t = s3;
            while self.own.op_name(t) == nn::CAST {
                t = self.own.nth_son(t, 1);
            }
            let mut defined = false;
            if self.p4_tree_literal(t) {
                let v = self.p4_tree_literal_value(t);
                self.p4d_define_se_value(self.own.son(node, 1), v, CBT_NULL);
                defined = true;
            } else if self.p4_v_prop().no_free_var {
                self.p4d_define_se_value(self.own.son(node, 1), 0, CBT_NULL);
                self.p4d_augment_se_value(self.own.son(node, 1), ext_type::VALUE, self.own.son(node, 3), false);
                self.own.set_son(node, 3, TREE_NULL);
                defined = true;
            } else if self.own.cons_tag(type_) == tc::TRANSFER {
                if let L::Symbol(sei) = t.kind() {
                    if self.own.id_constant(sei) {
                        let (value, info) = (self.own.id_value(sei), self.own.id_info(sei));
                        self.p4d_define_se_value(self.own.son(node, 1), value, info);
                        if self.own.id_extended(sei) {
                            let tree = self.own.find_extension(sei).1;
                            self.p4d_augment_se_value(self.own.son(node, 1), ext_type::FORM, tree, true);
                        }
                        defined = true;
                    }
                }
            }
            if defined {
                let s3 = self.own.free_tree(self.own.son(node, 3));
                self.own.set_son(node, 3, s3);
            } else {
                self.p4d_define_se_var(self.own.son(node, 1));
            }
        }
        match self.own.cons_tag(self.own.normal_type(type_)) {
            tc::REF | tc::ARRAYDESC | tc::RELATIVE => {
                let s3 = self.own.son(node, 3);
                if self.own.list_length(self.own.son(node, 1)) != 1 && s3 != TREE_NULL && !self.p4_structured_literal(s3) {
                    self.log_warning(ec::POINTER_INIT);
                }
            }
            _ => {}
        }
        self.p4_v_pop();
    }

    /// DeclItem's BodyInit.
    fn p4d_body_init(&mut self, node: TreeIndex, eq_flag: bool) {
        let exp_node = self.own.get_node(self.own.son(node, 3));
        let bti: CBTIndex = self.own.tn_info(exp_node);
        if eq_flag {
            if self.own.tn_attr3(exp_node) {
                // inline
                self.p4d_define_se_value(self.own.son(node, 1), 0, bti);
                let form = if self.data.interface { self.p4d_trim_tree(self.own.son(node, 3)) } else { TREE_NULL };
                self.p4d_augment_se_value(self.own.son(node, 1), ext_type::FORM, form, false);
            } else {
                let value = dummy_link(self.own.bb_entry_index(bti), OWN_GFI);
                self.p4d_define_se_value(self.own.son(node, 1), value, bti);
            }
            self.own.set_son(node, 3, TREE_NULL);
        } else {
            self.own.push_node(nn::BODY, 0);
            self.own.set_info(bti);
            let b = self.own.pop_tree();
            self.own.set_son(node, 3, b);
        }
    }

    fn p4d_type_for_decl(&mut self, node: TreeIndex) -> SEIndex {
        if self.own.son(node, 2) != TREE_NULL {
            self.p4_type_for_tree(self.own.son(node, 2))
        } else {
            self.own.id_type(self.p4d_first_id(node))
        }
    }

    fn p4d_const_init(&mut self, t: Link) -> bool {
        if self.own.op_name(t) != nn::ALL {
            self.p4_structured_literal(t)
        } else {
            let s = self.own.nth_son(t, 1);
            self.p4d_const_init(s)
        }
    }

    fn p4d_inline_op(&mut self, t: Link) -> Link { self.update_list(t, &mut |c, t| c.p4_neutral_exp(t)) }

    fn p4d_define_se_var(&mut self, ids: Link) {
        self.scan_list(ids, &mut |c, t| {
            let sei = c.p4d_item_id(t);
            c.own.set_id_constant(sei, false);
        });
    }

    fn p4d_define_se_value(&mut self, ids: Link, value: u32, info: CBTIndex) {
        self.scan_list(ids, &mut |c, t| {
            let sei = c.p4d_item_id(t);
            c.own.set_id_constant(sei, true);
            c.own.set_id_value(sei, value);
            c.own.set_id_info(sei, info);
        });
    }

    fn p4d_augment_se_value(&mut self, ids: Link, type_: u32, extension: Link, copy: bool) {
        let mut copy = copy;
        self.scan_list(ids, &mut |c, t| {
            let sei = c.p4d_item_id(t);
            let tree = if copy { c.identity_map(extension) } else { extension };
            c.own.enter_extension(sei, type_, tree);
            copy = true;
        });
    }

    fn p4d_mark_and_check_se(&mut self, ids: Link, initialized: bool) {
        self.scan_list(ids, &mut |c, t| {
            let sei = c.p4d_item_id(t);
            c.own.set_se_mark4(sei, true);
            if c.data.interface {
                c.p4d_check_definition(sei, initialized);
            }
            if c.own.id_type(sei) == TYPE_TYPE && c.own.ctx_level(c.own.id_ctx(sei)) != LZ {
                c.own.set_id_value(sei, sei);
            }
        });
    }

    fn p4d_check_definition(&mut self, sei: ISEIndex, initialized: bool) {
        if self.own.id_ctx(sei) == self.data.main_ctx {
            match self.own.link_mode(sei) {
                linkage::VAL => {
                    if !initialized || self.own.id_extended(sei) {
                        return;
                    }
                }
                linkage::REF => {
                    if !initialized {
                        return;
                    }
                }
                linkage::MANIFEST | linkage::TYPE => {
                    if self.own.constant_id(sei) {
                        return;
                    }
                }
                _ => {}
            }
        } else {
            return;
        }
        self.log_error_sei(ec::NON_DEFINITION, sei);
    }

    fn p4d_check_defaults(&mut self, t: Link) {
        if self.data.interface {
            self.scan_list(t, &mut |c, t| c.p4d_test_defaults(t));
        }
    }

    /// CheckDefaults' TestDefaults.
    fn p4d_test_defaults(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        let sei = self.p4d_first_id(node);
        self.data.text_index = self.own.tn_info(node);
        if self.own.id_extended(sei) {
            let type_ = self.own.under_type(if self.own.id_type(sei) == TYPE_TYPE { sei } else { self.own.id_type(sei) });
            let n_type = self.own.normal_type(type_);
            let t = self.own.find_extension(sei).1;
            let copy = self.identity_map(t);
            let mut v = self.update_list(copy, &mut |c, t| {
                if c.own.op_name(t) == nn::VOID {
                    t
                } else {
                    let r = c.p4_rhs(t, type_, false);
                    let b = c.p4_bias_for_type(type_);
                    let mut v = c.p4_adjust_bias(r, -b);
                    if c.p4_tree_literal(v) {
                        let force = if c.own.cons_tag(n_type) == tc::BASIC {
                            c.own.basic_code(n_type) != CODE_INT || c.p4_v_rep() == repr::SIGNED
                        } else {
                            true
                        };
                        if force {
                            v = c.p4_force_type(v, type_);
                        }
                    }
                    if !(c.p4_v_prop().no_free_var || c.p4_var_init()) {
                        c.log_error_tree(ec::NON_CONSTANT, v);
                    }
                    c.p4_v_pop();
                    v
                }
            });
            if !matches!(t.kind(), L::Symbol(_)) && self.p4_structured_literal(v) {
                self.p4d_update_defaults(self.own.son(node, 1), v);
            } else {
                v = self.own.free_tree(v);
                let _ = v;
            }
        }
        self.data.text_index = save_index;
    }

    fn p4d_update_defaults(&mut self, ids: Link, v: Link) {
        let mut copy = false;
        self.scan_list(ids, &mut |c, t| {
            let sei = c.p4d_item_id(t);
            let old = c.own.find_extension(sei).1;
            let tree = if copy { c.identity_map(v) } else { v };
            c.own.enter_extension(sei, ext_type::DEFAULT, tree);
            copy = true;
            c.own.free_tree(old);
        });
    }

    fn p4d_trim_tree(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::BODY => {
                    let s = self.p4d_trim_tree(self.own.son(node, 1));
                    self.own.push_tree(s);
                    self.p4d_push_trim_decls(self.own.son(node, 2));
                    let s = self.p4d_trim_tree(self.own.son(node, 3));
                    self.own.push_tree(s);
                    let s = self.p4d_trim_tree(self.own.son(node, 4));
                    self.own.push_tree(s);
                    self.own.push_node(nn::BODY, 4);
                    self.p4d_copy_info_attrs(node);
                    self.own.pop_tree()
                }
                nn::BLOCK => {
                    self.p4d_push_trim_decls(self.own.son(node, 1));
                    let s = self.p4d_trim_tree(self.own.son(node, 2));
                    self.own.push_tree(s);
                    self.own.push_node(nn::BLOCK, 2);
                    self.p4d_copy_info_attrs(node);
                    self.own.pop_tree()
                }
                nn::CDOT => self.p4d_trim_tree(self.own.son(node, 2)),
                _ => self.copy_tree(H::Own, t, &mut |c, t| c.p4d_trim_tree(t)),
            },
            _ => t,
        }
    }

    /// SetInfo[info]; SetAttr[1, attr1]; SetAttr[2, attr2]; SetAttr[3, attr3] from `node`.
    fn p4d_copy_info_attrs(&mut self, node: TreeIndex) {
        let info = self.own.tn_info(node);
        self.own.set_info(info);
        let (a1, a2, a3) = (self.own.tn_attr1(node), self.own.tn_attr2(node), self.own.tn_attr3(node));
        self.own.set_attr(1, a1);
        self.own.set_attr(2, a2);
        self.own.set_attr(3, a3);
    }

    fn p4d_push_trim_decls(&mut self, t: Link) {
        if self.own.op_name(t) == nn::INITLIST {
            let node = self.own.get_node(t);
            let s = self.p4d_trim_tree(self.own.son(node, 1));
            self.own.push_tree(s);
            self.p4d_push_trim_decls(self.own.son(node, 2));
            self.own.push_node(nn::INITLIST, 2);
            let info = self.own.tn_info(node);
            self.own.set_info(info);
        } else {
            let mut n = 0i32;
            self.scan_list(t, &mut |c, t| {
                let node = c.own.get_node(t);
                match c.own.tn_name(node) {
                    nn::TYPEDECL => {}
                    nn::DECL => {
                        if c.own.son(node, 3) != TREE_NULL {
                            let s = c.p4d_trim_tree(c.own.son(node, 1));
                            c.own.push_tree(s);
                            c.own.push_tree(TREE_NULL);
                            let s = c.p4d_trim_tree(c.own.son(node, 3));
                            c.own.push_tree(s);
                            c.own.push_node(nn::DECL, 3);
                            let info = c.own.tn_info(node);
                            c.own.set_info(info);
                            let (a1, a2) = (c.own.tn_attr1(node), c.own.tn_attr2(node));
                            c.own.set_attr(1, a1);
                            c.own.set_attr(2, a2);
                            c.own.set_attr(3, !MARK);
                            n += 1;
                        }
                    }
                    _ => panic!("PushTrimDecls"),
                }
            });
            self.own.push_list(n);
        }
    }

    pub fn p4_decl_update(&mut self, t: Link) -> Link {
        let node = self.own.get_node(t);
        let update;
        if self.own.tn_name(node) == nn::TYPEDECL || self.own.son(node, 3) == TREE_NULL {
            update = TREE_NULL;
        } else {
            let tt = self.p4d_type_for_decl(node);
            let type_ = self.own.under_type(tt);
            let rewrite = !matches!(self.own.op_name(self.own.son(node, 3)), nn::BODY | nn::SIGNALINIT);
            let n = self.own.list_length(self.own.son(node, 1));
            self.scan_list(self.own.son(node, 1), &mut |c, t| c.own.push_tree(t));
            let s3 = self.own.son(node, 3);
            self.own.push_tree(s3);
            for i in 1..=n {
                if i == n {
                    self.own.push_node(nn::ASSIGN, 2);
                } else {
                    self.own.push_node(nn::ASSIGNX, 2);
                    self.own.set_info(type_);
                }
                let konst = self.p4d_const_init(self.own.son(node, 3));
                self.p4d_set_init_attr(type_, konst);
                if rewrite {
                    let p = self.own.pop_tree();
                    let n = self.own.get_node(p);
                    let r = self.p4_rewrite_assign(n, type_);
                    self.own.push_tree(r);
                }
            }
            let info = self.own.tn_info(node);
            self.own.set_info(info);
            update = self.own.pop_tree();
            self.own.set_son(node, 3, TREE_NULL);
        }
        self.own.free_node(node);
        update
    }

    fn p4d_set_init_attr(&mut self, type_: CSEIndex, konst: bool) {
        self.own.set_attr(1, true);
        if self.p4.current_level == LG && !konst {
            match self.own.rc_type(type_) {
                ref_class::SIMPLE => {
                    self.own.set_attr(2, true);
                    self.own.set_attr(3, false);
                }
                ref_class::COMPOSITE => {
                    self.own.set_attr(2, true);
                    self.own.set_attr(3, true);
                }
                _ => self.own.set_attr(2, false),
            }
        } else {
            self.own.set_attr(2, false);
        }
    }

    /// TypeExp[typeExp, body, indirect]: body => arg records subsumed by frame.
    pub fn p4_type_exp(&mut self, type_exp: Link, body: bool, indirect: bool) {
        match type_exp.kind() {
            L::Symbol(i_sei) => {
                if !indirect && !self.own.se_mark4(i_sei) {
                    let decl = Link::subtree(self.own.id_value(i_sei));
                    self.p4_decl_item(decl);
                }
            }
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::DISCRIM_TC => self.p4_type_exp(self.own.son(node, 1), false, indirect),
                nn::CDOT => self.p4_type_exp(self.own.son(node, 2), body, indirect),
                nn::IMPLICIT_TC | nn::LINK_TC => {}
                nn::FRAME_TC => {}
                _ => {
                    let sei: CSEIndex = self.own.tn_info(node);
                    if !self.own.se_mark4(sei) {
                        self.p4d_type_exp_cons(node, sei, body, indirect);
                    }
                    self.own.set_se_mark4(sei, true);
                }
            },
            k => panic!("TypeExp: {k:?}"),
        }
    }

    /// TypeExp's WITH type: syms.seb[sei] SELECT.
    fn p4d_type_exp_cons(&mut self, node: TreeIndex, sei: CSEIndex, body: bool, indirect: bool) {
        match self.own.cons_tag(sei) {
            tc::ENUMERATED => {
                if self.own.enum_machine_dep(sei) {
                    let (sparse, n_values) = self.p4d_layout_enum(self.own.son(node, 1), self.own.enum_value_ctx(sei));
                    self.own.set_enum_n_values(sei, n_values);
                    self.own.set_enum_sparse(sei, sparse);
                }
            }
            tc::RECORD => {
                self.p4.var_init.push(false);
                let attr1 = self.own.tn_attr1(node);
                if attr1 {
                    let save_md_status = self.p4.md_status;
                    if !self.own.rec_linked(sei) {
                        // before Mesa 14 there was no initlist son, and only the default layout
                        self.p4.md_status = if self.own.tn_n_sons(node) < 2 { MdStatus::DEFAULT_MD }
                            else { self.p4d_get_md_status(self.own.son(node, 2)) };
                    }
                    if !self.p4.md_status.machine_dep() {
                        panic!("TypeExp: machine dependent record without MDStatus");
                    }
                    self.scan_list(self.own.son(node, 1), &mut |c, t| c.p4_decl_item(t));
                    self.p4.split_fields = false;
                    self.scan_list(self.own.son(node, 1), &mut |c, t| c.p4d_assign_positions(t));
                    self.p4.md_status = save_md_status;
                } else {
                    self.scan_list(self.own.son(node, 1), &mut |c, t| c.p4_decl_item(t));
                }
                if !self.own.rec_linked(sei) {
                    if attr1 {
                        if !self.p4.split_fields {
                            self.p4_check_fields(sei, 0);
                        }
                    } else {
                        self.p4_layout_fields(sei, 0);
                    }
                }
                self.p4d_extract_field_attributes(sei);
                self.p4d_check_defaults(self.own.son(node, 1));
                self.p4.var_init.pop();
            }
            tc::REF => self.p4_type_exp(self.own.son(node, 1), false, true),
            tc::ARRAY => {
                if self.own.son(node, 1) != TREE_NULL {
                    self.p4_type_exp(self.own.son(node, 1), false, false);
                }
                self.p4_type_exp(self.own.son(node, 2), false, indirect);
            }
            tc::ARRAYDESC => self.p4_type_exp(self.own.son(node, 1), false, true),
            tc::TRANSFER => {
                let mut origin = match self.own.xfer_mode_of(sei) {
                    xm::PROGRAM => GLOBAL_BASE,
                    xm::SIGNAL | xm::ERROR => LOCAL_BASE + 4,
                    xm::PROC => LOCAL_BASE,
                    _ => 0,
                };
                if self.own.op_name(self.own.son(node, 1)) != nn::ANY_TC {
                    self.scan_list(self.own.son(node, 1), &mut |c, t| c.p4_decl_item(t));
                    self.p4d_check_defaults(self.own.son(node, 1));
                }
                let r_sei = self.own.arg_record(self.own.xfer_type_in(sei));
                if r_sei != SE_NULL {
                    self.own.set_rec_comparable(r_sei, true); // for now
                    let new_origin = self.p4_layout_args(r_sei, origin, body);
                    self.own.set_rec_length(r_sei, (new_origin.wrapping_sub(origin) * WORD_LENGTH) & 0xFFFF);
                    self.own.set_se_mark4(r_sei, true);
                    origin = new_origin;
                }
                if self.own.op_name(self.own.son(node, 2)) != nn::ANY_TC {
                    self.scan_list(self.own.son(node, 2), &mut |c, t| c.p4_decl_item(t));
                    self.p4d_check_defaults(self.own.son(node, 2));
                }
                let r_sei = self.own.arg_record(self.own.xfer_type_out(sei));
                if r_sei != SE_NULL {
                    self.own.set_rec_comparable(r_sei, true); // for now
                    let new_origin = self.p4_layout_args(r_sei, origin, body);
                    self.own.set_rec_length(r_sei, (new_origin.wrapping_sub(origin) * WORD_LENGTH) & 0xFFFF);
                    self.own.set_se_mark4(r_sei, true);
                }
            }
            tc::DEFINITION => {}
            tc::UNION => {
                self.p4_decl_item(self.own.son(node, 1));
                if self.own.tn_attr1(node) && self.own.union_controlled(sei) {
                    self.p4d_assign_positions(self.own.son(node, 1));
                }
                let tag_type = self.own.under_type(self.own.id_type(self.own.union_tag_sei(sei)));
                self.p4d_process_variants(tag_type, self.own.son(node, 2));
            }
            tc::SEQUENCE => {
                self.p4_decl_item(self.own.son(node, 1));
                if self.own.tn_attr1(node) && self.own.seq_controlled(sei) {
                    self.p4d_assign_positions(self.own.son(node, 1));
                }
                self.p4_type_exp(self.own.son(node, 2), false, indirect);
            }
            tc::RELATIVE => {
                self.p4_type_exp(self.own.son(node, 1), false, true);
                self.p4_type_exp(self.own.son(node, 2), false, true);
            }
            tc::OPAQUE => {
                if self.own.son(node, 1) != TREE_NULL {
                    let tc_ = self.data.type_cardinal;
                    let s = self.p4_rhs(self.own.son(node, 1), tc_, false);
                    self.own.set_son(node, 1, s);
                    self.p4_v_pop();
                    if self.p4_tree_literal(s) {
                        let v = self.p4_tree_literal_value(s);
                        self.own.set_opq_length(sei, (v * WORD_LENGTH) & 0xFFFF);
                    }
                }
            }
            tc::ZONE => {}
            tc::SUBRANGE => {
                let t_sei = self.own.under_type(self.own.sub_range_type(sei));
                self.p4_type_exp(self.own.son(node, 1), false, indirect);
                let sub_node = self.own.get_node(self.own.son(node, 2));
                if self.p4_interval(sub_node, 0, repr::BOTH) {
                    let (origin, range, empty) = self.p4_constant_interval(sub_node);
                    if empty {
                        self.own.set_sub_empty(sei, true);
                    }
                    self.own.set_sub_origin(sei, origin as u32 & 0xFFFF);
                    self.own.set_sub_range(sei, range as u32 & 0xFFFF);
                } else {
                    self.own.set_sub_origin(sei, 0);
                    self.own.set_sub_range(sei, 0);
                }
                self.own.set_sub_filled(sei, true);
                let origin = int16(self.own.sub_origin(sei) as i32);
                match self.p4_v_rep() {
                    repr::NONE => self.log_error_tree(ec::MIXED_REPRESENTATION, self.own.son(node, 2)),
                    repr::UNSIGNED => {
                        if origin < 0 {
                            self.log_error(ec::SUBRANGE_NESTING);
                        }
                    }
                    _ => {}
                }
                self.p4_v_pop();
                if self.own.cons_tag(t_sei) == tc::SUBRANGE {
                    // incomplete test
                    if origin < int16(self.own.sub_origin(t_sei) as i32)
                        || (!self.own.sub_empty(sei) && self.own.sub_range(sei) > self.own.sub_range(t_sei))
                    {
                        self.log_error(ec::SUBRANGE_NESTING);
                    }
                }
                let s2 = self.own.free_tree(self.own.son(node, 2));
                self.own.set_son(node, 2, s2);
            }
            tc::LONG => self.p4_type_exp(self.own.son(node, 1), false, indirect),
            tc::ANY => {}
            t => panic!("TypeExp: type class {t}"),
        }
    }

    /// For machine-dependent records the recordTC or monitoredTC has an
    /// initlist node whose info field contains the mdstatus.
    fn p4d_get_md_status(&self, t: Link) -> MdStatus {
        let node = self.own.get_node(t);
        MdStatus(self.own.tn_info(node))
    }

    // machine dependent representations

    fn p4d_eval_unsigned(&mut self, t: Link, default: u32) -> (Link, u32) {
        let tc_ = self.data.type_cardinal;
        let v = self.p4_rhs(t, tc_, false);
        self.p4_v_pop();
        let n = if self.p4_tree_literal(v) { self.p4_tree_literal_value(v) } else { default };
        (v, n)
    }

    fn p4d_layout_enum(&mut self, t: Link, ctx: CTXIndex) -> (bool, u32) {
        let mut started = false;
        let mut sparse = false;
        let mut last = 0u32;
        let mut sei = self.own.first_ctx_se(ctx);
        self.scan_list(t, &mut |c, t| {
            let default = if started { (last + 1) & 0xFFFF } else { 0 };
            let val;
            if let L::Subtree(node) = t.kind() {
                let (v, n) = c.p4d_eval_unsigned(c.own.son(node, 2), default);
                c.own.set_son(node, 2, v);
                val = n;
            } else {
                val = default;
            }
            if !started {
                sparse = val != 0;
                started = true;
            } else {
                if val <= last {
                    c.log_error_sei(ec::ENUM_ORDER, sei);
                }
                if val != ((last + 1) & 0xFFFF) {
                    sparse = true;
                }
            }
            c.own.set_id_value(sei, val);
            last = c.own.id_value(sei);
            sei = c.own.next_se(sei);
        });
        let n_values = if !started { 0 } else { (last + 1) & 0xFFFF };
        (sparse, n_values)
    }

    fn p4d_assign_positions(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        let type_ = self.p4_type_for_tree(self.own.son(node, 2));
        let md_unit_size = match self.p4.md_status.unit_option() {
            MdStatus::WORD8 => 8,
            MdStatus::WORD16 => 16,
            MdStatus::WORD32 => 32,
            _ => panic!("AssignPositions: unit option"),
        };
        self.data.text_index = self.own.tn_info(node);
        let n_b = check_over(self.p4_bits_for_type(type_));
        let n_w = (n_b + (md_unit_size - 1)) / md_unit_size;
        self.scan_list(self.own.son(node, 1), &mut |c, t| {
            c.p4d_assign_position(t, n_b, n_w, md_unit_size);
        });
        self.data.text_index = save_index;
    }

    /// AssignPositions' AssignPosition.
    fn p4d_assign_position(&mut self, t: Link, n_b: u32, n_w: u32, md_unit_size: u32) {
        let d_b = if n_b == 0 { 0 } else { n_b - 1 };
        let sei = self.p4d_item_id(t);
        let s2 = self.own.nth_son(t, 2);
        let node = self.own.get_node(s2);
        let (v, mut wd) = self.p4d_eval_unsigned(self.own.son(node, 1), 0);
        self.own.set_son(node, 1, v);
        let (mut b_l, mut b_r);
        if self.own.son(node, 2) == TREE_NULL {
            b_l = 0;
            b_r = if n_b == 0 { 0 } else { (n_w * md_unit_size).wrapping_sub(1) & 0xFFFF };
        } else {
            let sub_node = self.own.get_node(self.own.son(node, 2));
            let (v, l) = self.p4d_eval_unsigned(self.own.son(sub_node, 1), 0);
            self.own.set_son(sub_node, 1, v);
            let (v, r) = self.p4d_eval_unsigned(self.own.son(sub_node, 2), d_b);
            self.own.set_son(sub_node, 2, v);
            b_l = l;
            b_r = r;
            // allows reverse notation, e.g., (0:7..0)
            if b_l > b_r {
                std::mem::swap(&mut b_l, &mut b_r);
            }
        }
        wd = (wd + b_l / md_unit_size) & 0xFFFF;
        if b_r >= b_l {
            b_r -= (b_l / md_unit_size) * md_unit_size;
        }
        b_l %= md_unit_size;
        let bad = if n_b == 0 {
            b_r < b_l
        } else if n_b >= WORD_LENGTH {
            b_l % WORD_LENGTH != 0 || b_r != b_l + d_b
        } else {
            (b_r.wrapping_sub((b_l / WORD_LENGTH) * WORD_LENGTH) & 0xFFFF) > WORD_LENGTH || b_r < b_l + d_b
        };
        if bad {
            self.log_error_sei(ec::FIELD_POSITION, sei);
            b_r = (b_l + d_b) & 0xFFFF;
        }
        if self.p4.md_status.bit_option() != MdStatus::MS_BIT && n_b != 0 {
            // TranslateBitOption: bL and wd already adjusted so that 0 <= bL < mdUnitSize.
            let field_size = (b_r.wrapping_sub(b_l) + 1) & 0xFFFF;
            if field_size >= md_unit_size {
                if field_size % md_unit_size != 0 || b_l != 0 {
                    self.log_error_sei(ec::SPLIT_FIELD, sei);
                    self.p4.split_fields = true;
                }
            } else {
                let save_b_l = b_l;
                if b_l + field_size > md_unit_size {
                    self.log_error_sei(ec::SPLIT_FIELD, sei);
                    self.p4.split_fields = true;
                }
                // Field fits entirely within a word of size mdUnitSize: reverse bit numbering.
                b_l = (md_unit_size - 1).wrapping_sub(b_r) & 0xFFFF;
                b_r = (md_unit_size - 1).wrapping_sub(save_b_l) & 0xFFFF;
            }
        }
        let offset = (wd * md_unit_size + b_l) & 0xFFFF;
        let addr = BitAddress { wd: offset / WORD_LENGTH, bd: offset % WORD_LENGTH };
        self.own.set_id_value(sei, addr.to_unspec());
        let info = if n_b == 0 && self.own.son(node, 2) == TREE_NULL { 0 } else { (b_r.wrapping_sub(b_l) + 1) & 0xFFFF };
        self.own.set_id_info(sei, info);
    }

    /// ExtractFieldAttributes (compatibility version).
    fn p4d_extract_field_attributes(&mut self, r_type: RecordSEIndex) {
        let mut comparable = true;
        let mut private_fields = false;
        let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(r_type));
        while sei != SE_NULL {
            if !self.own.id_public(sei) {
                private_fields = true;
            }
            let type_ = self.own.under_type(self.own.id_type(sei));
            match self.own.cons_tag(type_) {
                tc::RECORD => {
                    if !self.own.rec_comparable(type_) && !self.p4_comparable_type(type_) {
                        comparable = false;
                    }
                }
                tc::ARRAY => {
                    if !self.p4_comparable_type(type_) {
                        comparable = false;
                    }
                }
                tc::UNION => {
                    if !self.own.union_equal_lengths(type_) {
                        comparable = false;
                    }
                }
                tc::SEQUENCE => comparable = false,
                _ => {}
            }
            sei = self.own.next_se(sei);
        }
        self.own.set_rec_comparable(r_type, comparable);
        self.own.set_rec_private_fields(r_type, private_fields);
    }

    fn p4d_process_variants(&mut self, tag_type: CSEIndex, list: Link) {
        let lb = (self.p4_bias_for_type(tag_type) as u32) & 0xFFFF;
        let ub = check_over(lb + self.own.cardinality(tag_type));
        self.scan_list(list, &mut |c, t| {
            // ProcessVariant
            let save_index = c.data.text_index;
            let node = c.own.get_node(t);
            c.data.text_index = c.own.tn_info(node);
            c.scan_list(c.own.son(node, 1), &mut |c, t| {
                // CheckTag
                let sei = c.p4d_item_id(t);
                let tag = c.p4d_map_tag(tag_type, sei);
                if !(lb..ub).contains(&tag) {
                    c.log_error_sei(ec::BOUNDS_FAULT, sei);
                }
                c.own.set_id_value(sei, tag.wrapping_sub(lb) & 0xFFFF);
            });
            c.p4_decl_item(t);
            c.data.text_index = save_index;
        });
    }

    /// ProcessVariants' MapTag.
    fn p4d_map_tag(&self, tag_type: CSEIndex, v_sei: ISEIndex) -> u32 {
        if self.own.cons_tag(tag_type) == tc::ENUMERATED && self.own.enum_machine_dep(tag_type) {
            let sei = self.own.search_context(self.own.id_hash(v_sei), self.own.enum_value_ctx(tag_type));
            if sei != SE_NULL {
                return self.own.id_value(sei);
            }
        }
        self.own.id_value(v_sei)
    }

    pub fn p4_type_for_tree(&mut self, t: Link) -> SEIndex {
        match t.kind() {
            L::Symbol(index) => index,
            L::Subtree(index) => self.own.tn_info(index),
            _ => TYPE_ANY,
        }
    }

    pub fn p4_canonical_type(&mut self, type_: CSEIndex) -> CSEIndex {
        match self.own.cons_tag(type_) {
            tc::SUBRANGE => {
                let u = self.own.under_type(self.own.sub_range_type(type_));
                self.p4_canonical_type(u)
            }
            tc::RECORD => {
                let ctx = self.own.rec_field_ctx(type_);
                if self.own.rec_unifield(type_) && self.own.ctx_entries(ctx) == 1 {
                    let u = self.own.under_type(self.own.id_type(self.own.ctx_se_list(ctx)));
                    self.p4_canonical_type(u)
                } else {
                    type_
                }
            }
            _ => type_,
        }
    }

    pub fn p4_bias_for_type(&mut self, type_: CSEIndex) -> i32 {
        if type_ == SE_NULL {
            return 0;
        }
        match self.own.cons_tag(type_) {
            tc::SUBRANGE => int16(self.own.sub_origin(type_) as i32),
            tc::RECORD => {
                let ctx = self.own.rec_field_ctx(type_);
                if self.own.rec_unifield(type_) && self.own.ctx_entries(ctx) == 1 {
                    let u = self.own.under_type(self.own.id_type(self.own.ctx_se_list(ctx)));
                    self.p4_bias_for_type(u)
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    pub fn p4_rep_for_type(&mut self, type_: CSEIndex) -> u32 {
        if type_ == SE_NULL {
            return repr::NONE;
        }
        match self.own.cons_tag(type_) {
            tc::BASIC => match self.own.basic_code(type_) {
                CODE_ANY => repr::BOTH + repr::OTHER,
                CODE_INT => repr::SIGNED,
                CODE_CHAR => repr::BOTH,
                _ => repr::OTHER,
            },
            tc::ENUMERATED => repr::BOTH,
            tc::REF => repr::UNSIGNED,
            tc::RECORD => {
                let ctx = self.own.rec_field_ctx(type_);
                if self.own.rec_unifield(type_) && self.own.ctx_entries(ctx) == 1 {
                    let u = self.own.under_type(self.own.id_type(self.own.ctx_se_list(ctx)));
                    self.p4_rep_for_type(u)
                } else {
                    repr::OTHER
                }
            }
            tc::RELATIVE => {
                let u = self.own.under_type(self.own.rel_offset_type(type_));
                self.p4_rep_for_type(u)
            }
            tc::SUBRANGE => {
                let origin = int16(self.own.sub_origin(type_) as i32);
                let range = self.own.sub_range(type_);
                if origin >= 0 {
                    if ((check_over(origin as u32) + range) & 0xFFFF) > 0x7FFF { repr::UNSIGNED } else { repr::BOTH }
                } else if range <= 0x7FFF {
                    repr::SIGNED
                } else {
                    repr::NONE
                }
            }
            tc::LONG => {
                let u = self.own.under_type(self.own.long_range_type(type_));
                self.p4_rep_for_type(u)
            }
            tc::OPAQUE => {
                if self.own.opq_length_known(type_) { repr::OTHER } else { repr::NONE }
            }
            _ => repr::OTHER,
        }
    }

    pub fn p4_sparse_rep(&mut self, type_: CSEIndex) -> bool {
        let n_type = self.own.normal_type(type_);
        self.own.cons_tag(n_type) == tc::ENUMERATED && self.own.enum_sparse(n_type)
    }

    pub fn p4_words_for_type(&mut self, type_: CSEIndex) -> u32 {
        if !self.own.se_mark4(type_) {
            (self.p4_bits_for_type(type_) + (WORD_LENGTH - 1)) / WORD_LENGTH
        } else {
            self.own.words_for_type(type_)
        }
    }

    /// ComparableType (compatibility version).
    pub fn p4_comparable_type(&mut self, type_: CSEIndex) -> bool {
        match self.own.cons_tag(type_) {
            tc::RECORD => self.own.rec_comparable(type_) || self.own.rec_argument(type_), // for now
            tc::ARRAY => {
                let i = self.own.under_type(self.own.arr_index_type(type_));
                if self.p4_sparse_rep(i) {
                    false
                } else {
                    let c = self.own.under_type(self.own.arr_component_type(type_));
                    self.p4_comparable_type(c)
                }
            }
            tc::OPAQUE => self.own.opq_length_known(type_),
            tc::ANY => false,
            _ => true,
        }
    }

    pub fn p4_default_basic_ops(&mut self, type_: SEIndex, size: u32) -> bool {
        let u_type = self.own.under_type(type_);
        let mut s = type_;
        loop {
            if !self.own.se_is_cons(s) {
                let sei: ISEIndex = s;
                if self.own.id_extended(sei) {
                    if self.own.op_name(self.own.find_extension(sei).1) != nn::VOID {
                        return false;
                    }
                    break;
                }
                s = self.own.id_info(sei);
            } else {
                match self.own.cons_tag(s) {
                    tc::REF => {
                        if self.own.ref_counted(s) {
                            return false;
                        }
                        break;
                    }
                    tc::ARRAY => s = self.own.arr_component_type(s),
                    tc::RECORD => {
                        if self.own.rec_default(s) {
                            return false;
                        }
                        break;
                    }
                    tc::TRANSFER => {
                        if self.own.xfer_mode_of(s) == xm::PORT {
                            return false;
                        }
                        break;
                    }
                    tc::LONG => s = self.own.long_range_type(s),
                    tc::ZONE => {
                        if self.own.zone_counted(s) {
                            return false;
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        (self.p4_words_for_type(u_type) * WORD_LENGTH) & 0xFFFF == size
            && self.p4_comparable_type(u_type)
            && self.own.type_link(u_type) == SE_NULL
    }
}
