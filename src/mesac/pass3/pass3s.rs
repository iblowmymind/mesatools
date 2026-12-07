//! Pass3S: bodies and blocks, safety, statements, the case driver,
//! selection, iteration, labels, control transfers and basing.

use super::*;
use super::pass3xb::Driver;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3s_init(&mut self) {
        // syms <- h: the tables are self.own
    }

    // parameter usage: pathNP is self.p3.path_np
    // bodies and blocks: currentBody (current), currentScope, safety and
    // exits are self.p3.current_body, current_scope, safety and exits

    pub fn p3_body_list(&mut self, first_bti: BTIndex) {
        let mut bti = first_bti;
        if bti != BT_NULL {
            loop {
                if self.own.bb_kind(bti) == body::CALLABLE && self.own.bb_nesting(bti) != body::CATCH {
                    self.p3s_body(bti)
                }
                if self.own.bb_link_which(bti) == body::PARENT { break }
                bti = self.own.bb_link_index(bti);
            }
        }
    }

    fn p3s_body(&mut self, bti: CBTIndex) {
        let saved = self.p3.current_body;
        let save_index = self.data.text_index;
        let save_body_index = self.data.body_index;
        let save_scope = self.p3.current_scope;
        let save_safety = self.p3.safety;
        // lockVar and lockBit are unassigned in Mesa unless the body is an entry
        let mut lock_var: ISEIndex = ISE_NULL;
        let mut lock_bit = false;
        self.data.body_index = bti;
        self.p3.current_scope = bti;
        self.data.text_index = self.own.bb_source_index(bti);
        let node: TreeIndex = if self.own.bb_info_mark(bti) == body::INTERNAL { self.own.bb_body_tree(bti) }
            else { panic!("Body: external body") };
        self.p3.current_body.body_node = node;
        self.p3.current_body.level = self.own.bb_level(bti);
        self.p3.current_body.entry = self.own.bb_entry(bti);
        let sa = self.p3_safety_attr(node);
        self.p3_set_safety(sa);
        self.own.set_bb_resident(bti, false);
        self.p3.current_body.lock_held = self.own.bb_entry(bti) || self.own.bb_internal(bti);
        let arg_level = if bti == ROOT_BTI { LG } else { self.p3.current_body.level };
        let io_type = self.own.bb_io_type(bti);
        if io_type != TYPE_ANY { self.own.set_se_mark4(io_type, false) }
        let (in_record, out_record) = self.own.transfer_types(io_type);
        if in_record == SE_NULL { self.p3.current_body.arg_ctx = CTX_NULL } else {
            let arg_ctx = self.own.rec_field_ctx(in_record);
            self.p3.current_body.arg_ctx = arg_ctx;
            self.own.set_ctx_level(arg_ctx, arg_level);
            if arg_level == LG { self.p3s_enter_types(arg_ctx) }
        }
        if out_record != SE_NULL {
            let c = self.own.rec_field_ctx(out_record);
            self.own.set_ctx_level(c, arg_level);
        }
        self.p3.current_body.input_record = in_record;
        self.p3s_push_arg_ctx(in_record);
        self.p3s_set_arg_refs(in_record, 1);
        self.p3.current_body.return_record = out_record;
        self.p3s_push_arg_ctx(out_record);
        self.p3s_set_arg_refs(out_record, 0);
        self.p3_clear_ref_stack();
        // initialize computed attributes
        self.p3.current_body.label_list = TREE_NULL;
        self.p3.current_body.loop_depth = 0;
        self.p3.current_body.catch_depth = 0;
        self.p3.current_body.unwind_enabled = false;
        self.p3.current_body.resume_record = RECORD_SE_NULL;
        self.p3.current_body.resume_flag = false;
        if !self.p3.current_body.entry { self.p3.path_np = np_use::NONE } else {
            lock_var = self.p3_find_lock_params().1;
            if lock_var != SE_NULL {
                lock_bit = self.own.id_immutable(lock_var);
                self.own.set_id_immutable(lock_var, true);
            }
            let v = self.p3_copy_lock();
            self.own.set_son(node, 4, v);
            self.p3.path_np = self.p3.phrase_np;
        }

        {
            // ENABLE InsertCatchLabel => {Log.Error[catchLabel]; RESUME}
            self.p3.insert_catch_label.push(CatchLabelHandler::LogResume);
            let mut out_init = TREE_NULL;
            let s1 = self.own.son(node, 1);
            self.scan_list(s1, &mut |c, t| c.p3s_open_item(t));
            self.p3.current_body.no_xfers = true;
            let local_ctx = self.own.bb_local_ctx(bti);
            if in_record != SE_NULL { let a = self.p3.current_body.arg_ctx; self.p3_check_disjoint(a, local_ctx) }
            if out_record != SE_NULL {
                let oc = self.own.rec_field_ctx(out_record);
                self.p3_check_disjoint(oc, local_ctx);
                out_init = self.p3s_assign_defaults(oc);
            }
            self.p3_push_ctx(local_ctx);
            if bti == ROOT_BTI && self.data.monitored {
                let lock_node = self.p3.lock_node;
                let ctx: CTXIndex = self.own.tn_info(lock_node);
                self.p3_push_ctx(ctx);
                let d = self.own.son(lock_node, 1);
                self.p3_decl_list(d);
                lock_var = self.own.first_ctx_se(ctx);
                if lock_var != SE_NULL { self.p3_bump_count(lock_var) }
                let s2 = self.own.son(lock_node, 2);
                let v = self.p3_lock_var(s2);
                self.own.set_son(lock_node, 2, v);
                self.p3_pop_ctx();
                self.p3_clear_ref_stack();
            }
            let s2 = self.own.son(node, 2);
            self.p3_decl_list(s2);
            if out_init != TREE_NULL {
                self.own.push_tree(out_init);
                self.own.push_tree(self.own.son(node, 2));
                self.own.push_node(nn::INITLIST, 2);
                self.own.set_info(self.data.text_index);
                let v = self.own.pop_tree();
                self.own.set_son(node, 2, v);
            }
            self.p3.insert_catch_label.pop();
        }

        let r_type = self.own.bb_type(bti);
        if r_type != RECORD_SE_NULL {
            if bti == ROOT_BTI { self.p3s_set_body_attrs(r_type) }
            self.own.set_se_mark3(r_type, true);
        }
        self.p3.current_body.reachable = true;
        // ! InsertCatchLabel => {IF ~catchSeen THEN Log.Error[catchLabel]; RESUME}
        self.p3.insert_catch_label.push(CatchLabelHandler::LogUnlessSeenResume);
        let s3 = self.own.son(node, 3);
        let v = self.update_list(s3, &mut |c, t| c.p3_stmt(t));
        self.own.set_son(node, 3, v);
        self.p3.insert_catch_label.pop();
        if self.p3.current_body.reachable {
            let s3 = self.own.son(node, 3);
            let v = self.p3s_implied_return(s3);
            self.own.set_son(node, 3, v);
        }
        let first_son = self.own.bb_first_son(bti);
        self.p3_body_list(first_son);
        self.p3_pop_ctx();
        let s1 = self.own.son(node, 1);
        self.reverse_scan_list(s1, &mut |c, t| c.p3s_close_item(t));
        let no_xfers = self.p3.current_body.no_xfers;
        self.own.set_bb_no_xfers(bti, no_xfers);
        // hints <- [safe, argUpdated, nameSafe, needsFixup: ] (needsFixup is left as it is)
        let path_np = self.p3.path_np;
        let arg_updated = in_record != SE_NULL && self.own.ctx_var_updated(self.own.rec_field_ctx(in_record));
        self.own.set_bb_safe(bti, path_np <= np_use::REF);
        self.own.set_bb_arg_updated(bti, arg_updated);
        self.own.set_bb_name_safe(bti, path_np != np_use::UNSAFE);
        self.p3s_pop_arg_ctx(out_record);
        self.p3s_pop_arg_ctx(in_record);
        if bti == ROOT_BTI && self.symlit_describe_ref_lits().1 != 0 {
            let r_sei = self.own.bb_type(bti);
            self.own.set_rec_ref_field(r_sei, true);
            self.p3_enter_type(r_sei, true);
        }
        if self.p3.current_body.entry && lock_var != SE_NULL { self.own.set_id_immutable(lock_var, lock_bit) }
        self.p3.current_body = saved;
        self.p3.current_scope = save_scope;
        self.p3_set_safety(save_safety);
        self.data.body_index = save_body_index;
        self.data.text_index = save_index;
    }

    pub fn p3_scope(&mut self, node: TreeIndex, body: Map) {
        let bti: BTIndex = self.own.tn_info(node);
        let save_index = self.data.text_index;
        let save_scope = self.p3.current_scope;
        self.data.text_index = self.own.bb_source_index(bti);
        self.p3.current_scope = bti;
        let local_ctx = self.own.bb_local_ctx(bti);
        self.p3_push_ctx(local_ctx);
        // DeclList[...] ! InsertCatchLabel => {Log.Error[catchLabel]; RESUME}
        self.p3.insert_catch_label.push(CatchLabelHandler::LogResume);
        let s1 = self.own.son(node, 1);
        self.p3_decl_list(s1);
        self.p3.insert_catch_label.pop();
        let r_type = self.own.bb_type(bti);
        if r_type != RECORD_SE_NULL { self.own.set_se_mark3(r_type, true) }
        let s2 = self.own.son(node, 2);
        let v = body(self, s2);
        self.own.set_son(node, 2, v);
        let first_son = self.own.bb_first_son(bti);
        self.p3_body_list(first_son);
        self.p3_pop_ctx();
        self.p3.current_scope = save_scope;
        self.data.text_index = save_index;
    }

    fn p3s_push_arg_ctx(&mut self, r_sei: RecordSEIndex) {
        if r_sei != SE_NULL { let c = self.own.rec_field_ctx(r_sei); self.p3_push_ctx(c) }
    }

    fn p3s_pop_arg_ctx(&mut self, r_sei: RecordSEIndex) {
        if r_sei != SE_NULL { self.p3_pop_ctx() }
    }

    fn p3s_set_arg_refs(&mut self, r_sei: RecordSEIndex, n_refs: u32) {
        if r_sei != SE_NULL {
            self.own.set_se_mark4(r_sei, false);
            let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(r_sei));
            while sei != ISE_NULL {
                if self.own.se_mark4(sei) {
                    self.own.set_id_value(sei, 0); // FromTreeIndex[Tree.NullIndex]
                    self.own.set_se_mark4(sei, false);
                }
                self.own.set_id_info(sei, n_refs);
                sei = self.own.next_se(sei);
            }
        }
    }

    fn p3s_enter_types(&mut self, ctx: CTXIndex) {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            let ut = self.own.under_type(self.own.id_type(sei));
            if self.own.rc_type(ut) == ref_class::COMPOSITE {
                let ut = self.own.under_type(self.own.id_type(sei));
                self.p3_enter_type(ut, true);
            }
            sei = self.own.next_se(sei);
        }
    }

    fn p3s_assign_default(&mut self, sei: ISEIndex) -> Link {
        let v;
        if self.own.id_hash(sei) == HT_NULL && !self.own.id_extended(sei) { v = TREE_NULL } else {
            let t = if self.own.id_extended(sei) { self.p3_field_default(sei) }
                else { let it = self.own.id_type(sei); self.p3_default_init(it) };
            if t == TREE_NULL {
                let it = self.own.id_type(sei);
                if !self.p3_voidable(it) { self.log_error_sei(ec::MISSING_INIT, sei) }
                v = TREE_NULL;
            } else {
                let lhs = Link::symbol(sei);
                self.p3_record_mention(sei);
                let mode = self.p3_operand_lhs(lhs);
                self.own.push_tree(lhs);
                self.own.push_tree(t);
                self.own.push_node(nn::ASSIGN, 2);
                self.own.set_info(self.data.text_index);
                self.own.set_attr(1, true);
                if mode != lhs_mode::COUNTED { self.own.set_attr(2, false) } else {
                    let type_ = self.own.under_type(self.own.id_type(sei));
                    match self.own.rc_type(type_) {
                        ref_class::SIMPLE => {
                            let a2 = self.own.op_name(t) != nn::NIL;
                            self.own.set_attr(2, a2);
                            self.own.set_attr(3, false);
                        }
                        ref_class::COMPOSITE => {
                            self.own.set_attr(2, true);
                            self.own.set_attr(3, true);
                            self.p3_enter_composite(type_, t, true);
                        }
                        _ => self.own.set_attr(2, false),
                    }
                }
                v = self.own.pop_tree();
            }
            self.p3_r_pop();
        }
        v
    }

    fn p3s_assign_defaults(&mut self, ctx: CTXIndex) -> Link {
        let mut n: i32 = 0;
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if self.own.id_hash(sei) != HT_NULL || self.own.id_extended(sei) {
                let t = self.p3s_assign_default(sei);
                if t != TREE_NULL {
                    self.own.push_tree(t);
                    n += 1;
                    self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    self.p3_clear_ref_stack();
                }
            }
            sei = self.own.next_se(sei);
        }
        self.own.make_list(n)
    }

    fn p3s_set_body_attrs(&mut self, r_sei: RecordSEIndex) {
        let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(r_sei));
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) && self.own.rc_type(self.own.under_type(self.own.id_type(sei))) != ref_class::NONE {
                self.own.set_rec_ref_field(r_sei, true);
                self.p3_enter_type(r_sei, true);
                break;
            }
            sei = self.own.next_se(sei);
        }
    }

    pub fn p3_safety_attr(&mut self, node: TreeIndex) -> u32 {
        if self.own.tn_attr1(node) { safety::CHECKED }
        else if self.own.tn_attr2(node) { safety::ASSERTED }
        else { safety::NONE }
    }

    pub fn p3_set_safety(&mut self, new: u32) {
        if self.p3.safety != new {
            let id_any = self.data.id_any;
            match new {
                safety::CHECKED => {
                    if self.p3.checked_any == CSE_NULL { self.p3.checked_any = self.own.copy_basic_type(TYPE_ANY) }
                    let ca = self.p3.checked_any;
                    self.own.set_id_info(id_any, ca);
                }
                _ => self.own.set_id_info(id_any, TYPE_ANY),
            }
            self.p3.safety = new;
        }
    }

    // statements: continued and markCatch are self.p3.continued and mark_catch

    pub fn p3_stmt(&mut self, t: Link) -> Link {
        let save_index = self.data.text_index;
        let save_mark = self.p3.mark_catch;
        let save_continued = self.p3.continued;
        if t == TREE_NULL { return TREE_NULL }
        let mut v;
        match t.kind() {
            L::Subtree(index) => {
                let mut node = index;
                self.data.text_index = self.own.tn_info(node);
                if !self.p3.current_body.reachable && self.own.tn_name(node) != nn::LIST {
                    self.log_warning(ec::UNREACHABLE);
                    self.p3.current_body.reachable = true;
                }
                v = t; // the default
                self.p3.mark_catch = false;
                self.p3.continued = false;
                match self.own.tn_name(node) {
                    nn::ASSIGN => {
                        self.p3_assignment(node);
                        self.p3_r_pop();
                        self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    }
                    nn::EXTRACT => {
                        self.p3_extract(node);
                        self.p3_r_pop();
                        self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    }
                    nn::APPLY => {
                        node = self.p3_apply(node, TYPE_ANY, true);
                        v = Link::subtree(node);
                        match self.own.tn_name(node) {
                            nn::WAIT => { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
                            nn::ERROR => self.p3.current_body.reachable = false,
                            _ => {}
                        }
                        match self.p3_r_type() {
                            CSE_NULL | TYPE_ANY => {}
                            _ => self.log_error(ec::NON_VOID_STMT),
                        }
                        self.p3_r_pop();
                        self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    }
                    nn::BLOCK => {
                        let save_safety = self.p3.safety;
                        let sa = self.p3_safety_attr(node);
                        self.p3_set_safety(sa);
                        if save_safety == safety::CHECKED && self.p3.safety == safety::NONE { self.log_error(ec::UNSAFE_BLOCK) }
                        self.p3_scope(node, &mut |c, t| c.p3_stmt(t));
                        let sa = self.p3_safety_attr(node);
                        self.p3_set_safety(sa);
                    }
                    nn::IF => {
                        let tb = self.data.type_bool;
                        let s1 = self.own.son(node, 1);
                        let v1 = self.p3_rhs(s1, tb);
                        self.own.set_son(node, 1, v1);
                        self.p3_r_pop();
                        let entry_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                        self.p3.path_np = entry_np;
                        self.p3_clear_ref_stack();
                        let s2 = self.own.son(node, 2);
                        let v2 = self.update_list(s2, &mut |c, t| c.p3_stmt(t));
                        self.own.set_son(node, 2, v2);
                        let save_reachable = self.p3.current_body.reachable;
                        let save_np = self.p3.path_np;
                        self.p3.current_body.reachable = true;
                        self.p3.path_np = entry_np;
                        let s3 = self.own.son(node, 3);
                        let v3 = self.update_list(s3, &mut |c, t| c.p3_stmt(t));
                        self.own.set_son(node, 3, v3);
                        if save_reachable { self.p3.current_body.reachable = true }
                        self.p3.path_np = bound_np(save_np, self.p3.path_np);
                    }
                    nn::CASE => self.p3s_select_stmt(node, Driver::Case),
                    nn::BIND => self.p3s_select_stmt(node, Driver::Discrimination),
                    nn::DO => self.p3s_do_stmt(node),
                    nn::LABEL => {
                        let s2 = self.own.son(node, 2);
                        self.p3s_insert_labels(s2);
                        let s1 = self.own.son(node, 1);
                        let v1 = self.update_list(s1, &mut |c, t| c.p3_stmt(t));
                        self.own.set_son(node, 1, v1);
                        let s2 = self.own.son(node, 2);
                        self.p3s_delete_labels(s2);
                        let s2 = self.own.son(node, 2);
                        self.p3s_label_list(s2);
                    }
                    nn::GOTO => {
                        let s1 = self.own.son(node, 1);
                        self.p3s_validate_label(s1);
                        self.p3.current_body.reachable = false;
                    }
                    nn::RETURN => self.p3s_return(node),
                    nn::EXIT | nn::LOOP => {
                        if self.own.tn_name(node) == nn::EXIT { self.p3.exits = true }
                        if self.p3.current_body.loop_depth == 0 { self.log_error(ec::EXIT) }
                        self.p3.current_body.reachable = false;
                    }
                    nn::NULL => {}
                    nn::SYSERROR => self.p3.current_body.reachable = false,
                    nn::OPEN => {
                        let s1 = self.own.son(node, 1);
                        self.scan_list(s1, &mut |c, t| c.p3s_open_item(t));
                        let s2 = self.own.son(node, 2);
                        let v2 = self.update_list(s2, &mut |c, t| c.p3_stmt(t));
                        self.own.set_son(node, 2, v2);
                        let s1 = self.own.son(node, 1);
                        self.reverse_scan_list(s1, &mut |c, t| c.p3s_close_item(t));
                    }
                    nn::CHECKED => {
                        let save_safety = self.p3.safety;
                        let sa = self.p3_safety_attr(node);
                        self.p3_set_safety(sa);
                        if save_safety == safety::CHECKED && self.p3.safety == safety::NONE { self.log_error(ec::UNSAFE_BLOCK) }
                        let s1 = self.own.son(node, 1);
                        let v1 = self.p3_stmt(s1);
                        self.own.set_son(node, 1, v1);
                        self.p3_set_safety(save_safety);
                    }
                    nn::LIST => v = self.update_list(v, &mut |c, t| c.p3_stmt(t)),
                    _ => v = self.p3_misc_stmt(node),
                }
            }
            _ => panic!("Stmt"),
        }
        if self.p3.mark_catch {
            self.own.push_tree(v);
            self.own.push_node(nn::CATCHMARK, 1);
            self.own.set_info(self.data.text_index);
            v = self.own.pop_tree();
            if self.p3.continued { self.p3.current_body.reachable = true }
            self.p3.path_np = np_use::UNSAFE;
        }
        self.p3.mark_catch = save_mark;
        self.p3.continued = save_continued;
        self.p3_clear_ref_stack();
        self.data.text_index = save_index;
        v
    }

    // case driver

    pub fn p3_case(&mut self, node: TreeIndex, selection: Map) {
        let save_implicit = self.p3.implicit;
        let mut entry_np: u32;
        let mut attr: Attr;
        let mut eq_tests: bool;

        self.p3_seal_ref_stack();
        let s1 = self.own.son(node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(node, 1, v);
        let rt = self.p3_r_type();
        self.p3.implicit.type_ = self.p3_canonical_type(rt);
        attr = self.p3_r_attr();
        self.p3.implicit.attr = attr;
        self.p3_r_pop();
        entry_np = self.p3.phrase_np;
        let it = self.p3.implicit.type_;
        if !self.p3_identified_type(it) { let s1 = self.own.son(node, 1); self.log_error_tree(ec::RELATION_TYPE, s1) }
        self.p3.implicit.tree = self.own.son(node, 1);
        eq_tests = true;
        self.p3_unseal_ref_stack();
        let s2 = self.own.son(node, 2);
        self.scan_list(s2, &mut |c, t| {
            // CaseItem
            let mut switchable: bool;
            let save_index = c.data.text_index;
            let item = c.own.get_node(t);
            if c.own.op_name(c.own.son(item, 1)) == nn::DECL {
                let bti: BTIndex = c.own.tn_info(item);
                c.data.text_index = c.own.bb_source_index(bti);
                c.log_error(ec::OTHER);
                // switchable <- FALSE (not read again)
                c.p3_scope(item, &mut |c, t| { c.p3.phrase_np = entry_np; selection(c, t) });
            } else {
                c.data.text_index = c.own.tn_info(item);
                switchable = true;
                let s1 = c.own.son(item, 1);
                let v = c.update_list(s1, &mut |c, t| {
                    // CaseTest
                    let test = c.own.get_node(t);
                    let v;
                    match c.own.tn_name(test) {
                        nn::REL_E => {
                            let tt = c.p3_target_type(c.p3.implicit.type_);
                            let s2 = c.own.son(test, 2);
                            let r = c.p3_rhs(s2, tt);
                            c.own.set_son(test, 2, r);
                            let type_ = c.p3_r_type();
                            let tb = c.data.type_bool;
                            c.own.set_tn_info(test, tb);
                            match c.own.cons_tag(type_) {
                                tc::LONG => { c.own.set_tn_attr1(test, false); c.own.set_tn_attr2(test, true) }
                                tc::REAL => { c.own.set_tn_attr1(test, true); c.own.set_tn_attr2(test, false) }
                                _ => {
                                    let s2 = c.own.son(test, 2);
                                    if c.own.op_name(s2) == nn::SHORTEN {
                                        let s = c.own.nth_son(s2, 1);
                                        c.log_error_tree(ec::TYPE_CLASH, s)
                                    }
                                    c.own.set_tn_attr2(test, false);
                                    c.own.set_tn_attr1(test, false);
                                }
                            }
                            switchable = switchable && c.p3_r_attr().const_;
                            v = t;
                        }
                        _ => {
                            let tb = c.data.type_bool;
                            v = c.p3_rhs(t, tb);
                            switchable = false;
                            eq_tests = false;
                        }
                    }
                    let ra = c.p3_r_attr();
                    attr = and(ra, attr);
                    c.p3_r_pop();
                    entry_np = sequence_np(entry_np, c.p3.phrase_np);
                    v
                });
                c.own.set_son(item, 1, v);
                c.own.set_tn_attr1(item, switchable);
                c.p3.phrase_np = entry_np;
                let s2 = c.own.son(item, 2);
                let v = selection(c, s2);
                c.own.set_son(item, 2, v);
            }
            c.data.text_index = save_index;
        });
        self.own.set_tn_attr1(node, eq_tests);
        self.own.set_tn_attr2(node, attr.const_);
        self.p3.phrase_np = entry_np;
        let s3 = self.own.son(node, 3);
        let v = selection(self, s3);
        self.own.set_son(node, 3, v);
        self.p3_r_push(CSE_NULL, attr);
        self.p3.implicit = save_implicit;
    }

    // selection

    fn p3s_select_stmt(&mut self, node: TreeIndex, driver: Driver) {
        let mut new_reachable = false;
        let mut new_np = np_use::NONE;
        let save_np = self.p3.path_np;
        let mut selection = |c: &mut Compiler, t: Link| -> Link {
            c.p3.current_body.reachable = true;
            c.p3.path_np = sequence_np(save_np, c.p3.phrase_np);
            let v = c.p3_stmt(t);
            if c.p3.current_body.reachable { new_reachable = true }
            new_np = bound_np(new_np, c.p3.path_np);
            v
        };
        match driver {
            Driver::Case => self.p3_case(node, &mut selection),
            Driver::Discrimination => self.p3_discrimination(node, &mut selection),
        }
        self.p3_r_pop();
        self.p3.current_body.reachable = new_reachable;
        self.p3.path_np = new_np;
    }

    // iteration

    fn p3s_do_stmt(&mut self, node: TreeIndex) {
        // forNode is unassigned in Mesa when there is no for clause
        let mut for_node: TreeIndex = 0;
        let mut cv_type: CSEIndex = TYPE_ANY;
        let mut controlled = false;
        let mut block = false;
        let mut cv_update = false;
        let mut new_reachable = false;
        let save_scope = self.p3.current_scope;
        if self.own.son(node, 1) != TREE_NULL {
            let mode: u32;
            for_node = self.own.get_node(self.own.son(node, 1));
            if self.own.son(for_node, 1) == TREE_NULL {
                // sei <- ISENull
                mode = lhs_mode::UNCOUNTED;
                cv_type = TYPE_ANY;
            } else {
                let sei: ISEIndex;
                let f1 = self.own.son(for_node, 1);
                if self.own.op_name(f1) != nn::DECL {
                    let v = self.p3_exp(f1, TYPE_ANY);
                    self.own.set_son(for_node, 1, v);
                    mode = self.p3_operand_lhs(v);
                    if mode == lhs_mode::NONE { self.log_error_tree(ec::NON_LHS, v) }
                    sei = match v.kind() { L::Symbol(index) => index, _ => ISE_NULL };
                } else {
                    let bti: BTIndex = self.own.tn_info(for_node);
                    let decl_node = self.own.get_node(f1);
                    block = true;
                    self.p3.current_scope = bti;
                    let lc = self.own.bb_local_ctx(bti);
                    self.p3_push_ctx(lc);
                    self.p3_decl_list(f1);
                    sei = self.p3_first_id(decl_node);
                    self.own.set_id_immutable(sei, true);
                    let ut = self.own.under_type(self.own.id_type(sei));
                    self.p3_r_push(ut, VOID_ATTR);
                    mode = if self.own.ctx_level(self.own.id_ctx(sei)) == LG { lhs_mode::COUNTED } else { lhs_mode::UNCOUNTED };
                }
                if sei != ISE_NULL { // account for implicit refs
                    self.p3_bump_count(sei);
                    self.p3_bump_count(sei);
                } else { let f1 = self.own.son(for_node, 1); self.log_error_tree(ec::CONTROL_ID, f1) }
                let rt = self.p3_r_type();
                cv_type = self.p3_target_type(rt);
                self.p3_r_pop();
            }
            match mode {
                lhs_mode::COUNTED => match self.own.rc_type(cv_type) {
                    ref_class::SIMPLE => { self.own.set_tn_attr2(for_node, true); self.own.set_tn_attr3(for_node, false) }
                    ref_class::COMPOSITE => { self.own.set_tn_attr3(for_node, true); self.own.set_tn_attr2(for_node, true) }
                    _ => self.own.set_tn_attr2(for_node, false),
                },
                _ => self.own.set_tn_attr2(for_node, false),
            }
            match self.own.tn_name(for_node) {
                nn::FORSEQ => {
                    let s2 = self.own.son(for_node, 2);
                    let v = self.p3_rhs(s2, cv_type);
                    self.own.set_son(for_node, 2, v);
                    self.p3_r_pop();
                    if self.own.tn_attr2(for_node) && self.own.tn_attr3(for_node) {
                        let s2 = self.own.son(for_node, 2);
                        let init = self.own.op_name(self.own.son(for_node, 1)) == nn::DECL;
                        self.p3_enter_composite(cv_type, s2, init);
                    }
                    cv_update = true;
                }
                nn::UPTHRU | nn::DOWNTHRU => {
                    controlled = true;
                    let s2 = self.own.son(for_node, 2);
                    let v = self.p3_range(s2, cv_type);
                    self.own.set_son(for_node, 2, v);
                    let rt = self.p3_r_type();
                    if !self.types_assignable(th(cv_type), th(rt)) {
                        let s2 = self.own.son(for_node, 2);
                        self.log_error_tree(ec::TYPE_CLASH, s2)
                    }
                    self.p3_r_pop();
                }
                _ => panic!("DoStmt: for clause"),
            }
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
            self.p3_clear_ref_stack();
        }
        let mut save_np = self.p3.path_np;
        self.p3.path_np = np_use::NONE;
        if self.own.son(node, 2) != TREE_NULL {
            controlled = true;
            let tb = self.data.type_bool;
            let s2 = self.own.son(node, 2);
            let v = self.p3_rhs(s2, tb);
            self.own.set_son(node, 2, v);
            self.p3_r_pop();
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
            self.p3_clear_ref_stack();
        }
        let s3 = self.own.son(node, 3);
        self.scan_list(s3, &mut |c, t| c.p3s_open_item(t));
        let s5 = self.own.son(node, 5);
        self.p3s_insert_labels(s5);
        self.p3.current_body.loop_depth += 1;
        let save_exits = self.p3.exits;
        self.p3.exits = false;
        let s4 = self.own.son(node, 4);
        let v = self.update_list(s4, &mut |c, t| c.p3_stmt(t));
        self.own.set_son(node, 4, v);
        if self.p3.exits { new_reachable = true }
        self.p3.exits = save_exits;
        let s5 = self.own.son(node, 5);
        self.p3s_delete_labels(s5);
        self.p3.current_body.loop_depth -= 1;
        if cv_update {
            let s3 = self.own.son(for_node, 3);
            let v = self.p3_rhs(s3, cv_type);
            self.own.set_son(for_node, 3, v);
            self.p3_r_pop();
            if self.own.tn_attr2(for_node) && self.own.tn_attr3(for_node) {
                let s3 = self.own.son(for_node, 3);
                self.p3_enter_composite(cv_type, s3, false);
            }
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
            self.p3_clear_ref_stack();
        }
        if self.p3.path_np == np_use::REFSET { self.p3.path_np = np_use::UNSAFE }
        self.p3.path_np = sequence_np(save_np, self.p3.path_np);
        save_np = self.p3.path_np;
        if self.own.son(node, 5) != TREE_NULL {
            self.p3.current_body.reachable = false;
            let s5 = self.own.son(node, 5);
            self.p3s_label_list(s5);
            if self.p3.current_body.reachable { new_reachable = true }
        }
        let mut exit_np = self.p3.path_np;
        if self.own.son(node, 6) != TREE_NULL {
            self.p3.current_body.reachable = controlled;
            self.p3.path_np = save_np;
            let s6 = self.own.son(node, 6);
            let v = self.update_list(s6, &mut |c, t| c.p3_stmt(t));
            self.own.set_son(node, 6, v);
            if self.p3.current_body.reachable { new_reachable = true }
            exit_np = bound_np(exit_np, self.p3.path_np);
        } else if controlled { new_reachable = true }
        let s3 = self.own.son(node, 3);
        self.reverse_scan_list(s3, &mut |c, t| c.p3s_close_item(t));
        self.p3.current_body.reachable = new_reachable;
        self.p3.path_np = exit_np;
        if block { self.p3_pop_ctx() }
        self.p3.current_scope = save_scope;
    }

    // labels

    fn p3s_label_list(&mut self, t: Link) {
        let mut new_reachable = self.p3.current_body.reachable;
        let save_np = self.p3.path_np;
        let mut new_np = np_use::NONE;
        self.scan_list(t, &mut |c, t| {
            // LabelItem
            let node = c.own.get_node(t);
            c.p3.current_body.reachable = c.own.tn_attr1(node);
            c.p3.path_np = save_np;
            let s2 = c.own.son(node, 2);
            let v = c.update_list(s2, &mut |c, t| c.p3_stmt(t));
            c.own.set_son(node, 2, v);
            if c.p3.current_body.reachable { new_reachable = true }
            new_np = bound_np(new_np, c.p3.path_np);
        });
        self.p3.current_body.reachable = new_reachable;
        self.p3.path_np = new_np;
    }

    fn p3s_insert_labels(&mut self, tree: Link) {
        let label_mark = self.p3.current_body.label_list;
        self.scan_list(tree, &mut |c, t| {
            // InsertLabel
            let node = c.own.get_node(t);
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            let s1 = c.own.son(node, 1);
            c.scan_list(s1, &mut |c, t| c.p3s_stack_label(t, label_mark));
            c.data.text_index = save_index;
        });
    }

    fn p3s_stack_label(&mut self, t: Link, label_mark: Link) {
        let mut tt = self.p3.current_body.label_list;
        while tt != label_mark {
            let node = self.own.get_node(tt);
            if self.own.son(node, 1) == t && t != NULL_ID { self.log_error_tree(ec::DUPLICATE_LABEL, t) }
            tt = self.own.son(node, 2);
        }
        self.own.push_tree(t);
        self.own.push_tree(self.p3.current_body.label_list);
        self.own.push_node(nn::ITEM, 2);
        self.own.set_attr(1, false);
        self.p3.current_body.label_list = self.own.pop_tree();
    }

    fn p3s_validate_label(&mut self, id: Link) {
        let mut t = self.p3.current_body.label_list;
        while t != TREE_NULL {
            let node = self.own.get_node(t);
            if self.own.son(node, 1) == id { self.own.set_tn_attr1(node, true); return }
            t = self.own.son(node, 2);
        }
        self.log_error_tree(ec::UNKNOWN_LABEL, id)
    }

    fn p3s_delete_labels(&mut self, t: Link) {
        let mut any_reachable = false;
        self.reverse_scan_list(t, &mut |c, t| {
            // DeleteLabel
            let node = c.own.get_node(t);
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            any_reachable = false;
            let s1 = c.own.son(node, 1);
            c.reverse_scan_list(s1, &mut |c, _t| {
                // UnstackLabel
                let node = c.own.get_node(c.p3.current_body.label_list);
                if c.own.tn_attr1(node) { any_reachable = true } else {
                    let s1 = c.own.son(node, 1);
                    c.log_warning_tree(ec::UNUSED_ID, s1)
                }
                c.p3.current_body.label_list = c.own.son(node, 2);
                c.own.set_son(node, 2, TREE_NULL);
                c.own.free_node(node);
            });
            c.own.set_tn_attr1(node, any_reachable);
            c.data.text_index = save_index;
        });
    }

    // control transfers

    pub fn p3_bump_arg_refs(&mut self, record: RecordSEIndex, write: bool) {
        if record != SE_NULL {
            let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(record));
            while sei != SE_NULL {
                if write { self.p3_bump_count(sei) } else { self.p3_record_mention(sei) }
                sei = self.own.next_se(sei);
            }
        }
    }

    pub fn p3_check_locals(&mut self, t: Link) -> bool {
        let level = self.own.bb_level(self.data.body_index);
        let mut locals_only = true;
        self.scan_list(t, &mut |c, t| match t.kind() {
            L::Lit(_) | L::Str(_) => {}
            L::Symbol(sei) => {
                if !c.own.id_constant(sei) && c.own.ctx_level(c.own.id_ctx(sei)) != level { locals_only = false }
            }
            _ => locals_only = false,
        });
        locals_only
    }

    fn p3s_return(&mut self, node: TreeIndex) {
        let r_sei = self.p3.current_body.return_record;
        if self.p3.current_body.catch_depth != 0 || (self.data.body_index == ROOT_BTI && r_sei == SE_NULL) {
            self.log_error(ec::MISPLACED_RETURN)
        }
        if r_sei != SE_NULL && self.own.son(node, 1) == TREE_NULL {
            self.p3_bump_arg_refs(r_sei, false);
            let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(r_sei));
            while sei != ISE_NULL {
                if self.own.id_hash(sei) == HT_NULL && !self.own.id_extended(sei) {
                    self.log_error(ec::ILL_DEFINED_RETURN);
                    break;
                }
                sei = self.own.next_se(sei);
            }
            self.own.set_tn_attr2(node, true);
        } else {
            let s1 = self.own.son(node, 1);
            let v = if self.own.tn_attr3(node) && r_sei != SE_NULL { self.p3_rhs(s1, r_sei) }
                else { self.p3_match_fields(r_sei, s1, false, true) };
            self.own.set_son(node, 1, v);
            self.p3_r_pop();
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
            if self.p3.current_body.entry {
                let s1 = self.own.son(node, 1);
                let lo = self.p3_check_locals(s1);
                self.own.set_tn_attr2(node, lo);
            }
        }
        let entry = self.p3.current_body.entry;
        self.own.set_tn_attr1(node, entry);
        if entry {
            let s4 = self.own.son(self.p3.current_body.body_node, 4);
            self.p3_update_tree_attr(s4);
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
        }
        self.p3.current_body.reachable = false;
    }

    fn p3s_implied_return(&mut self, t: Link) -> Link {
        if self.p3.current_body.return_record != SE_NULL || self.p3.current_body.entry {
            self.own.push_tree(TREE_NULL);
            self.own.push_node(nn::RETURN, 1);
            self.own.set_info(self.data.text_index);
            self.own.set_attr(3, false);
            let r = self.own.pop_tree();
            let s = self.p3_stmt(r);
            self.own.push_tree(s);
            self.own.push_tree(t);
            self.own.make_list(-2)
        } else { t }
    }

    // basing

    fn p3s_open_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(node);
        match self.own.son(node, 1).kind() {
            L::Hash(index) => {
                // OpenBase[...] ! InsertCatchLabel => {Log.Error[catchLabel]; RESUME}
                self.p3.insert_catch_label.push(CatchLabelHandler::LogResume);
                let s2 = self.own.son(node, 2);
                let v = self.p3_open_base(s2, index);
                self.own.set_son(node, 2, v);
                self.p3.insert_catch_label.pop();
            }
            _ => panic!("OpenItem"),
        }
        self.p3_clear_ref_stack();
        self.data.text_index = save_index;
    }

    fn p3s_close_item(&mut self, t: Link) {
        let node = self.own.get_node(t);
        match self.own.son(node, 1).kind() {
            L::Hash(index) => { let s2 = self.own.son(node, 2); self.p3_close_base(s2, index) }
            _ => panic!("CloseItem"),
        }
    }
}
