//! Pass3M: miscellaneous statements, dynamic storage allocation, list
//! allocation, control transfers, monitors, signals, catch phrases and
//! rope identification.
//!
//! The SIGNAL P3.InsertCatchLabel that this module declares is
//! `Compiler::p3_insert_catch_label` (pass3/mod.rs), with its catch phrases
//! on the handler stack `State::insert_catch_label`.

use super::*;
use super::super::alloc;
use super::super::log::ec;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3m_init(&mut self) {
        // syms <- h: the tables are self.own
    }

    // current: self.p3.current_body

    // statements

    pub fn p3_misc_stmt(&mut self, node: TreeIndex) -> Link {
        let mut val = Link::subtree(node); // the default
        match self.own.tn_name(node) {
            nn::SIGNAL | nn::ERROR | nn::START | nn::JOIN | nn::WAIT => {
                let t = match self.own.tn_name(node) {
                    nn::START => self.p3m_start(node),
                    nn::JOIN => self.p3m_join(node),
                    nn::WAIT => self.p3m_wait(node),
                    _ => self.p3_signal(node),
                };
                self.own.push_tree(t);
                match self.p3_r_type() {
                    CSE_NULL | TYPE_ANY => {}
                    _ => self.log_error(ec::NON_VOID_STMT),
                }
                self.own.set_info(self.data.text_index);
                val = self.own.pop_tree();
                self.p3_r_pop();
                self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                if self.own.op_name(val) == nn::ERROR { self.p3.current_body.reachable = false }
            }

            nn::XERROR => {
                if self.p3.current_body.catch_depth != 0 { self.log_error(ec::MISPLACED_RETURN) }
                self.own.set_tn_name(node, nn::ERROR);
                val = self.p3_misc_stmt(node);
                let sub_node = self.own.get_node(val);
                if self.own.tn_attr1(sub_node) { self.log_error_tree(ec::TYPE_CLASH, val) }
                match self.own.tn_name(sub_node) {
                    nn::ERROR | nn::ERRORX => self.own.set_tn_name(sub_node, nn::XERROR),
                    _ => {}
                }
                let entry = self.p3.current_body.entry;
                self.own.set_tn_attr1(sub_node, entry);
                self.own.set_tn_attr3(sub_node, false);
                if entry {
                    let s2 = self.own.son(sub_node, 2);
                    let lo = self.p3_check_locals(s2);
                    self.own.set_tn_attr2(sub_node, lo);
                }
                if self.own.tn_n_sons(sub_node) > 2 { self.log_error(ec::MISPLACED_CATCH) }
                self.p3.current_body.reachable = false;
            }

            nn::RESUME => self.p3m_resume(node),

            nn::REJECT => {
                if self.p3.current_body.catch_depth == 0 { self.log_error(ec::MISPLACED_RESUME) }
                self.p3.current_body.reachable = false;
            }

            nn::CONTINUE | nn::RETRY => {
                let exit = self.own.tn_name(node) == nn::CONTINUE;
                self.p3_insert_catch_label(false, exit);
                self.p3.current_body.reachable = false;
            }

            nn::RESTART => {
                val = self.p3m_restart(node);
                self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
            }

            nn::STOP => {
                if self.data.body_index != ROOT_BTI || self.p3.current_body.catch_depth != 0
                    || self.p3.current_body.return_record != SE_NULL { self.log_error(ec::MISPLACED_STOP) }
                self.data.stopping = true;
                self.p3.path_np = set_np(self.p3.path_np);
            }

            nn::NOTIFY | nn::BROADCAST => {
                if !self.p3.current_body.lock_held { self.log_error(ec::MISPLACED_MONITOR_REF) }
                let s1 = self.own.son(node, 1);
                let v = self.p3_exp(s1, TYPE_ANY);
                self.own.set_son(node, 1, v);
                if self.p3_operand_lhs(v) == lhs_mode::NONE { self.log_error_tree(ec::NON_LHS, v) }
                let type_ = self.p3_r_type();
                self.p3_r_pop();
                self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                if type_ != self.data.type_condition { let s1 = self.own.son(node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
            }

            nn::FREE => {
                let s1 = self.own.son(node, 1);
                let (v, long, counted) = self.p3m_eval_zone(s1);
                self.own.set_son(node, 1, v);
                self.p3_r_pop();
                let s2 = self.own.son(node, 2);
                let v = self.p3_exp(s2, TYPE_ANY);
                self.own.set_son(node, 2, v);
                let mut type_ = self.p3_r_type();
                self.p3_r_pop();
                let sub_type = self.own.normal_type(type_);
                match self.own.cons_tag(sub_type) {
                    tc::REF => {
                        if self.own.ref_read_only(sub_type) { let s2 = self.own.son(node, 2); self.log_error_tree(ec::NON_LHS, s2) }
                        let fail = 'ok: {
                            type_ = self.own.under_type(self.own.ref_type(sub_type));
                            if long != (self.own.type_tag(type_) == tc::LONG) { break 'ok true }
                            type_ = self.own.normal_type(type_);
                            if self.own.cons_tag(type_) == tc::REF {
                                if self.own.ref_counted(type_) != counted { break 'ok true }
                            } else { break 'ok true }
                            if self.p3.safety == safety::CHECKED && !counted {
                                self.log_error_tree(ec::UNSAFE_OPERATION, Link::subtree(node))
                            }
                            false
                        };
                        if fail { let s2 = self.own.son(node, 2); self.log_error_tree(ec::TYPE_CLASH, s2) }
                    }
                    _ => { let s2 = self.own.son(node, 2); self.log_error_tree(ec::TYPE_CLASH, s2) }
                }
                if self.own.tn_n_sons(node) > 3 {
                    let save_np = self.p3.phrase_np;
                    let s4 = self.own.son(node, 4);
                    self.p3_catch_phrase(s4);
                    self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
                }
                self.own.set_tn_attr2(node, long);
                self.own.set_tn_attr3(node, counted);
                let s2 = self.own.son(node, 2);
                if !counted { self.own.set_tn_attr1(node, false) }
                else if self.own.op_name(s2) != nn::ADDR {
                    self.log_error_tree(ec::OTHER, s2);
                    self.own.set_tn_attr1(node, false);
                } else {
                    let s = self.own.nth_son(s2, 1);
                    let a1 = self.p3_operand_lhs(s) == lhs_mode::COUNTED;
                    self.own.set_tn_attr1(node, a1);
                }
            }

            nn::DSK | nn::LSK | nn::XE | nn::XF => {
                let name = self.own.tn_name(node);
                let fail = 'ok: {
                    let s1 = self.own.son(node, 1);
                    let mut v = self.p3_exp(s1, TYPE_ANY);
                    self.own.set_son(node, 1, v);
                    self.p3_r_pop();
                    match name {
                        nn::DSK | nn::LSK => if self.p3_operand_lhs(v) == lhs_mode::NONE { break 'ok true },
                        nn::XE => self.p3.current_body.no_xfers = false,
                        nn::XF => self.p3.current_body.reachable = false,
                        _ => {}
                    }
                    if name != nn::DSK && name != nn::LSK { self.p3.phrase_np = set_np(self.p3.phrase_np) }
                    self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
                    // check for simple addressability
                    loop {
                        match v.kind() {
                            L::Symbol(index) => if self.own.id_constant(index) { break 'ok true } else { break },
                            L::Subtree(index) => match self.own.tn_name(index) {
                                nn::DOLLAR | nn::LOOPHOLE => v = self.own.son(index, 1),
                                _ => break 'ok true,
                            },
                            _ => break 'ok true,
                        }
                    }
                    if self.p3.safety == safety::CHECKED { self.log_error_tree(ec::UNSAFE_OPERATION, Link::subtree(node)) }
                    false
                };
                if fail { let s1 = self.own.son(node, 1); self.log_error_tree(ec::NON_LHS, s1) }
            }

            nn::ENABLE => {
                let save_enabled = self.p3.current_body.unwind_enabled;
                let s1 = self.own.son(node, 1);
                if self.p3_catch_phrase(s1) { self.p3.current_body.unwind_enabled = true }
                if self.p3.phrase_np != np_use::NONE { self.p3.path_np = np_use::UNSAFE }
                let s2 = self.own.son(node, 2);
                let v = self.update_list(s2, &mut |c, t| c.p3_stmt(t));
                self.own.set_son(node, 2, v);
                self.own.set_tn_attr3(node, false);
                self.p3.current_body.unwind_enabled = save_enabled;
            }

            _ => self.log_error(ec::UNIMPLEMENTED),
        }
        val
    }

    // dynamic storage allocation

    fn p3m_new(&mut self, node: TreeIndex, target: CSEIndex) -> Link {
        let s1 = self.own.son(node, 1);
        let (v, long, counted) = self.p3m_eval_zone(s1);
        self.own.set_son(node, 1, v);
        let mut attr = self.p3_r_attr();
        self.p3_r_pop();
        let mut save_np = self.p3.phrase_np;
        attr.no_xfer = false;
        self.p3.current_body.no_xfers = false;
        attr.const_ = false;
        let s2 = self.own.son(node, 2);
        let v = self.p3_type_appl(s2);
        self.own.set_son(node, 2, v);
        attr = and(attr, self.p3_r_attr());
        save_np = merge_np(save_np, self.p3.phrase_np);
        self.p3_r_pop();
        let s2 = self.own.son(node, 2);
        let sub_type = self.p3_type_for_tree(s2);
        let root_type = self.own.type_root(sub_type);
        if !self.p3_newable_type(sub_type) { let s2 = self.own.son(node, 2); self.log_error_tree(ec::TYPE_LENGTH, s2) }
        if counted { self.p3_enter_type(root_type, false) }
        if self.own.son(node, 3) == TREE_NULL {
            let v = self.p3_default_init(sub_type);
            self.own.set_son(node, 3, v);
        } else {
            let s3 = self.own.son(node, 3);
            let (v, ext_flag) = self.p3_initial_exp(s3, sub_type);
            self.own.set_son(node, 3, v);
            if ext_flag { self.log_error_tree(ec::MISUSED_INLINE, v) }
            else if self.p3m_string_init(v) { self.log_error_tree(ec::DEFAULT_FORM, v) }
        }
        attr = and(attr, self.p3_r_attr());
        self.p3.phrase_np = sequence_np(save_np, self.p3.phrase_np);
        self.p3_r_pop();
        let hint = self.own.normal_type(target);
        let read_only = self.own.tn_attr1(node);
        let p_type = self.p3_make_ref_type(sub_type, hint, read_only, counted, false);
        if counted {
            // rType: RefSEIndex = MakeRefType[cType: rootType, counted: TRUE, hint: pType];
            // EnterType[IF long THEN MakeLongType[rType, target] ELSE rType, FALSE];
            if self.own.son(node, 3) != TREE_NULL {
                let ut = self.own.under_type(sub_type);
                let s3 = self.own.son(node, 3);
                self.p3_enter_composite(ut, s3, true);
            }
        }
        if self.own.son(node, 3) == TREE_NULL && !self.p3_voidable(sub_type) {
            self.log_error_tree(ec::MISSING_INIT, Link::subtree(node))
        }
        if self.own.tn_n_sons(node) > 3 {
            let save_np = self.p3.phrase_np;
            let s4 = self.own.son(node, 4);
            self.p3_catch_phrase(s4);
            self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
        }
        self.own.set_tn_attr2(node, long);
        self.own.set_tn_attr3(node, counted);
        let rt = if long { self.p3_make_long_type(p_type, target) } else { p_type };
        self.p3_r_push(rt, attr);
        Link::subtree(node)
    }

    /// New.StringInit (INLINE).
    fn p3m_string_init(&mut self, t: Link) -> bool {
        match self.own.op_name(t) {
            nn::STRINGINIT => true,
            nn::LENGTHEN => self.own.op_name(self.own.nth_son(t, 1)) == nn::STRINGINIT,
            _ => false,
        }
    }

    /// EvalZone: returns [v, long, counted], with the zone's entry pushed.
    fn p3m_eval_zone(&mut self, t: Link) -> (Link, bool, bool) {
        let mut v;
        let mut long = true;
        let counted = false;
        if t == TREE_NULL { v = TREE_NULL; self.p3_r_push(TYPE_ANY, FULL_ATTR) } else {
            v = self.p3_exp(t, TYPE_ANY);
            let mut type_ = self.p3_r_type();
            let mut n_derefs: u32 = 0;
            let success = loop {
                let n_type = self.own.normal_type(type_);
                match self.own.cons_tag(n_type) {
                    tc::ZONE => { long = !self.own.zone_mds(n_type); /* counted <- s.counted; */ break true }
                    tc::REF => {
                        n_derefs += 1;
                        if n_derefs > 63 { break false }
                        self.own.push_tree(v);
                        self.own.push_node(nn::UPARROW, 1);
                        let a2 = self.own.type_tag(type_) == tc::LONG;
                        self.own.set_attr(2, a2);
                        type_ = self.own.under_type(self.own.ref_type(n_type));
                        self.own.set_info(type_);
                        v = self.own.pop_tree();
                    }
                    tc::RECORD => {
                        if self.p3_bundling(n_type) != 0 { type_ = self.p3_unbundle(n_type) } else { break false }
                    }
                    _ => break false,
                }
            };
            if !success { self.log_error_tree(ec::TYPE_CLASH, v) }
        }
        (v, long, counted)
    }

    // list allocation

    fn p3m_cons(&mut self, node: TreeIndex, target: CSEIndex) -> Link {
        let n_type = self.p3m_node_type(target, Link::subtree(node));
        self.own.push_tree(self.own.son(node, 1));
        self.own.set_son(node, 1, TREE_NULL);
        self.own.push_node(nn::IMPLICIT_TC, 0);
        self.own.set_info(n_type);
        self.own.push_tree(self.own.son(node, 2));
        self.own.set_son(node, 2, TREE_NULL);
        self.own.push_tree(TREE_NULL);
        self.own.push_node(nn::APPLY, -2);
        self.own.set_attr(1, false);
        if self.own.tn_n_sons(node) > 2 {
            self.own.push_tree(self.own.son(node, 3));
            self.own.set_son(node, 3, TREE_NULL);
            self.own.push_node(nn::NEW, 4);
        } else { self.own.push_node(nn::NEW, 3) }
        self.own.free_node(node);
        let t = self.own.pop_tree();
        self.p3_exp(t, target)
    }

    fn p3m_list_cons(&mut self, node: TreeIndex, target: CSEIndex) -> Link {
        let n_type = self.p3m_node_type(target, Link::subtree(node));
        let n = self.own.list_length(self.own.son(node, 2));
        let mut k = n;
        let mut list: Link;
        self.own.push_tree(TREE_NULL);
        list = self.own.make_node(nn::NIL, 1);
        if n == 0 {
            let s1 = self.own.son(node, 1);
            let (v, _, _) = self.p3m_eval_zone(s1);
            self.own.set_son(node, 1, v);
        } else {
            let zone = self.own.son(node, 1);
            self.own.set_son(node, 1, TREE_NULL);
            let s2 = self.own.son(node, 2);
            let v = self.reverse_update_list(s2, &mut |c, t| {
                // ListItem
                k -= 1;
                let z = if k == 0 { zone } else { c.p3_copy_tree(zone) };
                c.own.push_tree(z);
                c.own.push_node(nn::IMPLICIT_TC, 0);
                c.own.set_info(n_type);
                c.own.push_tree(t);
                c.own.push_tree(list);
                c.own.push_list(2);
                c.own.push_tree(TREE_NULL);
                c.own.push_node(nn::APPLY, -2);
                c.own.set_attr(1, false);
                list = c.own.make_node(nn::NEW, 3);
                TREE_NULL
            });
            self.own.set_son(node, 2, v);
        }
        self.own.free_node(node);
        self.p3_exp(list, target)
    }

    fn p3m_node_type(&mut self, target: CSEIndex, t: Link) -> CSEIndex {
        let n_type;
        let sub_type = self.own.normal_type(target);
        match self.own.cons_tag(sub_type) {
            tc::REF => {
                let r_type = self.own.under_type(self.own.ref_type(sub_type));
                if !self.own.ref_list(sub_type) && (self.own.type_tag(r_type) == tc::ANY || r_type == TYPE_ANY) {
                    n_type = self.own.referent_type(self.data.type_list_any)
                } else {
                    if !self.own.ref_list(sub_type) { self.log_error_tree(ec::TYPE_CLASH, t) }
                    n_type = r_type;
                }
            }
            _ => {
                if sub_type == TYPE_ANY { n_type = self.own.referent_type(self.data.type_list_any) }
                else { self.log_error_tree(ec::TYPE_CLASH, t); n_type = TYPE_ANY }
            }
        }
        n_type
    }

    // control transfers

    pub fn p3_misc_xfer(&mut self, node: TreeIndex, target: CSEIndex) -> Link {
        match self.own.tn_name(node) {
            nn::NEW => self.p3m_new(node, target),
            nn::SIGNALX | nn::ERRORX => self.p3_signal(node),
            nn::CREATE => self.p3m_create(node, target),
            nn::STARTX => self.p3m_start(node),
            nn::FORK => self.p3m_fork(node, target),
            nn::JOINX => self.p3m_join(node),
            nn::CONS => self.p3m_cons(node, target),
            nn::LISTCONS => self.p3m_list_cons(node, target),
            _ => { self.log_error(ec::UNIMPLEMENTED); Link::subtree(node) }
        }
    }

    pub fn p3_make_frame_record(&mut self, t: Link) -> CSEIndex {
        let bti = self.p3m_xfer_body(t);
        if bti != CBT_NULL {
            let arg_type = self.own.transfer_types(self.own.bb_io_type(bti)).0;
            if self.own.bb_type(bti) != RECORD_SE_NULL && arg_type == SE_NULL { self.own.bb_type(bti) }
            else { self.p3m_alloc_frame_record(bti, arg_type) }
        } else { self.log_error(ec::NON_TYPE_CONS); TYPE_ANY }
    }

    fn p3m_alloc_frame_record(&mut self, bti: CBTIndex, link: SEIndex) -> RecordSEIndex {
        let sei = self.own.make_non_ctx_se(SIZE_RECORD_LINKED);
        let length = if self.own.bb_type(bti) != RECORD_SE_NULL { self.own.rec_length(self.own.bb_type(bti)) } else { 0 };
        let field_ctx = self.own.bb_local_ctx(bti);
        let monitored = self.own.bb_monitored(bti);
        let s = &mut self.own;
        s.set_se_mark3(sei, true); s.set_se_mark4(sei, false);
        s.set_cons_tag(sei, tc::RECORD);
        s.set_rec_machine_dep(sei, false);
        s.set_rec_painted(sei, true); s.set_rec_argument(sei, false);
        s.set_rec_unifield(sei, false); s.set_rec_variant(sei, false);
        s.set_rec_assignable(sei, false); s.set_rec_comparable(sei, false); s.set_rec_private_fields(sei, true);
        s.set_rec_ref_field(sei, true); s.set_rec_default(sei, false); s.set_rec_voidable(sei, false);
        s.set_rec_field_ctx(sei, field_ctx);
        s.set_rec_length(sei, length);
        s.set_rec_monitored(sei, monitored);
        s.set_rec_link_tag(sei, 1); // linked
        s.set_rec_link_type(sei, link);
        sei
    }

    pub fn p3_body_for_tree(&mut self, t: Link) -> CBTIndex {
        match t.kind() {
            L::Symbol(index) => {
                let sei = index;
                if self.own.se_mark4(sei) {
                    return if self.own.id_constant(sei) { self.own.id_info(sei) } else { CBT_NULL }
                } else if self.own.id_immutable(sei) {
                    let node: TreeIndex = self.own.id_value(sei);
                    if let L::Subtree(sub_node) = self.own.son(node, 3).kind() {
                        if self.own.tn_name(sub_node) == nn::BODY { return self.own.tn_info(sub_node) }
                    }
                }
            }
            L::Subtree(index) => {
                let node = index;
                match self.own.tn_name(node) {
                    nn::CDOT | nn::DOT | nn::DOLLAR => { let s2 = self.own.son(node, 2); return self.p3_body_for_tree(s2) }
                    _ => {}
                }
            }
            _ => {}
        }
        CBT_NULL
    }

    fn p3m_xfer_body(&mut self, t: Link) -> CBTIndex {
        match t.kind() {
            L::Symbol(index) => {
                let sei = index;
                let type_ = self.own.under_type(self.own.id_type(sei));
                if self.own.cons_tag(type_) == tc::TRANSFER {
                    if !self.own.id_immutable(sei) { CBT_NULL } else {
                        match self.own.xfer_mode_of(type_) {
                            xm::PROGRAM => if self.own.se_mark4(sei) {
                                if self.own.id_constant(sei) { self.own.id_info(sei) } else { CBT_NULL }
                            } else { ROOT_BTI },
                            xm::PROC => if sei == self.own.bb_id(self.data.body_index) { self.data.body_index } else { CBT_NULL },
                            _ => CBT_NULL,
                        }
                    }
                } else { CBT_NULL }
            }
            _ => CBT_NULL,
        }
    }

    pub fn p3_xfer_for_frame(&mut self, ctx: CTXIndex) -> CSEIndex {
        let mut bti: BTIndex = 0; // FIRST[BTIndex]
        let bt_limit = self.own.a.top(alloc::BODY);
        while bti != bt_limit {
            if self.own.bb_kind(bti) == body::CALLABLE {
                if self.own.bb_local_ctx(bti) == ctx { return self.own.under_type(self.own.bb_io_type(bti)) }
            }
            bti += self.own.bb_size(bti);
        }
        CSE_NULL
    }

    fn p3m_create(&mut self, node: TreeIndex, target: CSEIndex) -> Link {
        let n_type: CSEIndex;
        let val = self.p3m_force_application(self.own.son(node, 1));
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        let sub_node = self.own.get_node(val);
        // type is unassigned in Mesa on no path; the error paths set typeANY
        let mut type_: CSEIndex = TYPE_ANY;
        let m_type: CSEIndex;
        let mut attr: Attr;
        self.own.set_tn_name(sub_node, nn::CREATE);
        self.own.set_tn_attr1(sub_node, true);
        let s1 = self.own.son(sub_node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(sub_node, 1, v);
        m_type = self.p3_r_type();
        attr = self.p3_r_attr();
        self.p3_r_pop();
        self.p3.phrase_np = set_np(self.p3.phrase_np);
        n_type = self.own.normal_type(m_type);
        // CreateError: {Log.ErrorTree[typeClash, son[1]]; type <- typeANY}
        let create_error = |c: &mut Compiler, type_: &mut CSEIndex| {
            let s1 = c.own.son(sub_node, 1);
            c.log_error_tree(ec::TYPE_CLASH, s1);
            *type_ = TYPE_ANY;
        };
        match self.own.cons_tag(n_type) {
            tc::TRANSFER => {
                if self.own.xfer_mode_of(n_type) == xm::PROGRAM {
                    let s1 = self.own.son(sub_node, 1);
                    match self.p3m_xfer_body(s1) {
                        CBT_NULL => type_ = m_type,
                        ROOT_BTI => {
                            let nt = self.own.normal_type(target);
                            type_ = if self.own.type_tag(nt) == tc::REF {
                                let s1 = self.own.son(sub_node, 1);
                                let fr = self.p3_make_frame_record(s1);
                                let rt = self.p3_make_ref_type(fr, nt, false, false, false);
                                self.p3_make_long_type(rt, target)
                            } else { m_type };
                            self.own.set_tn_attr1(sub_node, false);
                        }
                        _ => create_error(self, &mut type_),
                    }
                } else { create_error(self, &mut type_) }
            }
            tc::REF => {
                type_ = if self.own.type_form(m_type) == tc::LONG { m_type } else { self.p3_make_long_type(m_type, TYPE_ANY) };
                let ref_type = self.own.ref_type(n_type);
                let r_type = self.own.under_type(ref_type);
                match self.own.cons_tag(r_type) {
                    tc::RECORD => {
                        let field_ctx = self.own.rec_field_ctx(r_type);
                        if self.own.ctx_level(field_ctx) != LG { create_error(self, &mut type_) }
                        else if self.own.type_tag(target) == tc::TRANSFER {
                            type_ = self.p3_xfer_for_frame(field_ctx);
                            if type_ == CSE_NULL { self.log_error(ec::UNIMPLEMENTED); type_ = TYPE_ANY }
                        }
                    }
                    _ => if ref_type != TYPE_ANY { create_error(self, &mut type_) },
                }
            }
            _ => if m_type == TYPE_ANY { type_ = TYPE_ANY } else { create_error(self, &mut type_) },
        }
        if self.own.son(sub_node, 2) != TREE_NULL {
            let s1 = self.own.son(sub_node, 1);
            self.log_error_tree(ec::NO_APPLICATION, s1);
            let s2 = self.own.son(sub_node, 2);
            let v = self.update_list(s2, &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(sub_node, 2, v);
        }
        if self.own.tn_n_sons(sub_node) > 2 { let s3 = self.own.son(sub_node, 3); self.p3_catch_phrase(s3); }
        attr.no_xfer = false;
        self.p3.current_body.no_xfers = false;
        attr.const_ = false;
        self.p3_r_push(type_, attr);
        val
    }

    fn p3m_start(&mut self, node: TreeIndex) -> Link {
        let t = self.p3m_force_application(self.own.son(node, 1));
        let n = self.own.get_node(t);
        let sub_node = self.p3_apply(n, TYPE_ANY, true);
        match self.own.tn_name(sub_node) {
            nn::START | nn::STARTX | nn::APPLY => {}
            _ => { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
        }
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        Link::subtree(sub_node)
    }

    fn p3m_restart(&mut self, node: TreeIndex) -> Link {
        let val = self.p3m_force_application(self.own.son(node, 1));
        let sub_node = self.own.get_node(val);
        let name = self.own.tn_name(node);
        self.own.set_tn_name(sub_node, name);
        let info = self.own.tn_info(node);
        self.own.set_tn_info(sub_node, info);
        let s1 = self.own.son(sub_node, 1);
        let v = self.p3_exp(s1, TYPE_ANY);
        self.own.set_son(sub_node, 1, v);
        let type_ = self.p3_r_type();
        self.p3_r_pop();
        self.p3.phrase_np = set_np(self.p3.phrase_np);
        match self.own.cons_tag(type_) {
            tc::REF => {} // a weak check for now
            tc::TRANSFER => {
                let s1 = self.own.son(sub_node, 1);
                if self.own.xfer_mode_of(type_) != xm::PROGRAM || self.p3m_xfer_body(s1) != CBT_NULL {
                    self.log_error_tree(ec::TYPE_CLASH, s1)
                }
            }
            _ => if type_ != TYPE_ANY { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) },
        }
        if self.own.son(sub_node, 2) != TREE_NULL {
            let s1 = self.own.son(sub_node, 1);
            self.log_error_tree(ec::NO_APPLICATION, s1);
            let s2 = self.own.son(sub_node, 2);
            let v = self.update_list(s2, &mut |c, t| c.p3_void_exp(t));
            self.own.set_son(sub_node, 2, v);
        }
        if self.own.tn_n_sons(sub_node) > 2 { let s3 = self.own.son(sub_node, 3); self.p3_catch_phrase(s3); }
        self.p3.current_body.no_xfers = false;
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        val
    }

    fn p3m_fork(&mut self, node: TreeIndex, _target: CSEIndex) -> Link {
        let type_: CSEIndex;
        let t = self.p3m_force_application(self.own.son(node, 1));
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        let n = self.own.get_node(t);
        let sub_node = self.p3_apply(n, TYPE_ANY, true);
        let attr = self.p3_r_attr();
        self.p3_r_pop();
        match self.own.tn_name(sub_node) {
            nn::CALL | nn::CALLX => {
                let mut s = self.own.son(sub_node, 1);
                if self.own.op_name(s) == nn::THREAD {
                    s = self.own.nth_son(s, 1);
                    self.log_error_tree(ec::MISUSED_INLINE, s);
                }
                if self.p3.current_body.lock_held && self.p3_operand_internal(s) {
                    self.log_error_tree(ec::INTERNAL_CALL, s)
                }
                let sub_type = self.p3_operand_type(s);
                match self.own.cons_tag(sub_type) {
                    tc::TRANSFER => {
                        type_ = self.own.make_non_ctx_se(SIZE_TRANSFER);
                        let safe = self.own.xfer_safe(sub_type);
                        let type_out = self.own.xfer_type_out(sub_type);
                        let st = &mut self.own;
                        st.set_se_mark3(type_, true); st.set_se_mark4(type_, true);
                        st.set_cons_tag(type_, tc::TRANSFER);
                        st.set_xfer_mode_of(type_, xm::PROCESS);
                        st.set_xfer_safe(type_, safe);
                        st.set_xfer_type_in(type_, RECORD_SE_NULL);
                        st.set_xfer_type_out(type_, type_out);
                        if self.p3.safety == safety::CHECKED {
                            let v = self.p3_check_scope(s, sub_type);
                            self.own.set_son(sub_node, 1, v);
                            let s2 = self.own.son(sub_node, 2);
                            let v = self.update_list(s2, &mut |c, t| {
                                // CheckArg
                                let arg_type = c.p3_operand_type(t);
                                let sub_type = c.own.normal_type(arg_type);
                                match c.own.cons_tag(sub_type) {
                                    tc::REF => { if c.own.ref_var(sub_type) { c.log_error_tree(ec::UNSAFE_OPERATION, t) } t }
                                    tc::TRANSFER => c.p3_check_scope(t, arg_type),
                                    _ => t,
                                }
                            });
                            self.own.set_son(sub_node, 2, v);
                        }
                    }
                    _ => panic!("Fork: not a transfer"),
                }
                self.own.set_tn_name(sub_node, nn::FORK);
            }
            nn::APPLY => type_ = TYPE_ANY,
            _ => {
                // node was freed above, as in Mesa
                let s1 = self.own.son(node, 1);
                self.log_error_tree(ec::TYPE_CLASH, s1);
                type_ = TYPE_ANY;
            }
        }
        self.own.set_tn_info(sub_node, type_);
        self.p3_r_push(type_, attr);
        Link::subtree(sub_node)
    }

    fn p3m_join(&mut self, node: TreeIndex) -> Link {
        let t = self.p3m_force_application(self.own.son(node, 1));
        let n = self.own.get_node(t);
        let sub_node = self.p3_apply(n, TYPE_ANY, true);
        match self.own.tn_name(sub_node) {
            nn::JOIN | nn::JOINX => {}
            nn::APPLY => {}
            _ => { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
        }
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        Link::subtree(sub_node)
    }

    fn p3m_wait(&mut self, node: TreeIndex) -> Link {
        if !self.p3.current_body.lock_held { self.log_error(ec::MISPLACED_MONITOR_REF) }
        let t = self.p3m_force_application(self.own.son(node, 1));
        let n = self.own.get_node(t);
        let sub_node = self.p3_apply(n, TYPE_ANY, true);
        match self.own.tn_name(sub_node) {
            nn::WAIT => {}
            nn::APPLY => {}
            _ => { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
        }
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        let s1 = self.own.son(sub_node, 1);
        if self.p3_operand_lhs(s1) == lhs_mode::NONE { self.log_error_tree(ec::NON_LHS, s1) }
        let s2 = self.own.son(sub_node, 2);
        self.own.free_tree(s2);
        let save_np = self.p3.phrase_np;
        let s1 = self.own.son(sub_node, 1);
        self.own.set_son(sub_node, 2, s1);
        let v = self.p3_copy_lock();
        self.own.set_son(sub_node, 1, v);
        self.p3.phrase_np = merge_np(save_np, self.p3.phrase_np);
        Link::subtree(sub_node)
    }

    // monitors

    pub fn p3_lock_var(&mut self, t: Link) -> Link {
        let mut val = self.p3_exp(t, TYPE_ANY);
        let mut long = self.p3_long_path(val);
        let mut type_ = self.p3_r_type();
        self.p3_r_pop();
        let mut n_derefs: u32 = 0;
        let success = loop {
            if type_ == self.data.type_lock {
                if n_derefs != 0 { val = self.p3m_lock_dereference(val, type_, long) }
                break true;
            }
            type_ = self.own.under_type(self.own.type_root(type_));
            let n_type = self.own.normal_type(type_);
            match self.own.cons_tag(n_type) {
                tc::RECORD => {
                    if self.own.rec_monitored(n_type) {
                        let hti = self.own.enter_string(b"LOCK");
                        let field_ctx = self.own.rec_field_ctx(n_type);
                        let (b, mut sei) = self.p3_search_ctx_list(hti, field_ctx);
                        if !b { self.log_error(ec::NO_ACCESS); sei = self.data.se_anon }
                        self.own.push_tree(val);
                        self.own.push_se(sei);
                        self.own.push_node(if n_derefs == 0 { nn::DOLLAR } else { nn::DOT }, 2);
                        self.own.set_info(self.data.type_lock);
                        self.own.set_attr(2, long);
                        val = self.own.pop_tree();
                        break true;
                    }
                    break false;
                }
                tc::REF => {
                    n_derefs += 1;
                    if n_derefs > 63 { break false }
                    long = self.own.type_tag(type_) == tc::LONG;
                    if n_derefs > 1 { val = self.p3m_lock_dereference(val, type_, long) }
                    type_ = self.own.under_type(self.own.ref_type(n_type));
                }
                _ => break false,
            }
        };
        if !success { self.log_error_tree(ec::TYPE_CLASH, val) }
        if self.p3_operand_lhs(val) == lhs_mode::NONE { self.log_error_tree(ec::NON_LHS, val) }
        val
    }

    /// LockVar.Dereference.
    fn p3m_lock_dereference(&mut self, val: Link, type_: CSEIndex, long: bool) -> Link {
        self.own.push_tree(val);
        self.own.push_node(nn::UPARROW, 1);
        self.own.set_info(type_);
        self.own.set_attr(2, long);
        self.own.pop_tree()
    }

    /// FindLockParams: returns [formal, actual].
    pub fn p3_find_lock_params(&mut self) -> (ISEIndex, ISEIndex) {
        let lock_node = self.p3.lock_node;
        let node = self.own.get_node(self.own.son(lock_node, 1));
        let formal;
        let mut actual = ISE_NULL; // unassigned in Mesa until the search
        if node == 0 { formal = ISE_NULL; actual = ISE_NULL } else {
            formal = self.p3_first_id(node);
            let found;
            let input_record = self.p3.current_body.input_record;
            if input_record == SE_NULL { found = false } else {
                let hti = self.own.id_hash(formal);
                let fc = self.own.rec_field_ctx(input_record);
                let r = self.p3_search_ctx_list(hti, fc);
                found = r.0;
                actual = r.1;
            }
            if !found { actual = ISE_NULL }
        }
        (formal, actual)
    }

    fn p3m_lambda_apply(&mut self, t: Link, formal: ISEIndex, actual: ISEIndex) -> Link {
        let v = self.p3_bind_tree(t, &mut |_c, sei| Link::symbol(if sei == formal { actual } else { sei }));
        self.p3_update_tree_attr(v);
        v
    }

    pub fn p3_copy_lock(&mut self) -> Link {
        let lock_node = self.p3.lock_node;
        if lock_node == 0 { TREE_NULL }
        else if self.own.son(self.p3.current_body.body_node, 4) != TREE_NULL {
            let s4 = self.own.son(self.p3.current_body.body_node, 4);
            self.p3m_lambda_apply(s4, ISE_NULL, ISE_NULL)
        } else {
            let (formal, mut actual) = self.p3_find_lock_params();
            if formal != SE_NULL {
                if actual == SE_NULL { self.log_error_sei(ec::MISSING_LOCK, formal); actual = self.data.se_anon }
                let ft = self.own.under_type(self.own.id_type(formal));
                let at = self.own.under_type(self.own.id_type(actual));
                if !self.types_assignable(th(ft), th(at)) { self.log_error_sei(ec::TYPE_CLASH, actual) }
            }
            let s2 = self.own.son(lock_node, 2);
            self.p3m_lambda_apply(s2, formal, actual)
        }
    }

    // signals

    pub fn p3_signal(&mut self, node: TreeIndex) -> Link {
        let node_tag = self.own.tn_name(node);
        let t = self.p3m_force_application(self.own.son(node, 1));
        let n = self.own.get_node(t);
        let sub_node = self.p3_apply(n, TYPE_ANY, true);
        match self.own.tn_name(sub_node) {
            nn::SIGNAL | nn::SIGNALX => self.own.set_tn_name(sub_node, node_tag),
            nn::ERROR | nn::ERRORX => {
                match node_tag {
                    nn::SIGNAL | nn::SIGNALX => { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
                    _ => {}
                }
                self.own.set_tn_name(sub_node, node_tag);
            }
            nn::APPLY => {}
            _ => { let s1 = self.own.son(sub_node, 1); self.log_error_tree(ec::TYPE_CLASH, s1) }
        }
        self.own.set_son(node, 1, TREE_NULL);
        self.own.free_node(node);
        Link::subtree(sub_node)
    }

    fn p3m_force_application(&mut self, t: Link) -> Link {
        if self.own.op_name(t) == nn::APPLY { return t }
        self.own.push_tree(t);
        self.own.push_tree(TREE_NULL);
        self.own.make_node(nn::APPLY, 2)
    }

    // catch phrases

    /// CatchPhrase: returns unwindCaught.
    pub fn p3_catch_phrase(&mut self, t: Link) -> bool {
        let save_reachable = self.p3.current_body.reachable;
        let save_path_np = self.p3.path_np;
        let save_safety = self.p3.safety;
        let enclosing_safe = save_safety == safety::CHECKED;
        let mut entry_np: u32;
        let mut exit_np: u32;
        let mut unwind_caught: bool;

        let node = self.own.get_node(t);
        self.p3_seal_ref_stack();
        unwind_caught = false;
        entry_np = np_use::NONE;
        exit_np = np_use::NONE;
        // ENABLE InsertCatchLabel => {IF ~catchSeen THEN {setLabel <- TRUE;
        //   IF exit THEN continued <- TRUE; SIGNAL InsertCatchLabel[TRUE, exit]; RESUME}}
        self.p3.insert_catch_label.push(CatchLabelHandler::CatchPhrase { set_label: false, continued: false });
        let s1 = self.own.son(node, 1);
        self.scan_list(s1, &mut |c, t| {
            // CatchItem
            let node = c.own.get_node(t);
            let mut type_: CSEIndex = TYPE_ANY;
            let mut mixed = false;
            let mut safe = false;
            let mut error = false;
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            let s1 = c.own.son(node, 1);
            let v = c.update_list(s1, &mut |c, t| {
                // CatchLabel
                let v = c.p3_exp(t, TYPE_ANY);
                let rt = c.p3_r_type();
                let sub_type = c.p3_canonical_type(rt);
                c.p3_r_pop();
                entry_np = sequence_np(entry_np, c.p3.phrase_np);
                match c.own.cons_tag(sub_type) {
                    tc::TRANSFER => {
                        let mode = c.own.xfer_mode_of(sub_type);
                        if mode == xm::SIGNAL || mode == xm::ERROR {
                            if type_ == TYPE_ANY { type_ = sub_type }
                            else if !c.types_equivalent(th(type_), th(sub_type)) { mixed = true }
                            if c.own.xfer_safe(sub_type) { safe = true }
                            if mode == xm::ERROR { error = true }
                        } else { c.log_error_tree(ec::TYPE_CLASH, v) }
                    }
                    _ => if sub_type != TYPE_ANY { c.log_error_tree(ec::TYPE_CLASH, v) },
                }
                v
            });
            c.own.set_son(node, 1, v);
            if mixed { type_ = TYPE_ANY }
            let s2 = c.own.son(node, 2);
            let v = c.p3m_catch_body(s2, type_, safe || (error && enclosing_safe), entry_np, &mut exit_np);
            c.own.set_son(node, 2, v);
            if c.own.son(node, 1) == Link::symbol(c.data.id_unwind) {
                unwind_caught = true;
                if c.p3.current_body.entry && !c.p3.current_body.unwind_enabled && c.p3.current_body.catch_depth == 0 {
                    c.own.push_tree(c.own.son(node, 2));
                    let l = c.p3_copy_lock();
                    c.own.push_tree(l);
                    c.own.push_node(nn::UNLOCK, 1);
                    c.own.set_info(c.data.text_index);
                    let v = c.own.make_list(2);
                    c.own.set_son(node, 2, v);
                }
            }
            let info = if type_ != TYPE_ANY { type_ } else { SE_NULL };
            c.own.set_tn_info(node, info);
            c.data.text_index = save_index;
        });
        if self.own.tn_n_sons(node) > 1 {
            let s2 = self.own.son(node, 2);
            let v = self.p3m_catch_body(s2, TYPE_ANY, enclosing_safe, entry_np, &mut exit_np);
            self.own.set_son(node, 2, v);
        }
        let (set_label, continued) = match self.p3.insert_catch_label.pop() {
            Some(CatchLabelHandler::CatchPhrase { set_label, continued }) => (set_label, continued),
            h => panic!("CatchPhrase: handler stack {h:?}"),
        };
        if set_label { self.p3.mark_catch = true; self.p3.continued = continued }
        self.p3_unseal_ref_stack();
        self.p3.current_body.reachable = save_reachable;
        self.p3.phrase_np = exit_np;
        self.p3.path_np = save_path_np;
        unwind_caught
    }

    /// CatchPhrase.CatchBody; entryNP and exitNP are CatchPhrase's.
    fn p3m_catch_body(&mut self, body: Link, type_: CSEIndex, _safe: bool, entry_np: u32, exit_np: &mut u32) -> Link {
        let save_record = self.p3.current_body.resume_record;
        let save_flag = self.p3.current_body.resume_flag;
        self.p3.current_body.catch_depth += 1;
        let is_xfer = self.own.cons_tag(type_) == tc::TRANSFER;
        if is_xfer {
            self.p3.current_body.resume_flag = self.own.xfer_mode_of(type_) == xm::SIGNAL;
            let type_in = self.own.xfer_type_in(type_);
            self.p3m_push_arg_ctx(type_in);
            let ar = self.own.arg_record(type_in);
            self.p3_bump_arg_refs(ar, true);
            let type_out = self.own.xfer_type_out(type_);
            let rr = self.own.arg_record(type_out);
            self.p3.current_body.resume_record = rr;
            self.p3m_push_arg_ctx(rr);
            self.p3_clear_ref_stack();
        } else {
            self.p3.current_body.resume_flag = false;
            self.p3.current_body.resume_record = RECORD_SE_NULL;
        }
        self.p3.current_body.reachable = true;
        self.p3.path_np = entry_np;
        // << SELECT OpName[syms, body] FROM block, checked => SetSafety[...]; ENDCASE;
        //    IF safe AND P3S.safety = none THEN Log.Error[unsafeBlock]; >>
        // ! InsertCatchLabel => {IF catchSeen THEN RESUME}
        self.p3.insert_catch_label.push(CatchLabelHandler::ResumeIfSeen);
        let val = self.update_list(body, &mut |c, t| c.p3_stmt(t));
        self.p3.insert_catch_label.pop();
        *exit_np = bound_np(*exit_np, self.p3.path_np);
        if is_xfer {
            let type_out = self.own.xfer_type_out(type_);
            self.p3m_pop_arg_ctx(type_out);
            let type_in = self.own.xfer_type_in(type_);
            self.p3m_pop_arg_ctx(type_in);
        }
        self.p3.current_body.catch_depth -= 1;
        self.p3.current_body.resume_record = save_record;
        self.p3.current_body.resume_flag = save_flag;
        // SetSafety[saveSafety];
        val
    }

    fn p3m_push_arg_ctx(&mut self, sei: CSEIndex) {
        let ctx = self.own.arg_ctx(sei);
        if ctx != CTX_NULL {
            let level = self.p3.current_body.level + self.p3.current_body.catch_depth;
            self.own.set_ctx_level(ctx, level);
            self.p3_push_ctx(ctx);
        }
    }

    fn p3m_pop_arg_ctx(&mut self, sei: CSEIndex) {
        let ctx = self.own.arg_ctx(sei);
        if ctx != CTX_NULL { self.p3_pop_ctx(); self.own.set_ctx_level(ctx, LZ) }
    }

    fn p3m_resume(&mut self, node: TreeIndex) {
        let r_sei = self.p3.current_body.resume_record;
        if !self.p3.current_body.resume_flag { self.log_error(ec::MISPLACED_RESUME) }
        if r_sei != SE_NULL && self.own.son(node, 1) == TREE_NULL {
            let mut n: i32 = 0;
            self.p3_bump_arg_refs(r_sei, false);
            let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(r_sei));
            while sei != SE_NULL {
                n += 1;
                if n == 1 && self.own.id_hash(sei) == HT_NULL { self.log_error(ec::ILL_DEFINED_RETURN) }
                self.own.push_se(sei);
                sei = self.own.next_se(sei);
            }
            let v = self.own.make_list(n);
            self.own.set_son(node, 1, v);
        } else {
            let s1 = self.own.son(node, 1);
            let v = if self.own.tn_attr1(node) && r_sei != SE_NULL { self.p3_rhs(s1, r_sei) }
                else { self.p3_match_fields(r_sei, s1, false, true) };
            self.own.set_son(node, 1, v);
            self.p3_r_pop();
            self.p3.path_np = sequence_np(self.p3.path_np, self.p3.phrase_np);
        }
        self.p3.current_body.reachable = false;
    }

    // Rope identification (temporary)

    fn p3m_check_hash(&mut self, hti: HTIndex, s: &[u8]) -> bool {
        self.own.find_string(s) == hti
    }

    pub fn p3_text_rep(&mut self, r_type: SEIndex) -> u32 {
        let mut form = text_form::TEXT;
        let type_ = self.own.under_type(r_type);
        if !self.own.se_is_cons(r_type) {
            let hash = self.own.id_hash(r_type);
            if self.p3m_check_hash(hash, b"RopeRep") { form = text_form::ROPE }
            else if self.p3m_check_hash(hash, b"TextRep") { form = text_form::ROPE_TEXT }
        }
        if self.own.cons_tag(type_) == tc::RECORD {
            let ctx = self.own.rec_field_ctx(type_);
            if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED {
                let module_id = self.own.md_module_id(self.own.ctx_module(ctx));
                if !self.p3m_check_hash(module_id, b"Rope") { form = text_form::TEXT }
            } else { form = text_form::TEXT }
        } else { form = text_form::TEXT }
        form
    }
}
