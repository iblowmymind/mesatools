//! Pass4S: statements and bodies (Pass4S.mesa).
//!
//! CaseDriver compares its selection with Stmt (`selection = Stmt`) to
//! choose between `if` and `ifx`; a Rust closure has no identity, so the
//! comparison is the `stmt` flag of `p4s_case_driver`: Pass4S's own calls
//! pass Stmt, and the exported `p4_case_driver` (called by Pass4Xb with an
//! expression map) is the case where the selection is not Stmt.

use super::super::log::ec;
use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

const WORD_LENGTH: u32 = 16;
/// PrincOps.localbase.
const PRINCOPS_LOCALBASE: u32 = 0;
/// SIZE[PrincOps.StateVector.dst] (stackDepth + 1) and SIZE[PrincOps.ControlLink].
const SIZE_STATE_VECTOR_DST: u32 = 15;
const SIZE_CONTROL_LINK: u32 = 2;
/// CatchFrameBase = SIZE[CatchFormat.CatchFrame] * WordLength.
const CATCH_FRAME_BASE: u32 = 4 * WORD_LENGTH;

/// RangeTest's result.
#[derive(PartialEq, Eq)]
enum Range {
    In,
    Out,
    Unknown,
}

impl Compiler {
    // bodies and blocks

    fn p4s_body_list(&mut self, first_bti: BTIndex) {
        let mut bti = first_bti;
        while bti != BT_NULL {
            let next_bti = if self.own.bb_link_which(bti) == body::PARENT { BT_NULL } else { self.own.bb_link_index(bti) };
            if self.own.bb_kind(bti) == body::CALLABLE {
                if !self.own.bb_inline(bti) || (self.data.interface && self.p4s_local_body(bti)) {
                    if self.own.bb_nesting(bti) == body::CATCH {
                        self.p4s_body_list(self.own.bb_first_son(bti));
                    } else {
                        self.p4_body(bti);
                    }
                } else {
                    self.own.delink_bti(bti);
                }
            } else {
                self.p4s_body_list(self.own.bb_first_son(bti));
            }
            bti = next_bti;
        }
    }

    fn p4s_local_body(&self, bti: CBTIndex) -> bool {
        let sei = self.own.bb_id(bti);
        sei == SE_NULL || self.own.ctx_tag(self.own.id_ctx(sei)) == ctx_tag::SIMPLE
    }

    pub fn p4_body(&mut self, bti: CBTIndex) {
        let old_body_index = self.data.body_index;
        let old_level = self.p4.current_level;
        let save_checked = self.p4.checked;
        let save_index = self.data.text_index;
        let save_catch_scope = self.p4.catch_scope;
        let save_record = self.p4.return_record;
        if self.own.bb_info_mark(bti) != body::INTERNAL {
            panic!("Body: external body");
        }
        let node = self.own.bb_body_tree(bti);
        let base;
        let mut init_tree;
        self.p4.catch_scope = false;
        self.p4.current_body = bti;
        self.data.body_index = bti;
        self.data.text_index = self.own.bb_source_index(bti);
        self.p4.current_level = if bti == ROOT_BTI { LG } else { self.own.bb_level(bti) };
        self.p4.checked = self.own.tn_attr1(node);
        if self.data.interface && self.own.bb_level(bti) > LL {
            let id = self.own.bb_id(bti);
            self.log_error_sei(ec::NON_DEFINITION, id);
        }
        self.p4.return_record = self.own.transfer_types(self.own.bb_io_type(bti)).1;
        self.own.reset_local_strings();
        if self.own.son(node, 4) != TREE_NULL {
            let s = self.p4_exp(self.own.son(node, 4), repr::NONE);
            self.own.set_son(node, 4, s);
            self.p4_v_pop();
        }
        let s = self.update_list(self.own.son(node, 1), &mut |c, t| c.p4s_open_item(t));
        self.own.set_son(node, 1, s);
        let (init, decls) = self.p4s_scan_decls(self.own.son(node, 2));
        init_tree = init;
        self.own.set_son(node, 2, decls);
        if bti == ROOT_BTI {
            let fragments = (self.symlit_describe_types().1 + self.symlit_describe_ref_lits().1) != 0;
            let stopping = self.data.stopping;
            let l = self.p4_layout_globals(bti, stopping, fragments);
            self.data.global_frame_size = (l + (WORD_LENGTH - 1)) / WORD_LENGTH;
            let r = self.own.bb_type(bti);
            if r != RECORD_SE_NULL {
                self.own.set_rec_length(r, (self.data.global_frame_size * WORD_LENGTH) & 0xFFFF);
            }
            self.p4_process_sym_literals();
            base = PRINCOPS_LOCALBASE * WORD_LENGTH;
            if self.data.monitored && self.own.tn_attr1(self.p4.lock_node) {
                let s2 = self.own.son(self.p4.lock_node, 2);
                self.own.push_tree(s2);
                let lti = self.own.lit_find(0x8000);
                self.own.push_lit(lti);
                self.own.push_node(nn::CAST, 1);
                let tl = self.data.type_lock;
                self.own.set_info(tl);
                self.own.push_node(nn::ASSIGN, 2);
                self.own.set_attr(1, true);
                let p = self.own.pop_tree();
                init_tree = self.p4s_prefix(p, init_tree);
            }
        } else {
            base = self.p4_layout_locals(bti);
            let r = self.own.bb_type(bti);
            if r != RECORD_SE_NULL {
                self.own.set_rec_length(r, base);
            }
            if self.own.bb_first_son(bti) != BT_NULL {
                let l = self.p4s_body_init_list(self.own.bb_first_son(bti));
                init_tree = self.p4s_prefix(l, init_tree);
            }
        }
        let r = self.own.bb_type(bti);
        if r != RECORD_SE_NULL {
            self.own.set_se_mark4(r, true);
        }
        let s = self.update_list(self.own.son(node, 3), &mut |c, t| c.p4s_stmt(t));
        self.own.set_son(node, 3, s);
        let bound = self.p4s_assign_sub_blocks(bti, base);
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            self.own.set_bb_frame_size(bti, (bound + (WORD_LENGTH - 1)) / WORD_LENGTH);
            let thread = self.own.reset_local_strings();
            self.own.set_bb_thread(bti, thread);
        }
        let resident = self.p4.resident;
        self.own.set_bb_resident(bti, resident);
        if self.own.bb_first_son(bti) != BT_NULL {
            self.p4s_body_list(self.own.bb_first_son(bti));
        }
        let s = self.reverse_update_list(self.own.son(node, 1), &mut |c, t| c.p4s_close_item(t));
        self.own.set_son(node, 1, s);
        let u = self.update_list(self.own.son(node, 2), &mut |c, t| c.p4_decl_update(t));
        let s = self.p4s_prefix(init_tree, u);
        self.own.set_son(node, 2, s);
        if self.data.interface && bti == ROOT_BTI {
            self.p4_layout_interface(bti);
        }
        self.p4.catch_scope = save_catch_scope;
        self.p4.current_body = old_body_index;
        self.data.body_index = old_body_index;
        self.p4.current_level = old_level;
        self.p4.checked = save_checked;
        self.data.text_index = save_index;
        self.p4.return_record = save_record;
    }

    /// MarkString[local] (its body is empty in Mesa 14).
    pub fn p4_mark_string(&mut self, _local: bool) {}

    fn p4s_scan_decls(&mut self, t: Link) -> (Link, Link) {
        let (init, decls);
        if self.own.op_name(t) == nn::INITLIST {
            let node = self.own.get_node(t);
            init = self.update_list(self.own.son(node, 1), &mut |c, t| c.p4s_stmt(t));
            self.own.set_son(node, 1, TREE_NULL);
            decls = self.own.son(node, 2);
            self.own.set_son(node, 2, TREE_NULL);
            self.own.free_node(node);
        } else {
            init = TREE_NULL;
            decls = t;
        }
        self.scan_list(decls, &mut |c, t| c.p4_decl_item(t));
        (init, decls)
    }

    fn p4s_prefix(&mut self, first: Link, rest: Link) -> Link {
        if first == TREE_NULL {
            rest
        } else if rest == TREE_NULL {
            first
        } else {
            self.own.push_tree(first);
            self.own.push_tree(rest);
            self.own.make_list(2)
        }
    }

    fn p4s_body_init_list(&mut self, first_bti: BTIndex) -> Link {
        let mut bti = first_bti;
        let mut n = 0i32;
        if bti != BT_NULL {
            loop {
                if self.own.bb_kind(bti) == body::CALLABLE && !self.own.bb_inline(bti) && self.own.bb_nesting(bti) != body::CATCH {
                    self.own.push_node(nn::PROCINIT, 0);
                    self.own.set_info(bti);
                    n += 1;
                }
                if self.own.bb_link_which(bti) == body::PARENT {
                    break;
                }
                bti = self.own.bb_link_index(bti);
            }
        }
        self.own.make_list(n)
    }

    fn p4s_assign_sub_blocks(&mut self, root_bti: BTIndex, base: u32) -> u32 {
        let level = self.own.bb_level(root_bti);
        let mut bound = base;
        let mut bti = self.own.bb_first_son(root_bti);
        if bti != BT_NULL {
            loop {
                if self.own.bb_kind(bti) == body::OTHER && self.own.bb_level(bti) == level {
                    let length = self.p4s_assign_block(bti, base);
                    bound = length.max(bound);
                }
                if self.own.bb_link_which(bti) == body::PARENT {
                    break;
                }
                bti = self.own.bb_link_index(bti);
            }
        }
        bound
    }

    pub fn p4_subst(&mut self, node: TreeIndex) -> Link {
        let save_record = self.p4.return_record;
        let save_checked = self.p4.checked;
        let s = self.p4_neutral_exp(self.own.son(node, 1));
        self.own.set_son(node, 1, s);
        let ot = self.p4_operand_type(s);
        self.p4.return_record = self.own.transfer_types(ot).1;
        if !self.own.tn_attr3(node) {
            self.p4.checked = self.own.tn_attr1(node);
        }
        let s = self.update_list(self.own.son(node, 2), &mut |c, t| c.p4s_stmt(t));
        self.own.set_son(node, 2, s);
        self.p4.checked = save_checked;
        self.p4.return_record = save_record;
        Link::subtree(node)
    }

    fn p4s_scope(&mut self, node: TreeIndex, item: Map) -> Link {
        let bti: BTIndex = self.own.tn_info(node);
        let save_index = self.data.text_index;
        let old_body_index = self.p4.current_body;
        let old_level = self.p4.current_level;
        self.data.text_index = self.own.bb_source_index(bti);
        self.p4.current_body = bti;
        self.p4.current_level = self.own.bb_level(bti);
        let (init_tree, decls) = self.p4s_scan_decls(self.own.son(node, 1));
        self.own.set_son(node, 1, decls);
        let r = self.own.bb_type(bti);
        if r != RECORD_SE_NULL {
            self.own.set_se_mark4(r, true);
        }
        self.p4_check_block(bti);
        let s = self.update_list(self.own.son(node, 2), item);
        self.own.set_son(node, 2, s);
        let u = self.update_list(self.own.son(node, 1), &mut |c, t| c.p4_decl_update(t));
        let s = self.p4s_prefix(init_tree, u);
        self.own.set_son(node, 1, s);
        if self.p4.catch_scope {
            let b = self.p4s_assign_block(bti, self.p4.catch_base);
            self.p4.catch_bound = b.max(self.p4.catch_bound);
        }
        self.p4.current_body = old_body_index;
        self.p4.current_level = old_level;
        self.data.text_index = save_index;
        Link::subtree(node)
    }

    fn p4s_assign_block(&mut self, bti: BTIndex, base: u32) -> u32 {
        let new_base = self.p4_layout_block(bti, base);
        let init_tree =
            if self.own.bb_first_son(bti) != BT_NULL { self.p4s_body_init_list(self.own.bb_first_son(bti)) } else { TREE_NULL };
        let r = self.own.bb_type(bti);
        if r != RECORD_SE_NULL {
            self.own.set_rec_length(r, new_base);
        }
        let bound = self.p4s_assign_sub_blocks(bti, new_base);
        let mut node = None;
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            self.own.set_bb_frame_size(bti, (bound + (WORD_LENGTH - 1)) / WORD_LENGTH);
            node = Some(self.own.bb_body_tree(bti));
        }
        if init_tree != TREE_NULL {
            let node = node.expect("AssignBlock: external block");
            let s = self.p4s_prefix(init_tree, self.own.son(node, 1));
            self.own.set_son(node, 1, s);
        }
        bound
    }

    // main dispatch

    fn p4s_stmt(&mut self, t: Link) -> Link {
        let save_index = self.data.text_index;
        let mut v = t; // the default case
        match t.kind() {
            L::Subtree(node) => {
                if node != 0 {
                    self.data.text_index = self.own.tn_info(node);
                    match self.own.tn_name(node) {
                        nn::ASSIGN => {
                            v = self.p4_assignment(node);
                            self.p4_v_pop();
                        }
                        nn::EXTRACT => v = self.p4s_extract_stmt(node),
                        nn::CALL | nn::PORTCALL | nn::SIGNAL | nn::ERROR | nn::XERROR | nn::START | nn::JOIN => {
                            v = self.p4_call(node);
                            self.p4_v_pop();
                        }
                        nn::SUBST => v = self.p4_subst(node),
                        nn::BLOCK => {
                            let save_checked = self.p4.checked;
                            self.p4.checked = self.own.tn_attr1(node);
                            v = self.p4s_scope(node, &mut |c, t| c.p4s_stmt(t));
                            self.p4.checked = save_checked;
                        }
                        nn::IF => v = self.p4s_if_stmt(node),
                        nn::CASE => v = self.p4s_case_driver(node, &mut |c, t| c.p4s_stmt(t), 0, true),
                        nn::BIND => {
                            v = if self.own.tn_attr3(node) {
                                self.p4_bind_type(node, &mut |c, t| c.p4s_stmt(t))
                            } else {
                                self.p4_bind_case(node, nn::CASE, &mut |c, t, label_bias| c.p4s_bind_stmt(t, label_bias))
                            };
                        }
                        nn::DO => v = self.p4s_do_stmt(node),
                        nn::RETURN | nn::RESULT => {
                            let r = self.p4.return_record;
                            self.p4s_return(node, r);
                        }
                        nn::RESUME => {
                            let r = self.p4.resume_record;
                            self.p4s_return(node, r);
                        }
                        nn::LABEL => {
                            let s = self.p4s_stmt(self.own.son(node, 1));
                            self.own.set_son(node, 1, s);
                            let s = self.update_list(self.own.son(node, 2), &mut |c, t| c.p4s_stmt(t));
                            self.own.set_son(node, 2, s);
                        }
                        nn::OPEN => {
                            let s = self.update_list(self.own.son(node, 1), &mut |c, t| c.p4s_open_item(t));
                            self.own.set_son(node, 1, s);
                            let s = self.update_list(self.own.son(node, 2), &mut |c, t| c.p4s_stmt(t));
                            self.own.set_son(node, 2, s);
                            let s = self.reverse_update_list(self.own.son(node, 1), &mut |c, t| c.p4s_close_item(t));
                            self.own.set_son(node, 1, s);
                        }
                        nn::CHECKED => {
                            let save_checked = self.p4.checked;
                            self.p4.checked = self.own.tn_attr1(node);
                            let s = self.p4s_stmt(self.own.son(node, 1));
                            self.own.set_son(node, 1, s);
                            self.p4.checked = save_checked;
                        }
                        nn::ENABLE => {
                            self.p4s_catch_phrase(self.own.son(node, 1));
                            let s = self.p4s_stmt(self.own.son(node, 2));
                            self.own.set_son(node, 2, s);
                        }
                        nn::CATCHMARK => {
                            let s = self.p4s_stmt(self.own.son(node, 1));
                            self.own.set_son(node, 1, s);
                        }
                        nn::LOCK => {
                            let s = self.update_list(self.own.son(node, 1), &mut |c, t| c.p4s_stmt(t));
                            self.own.set_son(node, 1, s);
                            let s = self.p4_exp(self.own.son(node, 2), repr::NONE);
                            self.own.set_son(node, 2, s);
                            self.p4_v_pop();
                        }
                        nn::NOTIFY | nn::BROADCAST | nn::UNLOCK => {
                            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                            self.own.set_son(node, 1, s);
                            self.p4_v_pop();
                        }
                        nn::WAIT => {
                            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                            self.own.set_son(node, 1, s);
                            self.p4_v_pop();
                            let s = self.p4_exp(self.own.son(node, 2), repr::NONE);
                            self.own.set_son(node, 2, s);
                            self.p4_v_pop();
                            if self.own.tn_n_sons(node) > 2 {
                                self.p4_catch_nest(self.own.son(node, 3));
                            }
                        }
                        nn::RESTART => {
                            let s = self.p4_neutral_exp(self.own.son(node, 1));
                            self.own.set_son(node, 1, s);
                            if self.own.tn_n_sons(node) > 2 {
                                self.p4_catch_nest(self.own.son(node, 3));
                            }
                        }
                        nn::DSK | nn::LSK => {
                            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                            self.own.set_son(node, 1, s);
                            let ot = self.p4_operand_type(s);
                            if self.p4_words_for_type(ot) < SIZE_STATE_VECTOR_DST {
                                self.log_error_tree(ec::SIZE_CLASH, s);
                            }
                            self.p4_v_pop();
                        }
                        nn::XE | nn::XF => {
                            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                            self.own.set_son(node, 1, s);
                            let ot = self.p4_operand_type(s);
                            if self.p4_words_for_type(ot) < 2 * SIZE_CONTROL_LINK {
                                self.log_error_tree(ec::SIZE_CLASH, s);
                            }
                            self.p4_v_pop();
                        }
                        nn::GOTO | nn::EXIT | nn::LOOP | nn::SYSERROR | nn::REJECT | nn::CONTINUE | nn::RETRY | nn::STOP
                        | nn::NULL => {}
                        nn::FREE => v = self.p4s_free(node),
                        nn::APPLY => {}
                        nn::ITEM => {
                            let s = self.p4s_stmt(self.own.son(node, 2));
                            self.own.set_son(node, 2, s);
                        }
                        nn::LIST => v = self.update_list(t, &mut |c, t| c.p4s_stmt(t)),
                        _ => self.log_error(ec::UNIMPLEMENTED),
                    }
                }
            }
            k => panic!("Stmt: {k:?}"),
        }
        self.data.text_index = save_index;
        v
    }

    // extraction

    fn p4s_extract_stmt(&mut self, node: TreeIndex) -> Link {
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let r_type: RecordSEIndex = self.own.tn_info(sub_node);
        let val;
        if r_type != RECORD_SE_NULL {
            val = self.p4_extract(node);
            self.p4_v_pop();
        } else {
            val = self.p4s_stmt(self.own.son(node, 2));
            self.own.set_son(node, 2, TREE_NULL);
            if let L::Subtree(index) = val.kind() {
                let info = self.own.tn_info(node);
                self.own.set_tn_info(index, info);
            }
            self.own.free_node(node);
        }
        val
    }

    // return

    fn p4s_return(&mut self, node: TreeIndex, type_: RecordSEIndex) {
        let s1 = self.own.son(node, 1);
        let s = if self.own.tn_attr3(node) && type_ != RECORD_SE_NULL {
            self.p4_rhs(s1, type_, false)
        } else {
            self.p4_make_arg_record(type_, s1)
        };
        self.own.set_son(node, 1, s);
        self.p4_v_pop();
    }

    // conditionals

    fn p4s_if_stmt(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_bool_value(self.own.son(node, 1));
        self.own.set_son(node, 1, s);
        self.p4_v_pop();
        let s = self.p4s_stmt(self.own.son(node, 2));
        self.own.set_son(node, 2, s);
        let s = self.p4s_stmt(self.own.son(node, 3));
        self.own.set_son(node, 3, s);
        let s1 = self.own.son(node, 1);
        if !self.p4_tree_literal(s1) {
            Link::subtree(node)
        } else {
            let val;
            if self.p4_tree_literal_value(s1) != 0 {
                val = self.own.son(node, 2);
                self.own.set_son(node, 2, TREE_NULL);
            } else {
                val = self.own.son(node, 3);
                self.own.set_son(node, 3, TREE_NULL);
            }
            self.own.free_node(node);
            val
        }
    }

    fn p4s_bind_stmt(&mut self, t: Link, label_bias: i32) -> Link {
        let node = self.own.get_node(t);
        self.p4s_case_driver(node, &mut |c, t| c.p4s_stmt(t), label_bias, true)
    }

    // drivers for processing selections

    pub fn p4_bind_type(&mut self, node: TreeIndex, eval: Map) -> Link {
        let save_type = self.p4.implicit_type;
        let save_bias = self.p4.implicit_bias;
        let save_attr = self.p4.implicit_attr;
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let type_ = self.p4_operand_type(self.own.son(sub_node, 2));
        let b = self.p4_bias_for_type(type_);
        let r = self.p4_rep_for_type(type_);
        let v = self.p4_r_value(self.own.son(sub_node, 2), b, r);
        self.own.push_tree(v);
        self.p4.implicit_type = type_;
        self.p4.implicit_attr = self.p4_v_attr();
        self.p4.implicit_bias = self.p4_v_bias();
        self.p4_v_pop();
        self.own.set_son(sub_node, 2, TREE_NULL);
        let s3 = self.own.son(node, 3);
        let u = self.update_list(s3, &mut |c, t| {
            // Item
            let n = c.own.get_node(t);
            c.p4s_scope(n, &mut *eval)
        });
        self.own.push_tree(u);
        self.own.set_son(node, 3, TREE_NULL);
        let e = eval(self, self.own.son(node, 4));
        self.own.push_tree(e);
        self.own.set_son(node, 4, TREE_NULL);
        let name = self.own.tn_name(node);
        self.own.push_node(name, 3);
        let info = self.own.tn_info(node);
        self.own.set_info(info);
        let (a1, a2) = (self.own.tn_attr1(node), self.own.tn_attr2(node));
        self.own.set_attr(1, a1);
        self.own.set_attr(2, a2);
        self.own.free_node(node);
        self.p4.implicit_attr = save_attr;
        self.p4.implicit_bias = save_bias;
        self.p4.implicit_type = save_type;
        self.own.pop_tree()
    }

    pub fn p4_bind_case(
        &mut self,
        node: TreeIndex,
        op: u32,
        eval: &mut dyn FnMut(&mut Compiler, Link, i32) -> Link,
    ) -> Link {
        let bt = self.p4s_bound_type(self.own.son(node, 1));
        let head = self.own.list_head(self.own.son(node, 3));
        let tc_ = self.p4s_test_ctx(head);
        let label_bias = self.p4s_tag_bias(bt, tc_);
        for i in 2..=4 {
            let s = self.own.son(node, i);
            self.own.push_tree(s);
            self.own.set_son(node, i, TREE_NULL);
        }
        let o = self.p4s_open_item(self.own.son(node, 1));
        self.own.push_tree(o);
        self.own.set_son(node, 1, TREE_NULL);
        self.own.push_node(op, 4);
        let info = self.own.tn_info(node);
        self.own.set_info(info);
        self.own.set_attr(1, false);
        self.own.set_attr(2, false);
        let a3 = self.own.tn_attr3(node);
        self.own.set_attr(3, a3);
        let p = self.own.pop_tree();
        let val = eval(self, p, label_bias);
        let sub_node = self.own.get_node(val);
        let c = self.p4s_close_item(self.own.son(sub_node, 4));
        self.own.set_son(sub_node, 4, c);
        self.own.free_node(node);
        val
    }

    fn p4s_bound_type(&mut self, base: Link) -> CSEIndex {
        let s = self.own.nth_son(base, 2);
        let ot = self.p4_operand_type(s);
        self.p4s_deref_type(ot)
    }

    fn p4s_test_ctx(&self, item: Link) -> CTXIndex {
        if item == TREE_NULL {
            CTX_NULL
        } else {
            let h = self.own.list_head(self.own.nth_son(item, 1));
            self.own.id_ctx(self.own.get_se(self.own.nth_son(h, 2)))
        }
    }

    fn p4s_tag_bias(&mut self, r_type: CSEIndex, test_ctx: CTXIndex) -> i32 {
        let mut sub_type = r_type;
        while sub_type != SE_NULL {
            if self.own.cons_tag(sub_type) != tc::RECORD {
                break;
            }
            if self.own.rec_variant(sub_type) {
                let sei = self.own.context_variant(self.own.rec_field_ctx(sub_type));
                let u_type = self.own.under_type(self.own.id_type(sei));
                if self.own.cons_tag(u_type) == tc::UNION
                    && (self.own.union_case_ctx(u_type) == test_ctx || test_ctx == CTX_NULL)
                {
                    let t = self.own.under_type(self.own.id_type(self.own.union_tag_sei(u_type)));
                    return self.p4_bias_for_type(t);
                }
            }
            sub_type = self.own.under_type(self.own.type_link(sub_type));
        }
        panic!("TagBias: no variant part")
    }

    pub fn p4_case_driver(&mut self, node: TreeIndex, selection: Map, label_bias: i32) -> Link {
        self.p4s_case_driver(node, selection, label_bias, false)
    }

    /// CaseDriver; `stmt` is `selection = Stmt`.
    fn p4s_case_driver(&mut self, node: TreeIndex, selection: Map, label_bias: i32, stmt: bool) -> Link {
        let save_type = self.p4.implicit_type;
        let save_bias = self.p4.implicit_bias;
        let save_attr = self.p4.implicit_attr;
        let type_ = self.p4_operand_type(self.own.son(node, 1));
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let mut val = TREE_NULL;
        if self.own.tn_attr2(node) {
            // not bind/bindx
            let mut found = false;
            let s2 = self.own.son(node, 2);
            self.search_list(s2, &mut |c, t| {
                // TestItem
                let sub_node = c.own.get_node(t);
                let u = c.update_list(c.own.son(sub_node, 1), &mut |c, t| {
                    // EvalTest
                    let sub_node = c.own.get_node(t);
                    if c.own.son(sub_node, 1) != TREE_NULL {
                        panic!("CaseDriver: EvalTest");
                    }
                    let m = c.identity_map(c.own.son(node, 1));
                    c.own.set_son(sub_node, 1, m);
                    let v = c.p4_bool_value(t);
                    c.p4_v_pop();
                    if c.p4_tree_literal(v) && c.p4_tree_literal_value(v) != 0 {
                        found = true;
                    }
                    v
                });
                c.own.set_son(sub_node, 1, u);
                if found {
                    val = c.own.son(sub_node, 2);
                    c.own.set_son(sub_node, 2, TREE_NULL);
                }
                found
            });
            if !found {
                val = self.own.son(node, 3);
                self.own.set_son(node, 3, TREE_NULL);
            }
            self.own.free_node(node);
            val = selection(self, val);
        } else if type_ == self.data.type_bool && self.own.tn_attr1(node) && self.p4_tree_literal(self.own.son(node, 1)) {
            let b = self.p4_v_bias();
            let s = self.p4_adjust_bias(self.own.son(node, 1), -b);
            self.own.set_son(node, 1, s);
            self.p4_v_pop();
            let s3 = self.own.son(node, 3);
            self.own.push_tree(s3);
            self.own.set_son(node, 3, TREE_NULL);
            let s2 = self.own.son(node, 2);
            self.reverse_scan_list(s2, &mut |c, t| {
                // CaseItem
                let sub_node = c.own.get_node(t);
                let s = c.own.son(sub_node, 2);
                c.own.push_tree(s);
                c.own.set_son(sub_node, 2, TREE_NULL);
                let mut started = false;
                c.scan_list(c.own.son(sub_node, 1), &mut |c, t| {
                    // PushTest
                    let t_node = c.own.get_node(t);
                    let s = c.own.son(t_node, 2);
                    c.own.push_tree(s);
                    c.own.set_son(t_node, 2, TREE_NULL);
                    let s1 = c.own.son(node, 1);
                    if c.p4_tree_literal(s1) && c.p4_tree_literal_value(s1) == 0 {
                        c.own.push_node(nn::NOT, 1);
                    }
                    if started {
                        c.own.push_node(nn::OR, 2);
                    }
                    started = true;
                });
                if stmt {
                    c.own.push_node(nn::IF, -3);
                    let info = c.own.tn_info(sub_node);
                    c.own.set_info(info);
                } else {
                    c.own.push_node(nn::IFX, -3);
                    let info = c.own.tn_info(node);
                    c.own.set_info(info);
                }
            });
            self.own.free_node(node);
            self.p4.implicit_attr = VOID_ATTR;
            let p = self.own.pop_tree();
            val = selection(self, p);
        } else {
            let n_sons = self.own.list_length(self.own.son(node, 2));
            let (mut first, mut last) = (0u32, 0u32);
            let (mut min_tree, mut max_tree) = (TREE_NULL, TREE_NULL);
            let multiword = self.p4_words_for_type(type_) != 1;
            let mut count: u32;
            self.p4.implicit_type = type_;
            self.p4.implicit_bias = int16(self.p4_v_bias() - label_bias);
            self.p4.implicit_attr = self.p4_v_attr();
            let rep = self.p4.implicit_attr.rep;
            self.p4_v_pop();
            let mut new_sons = n_sons;
            let mut i = 1u32;
            let mut next = 1u32;
            let mut copying = false;
            let list_node = self.own.get_node(self.own.son(node, 2));
            while i <= n_sons {
                while i <= n_sons {
                    let sub_node = self.own.get_node(self.own.son(list_node, i));
                    if self.own.tn_attr1(sub_node) && !multiword {
                        break;
                    }
                    let u = self.update_list(self.own.son(sub_node, 1), &mut |c, t| {
                        // TestExp
                        let v = c.p4_r_value(t, 0, repr::NONE);
                        let p = c.p4_v_prop();
                        c.p4.implicit_attr.prop = common_prop(c.p4.implicit_attr.prop, p);
                        c.p4_v_pop();
                        v
                    });
                    self.own.set_son(sub_node, 1, u);
                    let s = selection(self, self.own.son(sub_node, 2));
                    self.own.set_son(sub_node, 2, s);
                    i += 1;
                }
                let mut switchable = false;
                count = 0;
                while i <= n_sons {
                    // N.B. implicitBias is never changed by this loop
                    let sub_node = self.own.get_node(self.own.son(list_node, i));
                    if !self.own.tn_attr1(sub_node) || multiword {
                        break;
                    }
                    let index = i;
                    let u = self.update_list(self.own.son(sub_node, 1), &mut |c, t| {
                        // SwitchValue
                        let t_node = c.own.get_node(t);
                        let ib = c.p4.implicit_bias;
                        let val = c.p4_r_value(c.own.son(t_node, 2), ib, rep);
                        c.own.set_son(t_node, 2, val);
                        let p = c.p4_v_prop();
                        c.p4.implicit_attr.prop = common_prop(c.p4.implicit_attr.prop, p);
                        c.p4_v_pop();
                        if count == 0 {
                            first = index;
                            min_tree = val;
                            max_tree = val;
                        } else {
                            let sub_rep = match rep {
                                repr::OTHER | repr::NONE => repr::UNSIGNED,
                                r => r,
                            };
                            if c.p4_rel_test(val, min_tree, nn::REL_L, sub_rep) {
                                min_tree = val;
                            }
                            if c.p4_rel_test(val, max_tree, nn::REL_G, sub_rep) {
                                max_tree = val;
                            }
                        }
                        count = (count + 1) & 0xFFFF;
                        t
                    });
                    self.own.set_son(sub_node, 1, u);
                    let s = selection(self, self.own.son(sub_node, 2));
                    self.own.set_son(sub_node, 2, s);
                    switchable = true;
                    last = i;
                    i += 1;
                }
                if switchable {
                    let max = int16(self.p4_tree_literal_value(max_tree) as i32);
                    let min = int16(self.p4_tree_literal_value(min_tree) as i32);
                    if self.p4s_switch_worthy(count, ((max - min) as u32) & 0xFFFF) {
                        copying = true;
                        for j in next..first {
                            let s = self.own.son(list_node, j);
                            self.own.push_tree(s);
                        }
                        let a = self.p4_adjust_bias(TREE_NULL, min);
                        self.own.push_tree(a);
                        let l = self.p4_make_tree_literal(((max - min + 1) as u32) & 0xFFFF);
                        self.own.push_tree(l);
                        for j in first..=last {
                            let s = self.own.son(list_node, j);
                            let st = self.p4s_switch_tree(s, min);
                            self.own.push_tree(st);
                        }
                        self.own.push_proper_list((last - first + 1) as i32);
                        self.own.push_node(nn::CASESWITCH, 3);
                        next = last + 1;
                        new_sons = new_sons.wrapping_sub(last - first) & 0xFFFF;
                    }
                }
            }
            if copying {
                for j in next..=n_sons {
                    let s = self.own.son(list_node, j);
                    self.own.push_tree(s);
                }
                self.own.push_proper_list(new_sons as i32);
                let p = self.own.pop_tree();
                self.own.set_son(node, 2, p);
            }
            let s = selection(self, self.own.son(node, 3));
            self.own.set_son(node, 3, s);
            val = Link::subtree(node);
        }
        self.p4.implicit_attr = save_attr;
        self.p4.implicit_bias = save_bias;
        self.p4.implicit_type = save_type;
        val
    }

    // auxiliary routines for CaseDriver

    /// The decision function for using a switch.
    fn p4s_switch_worthy(&self, entries: u32, delta: u32) -> bool {
        delta < 0x7FFF && ((delta + 6) & 0xFFFF) < ((3 * entries) & 0xFFFF)
    }

    fn p4s_switch_tree(&mut self, t: Link, offset: i32) -> Link {
        let node = self.own.get_node(t);
        let mut count = 0i32;
        self.scan_list(self.own.son(node, 1), &mut |c, t| {
            // PushSwitchEntry
            let sub_node = c.own.get_node(t);
            count += 1;
            let v = c.p4_tree_literal_value(c.own.son(sub_node, 2));
            let l = c.p4_make_tree_literal((v as i32 - offset) as u32 & 0xFFFF);
            c.own.push_tree(l);
        });
        self.own.push_list(count);
        let s2 = self.own.son(node, 2);
        self.own.push_tree(s2);
        self.own.set_son(node, 2, TREE_NULL);
        self.own.free_node(node);
        self.own.make_node(nn::CASETEST, 2)
    }

    // iterative statements

    fn p4s_do_stmt(&mut self, node: TreeIndex) -> Link {
        let mut void = false;
        let mut bti = BT_NULL;
        if self.own.son(node, 1) != TREE_NULL {
            let n = self.own.get_node(self.own.son(node, 1));
            let (b, v) = self.p4s_for_clause(n);
            bti = b;
            void = v;
        }
        if self.own.son(node, 2) != TREE_NULL {
            let s = self.p4_bool_value(self.own.son(node, 2));
            self.own.set_son(node, 2, s);
            self.p4_v_pop();
            if self.p4_tree_literal(s) {
                match self.p4_tree_literal_value(s) {
                    1 => {
                        let f = self.own.free_tree(s);
                        self.own.set_son(node, 2, f);
                    }
                    0 => void = true,
                    _ => {}
                }
            }
        }
        let s = self.update_list(self.own.son(node, 3), &mut |c, t| c.p4s_open_item(t));
        self.own.set_son(node, 3, s);
        for i in 4..=6 {
            let s = self.update_list(self.own.son(node, i), &mut |c, t| c.p4s_stmt(t));
            self.own.set_son(node, i, s);
        }
        let s = self.reverse_update_list(self.own.son(node, 3), &mut |c, t| c.p4s_close_item(t));
        self.own.set_son(node, 3, s);
        if self.p4.catch_scope && bti != BT_NULL {
            let b = self.p4s_assign_block(bti, self.p4.catch_base);
            self.p4.catch_bound = b.max(self.p4.catch_bound);
        }
        if !void {
            Link::subtree(node)
        } else {
            let val = self.own.son(node, 6);
            self.own.set_son(node, 6, TREE_NULL);
            self.own.free_node(node);
            val
        }
    }

    fn p4s_for_clause(&mut self, node: TreeIndex) -> (BTIndex, bool) {
        let mut void = false;
        let bti: BTIndex = self.own.tn_info(node);
        let (id_type, id_bias, id_rep);
        if self.own.son(node, 1) == TREE_NULL {
            id_type = self.data.type_int;
            id_bias = 0;
            id_rep = repr::BOTH;
        } else {
            if self.own.op_name(self.own.son(node, 1)) == nn::DECL {
                let sub_node = self.own.get_node(self.own.son(node, 1));
                self.scan_list(self.own.son(node, 1), &mut |c, t| c.p4_decl_item(t));
                let s = self.own.son(sub_node, 1);
                self.own.set_son(node, 1, s);
                self.own.set_son(sub_node, 1, TREE_NULL);
                self.own.free_node(sub_node);
            }
            id_type = self.p4_operand_type(self.own.son(node, 1));
            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
            self.own.set_son(node, 1, s);
            id_bias = self.p4_v_bias();
            id_rep = self.p4_v_rep();
            self.p4_v_pop();
        }
        match self.own.tn_name(node) {
            nn::FORSEQ => {
                let s = self.p4_rhs(self.own.son(node, 2), id_type, false);
                self.own.set_son(node, 2, s);
                self.p4_v_pop();
                let s = self.p4_rhs(self.own.son(node, 3), id_type, false);
                self.own.set_son(node, 3, s);
                self.p4_v_pop();
            }
            nn::UPTHRU | nn::DOWNTHRU => {
                let s = self.p4_normalize_range(self.own.son(node, 2));
                self.own.set_son(node, 2, s);
                let i_node = self.own.get_node(s);
                let type1 = self.p4_operand_type(self.own.son(i_node, 1));
                let type2 = self.p4_operand_type(self.own.son(i_node, 2));
                let a1 = self.p4_interval(i_node, id_bias, id_rep) && self.own.cons_tag(id_type) != tc::LONG;
                self.own.set_tn_attr1(node, a1);
                if a1 && !self.own.tn_attr2(i_node) {
                    let (_, _, empty) = self.p4_constant_interval(i_node);
                    if empty {
                        void = true;
                    }
                }
                let rep = common_rep(self.p4_v_rep(), id_rep);
                self.own.set_tn_attr3(i_node, rep != repr::UNSIGNED);
                self.p4_v_pop();
                if rep == repr::NONE || (rep == repr::UNSIGNED && id_bias > 0) {
                    self.log_error_tree(ec::MIXED_REPRESENTATION, self.own.son(node, 2));
                }
                if void {
                } else if self.p4_words_for_type(id_type) == 0 {
                    self.log_error_tree(ec::SIZE_CLASH, self.own.son(node, 1));
                } else if id_type != self.data.type_int && id_type != TYPE_ANY {
                    let range = check_over(self.own.cardinality(id_type));
                    let (s1, s2) = (self.own.son(i_node, 1), self.own.son(i_node, 2));
                    if (self.p4.checked || self.data.switch('b')) && range != 0 {
                        if (self.p4_cover(id_type, id_rep, type1, rep) != covering::FULL
                            && self.p4s_range_test(s1, range) != Range::In)
                            || (self.p4_cover(id_type, id_rep, type2, rep) != covering::FULL
                                && self.p4s_range_test(s2, range) != Range::In)
                        {
                            let l = self.p4_make_tree_literal(range);
                            self.own.set_son(node, 3, l);
                        }
                    }
                    let name = self.own.tn_name(i_node);
                    if name == nn::INT_CC && type2 != self.data.type_int && self.p4_tree_literal(s1) {
                        let v = int16(int16(self.p4_tree_literal_value(s1) as i32) + id_bias);
                        if v <= self.p4_bias_for_type(type2) {
                            self.own.set_tn_attr1(node, true);
                        }
                    }
                    if self.own.tn_attr1(node) && range != 0 {
                        // nonvoid interval
                        if (name == nn::INT_CC || name == nn::INT_CO) && self.p4s_range_test(s1, range) == Range::Out {
                            self.log_error_tree(ec::BOUNDS_FAULT, s1);
                        }
                        if (name == nn::INT_CC || name == nn::INT_OC) && self.p4s_range_test(s2, range) == Range::Out {
                            self.log_error_tree(ec::BOUNDS_FAULT, s2);
                        }
                    }
                }
            }
            n => panic!("ForClause: {n}"),
        }
        (bti, void)
    }

    fn p4s_range_test(&mut self, t: Link, range: u32) -> Range {
        if self.p4_tree_literal(t) {
            if self.p4_tree_literal_value(t) < range { Range::In } else { Range::Out }
        } else {
            Range::Unknown
        }
    }

    // free

    fn p4s_free(&mut self, node: TreeIndex) -> Link {
        if self.own.son(node, 1) != TREE_NULL {
            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
            self.own.set_son(node, 1, s);
            self.p4_v_pop();
        }
        let s = self.p4_neutral_exp(self.own.son(node, 2));
        self.own.set_son(node, 2, s);
        let v_type = self.p4_operand_type(s);
        let p_type = self.p4s_deref_type(v_type);
        if self.own.op_name(s) == nn::ADDR {
            let sub_node = self.own.get_node(s);
            let s1 = self.own.son(sub_node, 1);
            self.own.set_son(node, 2, s1);
            self.own.set_son(sub_node, 1, TREE_NULL);
            self.own.free_node(sub_node);
        } else {
            self.own.push_tree(s);
            self.own.push_node(nn::UPARROW, 1);
            self.own.set_info(p_type);
            let a1 = self.p4.checked || self.data.switch('n');
            self.own.set_attr(1, a1);
            let a2 = self.own.cons_tag(v_type) == tc::LONG;
            self.own.set_attr(2, a2);
            let p = self.own.pop_tree();
            self.own.set_son(node, 2, p);
        }
        let d = self.p4s_deref_type(p_type);
        let w = self.p4_words_for_type(d);
        let l = self.p4_make_tree_literal(w);
        self.own.set_son(node, 3, l);
        if self.own.tn_n_sons(node) > 3 {
            self.p4_catch_nest(self.own.son(node, 4));
        }
        Link::subtree(node)
    }

    // basing

    fn p4s_deref_type(&self, type_: CSEIndex) -> CSEIndex {
        let sub_type = self.own.normal_type(type_);
        if self.own.cons_tag(sub_type) == tc::REF {
            self.own.under_type(self.own.ref_type(sub_type))
        } else {
            type_
        }
    }

    fn p4s_open_item(&mut self, t: Link) -> Link {
        let node = self.own.get_node(t);
        let v;
        if self.own.op_name(self.own.son(node, 2)) != nn::OPENX {
            v = TREE_NULL;
        } else {
            v = self.p4_neutral_exp(self.own.son(node, 2));
            self.own.set_son(node, 2, TREE_NULL);
        }
        self.own.free_node(node);
        v
    }

    fn p4s_close_item(&mut self, t: Link) -> Link {
        if self.own.bb_first_son(self.p4.current_body) != BT_NULL || self.own.op_name(t) != nn::OPENX {
            t
        } else {
            self.own.set_shared(t, false);
            let node = self.own.get_node(t);
            let v = self.own.son(node, 1);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
            v
        }
    }

    // catch phrases

    pub fn p4_catch_nest(&mut self, t: Link) {
        if t != TREE_NULL {
            self.p4s_catch_phrase(t);
        }
    }

    fn p4s_catch_phrase(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let save_catch_scope = self.p4.catch_scope;
        let save_catch_base = self.p4.catch_base;
        let save_catch_bound = self.p4.catch_bound;
        let save_level = self.p4.current_level;
        let bti: CBTIndex = self.own.tn_info(node);
        let ci = self.data.catch_index;
        self.own.set_bb_catch_index(bti, ci);
        self.data.catch_index += 1;
        self.p4.catch_scope = true;
        self.p4.current_level = self.own.bb_level(bti);
        let mut bound = CATCH_FRAME_BASE + WORD_LENGTH;
        self.scan_list(self.own.son(node, 1), &mut |c, t| {
            // CatchItem
            let node = c.own.get_node(t);
            let type_: CSEIndex = c.own.tn_info(node);
            let save_record = c.p4.resume_record;
            let u = c.update_list(c.own.son(node, 1), &mut |c, t| {
                // CatchTest
                c.own.push_tree(TREE_NULL);
                let e = c.p4_exp(t, repr::NONE);
                c.own.push_tree(e);
                c.p4_v_pop();
                c.own.push_node(nn::REL_E, 2);
                let tb = c.data.type_bool;
                c.own.set_info(tb);
                c.own.pop_tree()
            });
            c.own.set_son(node, 1, u);
            c.p4.catch_base = CATCH_FRAME_BASE;
            if type_ == SE_NULL {
                c.p4.resume_record = RECORD_SE_NULL;
            } else if c.own.cons_tag(type_) == tc::TRANSFER {
                c.p4.resume_record = c.own.arg_record(c.own.xfer_type_out(type_));
                let arg_in = c.own.arg_record(c.own.xfer_type_in(type_));
                let rr = c.p4.resume_record;
                c.p4.catch_base = (c.p4.catch_base + c.p4s_arg_length(arg_in) + c.p4s_arg_length(rr)) & 0xFFFF;
            } else {
                panic!("CatchItem: not a transfer type");
            }
            c.p4.catch_bound = c.p4.catch_base;
            let s = c.p4s_stmt(c.own.son(node, 2));
            c.own.set_son(node, 2, s);
            bound = bound.max(c.p4.catch_bound);
            c.p4.resume_record = save_record;
        });
        if self.own.tn_n_sons(node) > 1 {
            self.p4.catch_base = CATCH_FRAME_BASE;
            self.p4.catch_bound = CATCH_FRAME_BASE;
            let s = self.p4s_stmt(self.own.son(node, 2));
            self.own.set_son(node, 2, s);
            bound = bound.max(self.p4.catch_bound);
        }
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            self.own.set_bb_frame_size(bti, (bound + (WORD_LENGTH - 1)) / WORD_LENGTH);
        } else {
            panic!("CatchPhrase: external body");
        }
        self.p4.catch_base = save_catch_base;
        self.p4.catch_bound = save_catch_bound;
        self.p4.current_level = save_level;
        self.p4.catch_scope = save_catch_scope;
    }

    fn p4s_arg_length(&self, r_sei: RecordSEIndex) -> u32 {
        if r_sei == SE_NULL { 0 } else { self.own.rec_length(r_sei) }
    }
}
