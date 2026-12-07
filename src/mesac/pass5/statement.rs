//! Statement: code for Mesa statements, blocks, loops, catch phrases and
//! ENABLEs.

use super::*;
use super::catchf;
use crate::mesac::log::ec;
use crate::mesac::L;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};

#[derive(Clone, Debug, Default)]
pub struct State {
    pub catch_end_label: LabelCCIndex,
    /// recentStmt: for debugging.
    pub recent_stmt: Link,
}

/// PrincOps.AVHeapSize.
const AV_HEAP_SIZE: u32 = 0o40;
/// CatchFormat.defaultFsi.
const DEFAULT_FSI: u32 = 1;
/// PrincOps.localbase.
const LOCALBASE: u32 = 0;

impl Compiler {
    /// StatementTree: generates code for Mesa statements. The catch phrase
    /// for CodeNotImplemented (unless switch 'd') is a catch of its unwind.
    pub fn p5_statement_tree(&mut self, t: Link) -> Link {
        let save_index = self.data.text_index;
        self.p5.stmt.recent_stmt = t;
        if t == TREE_NULL { return TREE_NULL }
        let mut t = t;
        let hf_len = self.p5.hf.len();
        let unimplemented = if self.data.switch('d') {
            self.p5st_statement(&mut t)
        } else {
            match catch_unwind(AssertUnwindSafe(|| self.p5st_statement(&mut t))) {
                Ok(u) => u,
                Err(e) => {
                    if !e.is::<CodeNotImplemented>() { resume_unwind(e) }
                    self.p5.hf.truncate(hf_len);
                    true
                }
            }
        };
        if unimplemented {
            self.log_error(ec::UNIMPLEMENTED);
            self.p5_stk_clear();
        }
        self.data.text_index = save_index;
        self.own.free_tree(t)
    }

    /// The body of StatementTree inside its ENABLE; true for GO TO
    /// unimplementedConstruct.
    fn p5st_statement(&mut self, t: &mut Link) -> bool {
        self.p5.hf.push(Hf::HeapLex);
        let save_heap_list = self.p5_push_heap_list();
        if let L::Subtree(node) = t.kind() {
            let mut f_index = self.p5.inline_file_index;
            if f_index == NULL_FILE_INDEX5 { f_index = self.own.tn_info(node) }
            if f_index != NULL_FILE_INDEX5 {
                match self.own.tn_name(node) {
                    nn::LIST | nn::BLOCK | nn::NULL => {} // info is not a valid file index
                    _ => {
                        self.p5.fileindex = f_index;
                        self.data.text_index = f_index;
                        self.p5_out_source(f_index);
                    }
                }
            }
            if !self.p5.xtracting && self.p5_stk_depth() != 0 {
                self.p5_stack_not_empty_at_statement();
                self.p5_stk_clear();
            }
            match self.own.tn_name(node) {
                nn::LIST => *t = self.update_list(*t, &mut |c, t| c.p5_statement_tree(t)),
                nn::BLOCK => self.p5st_block(node),
                nn::START => self.p5_start(node),
                nn::RESTART => self.p5_restart(node),
                nn::STOP => self.p5_stop(node),
                nn::DSK => self.p5st_dl_state(node, fop::qDSK, true),
                nn::LSK => self.p5st_dl_state(node, fop::qLSK, true),
                nn::XE => self.p5st_dl_state(node, fop::qXE, false),
                nn::XF => {
                    self.p5st_dl_state(node, fop::qXF, false);
                    self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
                }
                nn::CALL | nn::PORTCALL => self.p5_call(node),
                nn::SIGNAL | nn::ERROR => self.p5_sig_err(node),
                nn::SYSCALL => self.p5st_sys_call_stmt(node),
                nn::SYSERROR => self.p5_sys_error(),
                nn::LABEL => self.p5_label(node),
                nn::ASSIGN => self.p5_assign(node),
                nn::EXTRACT => self.p5_extract(node),
                nn::IF => self.p5st_if_stmt(node),
                nn::CASE => { self.p5_case_stmt_exp(node, false); }
                nn::BIND => { self.p5_bind_stmt_exp(node, false); }
                nn::DO => self.p5st_do_stmt(node),
                nn::EXIT => self.p5_exit(),
                nn::LOOP => self.p5_loop(),
                nn::RETRY => self.p5_retry(),
                nn::CONTINUE => self.p5_continue(),
                nn::GOTO => self.p5_goto(node),
                nn::CATCHMARK => self.p5_catch_mark(node),
                nn::RETURN => self.p5_return(node),
                nn::RESUME => self.p5_resume(node),
                nn::REJECT => { let l = self.p5.stmt.catch_end_label; self.p5_out_jump(jt::JUMP, l) }
                nn::RESULT => self.p5_result(node),
                nn::OPEN => self.p5st_open(node),
                nn::ENABLE => self.p5st_enable(node),
                nn::CHECKED => {
                    let s1 = self.own.son(node, 1);
                    let s1 = self.p5_statement_tree(s1);
                    self.own.set_son(node, 1, s1);
                }
                nn::PROCINIT => self.p5_proc_init(node),
                nn::WAIT => self.p5_wait(node),
                nn::NOTIFY => self.p5st_notify(node, fop::qNC),
                nn::BROADCAST => self.p5st_notify(node, fop::qBC),
                nn::JOIN => self.p5_join(node),
                nn::UNLOCK => self.p5_unlock(node),
                nn::LOCK => self.p5_lock(node),
                nn::SUBST => self.p5_subst(node),
                nn::FREE => self.p5_free(node),
                nn::XERROR => self.p5_ret_with_error(node),
                nn::NULL => {}
                _ => { self.p5.hf.pop(); return true }
            }
        }
        self.p5_purge_heap_list(save_heap_list);
        self.p5_purge_pend_temp_list();
        self.p5.hf.pop();
        false
    }

    fn p5st_sys_call_stmt(&mut self, node: TreeIndex) {
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        self.scan_list(s2, &mut |c, t| c.p5_push_rhs(t));
        let s1 = self.own.son(node, 1);
        let v = self.p5_tree_literal_value(s1);
        self.p5_sys_call(v);
    }

    fn p5st_open(&mut self, node: TreeIndex) {
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        let s1 = self.own.son(node, 1);
        let s1 = self.reverse_update_list(s1, &mut |c, t| {
            c.own.set_shared(t, false);
            c.own.free_tree(t)
        });
        self.own.set_son(node, 1, s1);
    }

    /// DLState: does state move after checking for small currentcontext address.
    fn p5st_dl_state(&mut self, node: TreeIndex, opc: Byte, state_v: bool) {
        let low_bound = LOCALBASE + 3;
        let s1 = self.own.son(node, 1);
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        let var = self.p5_make_component(r, false);
        if var.tag == vs::FRAME {
            if var.level != self.p5.curctxlvl {
                self.log_error(ec::STATE_VECTOR);
                return;
            }
            if state_v && !(low_bound..=255).contains(&var.wd) { self.log_warning(ec::STATE_VECTOR) }
            self.p5_out1(opc, var.wd);
        } else { self.log_error(ec::STATE_VECTOR) }
    }

    fn p5st_block(&mut self, node: TreeIndex) {
        let bti = self.own.tn_info(node);
        self.p5_enter_block(bti, false);
        let s1 = self.own.son(node, 1);
        let s1 = self.p5_statement_tree(s1);
        self.own.set_son(node, 1, s1);
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        self.p5_exit_block(bti);
    }

    pub fn p5_enter_block(&mut self, bti: BTIndex, catch: bool) {
        if self.p5.inline_file_index == NULL_FILE_INDEX5 {
            let si = self.own.bb_source_index(bti);
            self.p5.fileindex = si;
            self.data.text_index = si;
        } else {
            let ifi = self.p5.inline_file_index;
            self.own.set_bb_source_index(bti, ifi);
        }
        if !catch {
            let si = self.own.bb_source_index(bti);
            self.p5_out_source(si);
        }
        self.p5st_mark_body(bti, true);
    }

    pub fn p5_exit_block(&mut self, bti: BTIndex) { self.p5st_mark_body(bti, false) }

    fn p5st_mark_body(&mut self, bti: BTIndex, start: bool) {
        self.p5_ccell_alloc(cct::OTHER);
        let c = self.p5.codeptr;
        self.set_cc_otag(c, ot::MARKBODY);
        self.set_cc_start(c, start);
        self.set_cc_oindex(c, bti);
    }

    /// IfStmt: generates code for an IF statement.
    fn p5st_if_stmt(&mut self, node: TreeIndex) {
        let e_label = self.p5_label_alloc();
        let s1 = self.own.son(node, 1);
        self.p5_with_hf(Hf::Reject, |c| c.p5_flow_tree(s1, false, e_label));
        self.p5_purge_pend_temp_list();
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        if self.own.son(node, 3) != TREE_NULL {
            let i_label = self.p5_label_alloc();
            self.p5_out_jump(jt::JUMP, i_label);
            self.p5_insert_label(e_label);
            let s3 = self.own.son(node, 3);
            let s3 = self.p5_statement_tree(s3);
            self.own.set_son(node, 3, s3);
            self.p5_insert_label(i_label);
        } else { self.p5_insert_label(e_label) }
    }

    /// DoStmt: generates code for all the loop statements.
    fn p5st_do_stmt(&mut self, root_node: TreeIndex) {
        let (mut step_loop, mut temp_index, mut temp_end, mut up_loop, mut for_seq_loop, mut big_for_seq) =
            (false, false, false, false, false, false);
        let (mut signed, mut long) = (false, false);
        let mut node: TreeIndex = 0;
        let mut bti = BT_NULL;
        let mut int_type = nn::NONE;
        let mut index_lex = NULL_LEX;
        let mut end_lex = NULL_LEX;
        let top_label = self.p5_label_alloc();
        let mut start_label = LABEL_CC_NULL;
        let fin_label = self.p5_label_alloc();
        let label_mark = self.p5_get_label_mark();

        fn update_cv(c: &mut Compiler, load_long: bool, long: bool, up_loop: bool, index_lex: Lexeme) {
            if long {
                if load_long { c.p5_push_lex(index_lex) }
                c.p5_push_lit_val(1);
                c.p5_push_lit_val(0);
                c.p5_out0(if up_loop { fop::qDADD } else { fop::qDSUB });
                c.p5_s_assign(index_lex.sei());
            } else { c.p5_out0(if up_loop { fop::qINC } else { fop::qDEC }) }
        }

        // set up for EXIT clause
        let (end_label, loop_label) = self.p5_make_exit_label();
        let s5 = self.own.son(root_node, 5);
        self.scan_list(s5, &mut |c, t| c.p5_label_create(t));

        // handle initialization node
        if self.own.son(root_node, 1) == TREE_NULL { self.p5_insert_label(top_label) }
        else {
            node = self.own.get_node(self.own.son(root_node, 1));
            bti = self.own.tn_info(node);
            if bti != BT_NULL { self.p5_enter_block(bti, false) }
            match self.own.tn_name(node) {
                nn::FORSEQ => {
                    self.p5.hf.push(Hf::Reject);
                    let t1 = self.own.son(node, 1);
                    let t2 = self.own.son(node, 2);
                    index_lex = Lexeme::Se(self.own.get_se(t1));
                    for_seq_loop = true;
                    big_for_seq = self.p5_words_for_operand(t1) > 2;
                    if big_for_seq {
                        self.p5_tt_assign(t1, t2);
                        self.p5_insert_label(top_label);
                    } else {
                        self.p5_push_rhs(t2);
                        self.p5_insert_label(top_label);
                        self.p5_s_assign(index_lex.sei());
                    }
                    self.p5_purge_heap_list(ISE_NULL);
                    self.p5.hf.pop();
                }
                nn::UPTHRU | nn::DOWNTHRU => {
                    self.p5.hf.push(Hf::Reject);
                    let cv_bound = self.own.son(node, 3);
                    let nonempty = self.own.tn_attr1(node);
                    step_loop = true;
                    up_loop = self.own.tn_name(node) == nn::UPTHRU;
                    let sub_node = self.own.get_node(self.own.son(node, 2));
                    int_type = self.own.tn_name(sub_node);
                    if self.own.tn_attr1(sub_node) { self.p5_code_not_implemented() }
                    long = self.own.tn_attr2(sub_node);
                    signed = self.own.tn_attr3(sub_node);
                    match self.own.son(node, 1).kind() {
                        L::Subtree(_) => { // son1 is empty
                            index_lex = self.p5_gen_anon_lex(if long { 2 } else { 1 });
                            temp_index = true;
                        }
                        L::Symbol(index) => index_lex = Lexeme::Se(index),
                        _ => {}
                    }
                    let (s_son, e_son);
                    if up_loop {
                        s_son = self.own.son(sub_node, 1);
                        e_son = self.own.son(sub_node, 2);
                    } else {
                        match int_type {
                            nn::INT_CO => int_type = nn::INT_OC,
                            nn::INT_OC => int_type = nn::INT_CO,
                            _ => {}
                        }
                        s_son = self.own.son(sub_node, 2);
                        e_son = self.own.son(sub_node, 1);
                    }
                    let anon_end = |c: &mut Compiler, end_lex: &mut Lexeme, temp_end: &mut bool| {
                        *end_lex = c.p5_gen_anon_lex(if long { 2 } else { 1 });
                        c.p5_push_rhs(e_son);
                        *temp_end = true;
                        if let Lexeme::Se(s) = *end_lex { c.p5_s_assign(s) }
                    };
                    match e_son.kind() {
                        L::Lit(index) => end_lex = Lexeme::Lit(index),
                        L::Str(_) => self.p5_error(769),
                        L::Symbol(index) => {
                            if self.own.id_immutable(index) { end_lex = Lexeme::Se(index) }
                            else { anon_end(self, &mut end_lex, &mut temp_end) }
                        }
                        _ => anon_end(self, &mut end_lex, &mut temp_end),
                    }
                    start_label = self.p5_label_alloc();
                    self.p5_push_rhs(s_son);
                    if long { self.p5_s_assign(index_lex.sei()) }
                    if (int_type == nn::INT_CC || int_type == nn::INT_OO) && !nonempty {
                        // earlier passes check for empty intervals
                        const TOP_TEST: [[[u32; 2]; 2]; 2] = [
                            [[jt::UJUMP_L, jt::UJUMP_LE],   // unsigned, down, closed/open
                             [jt::UJUMP_G, jt::UJUMP_GE]],  // unsigned, up, closed/open
                            [[jt::JUMP_L, jt::JUMP_LE],     // signed, down, closed/open
                             [jt::JUMP_G, jt::JUMP_GE]]];   // signed, up, closed/open
                        if long {
                            self.p5_out0(fop::qREC);
                            self.p5_out0(fop::qREC);
                        }
                        self.p5_push_lex(end_lex);
                        if long {
                            self.p5_out0(if signed { fop::qDCMP } else { fop::qUDCMP });
                            self.p5_push_lit_val(0);
                        }
                        let j = TOP_TEST[(long || signed) as usize][up_loop as usize][(int_type == nn::INT_OO) as usize];
                        self.p5_out_jump(j, fin_label);
                        if !long { self.p5_out0(fop::qREC) }
                    }
                    if !long { self.p5_stk_decr(1) }
                    self.p5_out_jump(jt::JUMP, start_label);
                    self.p5_insert_label(top_label);
                    if !long { self.p5_out0(fop::qREC) }
                    match int_type {
                        nn::INT_CC => {
                            update_cv(self, true, long, up_loop, index_lex);
                            self.p5_insert_label(start_label);
                        }
                        nn::INT_OC => update_cv(self, true, long, up_loop, index_lex),
                        _ => {}
                    }
                    if !long {
                        if cv_bound != TREE_NULL {
                            self.p5_push_rhs(cv_bound);
                            self.p5_out0(fop::qBNDCK);
                        }
                        self.p5_s_assign(index_lex.sei());
                    }
                    self.p5.hf.pop();
                }
                _ => {}
            }
        }

        // now the pre-body test
        if self.own.son(root_node, 2) != TREE_NULL {
            let s2 = self.own.son(root_node, 2);
            self.p5_with_hf(Hf::Reject, |c| c.p5_flow_tree(s2, false, fin_label));
        }

        // ignore the opens (son3)

        // now the body
        let s4 = self.own.son(root_node, 4);
        let s4 = self.p5_statement_tree(s4);
        self.own.set_son(root_node, 4, s4);

        // now (update and) test the control variable
        self.p5_insert_label(loop_label);
        if step_loop {
            if long && (int_type == nn::INT_OC || int_type == nn::INT_OO) { self.p5_insert_label(start_label) }
            self.p5_push_lex(index_lex);
            match int_type {
                nn::INT_CC => {}
                nn::INT_CO => {
                    update_cv(self, false, long, up_loop, index_lex);
                    self.p5_insert_label(start_label);
                }
                nn::INT_OC => if !long { self.p5_insert_label(start_label) },
                nn::INT_OO => {
                    if !long { self.p5_insert_label(start_label) }
                    update_cv(self, false, long, up_loop, index_lex);
                }
                _ => {}
            }
            if long && matches!(int_type, nn::INT_CO | nn::INT_OO) {
                self.p5_out0(fop::qREC);
                self.p5_out0(fop::qREC);
            }
            self.p5_push_lex(end_lex);
            if long {
                self.p5_out0(if signed { fop::qDCMP } else { fop::qUDCMP });
                self.p5_push_lit_val(0);
            }
            let j = if !long && !signed { if up_loop { jt::UJUMP_L } else { jt::UJUMP_G } }
                else if up_loop { jt::JUMP_L } else { jt::JUMP_G };
            self.p5_out_jump(j, top_label);
            self.p5_out_jump(jt::JUMP, fin_label);
            if temp_end { self.p5_release_temp_lex(end_lex) }
            if temp_index { self.p5_release_temp_lex(index_lex) }
        } else {
            if for_seq_loop {
                self.p5.hf.push(Hf::Reject);
                let s3 = self.own.son(node, 3);
                if big_for_seq { self.p5_tt_assign(Link::symbol(index_lex.sei()), s3) }
                else { self.p5_push_rhs(s3) }
                self.p5_purge_heap_list(ISE_NULL);
                self.p5.hf.pop();
            }
            self.p5_out_jump(jt::JUMP, top_label);
        }
        self.p5_stk_reset();
        self.p5_purge_pend_temp_list();

        // now the labelled EXITs
        let s5 = self.own.son(root_node, 5);
        self.p5_label_list(s5, end_label, label_mark);

        // finally the FINISHED clause
        self.p5_insert_label(fin_label);
        let s6 = self.own.son(root_node, 6);
        let s6 = self.p5_statement_tree(s6);
        self.own.set_son(root_node, 6, s6);
        if bti != BT_NULL { self.p5_exit_block(bti) }
        self.p5_insert_label(end_label);
    }

    /// CatchPhrase: process a catchphrase at procedure call.
    pub fn p5_catch_phrase(&mut self, node: TreeIndex) {
        let bti = self.own.tn_info(node);
        self.p5.catchcount += 1;
        let ci = self.own.bb_catch_index(bti);
        self.p5_out1(fop::qCATCH, ci);
        self.p5_s_catch_phrase(node);
        self.p5.catchcount -= 1;
    }

    /// Enable: generate code for an ENABLE.
    fn p5st_enable(&mut self, node: TreeIndex) {
        let save_act_enable = self.p5.actenable;
        let n1 = self.own.get_node(self.own.son(node, 1));
        let bti = self.own.tn_info(n1);
        let ei = self.p5_new_enable_item(bti);

        self.p5.catchcount += 1;
        self.p5_s_catch_phrase(n1);
        self.p5.actenable = bti;
        self.p5.enable_level += 1;
        self.p5.catchcount -= 1;
        self.p5_out_enable_mark(ei, true);
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        self.p5_out_enable_mark(ei, false);
        self.p5.enable_level -= 1;
        self.p5.actenable = save_act_enable;
    }

    /// SCatchPhrase: main subr for catchphrases and ENABLEs.
    pub fn p5_s_catch_phrase(&mut self, node: TreeIndex) {
        let save_case_cv_state = self.p5.case_cv_state;
        let save_mw_cv = self.p5.mw_case_cv;
        let save_end_label = self.p5.stmt.catch_end_label;
        let old_stk_ptr = self.p5_stk_new();
        let save_act_enable = self.p5.actenable;
        let save_enable_level = self.p5.enable_level;
        let bti = self.own.tn_info(node);

        if self.own.bb_info_mark(bti) != body::INTERNAL { panic!("SCatchPhrase: external body") }
        let initial_frame_size = self.own.bb_frame_size(bti);

        self.p5.stmt.catch_end_label = self.p5_label_alloc();
        self.p5.curctxlvl += 1;
        let temp_state = self.p5_push_temp_state(initial_frame_size);

        let mut var = VarComponent::new(vs::FRAME);
        var.w_size = 2;
        var.wd = 1;
        var.level = self.p5.curctxlvl;
        var.immutable = true;
        self.p5.mw_case_cv = Lexeme::Bdo(self.p5_o_var_item(var));
        self.p5.case_cv_state = ccvs::MULTI;
        self.p5.actenable = CBT_NULL;
        let (first, cur) = self.p5_begin_catch();
        self.p5_enter_block(bti, true);
        let s1 = self.own.son(node, 1);
        self.scan_list(s1, &mut |c, t| {
            let fail = c.p5_label_alloc();
            let n = c.own.get_node(t);
            c.p5st_catch_item(n, fail);
            let l = c.p5.stmt.catch_end_label;
            c.p5_out_jump(jt::JUMP, l);
            c.p5_insert_label(fail);
        });
        if self.own.son(node, 2) != TREE_NULL {
            let s2 = self.own.son(node, 2);
            let s2 = self.p5_statement_tree(s2);
            self.own.set_son(node, 2, s2);
        }
        self.p5.actenable = save_act_enable;
        self.p5.enable_level = save_enable_level;
        let l = self.p5.stmt.catch_end_label;
        self.p5_insert_label(l);
        self.p5_stk_off();
        if self.p5.actenable != BT_NULL {
            let ci = self.own.bb_catch_index(self.p5.actenable);
            self.p5_push_lit_val(ci);
            self.p5_push_lit_val(catchf::ENABLE);
            self.p5_out0(fop::qRET);
            self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        } else {
            self.p5_push_lit_val(catchf::REJECT);
            self.p5_out0(fop::qRET);
            self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        }
        self.p5_stk_on();
        self.p5_exit_block(bti);
        self.p5.curctxlvl -= 1;
        self.p5.case_cv_state = save_case_cv_state;
        self.p5.mw_case_cv = save_mw_cv;
        self.p5.stmt.catch_end_label = save_end_label;
        let fs = self.p5.framesz;
        let mut cfsi = self.p5_compute_frame_size(fs);
        self.p5_pop_temp_state(&temp_state);
        if self.own.bb_resident(self.data.body_index) { cfsi += AV_HEAP_SIZE }
        if cfsi > DEFAULT_FSI {
            self.p5.codeptr = self.cc_flink(self.p5.code_start); // the start body node
            self.p5_out1(fop::qCATCHFSI, cfsi);
        }
        self.p5_end_catch(first, cur);
        self.p5_stk_restore(old_stk_ptr);
    }

    /// CatchItem: generate code for a CATCH item.
    fn p5st_catch_item(&mut self, node: TreeIndex, fail_label: LabelCCIndex) {
        let save_catch_out_record = self.p5.catchoutrecord;
        let in_record;
        let t_sei = self.own.tn_info(node);
        let (mut save_in_ctx_level, mut save_out_ctx_level) = (0, 0);
        let (mut in_ctx, mut out_ctx) = (CTX_NULL, CTX_NULL);
        let s1 = self.own.son(node, 1);
        self.p5_case_test(s1, fail_label);
        if t_sei == CSE_NULL {
            in_record = RECORD_SE_NULL;
            self.p5.catchoutrecord = RECORD_SE_NULL;
        } else {
            let (i, o) = self.own.transfer_types(t_sei);
            in_record = i;
            self.p5.catchoutrecord = o;
            if in_record != RECORD_SE_NULL {
                in_ctx = self.own.rec_field_ctx(in_record);
                save_in_ctx_level = self.own.ctx_level(in_ctx);
                let l = self.p5.curctxlvl;
                self.own.set_ctx_level(in_ctx, l);
            }
            if self.p5.catchoutrecord != RECORD_SE_NULL {
                out_ctx = self.own.rec_field_ctx(self.p5.catchoutrecord);
                save_out_ctx_level = self.own.ctx_level(out_ctx);
                let l = self.p5.curctxlvl;
                self.own.set_ctx_level(out_ctx, l);
            }
            self.p5_pop_in_vals(in_record, true);
        }
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        if in_ctx != CTX_NULL { self.own.set_ctx_level(in_ctx, save_in_ctx_level) }
        if out_ctx != CTX_NULL { self.own.set_ctx_level(out_ctx, save_out_ctx_level) }
        self.p5.catchoutrecord = save_catch_out_record;
    }

    /// Notify and Broadcast (op qNC or qBC).
    fn p5st_notify(&mut self, node: TreeIndex, op: Byte) {
        let s1 = self.own.son(node, 1);
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        if !self.p5_load_address(r, false) { self.p5_out0(fop::qLP) }
        self.p5_out0(op);
    }
}
