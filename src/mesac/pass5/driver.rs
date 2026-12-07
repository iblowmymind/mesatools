//! Driver: the main driver of code generation (P5.Module, here
//! `p5drv_module`), procedure bodies, return values, INLINE substitution and
//! monitor locks.

use super::*;
use super::catchf;
use super::sdd;
use crate::mesac::L;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub m_lock: Link,
    pub long_lock: bool,
}

/// PrincOps.localbase, PrincOps.globalbase.
const LOCALBASE: u32 = 0;
const GLOBALBASE: u32 = 0;

impl Compiler {
    /// P5.Module: main driver for code generation. (Its ENABLE UNWIND =>
    /// {Stack.Reset[]; P5L.VarFinal[]} only matters to a caller that goes on
    /// after an error; a Rust panic ends the compilation.)
    pub fn p5drv_module(&mut self) {
        self.p5.body_in_record = RECORD_SE_NULL;
        self.p5.body_out_record = RECORD_SE_NULL;
        self.p5_cgen_util_init();
        self.p5_temp_init();
        self.p5_stk_init();
        self.p5_stk_off();
        self.p5.inline_file_index = NULL_FILE_INDEX5;
        self.p5.warn_stack_overflow = self.data.switch('l');
        self.p5.xtracting = false;
        self.p5.case_cv_state = ccvs::NONE;
        self.p5.catchoutrecord = RECORD_SE_NULL;
        self.p5.catchcount = 0;
        self.p5.actenable = CBT_NULL;
        self.p5.codeptr = CC_NULL;
        self.p5.code_start = CC_NULL;
        self.p5.enable_list = [EI_NULL; 16];
        self.data.code_offset_list = Vec::new();
        self.data.code_byte_offset_list = Vec::new();
        self.data.jump_indirect_list = Vec::new();
        self.p5_start_code_file();
        // EnumerateBodies[syms, RootBti, Body]: Body changes no body links, so
        // the bodies are listed first and then visited in the same order.
        let mut bodies = Vec::new();
        self.own.enumerate_bodies(ROOT_BTI, &mut |_, bti| { bodies.push(bti); false });
        for bti in bodies { self.p5drv_body(bti) }
        self.data.object_bytes = self.p5_end_code_file();
        self.p5_stk_reset();
        self.p5_var_final();
    }

    fn p5drv_body(&mut self, bti: BTIndex) {
        if self.own.bb_kind(bti) == body::CALLABLE && !self.own.bb_inline(bti)
            && self.own.bb_nesting(bti) != body::CATCH {
            self.p5drv_proc_body(bti);
        }
    }

    /// ProcBody: produces code for body.
    fn p5drv_proc_body(&mut self, bti: CBTIndex) {
        let entry_index = self.own.bb_entry_index(bti) as usize;
        self.p5.main_body = bti == ROOT_BTI;
        self.data.body_index = bti;
        self.data.text_index = self.own.bb_source_index(bti);
        self.p5.enable_level = 0;
        self.p5.tail_jump_ok = true;
        let mut body_node = 0;
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            body_node = self.own.bb_body_tree(bti);
            self.p5.curctxlvl = self.own.bb_level(bti);

            // set up input and output contexts
            let io = self.own.bb_io_type(bti);
            let (i, o) = self.own.transfer_types(io);
            self.p5.body_in_record = i;
            self.p5.body_out_record = o;

            let fs = self.own.bb_frame_size(bti);
            self.p5.first_temp = fs;
            self.p5.tempstart = fs;
            self.p5.framesz = fs;
            let si = self.own.bb_source_index(bti);
            self.p5.body_file_index = si;
            self.p5.fileindex = si;

            // init the code stream and put down bracketing labels
            self.p5.body_ret_label = self.p5_label_alloc();
            self.p5.body_com_ret_label = self.p5_label_alloc();
            let il = self.p5.initial_label[entry_index];
            self.p5.codeptr = il;
            self.p5.code_start = il;
            self.p5_out_source(si);

            // init data for creating temporaries
            let tc = self.p5.tempcontext;
            let lvl = self.p5.curctxlvl;
            self.own.set_ctx_level(tc, lvl);

            // tuck parameters away into the frame
            if self.p5_stk_depth() != 0 { self.p5_stack_not_empty_at_statement() }
            if self.own.bb_nesting(bti) == body::INNER {
                let fo = self.own.bb_frame_offset(bti);
                self.p5_out1(fop::qLKB, fo.wrapping_sub(LOCALBASE));
            }
            self.p5.body_recur_label = self.p5_create_label();
            self.p5_stk_on();
            let (ir, mb) = (self.p5.body_in_record, self.p5.main_body);
            self.p5drv_spop_in_vals(ir, false, mb);
            self.p5_purge_pend_temp_list();

            // do string literals
            if self.p5.main_body {
                let g = self.data.global_frame_size;
                self.data.global_frame_size = self.p5_process_global_strings(g);
            }
            let (ts, th) = (self.p5.tempstart, self.own.bb_thread(bti));
            let ts = self.p5_process_local_strings(ts, th);
            self.p5.first_temp = ts;
            self.p5.tempstart = ts;
            let fs = self.p5.framesz.max(self.p5.tempstart);
            self.p5.framesz = fs;
            self.own.set_bb_frame_size(bti, fs);

            // do initialization code and main body
            if self.p5.main_body && self.data.stopping {
                self.p5_out1(fop::qLA, 0);
                self.p5_out1(fop::qSG, GLOBALBASE);
            }
            if self.own.bb_entry(bti) {
                let s4 = self.own.son(body_node, 4);
                self.p5drv_set_lock(s4);
            } else { self.p5.drv.m_lock = TREE_NULL }

            // generate code for declaration initializations and statements
            let s2 = self.own.son(body_node, 2);
            let s2 = self.p5_statement_tree(s2);
            self.own.set_son(body_node, 2, s2);
            let s3 = self.own.son(body_node, 3);
            let s3 = self.p5_statement_tree(s3);
            self.own.set_son(body_node, 3, s3);
            self.own.set_son(body_node, 1, TREE_NULL);
            if self.p5_stk_depth() != 0 { self.p5_stack_not_empty_at_statement() }

            // push the return values onto the stack
            let monitored = self.p5.drv.m_lock != TREE_NULL;
            self.p5drv_insert_ret_labels(monitored);
            self.p5_stk_reset();
            if self.p5.main_body && self.data.stopping {
                self.p5_out1(fop::qLI, 0);
                self.p5_out1(fop::qSG, GLOBALBASE);
            }
            self.p5_stk_off();
            self.p5_out0(fop::qRET);
            self.p5_purge_pend_temp_list();

            // write frame size into bodyitem
            let fs = self.p5.framesz;
            self.own.set_bb_frame_size(bti, fs);

            // fixup jumps
            if self.data.n_errors == 0 {
                let cs = self.p5.code_start;
                self.p5_fixup(cs, entry_index as u32);
            }
        }

        // output the object code
        self.own.free_node(body_node);
        if self.data.n_errors == 0 {
            let cs = self.p5.code_start;
            self.p5_out_binary(bti, cs);
        } else {
            let mut c = self.p5.code_start;
            while c != CC_NULL {
                let next = self.cc_flink(c);
                self.p5_delete_cell(c);
                c = next;
            }
        }
    }

    fn p5drv_ssubst(&mut self, node: TreeIndex) -> u32 {
        let save_ret_e = self.p5.inline_ret_error_label;
        let save_ret_el = self.p5.inline_ret_error_list_label;
        let mut around = LABEL_CC_NULL;
        let s1 = self.own.son(node, 1);
        let t_sei = self.p5_operand_type(s1);
        fn jump_around(c: &mut Compiler, around: &mut LabelCCIndex) {
            if *around != LABEL_CC_NULL { return }
            *around = c.p5_label_alloc();
            c.p5_out_jump(jt::JUMP, *around);
        }

        let ss = self.p5_push_statement_state();
        self.p5.inline_ret_error_label = self.p5_label_alloc();
        self.p5.inline_ret_error_list_label = self.p5_label_alloc();
        self.p5.body_out_record = self.own.transfer_types(t_sei).1;
        let s2 = self.own.son(node, 2);
        let s2 = self.p5_statement_tree(s2);
        self.own.set_son(node, 2, s2);
        if self.p5_stk_depth() != 0 { self.p5_stack_not_empty_at_statement() }
        self.p5drv_insert_ret_labels(false); // if entry procedure, lock already dealt with
        self.p5_stk_reset();
        if self.cc_jumplist(self.p5.inline_ret_error_label) != CC_NULL {
            jump_around(self, &mut around);
            let l = self.p5.inline_ret_error_label;
            self.p5_insert_label(l);
            self.p5_out1(fop::qKFCB, sdd::S_ERROR);
        }
        if self.cc_jumplist(self.p5.inline_ret_error_list_label) != CC_NULL {
            jump_around(self, &mut around);
            let l = self.p5.inline_ret_error_list_label;
            self.p5_insert_label(l);
            self.p5_out1(fop::qKFCB, sdd::S_ERROR_LIST);
        }
        if around != LABEL_CC_NULL { self.p5_insert_label(around) }
        let n_rets = self.p5_words_for_sei(self.p5.body_out_record);
        self.p5_pop_statement_state(&ss);
        // saveRetE, saveRetEL: Mesa declares them and never puts them back.
        let _ = (save_ret_e, save_ret_el);
        n_rets
    }

    fn p5drv_insert_ret_labels(&mut self, monitored: bool) {
        if self.p5.body_com_ret_label != LABEL_CC_NULL {
            let l = self.p5.body_com_ret_label;
            self.p5_insert_label(l);
            if monitored { self.p5_release_lock() }
            if self.cc_jumplist(self.p5.body_com_ret_label) != JUMP_CC_NULL { self.p5drv_push_ret_vals() }
            let l = self.p5.body_ret_label;
            self.p5_insert_label(l);
            self.p5.body_com_ret_label = LABEL_CC_NULL;
            self.p5.body_ret_label = LABEL_CC_NULL;
        }
    }

    pub fn p5_subst(&mut self, node: TreeIndex) { self.p5drv_ssubst(node); }

    pub fn p5_subst_exp(&mut self, node: TreeIndex) -> Lexeme {
        let n_rets = self.p5drv_ssubst(node);
        self.p5_pret_lex(n_rets, node, false)
    }

    pub fn p5_pop_in_vals(&mut self, irecord: RecordSEIndex, isenable: bool) {
        self.p5drv_spop_in_vals(irecord, isenable, false)
    }

    fn p5drv_spop_in_vals(&mut self, irecord: RecordSEIndex, isenable: bool, start_params: bool) {
        let mp = if start_params { MAX_PARMS_IN_STACK - 1 } else { MAX_PARMS_IN_STACK };
        let mut np = 0;
        if irecord == CSE_NULL { return }
        let n_parms = self.p5_words_for_sei(irecord);
        if isenable { self.p5_out1(fop::qLL, catchf::MSG_OFFSET) }
        if n_parms == 0 {
            if isenable { self.p5_stk_pop(1) }
            return;
        }
        let fc = self.own.rec_field_ctx(irecord);
        let mut sei = self.p5_next_var(self.own.ctx_se_list(fc));
        while sei != ISE_NULL {
            self.own.push_se(sei);
            self.own.push_tree(TREE_NULL);
            self.own.push_node(nn::ASSIGN, 2);
            np += 1;
            sei = self.p5_next_var(self.own.next_se(sei));
        }
        self.own.push_list(np);
        let t = self.own.make_node(nn::EXLIST, 1);

        let r = if n_parms > mp || isenable {
            if !isenable { self.p5_stk_incr(1) }
            self.p5_tos_addr_lex(n_parms, false).bdo()
        } else {
            self.p5_stk_incr(n_parms);
            let l = self.p5_tos_lex(n_parms);
            self.p5_var_for_lex(l)
        };
        self.p5_extract_from(t, irecord, r, n_parms > mp && !isenable);
        self.own.free_tree(t);
    }

    /// PushRetVals: pushes the return vals from a body onto the stack.
    fn p5drv_push_ret_vals(&mut self) {
        let mut np = 0;
        if self.p5.body_out_record == CSE_NULL { return }
        let bor = self.p5.body_out_record;
        let _n_ret_vals = self.p5_words_for_sei(bor);
        let fc = self.own.rec_field_ctx(bor);
        let mut sei = self.own.ctx_se_list(fc);
        while sei != ISE_NULL {
            self.own.push_se(sei);
            np += 1;
            sei = self.p5_next_var(self.own.next_se(sei));
        }
        let t = self.own.make_list(np);
        self.p5_build_arg_record(t, bor, false, false);
        self.own.free_tree(t);
    }

    fn p5drv_set_lock(&mut self, lock: Link) {
        let retry_entry = self.p5_create_label();
        self.p5.drv.m_lock = lock;
        let l = self.p5_exp(lock);
        let r = self.p5_var_for_lex(l);
        self.p5.drv.long_lock = self.p5_load_address(r, false);
        if !self.p5.drv.long_lock { self.p5_out0(fop::qLP) }
        self.p5_out0(fop::qME);
        self.p5_out1(fop::qLI, 0);
        self.p5_out_jump(jt::JUMP_E, retry_entry);
    }

    pub fn p5_release_lock(&mut self) {
        self.p5_stk_dump();
        let ml = self.p5.drv.m_lock;
        let l = self.p5_exp(ml);
        let r = self.p5_var_for_lex(l);
        self.p5_load_address(r, false);
        if !self.p5.drv.long_lock { self.p5_out0(fop::qLP) }
        self.p5_out0(fop::qMX);
    }

    /// SReturn: generate code for RETURN and RESUME.
    fn p5drv_sreturn(&mut self, node: TreeIndex, is_resume: bool) {
        let s1 = self.own.son(node, 1);
        if !is_resume && self.p5drv_common_ret(s1) {
            let l = self.p5.body_com_ret_label;
            self.p5_out_jump(jt::JUMP, l);
            return;
        }

        let mut monitored = !is_resume && self.own.tn_attr1(node);
        if monitored && self.own.tn_attr2(node) {
            self.p5_release_lock();
            monitored = false;
        }
        let r_sei = if is_resume { self.p5.catchoutrecord } else { self.p5.body_out_record };
        let n_ret_vals = if self.own.tn_attr3(node) {
            self.p5_push_arg_record(s1, r_sei, is_resume, false)
        } else {
            self.p5_build_arg_record(s1, r_sei, is_resume, false)
        };
        let n_stack = if n_ret_vals > MAX_PARMS_IN_STACK || is_resume && n_ret_vals > MAX_PARMS_IN_STACK - 1 { 1 }
            else { n_ret_vals };

        if monitored {
            self.p5_stk_dump();
            self.p5_release_lock();
        }
        if n_stack != 0 {
            let s = self.p5_stk_top(n_stack);
            self.p5_stk_load(s, n_stack);
            self.p5_stk_decr(n_stack); // remove from model
        }
        if is_resume {
            self.p5_push_lit_val(catchf::RESUME);
            self.p5_stk_decr(1);
            self.p5_out0(fop::qRET);
            self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        } else {
            let l = self.p5.body_ret_label;
            self.p5_out_jump(jt::JUMP, l);
        }
    }

    pub fn p5_result(&mut self, node: TreeIndex) { self.p5_return(node) }

    /// Return: produce code for RETURN.
    pub fn p5_return(&mut self, node: TreeIndex) {
        self.p5_with_hf(Hf::Reject, |c| c.p5drv_sreturn(node, false));
    }

    /// Resume: produce code for RESUME.
    pub fn p5_resume(&mut self, node: TreeIndex) {
        self.p5_with_hf(Hf::Reject, |c| c.p5drv_sreturn(node, true));
    }

    /// CommonRet: test if the returns list duplicates the returns declaration.
    fn p5drv_common_ret(&mut self, t: Link) -> bool {
        let mut common = true;
        if t == TREE_NULL { return common }
        let mut sei;
        if self.p5.body_out_record != CSE_NULL {
            let fc = self.own.rec_field_ctx(self.p5.body_out_record);
            sei = self.p5_next_var(self.own.ctx_se_list(fc));
        } else { return false }
        self.search_list(t, &mut |c, t| {
            match t.kind() {
                L::Symbol(index) => common = sei == index,
                L::Lit(_) | L::Str(_) | L::Subtree(_) => common = false,
                _ => {}
            }
            if sei != ISE_NULL { sei = c.p5_next_var(c.own.next_se(sei)) }
            !common
        });
        common
    }

    pub fn p5_lock(&mut self, node: TreeIndex) {
        let save_lock = self.p5.drv.m_lock;
        let save_long_lock = self.p5.drv.long_lock;
        let s2 = self.own.son(node, 2);
        self.p5drv_set_lock(s2);
        let s1 = self.own.son(node, 1);
        let s1 = self.p5_statement_tree(s1);
        self.own.set_son(node, 1, s1);
        self.p5drv_insert_ret_labels(true); // we are in an INLINE procedure
        self.p5.drv.m_lock = save_lock;
        self.p5.drv.long_lock = save_long_lock;
    }
}
