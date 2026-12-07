//! Calls: procedure, signal and error calls, START/RESTART/STOP, process
//! operations (FORK, JOIN, WAIT), argument records, return records and
//! zone operations.

use super::*;
use super::opparams::p5_inst_length;
use super::sdd;
use crate::mesac::log::ec;
use crate::mesac::symops::BitAddress;
use crate::mesac::L;

/// PrincOps.AVHeapSize.
const AV_HEAP_SIZE: u32 = 0o40;
/// PrincOps.returnOffset.
const RETURN_OFFSET: u32 = 3;
/// SIZE[PrincOps.ControlLink].
const SIZE_CONTROL_LINK: u32 = 2;

impl Compiler {
    /// son[3] of a call node if it has more than two sons, else Tree.Null.
    fn p5ca_catch_son(&self, node: TreeIndex) -> Link {
        if self.own.tn_n_sons(node) > 2 { self.own.son(node, 3) } else { TREE_NULL }
    }

    pub fn p5_sys_error(&mut self) {
        self.p5_stk_dump();
        self.p5_stk_mark();
        self.p5_sys_call(sdd::S_UNNAMED_ERROR);
        self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
    }

    pub fn p5_sys_err_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5_words_for_sei(self.own.tn_info(node));
        self.p5_stk_dump();
        self.p5_stk_mark();
        self.p5_sys_call(sdd::S_UNNAMED_ERROR);
        self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        self.p5_pret_lex(nrets, node, true)
    }

    /// Create: generate code for NEW (of a program).
    pub fn p5_create(&mut self, node: TreeIndex) -> Lexeme {
        self.p5_stk_dump();
        self.p5_stk_mark();
        if self.own.tn_attr1(node) {
            let s1 = self.own.son(node, 1);
            let short = self.p5_words_for_operand(s1) == 1;
            self.p5_push_rhs(s1);
            if short { self.p5_out0(fop::qLP) }
        } else { self.p5_out1(fop::qLGA, 0) }
        self.p5_sys_call(sdd::S_COPY);
        let c = self.p5ca_catch_son(node);
        self.p5_call_catch(c);
        self.p5_stk_incr(2);
        self.p5_tos_lex(2)
    }

    fn p5ca_sstart(&mut self, node: TreeIndex) -> u32 {
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        self.p5_stk_dump();
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        let ab = self.own.tn_attr1(node);
        self.p5ca_push_parms(ab, s2, ptsei, true, true);
        self.p5_push_rhs(s1);
        self.p5_sys_call(sdd::S_START);
        let c = self.p5ca_catch_son(node);
        self.p5_call_catch(c);
        self.p5_words_for_sei(self.own.transfer_types(ptsei).1)
    }

    pub fn p5_start(&mut self, node: TreeIndex) { self.p5ca_sstart(node); }

    pub fn p5_start_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5ca_sstart(node);
        self.p5_pret_lex(nrets, node, false)
    }

    pub fn p5_restart(&mut self, node: TreeIndex) {
        self.p5_stk_dump();
        self.p5_stk_mark();
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        self.p5_sys_call(sdd::S_RESTART);
        let c = self.p5ca_catch_son(node);
        self.p5_call_catch(c);
    }

    pub fn p5_stop(&mut self, _node: TreeIndex) {
        if !self.data.stopping { self.p5_code_pass_inconsistency() }
        self.p5_out1(fop::qLA, 0);
        self.p5_out1(fop::qROB, RETURN_OFFSET);
        self.p5_out1(fop::qLI, 0);
        self.p5_out0(fop::qSFC);
    }

    pub fn p5_call_catch(&mut self, t: Link) {
        if t != TREE_NULL {
            let n = self.own.get_node(t);
            self.p5_catch_phrase(n);
        }
    }

    /// SCall: generates code for procedure call statement.
    fn p5ca_scall(&mut self, node: TreeIndex) -> u32 {
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        let portcall = self.own.xfer_mode(ptsei) == xm::PORT;
        let computedtarget;
        let mut sei = ISE_NULL;
        let inline_call;
        match s1.kind() {
            L::Symbol(index) => {
                sei = index;
                inline_call = self.own.id_constant(sei) && self.own.id_extended(sei);
                computedtarget = false;
            }
            _ => { inline_call = false; computedtarget = true }
        }
        if !inline_call { self.p5_stk_dump() }
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        let ab = self.own.tn_attr1(node);
        self.p5ca_push_parms(ab, s2, ptsei, false, !portcall);
        if inline_call {
            let inline_tree = self.own.find_extension(sei).1;
            self.p5_stk_delete_to_mark();
            let it1 = self.own.nth_son(inline_tree, 1);
            self.scan_list(it1, &mut |c, t| c.p5ca_code_inline(t));
        } else if computedtarget {
            if portcall {
                let l = self.p5_exp(s1);
                let r = self.p5_var_for_lex(l);
                self.p5_load_address(r, false);
                self.p5_out1(fop::qLI, 0);
                self.p5_stk_delete_to_mark();
                self.p5_stk_incr(2);
                self.p5_out0(fop::qPO);
                self.p5_out0(fop::qPI);
            } else {
                self.p5_push_rhs(s1);
                self.p5_stk_delete_to_mark();
                self.p5_stk_incr(2);
                self.p5_out0(fop::qSFC);
            }
        } else {
            // assert that loading pdesc won't dump stack and that it won't
            // need more than two words to load a symbol, the worst case being
            // up level addressing of the indirect word of an uncle
            self.p5_stk_delete_to_mark();
            if self.own.id_constant(sei) {
                let bti = self.own.id_info(sei);
                if bti == self.data.body_index { self.p5_out0(fop::qSELFC) }
                else if bti != CBT_NULL && self.own.bb_nesting(bti) == body::OUTER {
                    let l = self.p5.initial_label[self.own.bb_entry_index(bti) as usize];
                    self.p5_out_local_call(l);
                } else {
                    self.p5_push_lex(Lexeme::Se(sei));
                    self.p5_out0(fop::qSFC);
                }
            } else if portcall {
                let r = self.p5_var_for_lex(Lexeme::Se(sei));
                self.p5_load_address(r, false);
                self.p5_out1(fop::qLI, 0);
                self.p5_out0(fop::qPO);
                self.p5_out0(fop::qPI);
            } else if self.own.id_link_space(sei) {
                let a = BitAddress::from_unspec(self.own.id_value(sei));
                self.p5_out1(fop::qEFC, a.wd / 2);
            } else {
                self.p5_push_lex(Lexeme::Se(sei));
                self.p5_out0(fop::qSFC);
            }
        }
        let nrets = self.p5_words_for_sei(self.own.transfer_types(ptsei).1);
        if inline_call {
            if self.own.tn_n_sons(node) > 2 {
                let n3 = self.own.get_node(self.own.son(node, 3));
                self.p5_catch_phrase(n3);
            }
        } else {
            let c = self.p5ca_catch_son(node);
            self.p5_call_catch(c);
        }
        nrets
    }

    pub fn p5_construct_on_stack(&mut self, maint: Link, rcsei: RecordSEIndex) {
        let mut maint = maint;
        let ctx = self.own.rec_field_ctx(rcsei);
        let mut sei = ISE_NULL;
        let mut first_arg = true;

        fn do_safen(c: &mut Compiler, t: Link, first_arg: &mut bool) -> Link {
            let skip_safen = *first_arg;
            *first_arg = false;
            let mut v = t; // the normal case
            if let L::Subtree(node) = t.kind() {
                match c.own.tn_name(node) {
                    nn::SAFEN => if skip_safen {
                        // this dies horribly if there is only a single
                        // parameter, i.e., no list node, since the call node
                        // then contains a pointer to the safen which we free.
                        // Therefore, we test below for safen.
                        v = c.own.son(node, 1);
                        c.own.set_son(node, 1, TREE_NULL);
                        c.own.free_node(node);
                    } else {
                        let s1 = c.own.son(node, 1);
                        let l = c.p5_exp(s1);
                        let r = c.p5_var_for_lex(l);
                        let sei = c.p5_copy_to_temp(r, ISE_NULL).1;
                        let it = c.own.tn_info(node);
                        c.own.set_id_type(sei, it);
                        c.own.free_node(node);
                        v = Link::symbol(sei);
                    },
                    nn::CAST | nn::PAD => {
                        let s1 = c.own.son(node, 1);
                        let s1 = do_safen(c, s1, first_arg);
                        c.own.set_son(node, 1, s1);
                    }
                    _ => {} // dont unroll nested constructors
                }
            }
            v
        }

        match self.own.op_name(maint) {
            nn::LIST => {
                maint = self.update_list(maint, &mut |c, t| do_safen(c, t, &mut first_arg));
                sei = self.own.first_ctx_se(ctx);
                self.scan_list(maint, &mut |c, t| {
                    // LoadOne
                    if t == TREE_NULL {
                        let n = c.own.words_for_type(c.own.id_type(sei));
                        for _ in 0..n { c.p5_out1(fop::qLI, 0) }
                    } else if c.own.op_name(t) == nn::PAD {
                        let t1 = c.own.nth_son(t, 1);
                        let delta = c.p5_bits_for_type(c.own.id_type(sei)).wrapping_sub(c.p5_bits_for_operand(t1)) & 0xFFFF;
                        c.p5_push_rhs(t1);
                        if delta % WORD_LENGTH != 0 { panic!("ConstructOnStack: pad") }
                        for _ in 0..delta / WORD_LENGTH { c.p5_out1(fop::qLI, 0) }
                    } else { c.p5_push_rhs(t) }
                    sei = c.p5_next_var(c.own.next_se(sei));
                });
            }
            nn::SAFEN => { let s = self.own.nth_son(maint, 1); self.p5_push_rhs(s) }
            _ => self.p5_push_rhs(maint),
        }
    }

    /// SSigErr: generates code for signal/error.
    fn p5ca_ssig_err(&mut self, node: TreeIndex, error: bool) -> u32 {
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        const SYS_FN: [[u32; 2]; 2] = [
            [sdd::S_SIGNAL, sdd::S_SIGNAL_LIST],
            [sdd::S_ERROR, sdd::S_ERROR_LIST]];
        self.p5_stk_dump();
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        let ab = self.own.tn_attr1(node);
        let nparms = self.p5ca_push_parms(ab, s2, ptsei, true, true);
        if s1 == TREE_NULL { self.p5_push_lit_val(0xFFFF) } else { self.p5_push_rhs(s1) }
        self.p5_sys_call(SYS_FN[error as usize][(nparms > MAX_PARMS_IN_STACK - 1) as usize]);
        let nrets = self.p5_words_for_sei(self.own.transfer_types(ptsei).1);
        let c = self.p5ca_catch_son(node);
        self.p5_call_catch(c);
        nrets
    }

    /// RetWithError: generates code for RETURN WITH error.
    pub fn p5_ret_with_error(&mut self, node: TreeIndex) {
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        let mut monitored = self.own.tn_attr1(node);
        if monitored && self.own.tn_attr2(node) {
            self.p5_release_lock();
            monitored = false;
        }
        self.p5_stk_dump();
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        let nparms = self.p5ca_push_parms(false, s2, ptsei, true, false);
        if monitored {
            self.p5_stk_dump();
            self.p5_release_lock();
            if nparms != 0 {
                let s = self.p5_stk_top(nparms);
                self.p5_stk_load(s, nparms);
            }
        }
        if s1 == TREE_NULL { self.p5_push_lit_val(0xFFFF) } else { self.p5_push_rhs(s1) }
        if self.own.tn_attr3(node) {
            // inline expanded
            self.p5_stk_delete_to_mark();
            let l = if nparms > MAX_PARMS_IN_STACK - 1 { self.p5.inline_ret_error_list_label }
                else { self.p5.inline_ret_error_label };
            self.p5_out_jump(jt::JUMP, l);
        } else {
            self.p5_sys_call(if nparms > MAX_PARMS_IN_STACK - 1 { sdd::S_RETURN_ERROR_LIST } else { sdd::S_RETURN_ERROR });
        }
        self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
    }

    fn p5ca_code_inline(&mut self, t: Link) {
        let mut op_byte = [0u32; 7];
        let mut i_length = 0usize;
        self.scan_list(t, &mut |c, t| {
            // PickUpByte
            if i_length < 7 {
                op_byte[i_length] = match t.kind() {
                    L::Symbol(index) => c.own.id_value(index) as u32,
                    _ => c.p5_tree_literal_value(t),
                };
                i_length += 1;
            } else { c.log_error(ec::INST_LENGTH) }
        });
        if i_length == 0 { return }
        let t_length = p5_inst_length(op_byte[0] & 0xFF);
        if t_length != 0 && i_length as u32 != t_length { self.log_warning(ec::INST_LENGTH) }
        let c = self.p5_alloc_code_cc_item(i_length as u32 - 1);
        self.set_cc_realinst(c, true);
        self.set_cc_inst(c, op_byte[0] & 0xFF);
        self.set_cc_isize(c, i_length as u32);
        for i in 1..i_length { self.set_cc_param(c, i as u32, op_byte[i]) }
    }

    fn p5ca_push_parms(&mut self, args_built: bool, t: Link, ptsei: CSEIndex, save_one: bool, ref_safe: bool) -> u32 {
        let rsei = self.own.transfer_types(ptsei).0;
        if args_built { self.p5_push_arg_record(t, rsei, save_one, ref_safe) }
        else { self.p5_build_arg_record(t, rsei, save_one, ref_safe) }
    }

    pub fn p5_build_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 {
        let nparms = if rsei == SE_NULL { 0 } else { self.p5_words_for_sei(rsei) };
        if nparms > MAX_PARMS_IN_STACK || (sigerr && nparms > MAX_PARMS_IN_STACK - 1) {
            if !ref_safe && self.own.rec_ref_field(rsei) { self.log_warning(ec::UNSAFE_ARGS) }
            let res = self.own.bb_resident(self.data.body_index);
            self.p5_transfer_construct(nparms, res, t, rsei);
        } else if nparms != 0 { self.p5_construct_on_stack(t, rsei) }
        nparms
    }

    pub fn p5_push_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 {
        let nparms = if rsei == SE_NULL { 0 } else { self.p5_words_for_sei(rsei) };
        let off_stack = nparms > MAX_PARMS_IN_STACK || (sigerr && nparms > MAX_PARMS_IN_STACK - 1);
        if t != TREE_NULL {
            let (l, h) = self.p5_with_hf(Hf::OffStack { t, off_stack, frame_exists: false }, |c| c.p5_exp(t));
            let frame_exists = matches!(h, Hf::OffStack { frame_exists: true, .. });
            if frame_exists { self.p5_release_lex(l) }
            else if off_stack {
                let source = self.p5_var_for_lex(l);
                let mut fs = self.p5_compute_frame_size(nparms);
                if self.own.bb_resident(self.data.body_index) { fs += AV_HEAP_SIZE }
                if !ref_safe && self.own.rec_ref_field(rsei) { self.log_warning(ec::UNSAFE_ARGS) }
                self.p5_push_lit_val(fs);
                self.p5_out0(fop::qAF);
                let temp = self.p5_stk_temp_store(1);
                let dest = self.p5_gen_var_item(vt::BO);
                let mut offset = VarComponent::new(vs::FRAME);
                offset.w_size = nparms;
                self.p5vu_set_header(dest, vt::BO);
                self.set_vi_base(dest, temp);
                self.set_vi_offset(dest, offset);
                self.p5_var_var_assign(dest, source, false);
                self.p5_load_component(temp);
            } else { self.p5_push_lex(l) }
        }
        nparms
    }

    pub fn p5_call(&mut self, node: TreeIndex) { self.p5ca_scall(node); }

    pub fn p5_sig_err(&mut self, node: TreeIndex) {
        let error = self.own.tn_name(node) == nn::ERROR;
        self.p5ca_ssig_err(node, error);
        if error { self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL) }
    }

    pub fn p5_call_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5ca_scall(node);
        self.p5_pret_lex(nrets, node, false)
    }

    /// IndirectReturnRecord: also called by SubstExp.
    pub fn p5_indirect_return_record(&mut self, node: TreeIndex, nrets: u32) -> Lexeme {
        let (logged, mut hlex) = self.p5_log_heap_free(Link::subtree(node));
        if !logged {
            let tlex = self.p5_gen_temp_lex(1);
            self.p5_s_assign(tlex.sei());
            self.p5_out0(fop::qREC);
            hlex = self.p5_gen_temp_lex(nrets);
            self.p5_push_lit_val(nrets);
            let r = self.p5_var_for_lex(hlex);
            self.p5_load_address(r, false);
            self.p5_out0(fop::qBLT);
            self.p5_push_lex(tlex);
            self.p5_out0(fop::qFF);
            return hlex;
        }
        if hlex != NULL_LEX {
            self.p5_s_assign(hlex.sei());
            self.p5_push_lex(hlex); // will become PUSH, helps stack model
        }
        self.p5_tos_addr_lex(nrets, false)
    }

    pub fn p5_sig_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5ca_ssig_err(node, false);
        self.p5_pret_lex(nrets, node, true)
    }

    pub fn p5_err_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5_words_for_sei(self.own.tn_info(node));
        self.p5ca_ssig_err(node, true);
        self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        self.p5_pret_lex(nrets, node, true)
    }

    /// SysCall: puts out call via system transfer vector.
    pub fn p5_sys_call(&mut self, alpha: Byte) {
        self.p5_stk_delete_to_mark();
        self.p5_out1(fop::qKFCB, alpha);
    }

    pub fn p5_sys_call_n(&mut self, alpha: Byte, n: u32) {
        self.p5_stk_delete_to_mark();
        self.p5_out1(fop::qKFCB, alpha);
        self.p5_stk_incr(n);
    }

    pub fn p5_wait(&mut self, node: TreeIndex) {
        let load = |c: &mut Compiler, n: u32| {
            let s = c.own.son(node, n);
            let l = c.p5_exp(s);
            let r = c.p5_var_for_lex(l);
            if !c.p5_load_address(r, false) { c.p5_out0(fop::qLP) }
        };
        load(self, 1);
        load(self, 2);
        self.p5_out0(fop::qDDUP);
        self.p5_out1(fop::qRL, 1);
        self.p5_out0(fop::qMW);
        let retry = self.p5_create_label();
        load(self, 1);
        load(self, 2);
        self.p5_out0(fop::qMR);
        let c = self.p5ca_catch_son(node);
        self.p5_call_catch(c);
        self.p5_out1(fop::qLI, 0);
        self.p5_out_jump(jt::JUMP_E, retry);
    }

    pub fn p5_fork_exp(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        self.p5_stk_dump();
        self.p5_stk_mark();
        let s2 = self.own.son(node, 2);
        self.p5ca_push_parms(false, s2, ptsei, false, false);
        self.p5_push_rhs(s1);
        self.p5_sys_call(sdd::S_FORK);
        if self.own.tn_n_sons(node) > 2 {
            let s3 = self.own.son(node, 3);
            self.p5_call_catch(s3);
        }
        self.p5_stk_incr(1);
        self.p5_tos_lex(1)
    }

    pub fn p5_sjoin(&mut self, node: TreeIndex) -> u32 {
        let localcatch = self.own.tn_n_sons(node) > 2;
        let mut cbti = CBT_NULL;
        let s1 = self.own.son(node, 1);
        let ptsei = self.p5_operand_type(s1);
        self.p5_stk_dump();
        self.p5_stk_mark();
        self.p5_push_rhs(s1);
        self.p5_sys_call(sdd::S_JOIN);
        if localcatch {
            let n3 = self.own.get_node(self.own.son(node, 3));
            cbti = self.own.tn_info(n3);
            self.p5_catch_phrase(n3);
        }
        self.p5_stk_incr(SIZE_CONTROL_LINK);
        self.p5_out0(fop::qSFC);
        if localcatch {
            let ci = self.own.bb_catch_index(cbti);
            self.p5_out1(fop::qCATCH, ci);
        }
        self.p5_words_for_sei(self.own.transfer_types(ptsei).1)
    }

    pub fn p5_join_exp(&mut self, node: TreeIndex) -> Lexeme {
        let nrets = self.p5_sjoin(node);
        self.p5_pret_lex(nrets, node, false)
    }

    pub fn p5_join(&mut self, node: TreeIndex) { self.p5_sjoin(node); }

    pub fn p5_unlock(&mut self, node: TreeIndex) {
        let mlock = self.own.son(node, 1);
        if mlock != TREE_NULL {
            let l = self.p5_exp(mlock);
            let r = self.p5_var_for_lex(l);
            let long = self.p5_load_address(r, false);
            if !long { self.p5_out0(fop::qLP) }
            self.p5_out0(fop::qMX);
        }
    }

    pub fn p5_pret_lex(&mut self, nrets: u32, node: TreeIndex, sig: bool) -> Lexeme {
        if nrets > MAX_PARMS_IN_STACK || (sig && nrets > MAX_PARMS_IN_STACK - 1) {
            self.p5_stk_incr(1);
            self.p5_indirect_return_record(node, nrets)
        } else {
            self.p5_stk_incr(nrets);
            self.p5_tos_lex(nrets)
        }
    }

    pub fn p5_free(&mut self, node: TreeIndex) {
        let counted_var = self.own.tn_attr1(node);
        let counted = self.own.tn_attr3(node);
        let zone_link = self.own.son(node, 1);
        let var_link = self.own.son(node, 2);
        let catch_link = if self.own.tn_n_sons(node) > 3 { self.own.son(node, 4) } else { TREE_NULL };
        let l = self.p5_exp(var_link);
        let r = self.p5_var_for_lex(l);
        if counted { self.p5_cnt_free(r, counted_var, zone_link, catch_link) }
        else {
            let p_length = self.p5_words_for_operand(var_link);
            let mut cv = VarComponent::new(vs::CONST);
            cv.w_size = p_length;
            cv.d1 = 0;
            cv.d2 = 0;
            let c0 = self.p5_o_var_item(cv);
            let long = self.own.tn_attr2(node);
            let bor = self.p5_make_bo(r);
            let b = self.vi_base(bor);
            let b = self.p5_easily_loadable(b, md::LOAD);
            self.set_vi_base(bor, b);
            let rr = self.p5_copy_var_item(bor);
            self.p5_zone_op(zone_link, 1, &mut |c| {
                // PushVar
                c.p5_load_var(bor);
                c.p5_var_var_assign(rr, c0, false);
            }, catch_link, long);
        }
    }

    pub fn p5_zone_op(&mut self, zone: Link, index: u32, push_arg: &mut dyn FnMut(&mut Compiler), catch: Link, long: bool) {
        let offset = index * SIZE_CONTROL_LINK;
        let l = self.p5_exp(zone);
        let z = self.p5_var_for_lex(l);
        let (z, z_copy) = self.p5_reusable_copies(z, md::LOAD, false, false);
        self.p5_stk_dump();
        self.p5_stk_mark();
        self.p5_load_var(z);
        push_arg(self);
        self.p5_load_var(z_copy);
        if long {
            self.p5_out1(fop::qRDL, 0);
            self.p5_out1(fop::qRDL, offset);
        } else {
            self.p5_out1(fop::qR, 0);
            self.p5_out1(fop::qRD, offset);
        }
        self.p5_stk_delete_to_mark();
        self.p5_stk_incr(SIZE_CONTROL_LINK);
        self.p5_out0(fop::qSFC);
        self.p5_call_catch(catch);
    }
}
