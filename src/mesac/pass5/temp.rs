//! Temp: temporaries in the frame, heap temporaries, statement state.

use super::*;
use crate::mesac::log::ec;
use crate::mesac::symops::BitAddress;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub pend_temp_list: ISEIndex,
    pub temp_list_pool: ISEIndex,
    pub heap_list: ISEIndex,
}

/// PrincOps.MaxFrameSize.
pub const MAX_FRAME_SIZE: u32 = 4092;

impl Compiler {
    /// TempInit: called at beginning of MODULE to init stack stuff.
    pub fn p5_temp_init(&mut self) {
        self.p5.tmp.pend_temp_list = ISE_NULL;
        self.p5.tmp.temp_list_pool = ISE_NULL;
        self.p5.tmp.heap_list = ISE_NULL;
        self.p5.tempcontext = self.own.new_ctx(LZ);
    }

    pub fn p5_push_temp_state(&mut self, newfs: u32) -> TempStateRecord {
        let p = TempStateRecord {
            pendtemplist: self.p5.tmp.pend_temp_list,
            templist: ISE_NULL,
            heaplist: self.p5.tmp.heap_list,
            tempctxlvl: self.own.ctx_level(self.p5.tempcontext),
            first_temp: self.p5.first_temp,
            tempstart: self.p5.tempstart,
            framesz: self.p5.framesz,
        };
        self.p5.tmp.pend_temp_list = ISE_NULL;
        self.p5.tmp.heap_list = ISE_NULL;
        let (tc, lvl) = (self.p5.tempcontext, self.p5.curctxlvl);
        self.own.set_ctx_level(tc, lvl);
        self.p5.first_temp = newfs;
        self.p5.tempstart = newfs;
        self.p5.framesz = newfs;
        p
    }

    pub fn p5_pop_temp_state(&mut self, p: &TempStateRecord) {
        self.p5_purge_pend_temp_list();
        self.p5.tmp.pend_temp_list = p.pendtemplist;
        self.p5.tmp.heap_list = p.heaplist;
        let tc = self.p5.tempcontext;
        self.own.set_ctx_level(tc, p.tempctxlvl);
        self.p5.tempstart = p.tempstart;
        self.p5.first_temp = p.first_temp;
        self.p5.framesz = p.framesz;
    }

    pub fn p5_push_statement_state(&mut self) -> StatementStateRecord {
        self.p5_stk_dump();
        let p = StatementStateRecord {
            ret_label: self.p5.body_ret_label,
            com_ret_label: self.p5.body_com_ret_label,
            out_record: self.p5.body_out_record,
            pendtemplist: self.p5.tmp.pend_temp_list,
            stk_ptr: self.p5_stk_new(),
            inline_file_index: self.p5.inline_file_index,
        };
        self.p5.body_ret_label = self.p5_label_alloc();
        self.p5.body_com_ret_label = self.p5_label_alloc();
        self.p5.tmp.pend_temp_list = ISE_NULL;
        self.p5.inline_file_index = self.p5.fileindex;
        p
    }

    pub fn p5_pop_statement_state(&mut self, p: &StatementStateRecord) {
        self.p5_purge_pend_temp_list();
        self.p5.body_ret_label = p.ret_label;
        self.p5.body_com_ret_label = p.com_ret_label;
        self.p5.tmp.pend_temp_list = p.pendtemplist;
        self.p5.body_out_record = p.out_record;
        let sp = p.stk_ptr;
        self.p5.inline_file_index = p.inline_file_index;
        self.p5_stk_prefix(sp);
    }

    pub fn p5_gen_temp_lex(&mut self, nwords: u32) -> Lexeme {
        let l = self.p5_create_temp_lex(self.p5.tempstart, nwords);
        self.p5_release_temp_lex(l);
        self.p5t_bump_temps(nwords);
        l
    }

    pub fn p5_gen_anon_lex(&mut self, nwords: u32) -> Lexeme {
        let l = self.p5_create_temp_lex(self.p5.tempstart, nwords);
        self.p5t_bump_temps(nwords);
        l
    }

    pub fn p5_gen_string_body_lex(&mut self, nchars: u32) -> Lexeme {
        let nwords = self.p5_words_for_string(nchars);
        if !self.p5.main_body { return self.p5_gen_anon_lex(nwords) }
        let l = self.p5_create_temp_lex(self.data.global_frame_size, nwords);
        let mc = self.data.main_ctx;
        self.own.set_id_ctx(l.sei(), mc);
        self.data.global_frame_size += nwords;
        if self.data.global_frame_size > MAX_FRAME_SIZE { self.log_error(ec::ADDRESS_OVERFLOW) }
        l
    }

    /// BumpTemps: updates tempstart (and framesz, if necessary).
    fn p5t_bump_temps(&mut self, n: u32) {
        self.p5.tempstart += n;
        self.p5.framesz = self.p5.tempstart.max(self.p5.framesz);
        if self.p5.framesz > MAX_FRAME_SIZE {
            let id = self.own.bb_id(self.data.body_index);
            self.log_error_sei(ec::ADDRESS_OVERFLOW, id);
        }
    }

    /// PurgePendTempList: after each statement the temp sei's are released.
    pub fn p5_purge_pend_temp_list(&mut self) {
        let mut sei = self.p5.tmp.pend_temp_list;
        while sei != ISE_NULL {
            let n_sei = self.own.next_se(sei);
            self.p5t_release_temp_sei(sei);
            sei = n_sei;
        }
        self.p5.tmp.pend_temp_list = ISE_NULL;
    }

    /// PurgeHeapList: after each statement the heap chunks are freed.
    pub fn p5_purge_heap_list(&mut self, oldheaplist: ISEIndex) {
        let mut sei = self.p5.tmp.heap_list;
        while sei != ISE_NULL {
            let n_sei = self.own.next_se(sei);
            self.p5_free_heap_lex(Lexeme::Se(sei));
            sei = n_sei;
        }
        self.p5.tmp.heap_list = oldheaplist;
    }

    pub fn p5_free_heap_lex(&mut self, l: Lexeme) {
        self.p5_push_lex(l);
        self.p5_out0(fop::qFF);
        self.p5t_release_temp_sei(l.sei());
    }

    pub fn p5_push_heap_list(&mut self) -> ISEIndex {
        let old = self.p5.tmp.heap_list;
        self.p5.tmp.heap_list = ISE_NULL;
        old
    }

    pub fn p5_gen_heap_lex(&mut self) -> Lexeme {
        let l = self.p5_gen_anon_lex(1);
        let hl = self.p5.tmp.heap_list;
        self.own.set_se_link(l.sei(), hl);
        self.p5.tmp.heap_list = l.sei();
        l
    }

    /// FreeTempSei: de-links a temp sei from its chain.
    pub fn p5_free_temp_sei(&mut self, sei: ISEIndex) {
        let pool = self.p5.tmp.temp_list_pool;
        self.own.set_se_link(sei, pool);
        self.p5.tmp.temp_list_pool = sei;
    }

    /// ReleaseTempSei: puts a temp sei on the templist.
    fn p5t_release_temp_sei(&mut self, sei: ISEIndex) {
        let a = BitAddress::from_unspec(self.own.id_value(sei));
        self.p5.tempstart = self.p5.tempstart.min(a.wd);
        self.p5_free_temp_sei(sei);
    }

    /// CreateTempLex: inits (if nec) a new temp sei cell.
    pub fn p5_create_temp_lex(&mut self, wdoffset: u32, nwords: u32) -> Lexeme {
        let sei;
        let tc = self.p5.tempcontext;
        if self.p5.tmp.temp_list_pool != ISE_NULL {
            sei = self.p5.tmp.temp_list_pool;
            self.p5.tmp.temp_list_pool = self.own.next_se(sei);
            self.own.set_id_ctx(sei, tc);
        } else {
            sei = self.own.make_ctx_se(HT_NULL, CTX_NULL);
            self.own.set_id_constant(sei, false);
            self.own.set_id_extended(sei, false);
            self.own.set_id_link_space(sei, false);
            self.own.set_id_immutable(sei, true);
            // Mesa's MakeCtxSe leaves `public` unspecified and Temp.mesa never
            // sets it, so a Xerox temp's public bit is whatever an earlier
            // compilation in the same compiler session left in that table page
            // (Alloc.Reset keeps the pages).  A fresh session's pages are zero.
            self.own.set_id_public(sei, false);
            self.own.set_id_ctx(sei, tc);
            self.own.set_id_type(sei, TYPE_ANY);
        }
        self.own.set_se_link(sei, ISE_NULL);
        self.own.set_id_value(sei, BitAddress { wd: wdoffset, bd: 0 }.to_unspec());
        self.own.set_id_info(sei, nwords * WORD_LENGTH5);
        Lexeme::Se(sei)
    }

    /// ReleaseTempLex: releases a cell of temporary storage.
    pub fn p5_release_temp_lex(&mut self, l: Lexeme) {
        if self.own.next_se(l.sei()) == ISE_NULL {
            let pl = self.p5.tmp.pend_temp_list;
            self.own.set_se_link(l.sei(), pl);
            self.p5.tmp.pend_temp_list = l.sei();
        }
    }
}
