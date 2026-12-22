//! The records of the code table (CodeDefs.codeType) and their accessors.
//!
//! Sizes are the Mesa records' (SIZE[code CCItem] = 3 + parameters, label 4,
//! jump 6, other 5; EnableItem 4; LabelInfoRecord 4; StackItem 4 (mark 3);
//! o VarItem 5, bo 9, bdo 13, ind 14; CJItem 2). Word 0 of every record
//! starts with `free` in bit 0 and a 14-bit index after it, as the chunk
//! allocator's header expects. The positions of the other fields follow the
//! Mesa layout rules (MSB first, fields never straddle a word, the last field
//! of a word widened to fill it); the table is private to pass 5.

use super::*;
use crate::mesac::alloc::CODE;

macro_rules! cfields {
    ($($get:ident, $set:ident : $w:expr, $b:expr, $n:expr;)*) => {
        impl Compiler { $(
            #[inline] pub fn $get(&self, i: u32) -> u32 { self.own.rd(CODE, i + $w, $b, $n) }
            #[inline] pub fn $set(&mut self, i: u32, v: u32) { self.own.wr(CODE, i + $w, $b, $n, v) }
        )* }
    };
}
/// A 14-bit index. The shipped compiler took modules whose code table outgrows
/// 14 bits (Script8 and ScriptGenericCopy of the archive), so the bits above
/// them are kept beside the table.
macro_rules! cindexes {
    ($($get:ident, $set:ident : $w:expr, $b:expr;)*) => {
        impl Compiler { $(
            #[inline] pub fn $get(&self, i: u32) -> u32 {
                self.own.rd(CODE, i + $w, $b, 14) | (self.p5.high.get((i + $w) as usize).copied().unwrap_or(0) as u32) << 14
            }
            #[inline] pub fn $set(&mut self, i: u32, v: u32) {
                self.own.wr(CODE, i + $w, $b, 14, v);
                let at = (i + $w) as usize;
                if self.p5.high.len() <= at { self.p5.high.resize(at + 1024, 0); }
                self.p5.high[at] = (v >> 14) as u8;
            }
        )* }
    };
}
macro_rules! cflags {
    ($($get:ident, $set:ident : $w:expr, $b:expr, $n:expr;)*) => {
        impl Compiler { $(
            #[inline] pub fn $get(&self, i: u32) -> bool { self.own.rd(CODE, i + $w, $b, $n) != 0 }
            #[inline] pub fn $set(&mut self, i: u32, v: bool) { self.own.wr(CODE, i + $w, $b, $n, v as u32) }
        )* }
    };
}

pub const SIZE_CODE_CC: u32 = 3;
pub const SIZE_LABEL_CC: u32 = 4;
pub const SIZE_JUMP_CC: u32 = 6;
pub const SIZE_OTHER_CC: u32 = 5;
pub const SIZE_ENABLE_ITEM: u32 = 4;
pub const SIZE_LABEL_INFO: u32 = 4;
pub const SIZE_STACK_ITEM: u32 = 4;
pub const SIZE_MARK_STACK_ITEM: u32 = 3;
pub const SIZE_DATA_STACK_ITEM: u32 = 4;
pub const SIZE_VAR_COMPONENT: u32 = 4;
pub const SIZE_O_VAR: u32 = 5;
pub const SIZE_BO_VAR: u32 = 9;
pub const SIZE_BDO_VAR: u32 = 13;
pub const SIZE_IND_VAR: u32 = 14;
pub const SIZE_VAR_ITEM: u32 = 14;
pub const SIZE_CJ_ITEM: u32 = 2;

// ---------------------------------------------------------------- CCItem
cindexes!(
    cc_blink, set_cc_blink: 1, 0;
    cc_lei, set_cc_lei: 2, 2;
    cc_jumplist, set_cc_jumplist: 3, 2;
    cc_destlabel, set_cc_destlabel: 3, 2;
    si_downlink, set_si_downlink: 1, 0;
    cj_inst, set_cj_inst: 0, 0;
);
cflags!(
    cc_free, set_cc_free: 0, 0, 1;
    // code
    cc_realinst, set_cc_realinst: 2, 0, 1;
    cc_lco, set_cc_lco: 2, 12, 1;
    // label
    cc_offset_loaded, set_cc_offset_loaded: 2, 0, 1;
    cc_labelseen, set_cc_labelseen: 2, 1, 1;
    cc_catch, set_cc_catch: 3, 0, 1;
    cc_proc_entry, set_cc_proc_entry: 3, 1, 1;
    // jump
    cc_fixedup, set_cc_fixedup: 3, 0, 1;
    cc_completed, set_cc_completed: 3, 1, 1;
    cc_forward, set_cc_forward: 4, 0, 1;
    // other: table
    cc_btab, set_cc_btab: 3, 14, 2;
    // other: markbody, markEnable
    cc_start, set_cc_start: 2, 3, 13;
);
cfields!(
    cc_flink, set_cc_flink: 0, 1, 15;
    cc_tag, set_cc_tag: 1, 14, 2;
    // code
    cc_inst, set_cc_inst: 2, 1, 8;
    cc_isize, set_cc_isize: 2, 9, 3;
    cc_fill, set_cc_fill: 2, 13, 3;
    // label: generating
    // label: binding / coding
    cc_lmin_pc, set_cc_lmin_pc: 2, 1, 15;
    cc_lmax_pc, set_cc_lmax_pc: 3, 0, 16;
    cc_lfilltoword, set_cc_lfilltoword: 2, 1, 15;
    cc_lpc, set_cc_lpc: 3, 0, 16;
    // jump
    cc_jsize, set_cc_jsize: 2, 0, 3;
    cc_jtype, set_cc_jtype: 2, 3, 5;
    cc_jparam, set_cc_jparam: 2, 8, 8;
    // jump: generating
    cc_jei, set_cc_jei: 4, 1, 15;
    cc_thread, set_cc_thread: 5, 0, 16;
    // jump: binding / coding
    cc_jmin_pc, set_cc_jmin_pc: 4, 1, 15;
    cc_jmax_pc, set_cc_jmax_pc: 5, 0, 16;
    cc_jfilltoword, set_cc_jfilltoword: 4, 1, 15;
    cc_jpc, set_cc_jpc: 5, 0, 16;
    // other
    cc_otag, set_cc_otag: 2, 0, 3;
    // other: table
    cc_table_size, set_cc_table_size: 3, 0, 14;
    cc_taboffset, set_cc_taboffset: 4, 0, 16;
    // other: markbody (BTIndex), markEnable (EnableIndex), source (CARDINAL)
    cc_oindex, set_cc_oindex: 3, 0, 16;
    // other: localCall
    cc_target, set_cc_target: 3, 0, 16;
);

impl Compiler {
    /// parameters[i] (i from 1) of a code CCItem.
    #[inline] pub fn cc_param(&self, c: u32, i: u32) -> u32 { self.own.word(CODE, c + 2 + i) as u32 }
    #[inline] pub fn set_cc_param(&mut self, c: u32, i: u32, v: u32) { self.own.set_word(CODE, c + 2 + i, v as u16) }

    /// filltoword of a label or jump (the coding variants).
    pub fn cc_filltoword(&self, c: u32) -> u32 {
        if self.cc_tag(c) == cct::JUMP { self.cc_jfilltoword(c) } else { self.cc_lfilltoword(c) }
    }
    pub fn set_cc_filltoword(&mut self, c: u32, v: u32) {
        if self.cc_tag(c) == cct::JUMP { self.set_cc_jfilltoword(c, v) } else { self.set_cc_lfilltoword(c, v) }
    }
    /// pc of a label or jump (the coding variants).
    pub fn cc_pc(&self, c: u32) -> u32 {
        if self.cc_tag(c) == cct::JUMP { self.cc_jpc(c) } else { self.cc_lpc(c) }
    }
    pub fn set_cc_pc(&mut self, c: u32, v: u32) {
        if self.cc_tag(c) == cct::JUMP { self.set_cc_jpc(c, v) } else { self.set_cc_lpc(c, v) }
    }
    /// minPC / maxPC of a label or jump (the binding variants).
    pub fn cc_min_pc(&self, c: u32) -> u32 { if self.cc_tag(c) == cct::JUMP { self.cc_jmin_pc(c) } else { self.cc_lmin_pc(c) } }
    pub fn set_cc_min_pc(&mut self, c: u32, v: u32) { if self.cc_tag(c) == cct::JUMP { self.set_cc_jmin_pc(c, v) } else { self.set_cc_lmin_pc(c, v) } }
    pub fn cc_max_pc(&self, c: u32) -> u32 { if self.cc_tag(c) == cct::JUMP { self.cc_jmax_pc(c) } else { self.cc_lmax_pc(c) } }
    pub fn set_cc_max_pc(&mut self, c: u32, v: u32) { if self.cc_tag(c) == cct::JUMP { self.set_cc_jmax_pc(c, v) } else { self.set_cc_lmax_pc(c, v) } }
    /// ei of a label or jump (the generating variants).
    pub fn cc_ei(&self, c: u32) -> u32 { if self.cc_tag(c) == cct::JUMP { self.cc_jei(c) } else { self.cc_lei(c) } }
    pub fn set_cc_ei(&mut self, c: u32, v: u32) { if self.cc_tag(c) == cct::JUMP { self.set_cc_jei(c, v) } else { self.set_cc_lei(c, v) } }
}

// ---------------------------------------------------------------- EnableItem
cflags!(ei_free, set_ei_free: 0, 0, 1;);
cfields!(
    ei_next, set_ei_next: 0, 1, 15;
    ei_bti, set_ei_bti: 1, 0, 16;
    ei_start_pc, set_ei_start_pc: 2, 0, 16;
    ei_bytes, set_ei_bytes: 3, 0, 16;
);

// ---------------------------------------------------------------- LabelInfoRecord
cflags!(li_free, set_li_free: 0, 0, 1;);
cfields!(
    li_thread, set_li_thread: 0, 1, 15;
    li_catch_level, set_li_catch_level: 1, 0, 14;
    li_tag, set_li_tag: 1, 14, 2;
    // named
    li_hti, set_li_hti: 2, 0, 16;
    li_cci, set_li_cci: 3, 0, 16;
    // loop
    li_exit, set_li_exit: 2, 0, 16;
    li_loop, set_li_loop: 3, 0, 16;
    // stmt
    li_retry, set_li_retry: 2, 0, 16;
    li_continue, set_li_continue: 3, 0, 16;
);

// ---------------------------------------------------------------- StackItem
cflags!(
    si_free, set_si_free: 0, 0, 1;
    si_loaded, set_si_loaded: 1, 15, 1;
);
cfields!(
    si_uplink, set_si_uplink: 0, 1, 15;
    // mark 0, data 1
    si_tag, set_si_tag: 1, 14, 1;
    si_label, set_si_label: 2, 0, 16;
);
pub mod stag { pub const MARK: u32 = 0; pub const DATA: u32 = 1; }

impl Compiler {
    /// backup of a data StackItem (words 2-3).
    pub fn si_backup(&self, s: u32) -> StackBackup {
        let w2 = self.own.word(CODE, s + 2) as u32;
        let w3 = self.own.word(CODE, s + 3) as u32;
        let where_ = w2 >> 13;
        match where_ {
            sbl::FRAME | sbl::FADDR => StackBackup { where_, t_level: (w2 >> 10) & 7, t_offset: w3, value: 0 },
            sbl::CONST => StackBackup { where_, t_level: 0, t_offset: 0, value: w3 },
            _ => StackBackup { where_, t_level: 0, t_offset: 0, value: 0 },
        }
    }
    pub fn set_si_backup(&mut self, s: u32, b: StackBackup) {
        let w2 = (b.where_ << 13) | ((b.t_level & 7) << 10);
        let w3 = match b.where_ { sbl::FRAME | sbl::FADDR => b.t_offset, sbl::CONST => b.value, _ => 0 };
        self.own.set_word(CODE, s + 2, w2 as u16);
        self.own.set_word(CODE, s + 3, w3 as u16);
    }
}

// ---------------------------------------------------------------- VarItem
cflags!(
    vi_free, set_vi_free: 0, 0, 1;
    // ind
    vi_simple, set_vi_simple: 13, 0, 1;
);
cfields!(
    vi_tag, set_vi_tag: 0, 1, 2;
    // ind: packtag packed 0, notPacked 1
    vi_packtag, set_vi_packtag: 13, 1, 1;
    vi_grain, set_vi_grain: 13, 2, 14;
    vi_ewords, set_vi_ewords: 13, 2, 14;
);
pub mod ptag { pub const PACKED: u32 = 0; pub const NOT_PACKED: u32 = 1; }

impl Compiler {
    /// The VarComponent stored at word `at` of the code table.
    pub fn vc_at(&self, at: u32) -> VarComponent {
        let w = |k: u32| self.own.word(CODE, at + k) as u32;
        let (w0, w1, w2, w3) = (w(0), w(1), w(2), w(3));
        let tag = (w1 >> 8) & 0xF;
        let lo = w1 & 0xFF;
        let mut v = VarComponent::new(tag);
        v.w_size = w0;
        v.b_size = w1 >> 12;
        match tag {
            vs::FRAME => { v.immutable = lo & 0x80 != 0; v.level = lo & 7; v.wd = w2; v.bd = w3 }
            vs::CODE => { v.bd = lo & 0xF; v.wd = w2; v.lti = w3 }
            vs::FADDR => { v.wd = w2; v.level = w3 }
            vs::LFADDR => { v.wd = w2; v.level = w3 & 0xFF; v.op = w3 >> 8 }
            vs::FRAMEUP => { v.immutable = lo & 0x80 != 0; v.level = lo & 7; v.pw_size = (lo >> 4) & 3; v.wd = w2; v.delta = w3 }
            vs::CADDR | vs::LINK => { v.wd = w2 }
            vs::LINKUP => { v.wd = w2; v.delta = w3 }
            vs::STACK => { v.bd = lo & 0xF; v.wd = w2; v.sti = w3 }
            vs::CONST => { v.bd = lo & 0xF; v.d1 = w2; v.d2 = w3 }
            vs::PDESC => { v.ep = w2; v.part = w3 }
            vs::SIGDESC => { v.sig = w2 }
            _ => {}
        }
        v
    }
    /// Store a VarComponent at word `at` of the code table.
    pub fn set_vc_at(&mut self, at: u32, v: VarComponent) {
        let (mut lo, mut w2, mut w3) = (0u32, 0u32, 0u32);
        match v.tag {
            vs::FRAME => { lo = ((v.immutable as u32) << 7) | (v.level & 7); w2 = v.wd; w3 = v.bd }
            vs::CODE => { lo = v.bd & 0xF; w2 = v.wd; w3 = v.lti }
            vs::FADDR => { w2 = v.wd; w3 = v.level }
            vs::LFADDR => { w2 = v.wd; w3 = (v.level & 0xFF) | (v.op << 8) }
            vs::FRAMEUP => { lo = ((v.immutable as u32) << 7) | ((v.pw_size & 3) << 4) | (v.level & 7); w2 = v.wd; w3 = v.delta }
            vs::CADDR | vs::LINK => { w2 = v.wd }
            vs::LINKUP => { w2 = v.wd; w3 = v.delta }
            vs::STACK => { lo = v.bd & 0xF; w2 = v.wd; w3 = v.sti }
            vs::CONST => { lo = v.bd & 0xF; w2 = v.d1; w3 = v.d2 }
            vs::PDESC => { w2 = v.ep; w3 = v.part }
            vs::SIGDESC => { w2 = v.sig }
            _ => {}
        }
        let w1 = ((v.b_size & 0xF) << 12) | ((v.tag & 0xF) << 8) | lo;
        self.own.set_word(CODE, at, v.w_size as u16);
        self.own.set_word(CODE, at + 1, w1 as u16);
        self.own.set_word(CODE, at + 2, w2 as u16);
        self.own.set_word(CODE, at + 3, w3 as u16);
    }
    /// var of an o VarItem, offset of the others.
    pub fn vi_var(&self, r: u32) -> VarComponent { self.vc_at(r + 1) }
    pub fn set_vi_var(&mut self, r: u32, v: VarComponent) { self.set_vc_at(r + 1, v) }
    pub fn vi_offset(&self, r: u32) -> VarComponent { self.vc_at(r + 1) }
    pub fn set_vi_offset(&mut self, r: u32, v: VarComponent) { self.set_vc_at(r + 1, v) }
    pub fn vi_base(&self, r: u32) -> VarComponent { self.vc_at(r + 5) }
    pub fn set_vi_base(&mut self, r: u32, v: VarComponent) { self.set_vc_at(r + 5, v) }
    /// disp of a bdo VarItem, index of an ind VarItem.
    pub fn vi_disp(&self, r: u32) -> VarComponent { self.vc_at(r + 9) }
    pub fn set_vi_disp(&mut self, r: u32, v: VarComponent) { self.set_vc_at(r + 9, v) }
    pub fn vi_index(&self, r: u32) -> VarComponent { self.vc_at(r + 9) }
    pub fn set_vi_index(&mut self, r: u32, v: VarComponent) { self.set_vc_at(r + 9, v) }
}

// ---------------------------------------------------------------- CJItem (CrossJump)
cfields!(
    // fallIn 0, jumpIn 1
    cj_tag, set_cj_tag: 0, 14, 2;
    // lc of fallIn, jc of jumpIn
    cj_lc, set_cj_lc: 1, 0, 16;
);
