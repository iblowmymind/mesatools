//! OutCode: writing a body's code bytes, the jump tables, string literals,
//! the catch tables, the fine grain table and the code segment prefix.
//!
//! The object stream is `self.obj` (CompilerUtil.AcquireStream[object] and
//! ReleaseStream only hand out and give back that one stream).

use super::*;
use super::optable::{fop, mop};
use super::temp::MAX_FRAME_SIZE;
use crate::mesac::comdata::FgtEntry;
use crate::mesac::log::ec;

/// SymbolSegment.SourceStep, ObjectStep, Stride.
const SOURCE_STEP: u32 = 0o377;
const OBJECT_STEP: u32 = 0o177;
const STRIDE: u32 = 0o37777;
/// Environment.bytesPerPage.
const PAGE_SIZE: u32 = 512;
/// SIZE[PrincOps.PrefixHeader] (CSegPrefix).
const SIZE_CSEG_PREFIX: u32 = 4;
/// SIZE[PrincOps.GlobalOverhead].
const SIZE_GLOBAL_OVERHEAD: u32 = 4;
/// PrincOps.AVHeapSize.
const AV_HEAP_SIZE: u32 = 0o40;
/// SIZE[CatchFormat.EnableItem].
const SIZE_ENABLE_ITEM_CF: u32 = 3;
/// MTRecord: code.length is word 5, the flags word 8 (crossJumped is bit 8),
/// framesize word 9.
const MT_CODE_LENGTH: usize = 5;
const MT_FLAGS: usize = 8;
const MT_FRAMESIZE: usize = 9;
const MT_CROSS_JUMPED: u16 = 0x8000 >> 8;

/// LabelPcInfo: a label's pc, and the code bytes waiting for it.
#[derive(Clone, Debug, Default)]
pub struct LabelPcInfo {
    pub label: LabelCCIndex,
    pub pc: u32,
    /// LabelPendingRef: offsets of the words to patch, newest last.
    pub pending: Vec<u32>,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    /// fgt[0..fgti]
    pub fgt: Vec<u16>,
    pub fgti: i32,
    pub label_pc_list: Vec<LabelPcInfo>,
    pub code_base: u32,
    pub catch_entry: Vec<u16>,
    pub code_byte_index: u32,
    pub last_object: u32,
    pub last_source: u32,
    pub fixup_this_proc: bool,
    pub first_catch: CCIndex,
    pub last_catch: CCIndex,
    pub catch_offset: u32,
}

/// String.WordsForString.
fn words_for_string(nchars: u32) -> u32 { 2 + (nchars + 1) / 2 }

impl Compiler {
    fn p5oc_set_label_pc(&mut self, label: LabelCCIndex, pc: u32) {
        let save_index = self.obj.get_index();
        let pci = self.p5oc_find_label(label);
        let pending = std::mem::take(&mut self.p5.oc.label_pc_list[pci].pending);
        let code_base = self.p5.oc.code_base;
        for &offset in pending.iter().rev() {
            self.obj.set_index(code_base + offset);
            self.obj.put_word(pc as u16);
        }
        if !pending.is_empty() { self.obj.set_index(save_index) }
        self.p5.oc.label_pc_list[pci].pc = pc;
    }

    fn p5oc_put_label_pc(&mut self, label: LabelCCIndex) {
        let pci = self.p5oc_find_label(label);
        let pc = self.p5.oc.label_pc_list[pci].pc & 0xFFFF;
        if pc == 0 {
            let cbi = self.p5.oc.code_byte_index;
            self.p5.oc.label_pc_list[pci].pending.push(cbi);
        }
        self.p5oc_write_code_byte(pc >> 8);
        self.p5oc_write_code_byte(pc & 0xFF);
    }

    fn p5oc_find_label(&mut self, label: LabelCCIndex) -> usize {
        if let Some(i) = self.p5.oc.label_pc_list.iter().position(|l| l.label == label) { return i }
        self.p5.oc.label_pc_list.push(LabelPcInfo { label, pc: 0, pending: Vec::new() });
        self.p5.oc.label_pc_list.len() - 1
    }

    /// StartCodeFile: called to set up bodytable and init binary file header.
    pub fn p5_start_code_file(&mut self) {
        if self.data.link_count > 0o377 { self.p5_error(834) }
        self.data.code_seg.base = self.next_file_page() as u16;
        self.p5.oc.fgti = -1;
        self.p5.oc.code_base = self.obj.get_index();
        self.p5.oc.code_byte_index = SIZE_CSEG_PREFIX * 2;
        let i = self.p5.oc.code_base + self.p5.oc.code_byte_index;
        self.obj.set_index(i);
        self.p5.oc.label_pc_list = Vec::new();
        self.p5.oc.fgt = Vec::new();
        let n_bodies = self.data.n_bodies as usize;
        self.data.entry_vector = vec![0; n_bodies];
        self.p5.oc.catch_entry = vec![0; self.data.catch_index as usize];
        self.p5.initial_label = vec![LABEL_CC_NULL; n_bodies];
        for i in 0..n_bodies {
            let c = self.p5_label_alloc();
            self.set_cc_offset_loaded(c, true);
            self.set_cc_proc_entry(c, true);
            self.p5.initial_label[i] = c;
        }
        self.p5.oc.first_catch = CC_NULL;
        self.p5.oc.last_catch = CC_NULL;
    }

    pub fn p5_move_to_code_word(&mut self) -> u32 {
        if self.p5.oc.code_byte_index % 2 == 1 {
            self.obj.put_byte(0o377);
            self.p5.oc.code_byte_index += 1;
        }
        self.p5.oc.code_byte_index / 2
    }

    pub fn p5_write_code_word(&mut self, w: u32) {
        if self.p5.oc.code_byte_index % 2 == 1 { self.p5_error(835) }
        self.obj.put_word(w as u16);
        self.p5.oc.code_byte_index += 2;
    }

    fn p5oc_write_code_byte(&mut self, b: u32) {
        self.obj.put_byte(b as u8);
        self.p5.oc.code_byte_index += 1;
    }

    /// NewFgtEntry: enters new value into fgt.
    fn p5oc_new_fgt_entry(&mut self, source: u32, object: u32) {
        let mut d_source = source.wrapping_sub(self.p5.oc.last_source) & 0xFFFF;
        let mut d_object = object.wrapping_sub(self.p5.oc.last_object) & 0xFFFF;
        while d_source > SOURCE_STEP {
            let t = d_source.min(STRIDE);
            self.p5oc_add_entry(0x8000 | t); // step[which: source, delta: t]
            d_source -= t;
        }
        while d_object > OBJECT_STEP {
            let t = d_object.min(STRIDE);
            self.p5oc_add_entry(0x8000 | 0x4000 | t); // step[which: object, delta: t]
            d_object -= t;
        }
        self.p5oc_add_entry((d_object << 8) | d_source); // normal[deltaObject, deltaSource]
        self.p5.oc.last_source = source;
        self.p5.oc.last_object = object;
    }

    fn p5oc_add_entry(&mut self, e: u32) {
        self.p5.oc.fgti += 1;
        let i = self.p5.oc.fgti as usize;
        if i >= self.p5.oc.fgt.len() { self.p5.oc.fgt.resize(i + 1, 0) }
        self.p5.oc.fgt[i] = e as u16;
    }

    /// OutJumpTables: outputs the jump tables of the body starting at start.
    pub fn p5_out_jump_tables(&mut self, start: CCIndex) -> u32 {
        let mut body_start = self.p5.oc.code_byte_index;
        let mut offset = body_start;
        let mut c = start;
        while c != CC_NULL {
            match self.cc_tag(c) {
                cct::CODE => offset += self.cc_isize(c),
                cct::OTHER => if self.cc_otag(c) == ot::TABLE {
                    offset += TABLE_CODE_BYTES;
                    let t = self.p5_move_to_code_word();
                    self.set_cc_taboffset(c, t);
                    let flink = self.cc_flink(c);
                    let byte_table = self.p5oc_byteable_jumps(flink);
                    self.set_cc_btab(c, byte_table);
                    let mut cj = flink;
                    while cj != CC_NULL && self.cc_tag(cj) == cct::JUMP && self.cc_jtype(cj) == jt::JUMP_C {
                        // jBytes is surprisingly correct for both forward and backward jumps.
                        let d = self.cc_destlabel(cj);
                        let j_bytes = (self.cc_lpc(d) as i32 - self.cc_jpc(cj) as i32 + 1) + 2;
                        if byte_table { self.p5oc_write_code_byte(j_bytes as u32 & 0xFF) } else { self.p5_write_code_word(j_bytes as u32 & 0xFFFF) }
                        cj = self.cc_flink(cj);
                    }
                    if byte_table { self.p5_move_to_code_word(); }
                    body_start = self.p5.oc.code_byte_index;
                },
                _ => {}
            }
            c = self.cc_flink(c);
        }
        let _ = offset;
        body_start
    }

    /// OutChunks: outputs binary bytes for the code list starting at start.
    pub fn p5_out_chunks(&mut self, start: CCIndex) {
        let mut body_start = self.p5.oc.code_byte_index;
        let mut offset = body_start;
        let mut c = start;
        while c != CC_NULL {
            let mut label_to_keep = false;
            match self.cc_tag(c) {
                cct::CODE => {
                    if !self.cc_realinst(c) { panic!("OutChunks: not a real instruction") }
                    let inst = self.cc_inst(c);
                    match self.cc_isize(c) {
                        0 => panic!("OutChunks: isize 0"),
                        1 => self.p5oc_write_code_byte(inst),
                        2 => {
                            self.p5oc_write_code_byte(inst);
                            let p1 = self.cc_param(c, 1);
                            self.p5oc_write_code_byte(p1 & 0xFF);
                        }
                        3 => {
                            if inst == mop::zLIW && self.cc_lco(c) {
                                self.data.code_offset_list.push(offset);
                                self.p5.oc.fixup_this_proc = true;
                            }
                            self.p5oc_write_code_byte(inst);
                            let (p1, p2) = (self.cc_param(c, 1), self.cc_param(c, 2));
                            self.p5oc_write_code_byte(p1 & 0xFF);
                            self.p5oc_write_code_byte(p2 & 0xFF);
                        }
                        _ => self.p5_error(837),
                    }
                    offset += self.cc_isize(c);
                }
                cct::LABEL => if self.cc_offset_loaded(c) {
                    self.p5oc_set_label_pc(c, offset);
                    label_to_keep = true;
                },
                cct::JUMP => match self.cc_jtype(c) {
                    t @ (jt::JUMP_LIO | jt::JUMP_DESC) => {
                        self.data.code_byte_offset_list.push(offset);
                        self.p5oc_write_code_byte(if t == jt::JUMP_LIO { mop::zLIW } else { mop::zDESC });
                        let d = self.cc_destlabel(c);
                        self.p5oc_put_label_pc(d);
                        offset += 3;
                        self.p5.oc.fixup_this_proc = true;
                    }
                    _ => {}
                },
                _ => match self.cc_otag(c) {
                    ot::TABLE => {
                        let ts = self.cc_table_size(c);
                        self.data.jump_indirect_list.push((offset, ts));
                        self.p5.codeptr = c;
                        let op = if self.cc_btab(c) { mop::zJIB } else { mop::zJIW };
                        let t = self.cc_taboffset(c);
                        self.p5_c1w(op, t);
                        self.p5.oc.fixup_this_proc = true;
                    }
                    ot::MARKBODY => {
                        let index = self.cc_oindex(c);
                        if self.cc_start(c) {
                            // immediately prior chunk was source unless catch
                            if self.own.bb_kind(index) == body::OTHER {
                                self.own.set_bb_rel_offset(index, offset - body_start);
                                self.data.rel_offsets_set.push(index);
                            } else if self.own.bb_nesting(index) == body::CATCH {
                                let ci = self.own.bb_catch_index(index) as usize;
                                self.p5.oc.catch_entry[ci] = offset as u16;
                                self.p5.oc.last_source = self.own.bb_source_index(index);
                                body_start = offset;
                                self.p5.oc.last_object = offset;
                                let (s, o) = (self.p5.oc.last_source, self.p5.oc.last_object);
                                self.p5oc_new_fgt_entry(s, o); // a [0,0] for this body
                            } else { panic!("OutChunks: markbody") }
                            self.p5oc_set_external(index);
                        } else if self.own.bb_info_mark(index) == body::EXTERNAL {
                            let il = (self.p5.oc.fgti - self.own.bb_start_index(index) as i32 + 1) as u32;
                            self.own.set_bb_index_length(index, il);
                            let bytes = if self.own.bb_kind(index) == body::OTHER {
                                offset.wrapping_sub(self.own.bb_rel_offset(index)).wrapping_sub(body_start)
                            } else if self.own.bb_nesting(index) == body::CATCH {
                                let ci = self.own.bb_catch_index(index) as usize;
                                offset.wrapping_sub(self.p5.oc.catch_entry[ci] as u32)
                            } else { panic!("OutChunks: markbody") };
                            self.own.set_bb_bytes(index, bytes);
                        }
                    }
                    ot::MARK_ENABLE => {
                        let ei = self.cc_oindex(c);
                        if self.cc_start(c) { self.set_ei_start_pc(ei, offset) }
                        else { let s = self.ei_start_pc(ei); self.set_ei_bytes(ei, offset.wrapping_sub(s)) }
                    }
                    ot::SOURCE => {
                        let index = self.cc_oindex(c);
                        if index != NULL_FILE_INDEX5 {
                            let (ls, lo) = (self.p5.oc.last_source, self.p5.oc.last_object);
                            if index > ls || (index == ls && offset != lo) { self.p5oc_new_fgt_entry(index, offset) }
                        }
                    }
                    ot::LOCAL_CALL => {
                        self.data.code_byte_offset_list.push(offset);
                        self.p5oc_write_code_byte(mop::zLFC);
                        let t = self.cc_target(c);
                        self.p5oc_put_label_pc(t);
                        offset += 3;
                        self.p5.oc.fixup_this_proc = true;
                    }
                    _ => {}
                },
            }
            let next_c = self.cc_flink(c);
            if label_to_keep {
                self.set_cc_flink(c, CC_NULL);
                self.set_cc_blink(c, CC_NULL);
            } else {
                let nw = match self.cc_tag(c) {
                    cct::CODE => self.cc_isize(c).max(1) - 1 + SIZE_CODE_CC,
                    cct::LABEL => SIZE_LABEL_CC,
                    cct::JUMP => SIZE_JUMP_CC,
                    _ => SIZE_OTHER_CC,
                };
                self.p5_free_chunk(c, nw);
            }
            c = next_c;
        }
    }

    /// syms.bb[index].info <- BodyInfo[External[bytes: , startIndex: fgti, indexLength: ]]
    fn p5oc_set_external(&mut self, index: u32) {
        self.own.set_bb_info_mark(index, body::EXTERNAL);
        self.own.set_bb_bytes(index, 0);
        self.own.set_bb_start_index(index, self.p5.oc.fgti as u32 & 0xFFFF);
        self.own.set_bb_index_length(index, 0);
    }

    /// OutBinary: outputs binary bytes for body bti starting at start.
    pub fn p5_out_binary(&mut self, bti: CBTIndex, start: CCIndex) {
        self.p5.oc.fixup_this_proc = false;
        let body_start = self.p5_out_jump_tables(start);
        self.p5oc_remove_catch_code(start);
        let e = self.own.bb_entry_index(bti) as usize;
        self.p5.oc.last_source = self.own.bb_source_index(bti);
        self.p5.oc.last_object = body_start;
        let mut fs = 0;
        if self.own.bb_info_mark(bti) == body::INTERNAL {
            let f = self.own.bb_frame_size(bti);
            fs = self.p5_compute_frame_size(f);
            if self.own.bb_resident(bti) { fs += AV_HEAP_SIZE }
        } else { self.p5_error(836) }
        let (s, o) = (self.p5.oc.last_source, self.p5.oc.last_object);
        self.p5oc_new_fgt_entry(s, o); // put out [0,0]
        self.data.entry_vector[e] = body_start as u16;
        self.p5oc_set_external(bti);
        let cbi = self.p5.oc.code_byte_index;
        self.p5oc_set_label_pc(start, cbi);
        self.p5oc_write_code_byte(fs);
        let first = self.cc_flink(start);
        self.p5_out_chunks(first);
        self.set_cc_flink(start, CC_NULL);
        if self.own.bb_info_mark(bti) == body::EXTERNAL {
            let il = (self.p5.oc.fgti - self.own.bb_start_index(bti) as i32 + 1) as u32;
            self.own.set_bb_index_length(bti, il);
            self.own.set_bb_bytes(bti, self.p5.oc.code_byte_index - body_start);
        }
        let f = self.p5.oc.fixup_this_proc;
        self.own.set_bb_needs_fixup(bti, f);
    }

    fn p5oc_remove_catch_code(&mut self, start: CCIndex) {
        let mut c = start;
        while c != CC_NULL {
            if self.cc_tag(c) == cct::OTHER && self.cc_otag(c) == ot::MARKBODY && self.cc_start(c) {
                let index = self.cc_oindex(c);
                if self.own.bb_kind(index) == body::CALLABLE && self.own.bb_nesting(index) == body::CATCH {
                    self.p5oc_delink_catch(c);
                    return;
                }
            }
            c = self.cc_flink(c);
        }
    }

    fn p5oc_delink_catch(&mut self, c: CCIndex) {
        let prev = self.cc_blink(c);
        if self.p5.oc.first_catch == CC_NULL { self.p5.oc.first_catch = c } else { let lc = self.p5.oc.last_catch; self.set_cc_flink(lc, c) }
        let lc = self.p5.oc.last_catch;
        self.set_cc_blink(c, lc);
        self.set_cc_flink(prev, CC_NULL);
        self.p5.oc.last_catch = c;
        while self.cc_flink(self.p5.oc.last_catch) != CC_NULL {
            self.p5.oc.last_catch = self.cc_flink(self.p5.oc.last_catch);
        }
    }

    fn p5oc_byteable_jumps(&self, j: CCIndex) -> bool {
        let mut j = j;
        loop {
            if j == CC_NULL || self.cc_tag(j) != cct::JUMP || self.cc_jtype(j) != jt::JUMP_C { return true }
            let d = self.cc_destlabel(j);
            let j_bytes = self.cc_lpc(d) as i32 - self.cc_jpc(j) as i32 + 3;
            if !self.cc_forward(j) || j_bytes > 255 { return false }
            j = self.cc_flink(j);
        }
    }

    fn p5oc_write_code_string(&mut self, msti: STIndex, nw: u32) {
        for i in 0..nw {
            let w = self.own.word(crate::mesac::alloc::ST, msti + 3 + i);
            self.obj.put_word(w);
        }
    }

    /// ProcessGlobalStrings.
    pub fn p5_process_global_strings(&mut self, framestart: u32) -> u32 {
        let first_new_code = self.p5_move_to_code_word();
        let mut next_new_code = first_new_code;
        let mut nextnewframe = framestart;
        for msti in self.own.master_strings() {
            if self.own.st_info(msti) == 0 { self.own.set_st_local(msti, true); continue }
            let nw = words_for_string(self.own.st_length(msti));
            self.own.set_st_info(msti, nextnewframe);
            nextnewframe += nw;
            if nextnewframe > MAX_FRAME_SIZE { self.log_error_tree(ec::ADDRESS_OVERFLOW, Link::string(msti)) }
            self.own.set_st_code_index(msti, next_new_code);
            next_new_code += nw;
            self.p5oc_write_code_string(msti, nw);
            self.p5.oc.code_byte_index += 2 * nw;
        }
        let lit_size = next_new_code - first_new_code;
        let st_size = nextnewframe - framestart;
        if lit_size > 0 {
            self.p5_record_constant(first_new_code, lit_size);
            if st_size > 0 { self.p5oc_blt_strings(first_new_code, st_size, framestart, false) }
        }
        nextnewframe
    }

    /// ProcessLocalStrings.
    pub fn p5_process_local_strings(&mut self, framestart: u32, first: STIndex) -> u32 {
        let mut framestart = framestart;
        let locals = self.own.local_strings_from(first);
        let n_strings = locals.iter().filter(|&&m| self.own.st_local(m) && self.own.st_code_index(m) != 0).count();
        let mut first_new_code = 0;
        let mut next_new_code = 0;
        let mut first_code = true;
        let mut cur_size = 0usize;
        // StringInfo: [offset, sti]
        let mut star: Vec<(u32, STIndex)> = vec![(0, 0); n_strings];
        let mut nextnewframe = framestart;
        for msti in locals {
            if !self.own.st_local(msti) { continue }
            let co = self.own.st_code_index(msti);
            if co != 0 {
                let mut i = cur_size;
                while i > 0 && co < star[i - 1].0 { star[i] = star[i - 1]; i -= 1 }
                star[i] = (co, msti);
                cur_size += 1;
            } else {
                let nw = words_for_string(self.own.st_length(msti));
                self.own.set_st_info(msti, nextnewframe);
                nextnewframe += nw;
                if nextnewframe > MAX_FRAME_SIZE { self.log_error_tree(ec::ADDRESS_OVERFLOW, Link::string(msti)) }
                if first_code {
                    first_code = false;
                    first_new_code = self.p5_move_to_code_word();
                    next_new_code = first_new_code;
                }
                self.own.set_st_code_index(msti, next_new_code);
                next_new_code += nw;
                self.p5oc_write_code_string(msti, nw);
                self.p5.oc.code_byte_index += nw * 2;
            }
        }
        let st_size = nextnewframe - framestart;
        if st_size > 0 {
            self.p5oc_blt_strings(first_new_code, st_size, framestart, true);
            self.p5_record_constant(first_new_code, st_size);
        }
        let mut i = 0;
        while i < n_strings {
            framestart = nextnewframe;
            first_new_code = star[i].0;
            next_new_code = first_new_code;
            while i < n_strings && star[i].0 == next_new_code {
                let sti = star[i].1;
                let nw = words_for_string(self.own.st_length(sti));
                next_new_code += nw;
                self.own.set_st_info(sti, nextnewframe);
                nextnewframe += nw;
                if nextnewframe > MAX_FRAME_SIZE { self.log_error_tree(ec::ADDRESS_OVERFLOW, Link::string(sti)) }
                i += 1;
            }
            let st_size = nextnewframe - framestart;
            self.p5oc_blt_strings(first_new_code, st_size, framestart, true);
        }
        nextnewframe
    }

    fn p5oc_blt_strings(&mut self, coffset: u32, length: u32, foffset: u32, local: bool) {
        self.p5_stk_dump(); // though I don't see how it could be non-empty now
        self.p5_out1(fop::qLCO, coffset);
        self.p5_push_lit_val(length);
        let o = self.data.switch('o');
        self.p5_out1(if local { fop::qLA } else if o { fop::qGA } else { fop::qLGA }, foffset);
        self.p5_out0(if local || o { fop::qBLTC } else { fop::qBLTCL });
    }

    fn p5oc_output_catch_bodies(&mut self) {
        let fc = self.p5.oc.first_catch;
        if fc != CC_NULL { self.p5_out_chunks(fc) }
        self.data.catch_bytes = self.p5.oc.code_byte_index - 2 * self.p5.oc.catch_offset; // count CEV, etc
    }

    fn p5oc_out_enable_level(&mut self, i: usize, max_level: usize) {
        let lei = self.p5.enable_list[i];
        let mut n = 0;
        let mut ei = lei;
        while ei != EI_NULL { n += 1; ei = self.ei_next(ei) }
        self.p5_write_code_word(n);
        let mut ei = lei;
        while ei != EI_NULL {
            let start = self.ei_start_pc(ei);
            let length = self.ei_bytes(ei);
            let index = self.own.bb_catch_index(self.ei_bti(ei));
            let mut also_nested = false;
            if i < max_level {
                let lnei = self.p5.enable_list[i + 1];
                if lnei != EI_NULL {
                    // look for nested catch phrases
                    let mut nei = lnei;
                    while nei != EI_NULL {
                        let ns = self.ei_start_pc(nei);
                        if ns >= start {
                            if ns < start + length { also_nested = true }
                            break;
                        }
                        nei = self.ei_next(nei);
                    }
                }
            }
            // CatchFormat.EnableItem [start, length, index (bits 0-14), alsoNested (bit 15)]
            self.obj.put_words(&[start as u16, length as u16, ((index << 1) | also_nested as u32) as u16]);
            ei = self.ei_next(ei);
        }
    }

    fn p5oc_output_catch_tables(&mut self) {
        let max_level = self.p5.enable_list.len() - 1;
        self.p5oc_sort_enable_lists();
        let n = self.p5.oc.catch_entry.len() as u32;
        self.p5_write_code_word(n);
        if n != 0 {
            let ce = self.p5.oc.catch_entry.clone();
            self.obj.put_words(&ce);
        }
        if self.p5.enable_list[0] == EI_NULL { self.p5_write_code_word(0) }
        for l in 0..=max_level {
            if self.p5.enable_list[l] == EI_NULL { break }
            self.p5oc_out_enable_level(l, max_level);
        }
    }

    /// SortEnableLists: simple insertion sort of each list by startPC.
    fn p5oc_sort_enable_lists(&mut self) {
        for l in 0..self.p5.enable_list.len() {
            if self.p5.enable_list[l] == EI_NULL { break }
            let mut new = EI_NULL;
            let mut ei = self.p5.enable_list[l];
            while ei != EI_NULL {
                let next = self.ei_next(ei);
                if new == EI_NULL || self.ei_start_pc(ei) < self.ei_start_pc(new) {
                    self.set_ei_next(ei, new);
                    new = ei;
                } else {
                    let mut prev_ei = new;
                    while self.ei_next(prev_ei) != EI_NULL && self.ei_start_pc(self.ei_next(prev_ei)) < self.ei_start_pc(ei) {
                        prev_ei = self.ei_next(prev_ei);
                    }
                    let pn = self.ei_next(prev_ei);
                    self.set_ei_next(ei, pn);
                    self.set_ei_next(prev_ei, ei);
                }
                self.p5.enable_list[l] = new;
                ei = next;
            }
        }
    }

    fn p5oc_set_mt_word(&mut self, i: usize, f: impl FnOnce(u16) -> u16) {
        if self.data.mt_root.len() <= i { self.data.mt_root.resize(i + 1, 0) }
        self.data.mt_root[i] = f(self.data.mt_root[i]);
    }

    /// EndCodeFile.
    pub fn p5_end_code_file(&mut self) -> u32 {
        let max_level = self.p5.enable_list.len() - 1;
        let no_catch = self.p5.oc.catch_entry.is_empty();
        let mut ct_size = 1 + self.p5.oc.catch_entry.len() as u32 + 1;
        let mut catch_index = 0;
        if no_catch {
            self.p5.oc.catch_offset = 0;
            self.data.catch_bytes = 0;
        } else {
            self.p5.oc.catch_offset = self.p5_move_to_code_word();
            catch_index = self.obj.get_index();
            for l in 0..=max_level {
                let lei = self.p5.enable_list[l];
                if lei == EI_NULL { break }
                if l != 0 { ct_size += 1 }
                let mut ei = lei;
                while ei != EI_NULL { ct_size += SIZE_ENABLE_ITEM_CF; ei = self.ei_next(ei) }
            }
            self.p5.oc.code_byte_index += ct_size * 2; // make room for catch entry, enables
            let i = self.p5.oc.code_base + self.p5.oc.code_byte_index;
            self.obj.set_index(i);
            self.p5oc_output_catch_bodies();
        }
        let length = self.p5.oc.code_byte_index;
        self.p5oc_set_mt_word(MT_CODE_LENGTH, |_| length as u16);
        self.p5_move_to_code_word();
        let saveindex = self.obj.get_index();
        if !no_catch {
            self.obj.set_index(catch_index);
            self.p5.oc.code_byte_index = self.p5.oc.catch_offset * 2;
            self.p5oc_output_catch_tables();
        }
        let n = (self.p5.oc.fgti + 1) as usize;
        self.data.fg_table = self.p5.oc.fgt[..n].iter().map(|&w| FgtEntry(w)).collect();
        self.data.code_seg.pages = ((length + (PAGE_SIZE - 1)) / PAGE_SIZE) as u8;
        let cb = self.p5.oc.code_base;
        self.obj.set_index(cb);
        let gfs = self.data.global_frame_size;
        let mut fs = self.p5_compute_frame_size(gfs);
        if self.own.bb_resident(ROOT_BTI) { fs += AV_HEAP_SIZE }
        // PrincOps.PrefixHeader [globalFsi, nlinks, stops, available: 0, mainBodyPC, catchCode]
        let prefix = [
            (((fs & 0xFF) << 8) | (self.data.link_count & 0xFF)) as u16,
            if self.data.stopping { 0x8000 } else { 0 },
            self.data.entry_vector[0],
            (self.p5.oc.catch_offset * 2) as u16,
        ];
        self.obj.put_words(&prefix);
        self.p5.oc.catch_entry = Vec::new();
        let framesize = self.data.global_frame_size + SIZE_GLOBAL_OVERHEAD;
        self.p5oc_set_mt_word(MT_FRAMESIZE, |_| framesize as u16);
        let cj = self.data.switch('j');
        self.p5oc_set_mt_word(MT_FLAGS, |w| if cj { w | MT_CROSS_JUMPED } else { w & !MT_CROSS_JUMPED });
        self.obj.set_index(saveindex);
        let labels: Vec<LabelCCIndex> = self.p5.oc.label_pc_list.iter().map(|l| l.label).collect();
        for l in labels { self.p5_free_chunk(l, SIZE_LABEL_CC) }
        self.p5.oc.label_pc_list = Vec::new();
        length
    }
}
