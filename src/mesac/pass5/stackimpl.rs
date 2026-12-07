//! StackImpl (Stack): the model of the evaluation stack.
//!
//! The Stack interface's procedures are `p5_stk_<name>` (P5's New and
//! Counting's names would collide with plain `p5_`).

use super::*;
use crate::mesac::log::ec;
use crate::mesac::symops::BitAddress;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub u_bound: u32,
    /// CodeDefs.EvalStackSize.
    pub eval_stack_size: u32,
    pub stk_head: StackIndex,
    pub stk_ptr: StackIndex,
}

/// PrincOps.stackDepth.
pub const STACK_DEPTH: u32 = 14;

impl Compiler {
    /// SIGNAL StackModelingError (never caught).
    fn p5sk_error(&self) -> ! { panic!("StackModelingError") }

    fn si_is_mark(&self, s: StackIndex) -> bool { self.si_tag(s) == stag::MARK }

    pub fn p5_stk_above(&mut self, s: StackIndex, count: u32, null_ok: bool) -> StackIndex {
        let mut s = s;
        for _ in 0..count {
            if s == STACK_NULL { self.p5sk_error() }
            s = self.si_uplink(s);
        }
        if s == STACK_NULL && !null_ok { self.p5sk_error() }
        s
    }

    pub fn p5_stk_also(&mut self, place: StackBackup, n: u32) {
        let mut s = self.p5_stk_top(n);
        let mut place = place;
        let mut forget = false;
        if n == 1 {
            if self.si_is_mark(s) { self.p5sk_error() }
            self.set_si_backup(s, place);
            return;
        }
        match place.where_ {
            sbl::FRAME => {}
            sbl::NONE => forget = true,
            _ => self.p5sk_error(),
        }
        for _ in 0..n {
            if self.si_is_mark(s) { self.p5sk_error() }
            self.set_si_backup(s, place);
            if !forget { place.t_offset += 1 }
            s = self.si_uplink(s);
        }
    }

    pub fn p5_stk_check(&mut self, b: Byte) {
        let pusheffect = opparams::p5_push_effect(b);
        let popeffect = opparams::p5_pop_effect(b);
        let mut extra = 0;
        let mut s = self.p5.stk.stk_ptr;
        for _ in 0..popeffect { s = self.si_downlink(s) }
        while s != self.p5.stk.stk_head {
            if !self.si_is_mark(s) && self.si_loaded(s) { extra += 1 }
            s = self.si_downlink(s);
        }
        if extra + pusheffect > self.p5.stk.u_bound { self.p5sk_dump_and_complain() }
        if b == fop::qBNDCK {
            let t = self.p5_stk_top(2);
            self.p5_stk_load(t, 2);
            self.p5_stk_decr(1);
        } else {
            if popeffect != 0 { self.p5sk_load_to_depth(popeffect) }
            self.p5_stk_incr(pusheffect);
        }
    }

    pub fn p5_stk_clear(&mut self) {
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        while self.p5.stk.stk_ptr != self.p5.stk.stk_head {
            let p = self.p5.stk.stk_ptr;
            if self.si_is_mark(p) { self.p5sk_error() }
            if self.si_loaded(p) { self.p5_out0(fop::qDIS) }
            self.p5sk_del_stack_item(p);
        }
        self.p5.stking = save_stking;
    }

    pub fn p5_stk_component_for_backup(&mut self, sb: StackBackup, words: u32) -> VarComponent {
        match sb.where_ {
            sbl::FRAME => VarComponent { w_size: words, wd: sb.t_offset, level: sb.t_level, immutable: true, ..VarComponent::new(vs::FRAME) },
            sbl::FADDR => VarComponent { w_size: words, wd: sb.t_offset, level: sb.t_level, ..VarComponent::new(vs::FADDR) },
            sbl::CONST => {
                if words != 1 { self.p5sk_error() }
                VarComponent { w_size: 1, d1: sb.value, ..VarComponent::new(vs::CONST) }
            }
            _ => self.p5sk_error(),
        }
    }

    /// DataIndex: discriminate on cb[s], insuring variant of data.
    pub fn p5_stk_data_index(&mut self, s: StackIndex) -> DataStackIndex {
        if s == STACK_NULL { return s }
        if !self.si_is_mark(s) { return s }
        self.p5sk_error()
    }

    pub fn p5_stk_decr(&mut self, count: u32) {
        for _ in 0..count {
            if self.si_is_mark(self.p5.stk.stk_ptr) { self.p5sk_error() }
            let p = self.p5.stk.stk_ptr;
            self.p5sk_del_stack_item(p);
        }
    }

    pub fn p5_stk_delete_to_mark(&mut self) {
        self.p5_stk_reset_to_mark();
        let p = self.p5.stk.stk_ptr;
        self.p5sk_del_stack_item(p);
    }

    fn p5sk_del_stack_item(&mut self, s: StackIndex) {
        let up = self.si_uplink(s);
        let down = self.si_downlink(s);
        if self.si_is_mark(s) {
            if s == self.p5.stk.stk_head { self.p5sk_error() }
            let label = self.si_label(s);
            if self.p5.codeptr == label { self.p5.codeptr = self.cc_blink(label) }
            self.p5_delete_cell(label);
        }
        self.p5_free_chunk(s, SIZE_STACK_ITEM);
        if up != STACK_NULL { self.set_si_downlink(up, down) } else { self.p5.stk.stk_ptr = down }
        self.set_si_uplink(down, up);
    }

    pub fn p5_stk_depth(&self) -> StackPos {
        let mut d = 0;
        let mut s = self.p5.stk.stk_ptr;
        while s != self.p5.stk.stk_head {
            if !self.si_is_mark(s) && self.si_loaded(s) { d += 1 }
            s = self.si_downlink(s);
        }
        d
    }

    pub fn p5_stk_dump(&mut self) {
        let mut extra = 0;
        let mut s = self.p5.stk.stk_ptr;
        let mut wa: u32 = 0;
        let savec = self.p5.codeptr;
        let target = self.cc_flink(savec);
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        while s != self.p5.stk.stk_head {
            if !self.si_is_mark(s) && self.si_backup(s).where_ == sbl::NONE { extra += 1 }
            s = self.si_downlink(s);
        }
        if extra != 0 {
            let tlex = self.p5_gen_temp_lex(extra);
            let a = BitAddress::from_unspec(self.own.id_value(tlex.sei()));
            wa = a.wd + extra - 1;
        }
        s = self.p5.stk.stk_ptr;
        while s != self.p5.stk.stk_head {
            if self.si_is_mark(s) { self.p5.codeptr = self.si_label(s) }
            else if self.si_loaded(s) { wa = self.p5sk_store(s, wa, false) }
            s = self.si_downlink(s);
        }
        self.p5.codeptr = savec;
        loop {
            let next = self.cc_flink(self.p5.codeptr);
            if next == target { break }
            self.p5.codeptr = next;
        }
        self.p5.stking = save_stking;
    }

    fn p5sk_dump_and_complain(&mut self) {
        self.p5_stk_dump();
        if self.data.switch('l') { self.log_warning(ec::AWFUL_CODE) }
    }

    pub fn p5_stk_dup(&mut self, load: bool) {
        let old_top = self.p5_stk_data_index(self.p5.stk.stk_ptr);
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        if self.p5_stk_depth() + 1 > self.p5.stk.u_bound { self.p5sk_dump_and_complain() }
        self.p5_stk_incr(1);
        let ds = self.p5.stk.stk_ptr;
        let b = self.si_backup(old_top);
        self.set_si_backup(ds, b);
        if self.si_loaded(old_top) { self.p5_out0(fop::qDUP) } else {
            self.set_si_loaded(ds, false);
            if self.si_backup(old_top).where_ == sbl::NONE { self.p5sk_error() }
            else if load { let p = self.p5.stk.stk_ptr; self.p5sk_load_item(p) }
        }
        self.p5.stking = save_stking;
    }

    pub fn p5_stk_ddup(&mut self, load: bool) {
        let old2 = self.p5_stk_data_index(self.p5.stk.stk_ptr);
        let d = self.si_downlink(old2);
        let old1 = self.p5_stk_data_index(d);
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        if self.p5_stk_depth() + 2 > self.p5.stk.u_bound { self.p5sk_dump_and_complain() }
        self.p5_stk_incr(1);
        let ds1 = self.p5.stk.stk_ptr;
        self.p5_stk_incr(1);
        let ds2 = self.p5.stk.stk_ptr;
        let b1 = self.si_backup(old1);
        self.set_si_backup(ds1, b1);
        let b2 = self.si_backup(old2);
        self.set_si_backup(ds2, b2);
        if self.si_loaded(old1) && self.si_loaded(old2) { self.p5_out0(fop::qDDUP) } else {
            self.set_si_loaded(ds1, false);
            self.set_si_loaded(ds2, false);
            if load { self.p5sk_load_item(ds1); self.p5sk_load_item(ds2) }
        }
        self.p5.stking = save_stking;
    }

    pub fn p5_stk_exchange(&mut self) {
        let st1 = self.p5_stk_data_index(self.p5.stk.stk_ptr);
        let d = self.si_downlink(st1);
        let st2 = self.p5_stk_data_index(d);
        if self.si_loaded(st1) { self.p5_stk_load(st2, 1) } else {
            let t = self.si_downlink(st2);
            self.set_si_uplink(t, st1); self.set_si_downlink(st1, t);
            self.set_si_uplink(st1, st2); self.set_si_downlink(st2, st1);
            self.set_si_uplink(st2, STACK_NULL);
            self.p5.stk.stk_ptr = st2;
        }
    }

    pub fn p5_stk_dexchange(&mut self) {
        let st1 = self.p5_stk_data_index(self.p5.stk.stk_ptr);
        let d = self.si_downlink(st1);
        let st2 = self.p5_stk_data_index(d);
        let d = self.si_downlink(st2);
        let st3 = self.p5_stk_data_index(d);
        let d = self.si_downlink(st3);
        let st4 = self.p5_stk_data_index(d);
        if self.si_loaded(st1) || self.si_loaded(st2) { self.p5_stk_load(st3, 2) } else {
            let t = self.si_downlink(st4);
            self.set_si_uplink(t, st2); self.set_si_downlink(st2, t);
            self.set_si_uplink(st1, st4); self.set_si_downlink(st4, st1);
            self.set_si_uplink(st3, STACK_NULL);
            self.p5.stk.stk_ptr = st3;
        }
    }

    pub fn p5_stk_forget(&mut self, s: StackIndex, count: u32) {
        let mut s = s;
        for _ in 0..count {
            if s == STACK_NULL { self.p5sk_error() }
            let next = self.si_uplink(s);
            self.p5sk_del_stack_item(s);
            s = next;
        }
    }

    pub fn p5_stk_incr(&mut self, count: u32) {
        for _ in 0..count {
            let s = self.p5_get_chunk(SIZE_STACK_ITEM);
            let p = self.p5.stk.stk_ptr;
            self.set_si_uplink(p, s);
            self.set_si_free(s, false);
            self.set_si_uplink(s, STACK_NULL);
            self.set_si_downlink(s, p);
            self.set_si_tag(s, stag::DATA);
            self.set_si_loaded(s, true);
            self.set_si_backup(s, StackBackup::NONE);
            self.p5.stk.stk_ptr = s;
        }
    }

    pub fn p5_stk_init(&mut self) {
        self.p5.stk.eval_stack_size = STACK_DEPTH;
        self.p5.stk.u_bound = self.p5.stk.eval_stack_size - 1;
        let h = self.p5_get_chunk(SIZE_STACK_ITEM);
        self.p5.stk.stk_head = h;
        self.set_si_free(h, false);
        self.set_si_uplink(h, STACK_NULL);
        self.set_si_downlink(h, h);
        self.set_si_tag(h, stag::MARK);
        self.set_si_label(h, LABEL_CC_NULL);
        self.p5.stk.stk_ptr = h;
        self.p5.stking = false;
    }

    /// KeepOnly: used when taking initial field of larger stacked record.
    pub fn p5_stk_keep_only(&mut self, s: StackIndex, count: u32) {
        let mut s = s;
        let mut n = 0;
        for _ in 0..count {
            if s == STACK_NULL { self.p5sk_error() }
            s = self.si_uplink(s);
        }
        while s != STACK_NULL { n += 1; s = self.si_uplink(s) }
        if n != 0 { self.p5_stk_pop(n) }
    }

    pub fn p5_stk_load(&mut self, s: StackIndex, count: u32) {
        let loc = self.p5_stk_loc(s, count);
        let first = self.p5_stk_data_index(s);
        let a = self.p5_stk_above(first, count - 1, false);
        let last = self.p5_stk_data_index(a);
        let mut ts: StackIndex;
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        let link_to_top: bool = 'blk: {
            match loc {
                StackLocRec::OnStack { depth } => {
                    if depth == 0 { break 'blk false }
                    let mut ad = 0;
                    ts = self.p5.stk.stk_ptr;
                    for _ in 0..depth {
                        if !self.si_is_mark(ts) && self.si_loaded(ts) { ad += 1 }
                        ts = self.si_downlink(ts);
                    }
                    if ad == 0 { break 'blk true }
                    if ad == 1 && count == 1 { self.p5_out0(fop::qEXCH); break 'blk true }
                    if ad == 2 && count == 2 { self.p5_out0(fop::qDEXCH); break 'blk true }
                    let u = self.si_uplink(last);
                    self.p5sk_store_items(u, depth);
                    true
                }
                StackLocRec::Contig { .. } | StackLocRec::Stored => {
                    if self.p5_stk_depth() + count > self.p5.stk.u_bound { self.p5sk_dump_and_complain() }
                    ts = first;
                    for _ in 0..count { self.p5sk_load_item(ts); ts = self.si_uplink(ts) }
                    true
                }
                StackLocRec::Mixed => {
                    // usually some things in temps with some loaded above
                    let mut to_load = count;
                    let mut xs = first;
                    let mut ds: DataStackIndex = STACK_NULL;
                    for _ in 0..count {
                        ds = self.p5_stk_data_index(xs);
                        if self.si_loaded(ds) { to_load -= 1 }
                        xs = self.si_uplink(ds);
                    }
                    if self.p5_stk_depth() + to_load > self.p5.stk.u_bound { self.p5sk_dump_and_complain() }
                    if to_load == count.wrapping_sub(1) && count <= 3 && self.si_loaded(last) && ds != STACK_NULL {
                        ts = first;
                        for _ in 0..to_load {
                            self.p5sk_load_item(ts);
                            self.p5_out0(fop::qEXCH);
                            ts = self.si_uplink(ts);
                        }
                        break 'blk true;
                    }
                    if to_load == count.wrapping_sub(2) && count <= 6 && count % 2 == 0 && self.si_loaded(last)
                        && self.si_loaded(self.si_downlink(last)) && ds != STACK_NULL {
                        ts = first;
                        for _ in 0..to_load / 2 {
                            self.p5sk_load_item(ts);
                            ts = self.si_uplink(ts);
                            self.p5sk_load_item(ts);
                            self.p5_out0(fop::qDEXCH);
                            ts = self.si_uplink(ts);
                        }
                        break 'blk true;
                    }
                    xs = first;
                    let mut extra = count;
                    for _ in 0..count {
                        ds = self.p5_stk_data_index(xs);
                        if !self.si_loaded(ds) { break }
                        extra -= 1;
                        xs = self.si_uplink(ds);
                    }
                    let vd = self.p5_stk_vdepth_of(ds);
                    self.p5sk_store_items(ds, vd + 1); // in the unlikely case stuff is above
                    ts = ds;
                    for _ in 0..extra { self.p5sk_load_item(ts); ts = self.si_uplink(ts) }
                    true
                }
            }
        };
        if link_to_top {
            let rest = self.p5_stk_above(first, count, true);
            if rest != STACK_NULL {
                let down = self.si_downlink(first);
                let p = self.p5.stk.stk_ptr;
                self.set_si_uplink(p, first);
                self.set_si_downlink(first, p);
                self.set_si_downlink(rest, down);
                self.set_si_uplink(down, rest);
                self.set_si_uplink(last, STACK_NULL);
                self.p5.stk.stk_ptr = last;
            }
        }
        self.p5.stking = save_stking;
    }

    /// LoadItem: stking is off when called.
    fn p5sk_load_item(&mut self, s: StackIndex) {
        let ds = self.p5_stk_data_index(s);
        let sb = self.si_backup(ds);
        if self.si_loaded(ds) { return }
        match sb.where_ {
            sbl::FRAME => {
                let var = VarComponent { w_size: 1, level: sb.t_level, wd: sb.t_offset, immutable: true, ..VarComponent::new(vs::FRAME) };
                self.p5_load_component(var);
            }
            sbl::CONST => self.p5_out1(fop::qLI, sb.value),
            sbl::FADDR => {
                let var = VarComponent { w_size: 1, level: sb.t_level, wd: sb.t_offset, ..VarComponent::new(vs::FADDR) };
                self.p5_load_component(var);
            }
            _ => self.p5sk_error(),
        }
        self.set_si_loaded(ds, true);
    }

    fn p5sk_load_to_depth(&mut self, n: StackPos) {
        if n == 0 { return }
        let t = self.p5_stk_top(n);
        self.p5_stk_load(t, n);
        self.p5_stk_decr(n);
    }

    pub fn p5_stk_loc(&mut self, s: StackIndex, count: u32) -> StackLocRec {
        let mut ds = self.p5_stk_data_index(s);
        let mut contig = true;
        let mut i = 0;
        let mut off: TempAddr = 0;
        let mut lvl: u32 = 0;
        if self.si_loaded(ds) {
            let mut d = 0;
            for _ in 1..count {
                let u = self.si_uplink(ds);
                ds = self.p5_stk_data_index(u);
                if !self.si_loaded(ds) { return StackLocRec::Mixed }
            }
            let mut s = ds;
            while s != self.p5.stk.stk_ptr { // note: this counts marks, used by Load
                d += 1;
                s = self.si_uplink(s);
            }
            return StackLocRec::OnStack { depth: d };
        }
        loop {
            let sb = self.si_backup(ds);
            match sb.where_ {
                sbl::FRAME => {
                    if i == 0 { lvl = sb.t_level; off = sb.t_offset }
                    else if sb.t_level != lvl || sb.t_offset != off + i { contig = false }
                }
                sbl::CONST | sbl::FADDR => {
                    if count == 1 { return StackLocRec::Contig { place: sb } }
                    contig = false;
                }
                _ => {}
            }
            i += 1;
            if i == count { break }
            let u = self.si_uplink(ds);
            ds = self.p5_stk_data_index(u);
            if self.si_loaded(ds) { return StackLocRec::Mixed }
        }
        if contig { StackLocRec::Contig { place: StackBackup::frame(lvl, off) } } else { StackLocRec::Stored }
    }

    pub fn p5_stk_mark(&mut self) {
        let down = self.p5.stk.stk_ptr;
        let s = self.p5_get_chunk(SIZE_STACK_ITEM);
        self.p5.stk.stk_ptr = s;
        let l = self.p5_create_label();
        self.set_si_free(s, false);
        self.set_si_uplink(s, STACK_NULL);
        self.set_si_downlink(s, down);
        self.set_si_tag(s, stag::MARK);
        self.set_si_label(s, l);
        self.set_si_uplink(down, s);
    }

    /// MoveToTemp: store "count" words from stack into contiguous temps and
    /// pop off preChaff words ahead of firstIndex.
    pub fn p5_stk_move_to_temp(&mut self, first_index: StackIndex, count: u32, pre_chaff: u32) -> VarComponent {
        let mut t_start: TempAddr = 0;
        let mut temp_prev: TempAddr = 0;
        let ctlvl = self.own.ctx_level(self.p5.tempcontext);
        let mut lvl_prev: u32 = 0;
        let mut first = true;
        let mut remaining = count;
        let save_stking = self.p5.stking;
        let above = self.p5_stk_above(first_index, count, true);
        let put_back_junk = |c: &mut Compiler| {
            let p = c.p5.stk.stk_ptr;
            c.set_si_uplink(p, above);
            c.set_si_downlink(above, p);
            while c.si_uplink(c.p5.stk.stk_ptr) != STACK_NULL {
                c.p5.stk.stk_ptr = c.si_uplink(c.p5.stk.stk_ptr);
            }
        };
        self.p5.stking = false;
        if above != STACK_NULL { // unlikely
            let vd = self.p5_stk_vdepth_of(above);
            self.p5sk_store_items(above, vd + 1);
            self.p5.stk.stk_ptr = self.si_downlink(above);
            let p = self.p5.stk.stk_ptr;
            self.set_si_uplink(p, STACK_NULL); // temporarily unlink
        }
        if count == 1 { // trade space for clarity
            let ds = self.p5_stk_data_index(first_index);
            let mut sb = self.si_backup(ds);
            let mut var = VarComponent::new(vs::FRAME);
            if self.si_loaded(ds) { self.p5sk_store_items(ds, 1); sb = self.si_backup(ds) }
            match sb.where_ {
                sbl::FRAME => var = VarComponent { w_size: 1, wd: sb.t_offset, immutable: true, level: sb.t_level, ..VarComponent::new(vs::FRAME) },
                sbl::FADDR => var = VarComponent { w_size: 1, wd: sb.t_offset, level: sb.t_level, ..VarComponent::new(vs::FADDR) },
                sbl::CONST => var = VarComponent { w_size: 1, d1: sb.value, ..VarComponent::new(vs::CONST) },
                _ => {}
            }
            self.p5sk_del_stack_item(first_index);
            if pre_chaff != 0 { self.p5_stk_pop(pre_chaff) }
            self.p5.stking = save_stking;
            if above != STACK_NULL { put_back_junk(self) }
            return var;
        }
        // 0: fell out of the loop, 1: moveAll, 2: moveRest
        let mut exit = 0;
        let mut s = first_index;
        while s != STACK_NULL {
            let ds = self.p5_stk_data_index(s);
            let sb = self.si_backup(ds);
            match sb.where_ {
                sbl::FRAME => {
                    if first {
                        t_start = sb.t_offset;
                        lvl_prev = sb.t_level;
                        first = false;
                    } else if sb.t_level != lvl_prev || sb.t_offset != temp_prev + 1 {
                        exit = 1; break; // not worth a check for hole after prev
                    }
                    temp_prev = sb.t_offset;
                    remaining -= 1;
                }
                sbl::CONST | sbl::FADDR | sbl::NONE => {
                    if first || lvl_prev != ctlvl || temp_prev != self.p5.tempstart.wrapping_sub(1) { exit = 1 } else { exit = 2 }
                    break;
                }
                _ => self.p5sk_error(),
            }
            s = self.si_uplink(s);
        }
        if exit == 1 {
            remaining = count;
            t_start = self.p5.tempstart;
            lvl_prev = ctlvl;
            exit = 2;
        }
        if exit == 2 {
            let mut n = remaining;
            let tlex = self.p5_gen_temp_lex(remaining);
            let a = BitAddress::from_unspec(self.own.id_value(tlex.sei()));
            let mut wa = a.wd + remaining - 1;
            while n > 0 {
                let k = n.min(2);
                let t = self.p5_stk_top(k);
                self.p5_stk_load(t, k);
                for _ in 0..k {
                    let p = self.p5.stk.stk_ptr;
                    wa = self.p5sk_store(p, wa, true);
                    let p = self.p5.stk.stk_ptr;
                    self.p5sk_del_stack_item(p); // this updates stkPtr
                }
                n -= k;
            }
        }
        if remaining < count { self.p5_stk_pop(count - remaining) }
        if pre_chaff != 0 { self.p5_stk_pop(pre_chaff) }
        self.p5.stking = save_stking;
        if above != STACK_NULL { put_back_junk(self) }
        VarComponent { w_size: count, wd: t_start, immutable: true, level: lvl_prev, ..VarComponent::new(vs::FRAME) }
    }

    pub fn p5_stk_new(&mut self) -> StackIndex {
        let h = self.p5.stk.stk_head;
        let old = self.si_uplink(h);
        self.set_si_uplink(h, STACK_NULL);
        self.p5.stk.stk_ptr = h;
        old
    }

    pub fn p5_stk_off(&mut self) { self.p5.stking = false }
    pub fn p5_stk_on(&mut self) { self.p5.stking = true }

    pub fn p5_stk_pop(&mut self, count: u32) {
        let save_stking = self.p5.stking;
        self.p5.stking = false;
        for _ in 0..count {
            let p = self.p5.stk.stk_ptr;
            let ds = self.p5_stk_data_index(p);
            if self.si_loaded(ds) { self.p5_out0(fop::qDIS) }
            let p = self.p5.stk.stk_ptr;
            self.p5sk_del_stack_item(p);
        }
        self.p5.stking = save_stking;
    }

    pub fn p5_stk_prefix(&mut self, sti: StackIndex) {
        if sti == STACK_NULL { return }
        let mut ts = sti;
        while self.si_uplink(ts) != STACK_NULL { ts = self.si_uplink(ts) }
        let h = self.p5.stk.stk_head;
        let bs = self.si_uplink(h);
        self.set_si_uplink(ts, bs);
        if bs == STACK_NULL { self.p5.stk.stk_ptr = ts } else { self.set_si_downlink(bs, ts) }
        self.set_si_uplink(h, sti);
        self.set_si_downlink(sti, h);
    }

    pub fn p5_stk_require(&mut self, n: StackPos) {
        let mut extra = 0;
        let mut s = self.p5.stk.stk_ptr;
        for _ in 0..n { s = self.si_downlink(s) }
        while s != self.p5.stk.stk_head {
            if !self.si_is_mark(s) && self.si_loaded(s) { extra += 1 }
            s = self.si_downlink(s);
        }
        if extra != 0 { self.p5_stk_dump() }
    }

    pub fn p5_stk_reset(&mut self) {
        while self.p5.stk.stk_ptr != self.p5.stk.stk_head {
            let p = self.p5.stk.stk_ptr;
            self.p5sk_del_stack_item(p);
        }
    }

    pub fn p5_stk_reset_to_mark(&mut self) {
        let mut n = 0;
        let mut s = self.p5.stk.stk_ptr;
        loop {
            if self.si_is_mark(s) {
                if s == self.p5.stk.stk_head { self.p5sk_error() } else { break }
            } else { n += 1 }
            s = self.si_downlink(s);
        }
        if n != 0 { self.p5sk_load_to_depth(n) }
    }

    pub fn p5_stk_restore(&mut self, s: StackIndex) {
        self.p5_stk_reset(); // free all but head
        let h = self.p5.stk.stk_head;
        self.set_si_uplink(h, s);
        self.p5.stk.stk_ptr = h;
        let mut s = s;
        while s != STACK_NULL {
            self.p5.stk.stk_ptr = s;
            s = self.si_uplink(s);
        }
    }

    pub fn p5_stk_room_for(&self, n: u32) -> bool { self.p5_stk_depth() + n <= self.p5.stk.u_bound }

    /// Store: stack is off when called. Store the top element at addr; if
    /// storeNew = FALSE and in memory, then generate POP instead.
    fn p5sk_store(&mut self, s: StackIndex, addr: TempAddr, store_new: bool) -> TempAddr {
        let mut addr = addr;
        let ds = self.p5_stk_data_index(s);
        let sb = self.si_backup(ds);
        if !self.si_loaded(ds) { return addr }
        if store_new || sb.where_ == sbl::NONE {
            let lvl = self.own.ctx_level(self.p5.tempcontext);
            self.p5sk_store_word(addr, lvl);
            self.set_si_backup(ds, StackBackup::frame(lvl, addr));
            addr = addr.wrapping_sub(1);
        } else {
            self.p5_out0(fop::qDIS);
        }
        self.set_si_loaded(ds, false);
        addr
    }

    /// StoreItems: not necessarily contiguously.
    fn p5sk_store_items(&mut self, start: StackIndex, count: u32) {
        let mut needed = 0;
        let mut last: DataStackIndex = STACK_NULL;
        let mut ts = start;
        let mut wa: u32 = 0;
        for _ in 0..count {
            if ts == STACK_NULL { self.p5sk_error() }
            let s = self.p5_stk_data_index(ts);
            if self.si_loaded(s) && self.si_backup(s).where_ == sbl::NONE { needed += 1 }
            last = s;
            ts = self.si_uplink(s);
        }
        if needed != 0 {
            let tlex = self.p5_gen_temp_lex(needed);
            let a = BitAddress::from_unspec(self.own.id_value(tlex.sei()));
            wa = a.wd + needed - 1;
        }
        ts = last;
        for _ in 0..count {
            let s = self.p5_stk_data_index(ts);
            if self.si_loaded(s) { wa = self.p5sk_store(s, wa, false) }
            ts = self.si_downlink(s);
        }
    }

    fn p5sk_store_word(&mut self, offset: TempAddr, lvl: u32) {
        let var = VarComponent { w_size: 1, wd: offset, level: lvl, ..VarComponent::new(vs::FRAME) };
        self.p5_store_component(var);
    }

    /// TempStore: store top of stack into contiguous temps.
    pub fn p5_stk_temp_store(&mut self, count: u32) -> VarComponent {
        let t = self.p5_stk_top(count);
        self.p5_stk_move_to_temp(t, count, 0)
    }

    pub fn p5_stk_top(&mut self, count: u32) -> StackIndex {
        let mut s = self.p5.stk.stk_ptr;
        for _ in 1..count { s = self.si_downlink(s) }
        if s == self.p5.stk.stk_head { self.p5sk_error() }
        s
    }

    pub fn p5_stk_un_mark(&mut self) {
        let mut n = 0;
        let mut s = self.p5.stk.stk_ptr;
        loop {
            if self.si_is_mark(s) {
                if s == self.p5.stk.stk_head { self.p5sk_error() } // fell off the end
                self.p5sk_del_stack_item(s);
                self.p5sk_load_to_depth(n); // make sure loaded, also forget from where
                self.p5_stk_incr(n); // remember how many things loaded
                return;
            }
            n += 1;
            s = self.si_downlink(s);
        }
    }

    pub fn p5_stk_vdepth(&mut self) -> StackPos { let h = self.p5.stk.stk_head; self.p5_stk_vdepth_of(h) }

    pub fn p5_stk_vdepth_of(&mut self, s: StackIndex) -> StackPos {
        let mut d = 0;
        let mut s = s;
        if s == STACK_NULL { self.p5sk_error() }
        loop {
            s = self.si_uplink(s);
            if s == STACK_NULL { return d }
            if !self.si_is_mark(s) { d += 1 }
        }
    }
}
