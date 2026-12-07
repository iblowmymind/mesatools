//! VarUtils (P5L): utilities on VarComponents and VarItems.

use super::*;
use crate::mesac::symops::BitAddress;

pub const PF_SIZE: usize = 4;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub var_count: u32,
    pub var_max: u32,
    pub pending_free: [VarIndex; PF_SIZE],
    pub pf_first: usize,
    pub pf_last: usize,
}

/// pfDebug (always TRUE in Mesa 14).
pub const PF_DEBUG: bool = true;

/// Inline.BITSHIFT on a 16-bit word.
pub fn bitshift(v: u32, n: i32) -> u32 {
    if n >= 0 { if n >= 16 { 0 } else { (v << n) & 0xFFFF } } else if -n >= 16 { 0 } else { (v & 0xFFFF) >> (-n) }
}

fn in_byte(v: u32) -> bool { v <= 255 }

impl Compiler {
    pub fn p5_adjust_component(&mut self, var: &mut VarComponent, r_sei: RecordSEIndex, f_sei: ISEIndex, t_bits: u32) {
        let length = self.own.rec_length(r_sei);
        let first = self.own.id_value(f_sei) == 0;
        if length < WORD_LENGTH5 {
            let delta = t_bits.wrapping_sub(length);
            if delta != 0 {
                if first {
                    let new_b = var.b_size + delta;
                    var.b_size = new_b % WORD_LENGTH5;
                    var.w_size = new_b / WORD_LENGTH5;
                } else {
                    self.p5_mod_component(var, 0, delta);
                }
            }
        }
    }

    /// AllLoaded: is completely on stack (there may be stuff above it, tho).
    pub fn p5_all_loaded(&mut self, r: VarIndex, junk_ok: bool) -> bool {
        if self.vi_tag(r) == vt::O {
            let var = self.vi_var(r);
            if var.tag == vs::STACK && (junk_ok || var.wd == 0) && var.bd == 0 && var.b_size == 0 {
                let sti = if var.wd != 0 { self.p5_stk_above(var.sti, var.wd, false) } else { var.sti };
                let loc = self.p5_stk_loc(sti, var.w_size);
                if let StackLocRec::OnStack { .. } = loc { return true }
            }
        }
        false
    }

    pub fn p5_component_for_lex(&mut self, l: Lexeme, allow_fields: bool) -> VarComponent {
        match l {
            Lexeme::Bdo(r) => self.p5_make_component(r, allow_fields),
            Lexeme::Se(sei) => self.p5_component_for_se(sei),
            Lexeme::Lit(lti) => VarComponent { w_size: 1, d1: self.own.lit_value(lti) as u32, ..VarComponent::new(vs::CONST) },
            Lexeme::Str(sti) => {
                let msti = self.own.master_string(sti);
                if self.own.st_kind(sti) == crate::mesac::symtab::lit::HEAP {
                    VarComponent { w_size: 2, wd: self.own.st_heap_info(sti), level: LG, immutable: true, ..VarComponent::new(vs::FRAME) }
                } else if self.own.st_local(msti) || self.data.switch('o') {
                    let level = if self.own.st_local(msti) { self.p5.curctxlvl - self.p5.catchcount } else { LG };
                    VarComponent { w_size: 1, wd: self.own.st_info(msti), level, ..VarComponent::new(vs::FADDR) }
                } else {
                    // NFS: changed wSize from 1 to 2 here.
                    VarComponent { w_size: 2, wd: self.own.st_info(msti), level: LG, op: aop::PAD, ..VarComponent::new(vs::LFADDR) }
                }
            }
            Lexeme::Stack(sti) => VarComponent { w_size: 1, sti, ..VarComponent::new(vs::STACK) },
        }
    }

    pub fn p5_component_for_se(&mut self, sei: ISEIndex) -> VarComponent {
        use crate::mesac::symtab::{xm, body, CBT_NULL};
        if sei == ISE_NULL { panic!("ComponentForSE: ISENull") }
        if self.own.id_link_space(sei) {
            let a = BitAddress::from_unspec(self.own.id_value(sei));
            return VarComponent { w_size: 2, wd: a.wd, ..VarComponent::new(vs::LINK) };
        }
        if self.own.id_constant(sei) {
            let v = self.own.id_value(sei);
            let (gfi, ep) = ((v >> 8) & 0xFF, v & 0xFF);
            match self.own.xfer_mode(self.own.id_type(sei)) {
                xm::PROC => {
                    let bti = self.own.id_info(sei);
                    if bti == CBT_NULL {
                        return VarComponent { w_size: 2, d1: gfi + 1, d2: ep, ..VarComponent::new(vs::CONST) };
                    }
                    match self.own.bb_nesting(bti) {
                        body::INNER => {
                            let lvl = self.own.bb_level(bti) - 1;
                            return VarComponent { w_size: 2, wd: self.own.bb_frame_offset(bti), level: lvl, op: aop::PAD, ..VarComponent::new(vs::LFADDR) };
                        }
                        body::OUTER => return VarComponent { w_size: 2, ep: self.own.bb_entry_index(bti), part: pdp::ALL, ..VarComponent::new(vs::PDESC) },
                        // ENDCASE falls out of the SELECT with var undefined
                        _ => return VarComponent::new(vs::FRAME),
                    }
                }
                xm::SIGNAL | xm::ERROR => {
                    if gfi != 0 { return VarComponent { w_size: 2, sig: ep, ..VarComponent::new(vs::SIGDESC) } }
                    return VarComponent { w_size: 2, d1: gfi, d2: ep, ..VarComponent::new(vs::CONST) };
                }
                xm::PROGRAM => {
                    if gfi == 1 && ep == 0 {
                        return VarComponent { w_size: 2, wd: 0, level: LG, op: aop::LENGTHEN, ..VarComponent::new(vs::LFADDR) };
                    }
                    panic!("ComponentForSE: program")
                }
                _ => panic!("ComponentForSE: xfer mode"),
            }
        }
        let a = BitAddress::from_unspec(self.own.id_value(sei));
        let s = self.own.id_info(sei);
        VarComponent {
            w_size: s / WORD_LENGTH5, b_size: s % WORD_LENGTH5,
            wd: a.wd, bd: a.bd, immutable: self.own.id_immutable(sei),
            level: self.own.ctx_level(self.own.id_ctx(sei)),
            ..VarComponent::new(vs::FRAME)
        }
    }

    pub fn p5_copy_lex(&mut self, l: Lexeme) -> Lexeme {
        match l { Lexeme::Bdo(r) => Lexeme::Bdo(self.p5_copy_var_item(r)), _ => l }
    }

    /// CopyToTemp: needs work for non aligned things; tsei, if # ISENull,
    /// is an available temp of the right size.
    pub fn p5_copy_to_temp(&mut self, r: VarIndex, tsei: ISEIndex) -> (VarComponent, ISEIndex) {
        let mut sei = tsei;
        let mut var;
        let (bd, b_size, w_size) = self.p5_var_alignment(r, md::LOAD);
        let w_s = self.p5_words(w_size, b_size);
        if self.vi_tag(r) == vt::O {
            let vv = self.vi_var(r);
            if vv.tag == vs::STACK && vv.bd == 0 && vv.b_size == 0 {
                let junk = vv.wd;
                let original_first = vv.sti;
                let sti = self.p5_stk_above(vv.sti, junk, false);
                if sei == ISE_NULL { // can store anywhere
                    var = self.p5_stk_move_to_temp(sti, w_s, junk);
                    let mut do_move = true;
                    if var.tag == vs::FRAME && var.level == self.own.ctx_level(self.p5.tempcontext) {
                        do_move = false;
                        let tlex = self.p5_create_temp_lex(var.wd, w_s);
                        sei = tlex.sei();
                        if var.wd >= self.p5.first_temp { // not somebody's immutable
                            self.p5_release_temp_lex(tlex); // will be freed after stmt
                        }
                    }
                    if do_move {
                        let tlex = self.p5_gen_temp_lex(w_s);
                        sei = tlex.sei();
                        let to = self.p5_var_for_lex(tlex);
                        let from = self.p5_o_var_item(var);
                        self.p5_var_var_assign(to, from, false);
                        var = self.p5_component_for_se(sei);
                    }
                } else {
                    var = self.p5_component_for_se(sei);
                    for i in (0..w_s).rev() {
                        let s = self.p5_stk_above(sti, i, false);
                        self.p5_stk_load(s, 1);
                        let mut tvar = var;
                        self.p5_field_of_component(&mut tvar, i, 0, 1, 0);
                        self.p5_store_component(tvar);
                    }
                    if junk != 0 {
                        self.p5_stk_load(original_first, junk); // in case they aren't on top
                        self.p5_stk_pop(junk);
                    }
                }
                self.p5_release_var_item(r);
                return (var, sei);
            }
        }
        if sei == ISE_NULL { sei = self.p5_gen_temp_lex(w_s).sei() }
        var = self.p5_component_for_se(sei);
        if w_s > 1 {
            var.w_size = w_size;
            var.b_size = b_size;
            if var.tag == vs::FRAME { var.bd = bd }
        }
        let rr = self.p5_o_var_item(var);
        self.p5_var_var_assign(rr, r, false);
        (var, sei)
    }

    fn p5vu_size_of(&self, r: VarIndex) -> u32 {
        match self.vi_tag(r) { vt::O => SIZE_O_VAR, vt::BO => SIZE_BO_VAR, vt::BDO => SIZE_BDO_VAR, _ => SIZE_IND_VAR }
    }

    pub fn p5_copy_var_item(&mut self, r: VarIndex) -> VarIndex {
        let tag = self.vi_tag(r);
        let rr = self.p5_gen_var_item(tag);
        let n = self.p5vu_size_of(r);
        for k in 0..n { let w = self.own.word(crate::mesac::alloc::CODE, r + k); self.own.set_word(crate::mesac::alloc::CODE, rr + k, w) }
        rr
    }

    /// EasilyLoadable: dir = store means it could be clobbered between loads.
    pub fn p5_easily_loadable(&mut self, var: VarComponent, dir: u32) -> VarComponent {
        let size = self.p5_words(var.w_size, var.b_size); // < 3
        if self.p5_easy_to_load(var, dir) { return var }
        if var.tag == vs::STACK && var.wd == 0 {
            let loc = self.p5_stk_loc(var.sti, size);
            if let StackLocRec::Contig { place } = loc {
                if place.where_ == sbl::FRAME {
                    let tvar = VarComponent { w_size: var.w_size, b_size: var.b_size, immutable: true, level: place.t_level, wd: place.t_offset, bd: var.bd, ..VarComponent::new(vs::FRAME) };
                    self.p5_stk_forget(var.sti, size);
                    return self.p5_easily_loadable(tvar, dir);
                }
            }
        }
        self.p5_load_component(var);
        self.p5_stk_temp_store(size)
    }

    /// EasyToLoad: dir = store means it could be clobbered between loads.
    pub fn p5_easy_to_load(&mut self, var: VarComponent, dir: u32) -> bool {
        let lvl;
        match var.tag {
            vs::CONST | vs::LINK | vs::LINKUP | vs::CADDR | vs::CODE => return true,
            vs::FADDR => lvl = var.level,
            // Mesa tests the local lvl here before setting it
            // (`IF lvl # lG OR switches['o] THEN RETURN[FALSE]`); in the
            // Xerox compiler's own output that test always fails, so a long
            // frame address is never easy to load (it goes to a temp).
            vs::LFADDR => return false,
            vs::FRAME => {
                if var.bd != 0 || var.b_size != 0 || !(1..=2).contains(&var.w_size) || (dir == md::STORE && !var.immutable) { return false }
                lvl = var.level;
            }
            vs::FRAMEUP => {
                if dir == md::STORE && !var.immutable { return false }
                lvl = var.level;
            }
            _ => return false,
        }
        if lvl == LZ { panic!("EasyToLoad: lZ") }
        lvl == LG || lvl == self.p5.curctxlvl
    }

    pub fn p5_field_of_component(&mut self, var: &mut VarComponent, wd: u32, bd: u32, w_size: u32, b_size: u32) {
        const MASK: [u32; 16] = [0o0, 0o1, 0o3, 0o7, 0o17, 0o37, 0o77, 0o177, 0o377, 0o777, 0o1777, 0o3777, 0o7777, 0o17777, 0o37777, 0o77777];
        let (mut w_size, mut b_size) = (w_size, b_size);
        self.p5_mod_component(var, wd, bd);
        if w_size == 0 && var.tag == vs::CONST {
            var.d1 = bitshift(var.d1, var.bd as i32 + b_size as i32 - WORD_LENGTH5 as i32) & MASK[b_size as usize];
            w_size = 1; b_size = 0;
        }
        self.p5vu_field_size_adjust(var, w_size, b_size);
    }

    pub fn p5_field_of_component_only(&mut self, var: &mut VarComponent, wd: u32, bd: u32, w_size: u32, b_size: u32) {
        if var.tag == vs::STACK { // throw away anything above this new field
            let b = var.bd + bd;
            let ws = self.p5_words(w_size, b_size);
            var.wd = var.wd + wd + b / WORD_LENGTH5;
            var.bd = b % WORD_LENGTH5;
            let s = self.p5_stk_above(var.sti, var.wd, false);
            self.p5_stk_keep_only(s, ws);
            self.p5vu_field_size_adjust(var, w_size, b_size);
        } else {
            self.p5_field_of_component(var, wd, bd, w_size, b_size);
        }
    }

    pub fn p5_field_of_var(&mut self, r: VarIndex, wd: u32, bd: u32, w_size: u32, b_size: u32) {
        let mod_field = |c: &mut Compiler, var: &mut VarComponent| {
            match var.tag {
                vs::FRAME => {
                    if var.level != LZ { panic!("FieldOfVar: level") }
                    let b = var.bd + bd;
                    var.wd = var.wd + wd + b / WORD_LENGTH5;
                    var.bd = b % WORD_LENGTH5;
                }
                vs::CODE => {
                    var.lti = LT_NULL;
                    let b = var.bd + bd;
                    var.wd = var.wd + wd + b / WORD_LENGTH5;
                    var.bd = b % WORD_LENGTH5;
                }
                _ => panic!("FieldOfVar: space"),
            }
            c.p5vu_field_size_adjust(var, w_size, b_size);
        };
        match self.vi_tag(r) {
            vt::O => {
                let mut v = self.vi_var(r);
                self.p5_field_of_component(&mut v, wd, bd, w_size, b_size);
                self.set_vi_var(r, v);
            }
            _ => {
                let mut v = self.vi_offset(r);
                mod_field(self, &mut v);
                self.set_vi_offset(r, v);
            }
        }
    }

    pub fn p5_field_of_var_only(&mut self, r: VarIndex, wd: u32, bd: u32, w_size: u32, b_size: u32) {
        if self.vi_tag(r) == vt::O {
            let mut v = self.vi_var(r);
            self.p5_field_of_component_only(&mut v, wd, bd, w_size, b_size);
            self.set_vi_var(r, v);
        } else {
            self.p5_field_of_var(r, wd, bd, w_size, b_size);
        }
    }

    /// FieldSizeAdjust: deal with INLINE expansions where you get a fullword
    /// field (from the procedure RETURN record) of a partial word field.
    fn p5vu_field_size_adjust(&mut self, var: &mut VarComponent, w_size: u32, b_size: u32) {
        let (mut w_size, mut b_size) = (w_size, b_size);
        if var.w_size == 0 && var.b_size != 0 {
            // 0 is a special case, allow to grow
            b_size = (w_size * WORD_LENGTH5 + b_size).min(var.b_size);
            w_size = 0;
        }
        var.w_size = w_size;
        var.b_size = b_size;
    }

    /// GenVarItem: returns the cb-relative index of a VarItem.
    pub fn p5_gen_var_item(&mut self, tag: u32) -> VarIndex {
        self.p5.vu.var_count += 1;
        self.p5.vu.var_max = self.p5.vu.var_max.max(self.p5.vu.var_count);
        let size = match tag { vt::O => SIZE_O_VAR, vt::BO => SIZE_BO_VAR, vt::BDO => SIZE_BDO_VAR, vt::IND => SIZE_IND_VAR, _ => panic!("GenVarItem") };
        self.p5_get_chunk(size)
    }

    /// Write a fresh VarItem header (free FALSE, tag) at r.
    pub fn p5vu_set_header(&mut self, r: VarIndex, tag: u32) {
        self.set_vi_free(r, false);
        self.set_vi_tag(r, tag);
    }

    pub fn p5_in_code(&mut self, r: VarIndex) -> bool {
        match self.vi_tag(r) {
            vt::O => self.vi_var(r).tag == vs::CODE,
            _ => self.vi_offset(r).tag == vs::CODE,
        }
    }

    pub fn p5_is_copy_known(&mut self, var: VarComponent) -> (bool, VarComponent) {
        let nope = (false, VarComponent::new(vs::FRAME));
        let w_s = self.p5_words(var.w_size, var.b_size);
        if var.tag != vs::STACK { return nope }
        let a = self.p5_stk_above(var.sti, var.wd, false);
        let mut sti = self.p5_stk_data_index(a);
        let t_level; let t_offset;
        let sb = self.si_backup(sti);
        match sb.where_ {
            sbl::FRAME => { t_level = sb.t_level; t_offset = sb.t_offset }
            sbl::CONST => {
                if var.b_size == 0 && var.bd == 0 {
                    match w_s {
                        1 => return (true, VarComponent { w_size: 1, d1: sb.value, ..VarComponent::new(vs::CONST) }),
                        2 => {
                            let a = self.p5_stk_above(sti, 1, false);
                            let nsti = self.p5_stk_data_index(a);
                            let bb2 = self.si_backup(nsti);
                            if bb2.where_ == sbl::CONST {
                                return (true, VarComponent { w_size: 1, d1: sb.value, d2: bb2.value, ..VarComponent::new(vs::CONST) });
                            }
                            return nope;
                        }
                        _ => return nope,
                    }
                }
                return nope;
            }
            _ => return nope,
        }
        for i in 1..w_s {
            let a = self.p5_stk_above(sti, 1, false);
            sti = self.p5_stk_data_index(a);
            let sb = self.si_backup(sti);
            if sb.where_ != sbl::FRAME || sb.t_level != t_level || sb.t_offset != t_offset + i { return nope }
        }
        (true, VarComponent { w_size: var.w_size, b_size: var.b_size, wd: t_offset, level: t_level, bd: var.bd, ..VarComponent::new(vs::FRAME) })
    }

    pub fn p5_long_var_address(&mut self, r: VarIndex) -> bool {
        match self.vi_tag(r) {
            vt::O => {
                if self.data.switch('o') { return false }
                let v = self.vi_var(r);
                v.tag == vs::FRAME && v.level == LG
            }
            vt::BO | vt::IND => { let b = self.vi_base(r); self.p5_words(b.w_size, b.b_size) > 1 }
            vt::BDO => {
                let d = self.vi_disp(r); let b = self.vi_base(r);
                self.p5_words(d.w_size, d.b_size) > 1 || self.p5_words(b.w_size, b.b_size) > 1
            }
            _ => panic!("LongVarAddress"),
        }
    }

    pub fn p5_mod_component(&mut self, var: &mut VarComponent, wd: u32, bd: u32) {
        match var.tag {
            vs::STACK => {
                let b = var.bd + bd;
                let dwd = wd.wrapping_add(b / WORD_LENGTH5) & 0xFFFF;
                if dwd != 0 {
                    let nsti = self.p5_stk_above(var.sti, var.wd.wrapping_add(dwd) & 0xFFFF, false);
                    var.sti = nsti;
                    var.wd = 0;
                }
                var.bd = b % WORD_LENGTH5;
            }
            vs::FRAME => {
                let b = var.bd + bd;
                var.wd = var.wd.wrapping_add(wd).wrapping_add(b / WORD_LENGTH5) & 0xFFFF; // CARDINAL
                var.bd = b % WORD_LENGTH5;
            }
            vs::LFADDR => {
                if var.level == LG && !self.data.switch('o') { panic!("ModComponent: lfaddr") }
                if bd != 0 { panic!("ModComponent: lfaddr bd") }
                if var.op == aop::LENGTHEN && wd == 0 {
                    *var = VarComponent { w_size: var.w_size, wd: var.wd, level: var.level, ..VarComponent::new(vs::FADDR) };
                } else if var.op == aop::PAD && wd == 1 {
                    *var = VarComponent { w_size: var.w_size, wd: 1, level: var.level, ..VarComponent::new(vs::FADDR) };
                } else { panic!("ModComponent: lfaddr op") }
            }
            vs::CODE => {
                var.lti = LT_NULL;
                let b = var.bd + bd;
                var.wd = var.wd.wrapping_add(wd).wrapping_add(b / WORD_LENGTH5) & 0xFFFF; // CARDINAL
                var.bd = b % WORD_LENGTH5;
            }
            vs::CONST => {
                let b = var.bd + bd;
                match wd.wrapping_add(b / WORD_LENGTH5) & 0xFFFF {
                    0 => {}
                    1 => var.d1 = var.d2,
                    _ => panic!("ModComponent: const"),
                }
                var.bd = b % WORD_LENGTH5;
            }
            vs::PDESC => {
                if var.part == pdp::ALL && bd == 0 {
                    if wd == 0 { var.part = pdp::HIGH } else if wd == 1 { var.part = pdp::LOW } else { panic!("ModComponent: pdesc") }
                } else { panic!("ModComponent: pdesc") }
            }
            _ => panic!("ModComponent: space"),
        }
    }

    pub fn p5_normalize_exp(&mut self, r: VarIndex, tempsei: ISEIndex, code_ok: bool) -> (u32, bool, ISEIndex) {
        let mut tsei = tempsei;
        let long;
        let (_, b_size, w_size) = self.p5_var_alignment(r, md::LOAD);
        let nwords = self.p5_words(w_size, b_size);
        if nwords <= 2 { self.p5_load_var(r); long = false }
        else if code_ok || !self.p5_in_code(r) { long = self.p5_load_address(r, code_ok) }
        else {
            if tsei == ISE_NULL { tsei = self.p5_gen_anon_lex(nwords).sei() }
            let (tvar, s) = self.p5_copy_to_temp(r, tsei);
            tsei = s;
            let a = self.p5_addr_component(tvar);
            self.p5_load_component(a);
            long = false;
        }
        (nwords, long, tsei)
    }

    pub fn p5_normal_lex(&mut self, nwords: u32, long: bool, code: bool) -> Lexeme {
        if nwords <= 2 { self.p5_tos_lex(nwords) }
        else if code { self.p5_tos_code_addr_lex(nwords) }
        else { self.p5_tos_addr_lex(nwords, long) }
    }

    pub fn p5_o_var_item(&mut self, var: VarComponent) -> VarIndex {
        let r = self.p5_gen_var_item(vt::O);
        self.p5vu_set_header(r, vt::O);
        self.set_vi_var(r, var);
        r
    }

    pub fn p5_release_lex(&mut self, lex: Lexeme) {
        if let Lexeme::Bdo(r) = lex { self.p5_release_var_item(r) }
    }

    pub fn p5_release_var_item(&mut self, r: VarIndex) {
        let bad = r == VAR_NULL || self.vi_free(r) || (PF_DEBUG && self.p5.vu.pending_free.contains(&r));
        if bad { panic!("BadRelease[{r}]") }
        if !PF_DEBUG { self.p5vu_release_really(r) } else {
            self.p5.vu.pf_last = (self.p5.vu.pf_last + 1) % PF_SIZE;
            if self.p5.vu.pf_last == self.p5.vu.pf_first {
                let x = self.p5.vu.pending_free[self.p5.vu.pf_first];
                self.p5vu_release_really(x);
                self.p5.vu.pf_first = (self.p5.vu.pf_first + 1) % PF_SIZE;
            }
            let l = self.p5.vu.pf_last;
            self.p5.vu.pending_free[l] = r;
        }
    }

    fn p5vu_release_really(&mut self, r: VarIndex) {
        if r == VAR_NULL { return }
        self.p5.vu.var_count -= 1;
        let n = self.p5vu_size_of(r);
        self.p5_free_chunk(r, n);
    }

    /// ReusableCopies: make sure r has reusable pointer parts.
    pub fn p5_reusable_copies(&mut self, r: VarIndex, dir: u32, stack_ok: bool, stack_free: bool) -> (VarIndex, VarIndex) {
        let mut first = r; // in case it's already reusable
        let mut do_bo = false;
        match self.vi_tag(r) {
            vt::O => if !stack_ok {
                let var = self.vi_var(r);
                match var.tag {
                    vs::STACK => {
                        let mut stor_it = stack_free;
                        if !stor_it {
                            let (known_copy, cvar) = self.p5_is_copy_known(var);
                            if known_copy {
                                let next = self.p5_o_var_item(cvar);
                                return (first, next);
                            }
                            stor_it = true;
                        }
                        if stor_it {
                            let tvar = self.p5_copy_to_temp(r, ISE_NULL).0;
                            first = self.p5_o_var_item(tvar);
                        }
                    }
                    vs::FRAMEUP => if !var.immutable { do_bo = true },
                    _ => {}
                }
            },
            vt::BO => {
                let base = self.vi_base(r);
                if base.tag == vs::STACK && !stack_free {
                    let (known_copy, cvar) = self.p5_is_copy_known(base);
                    if known_copy {
                        let next = self.p5_gen_var_item(vt::BO);
                        let off = self.vi_offset(r);
                        self.p5vu_set_header(next, vt::BO);
                        self.set_vi_base(next, cvar);
                        self.set_vi_offset(next, off);
                        return (first, next);
                    }
                }
                do_bo = true;
            }
            vt::IND => {
                if self.vi_packtag(r) == ptag::PACKED {
                    let b = self.vi_base(r);
                    let b = self.p5_easily_loadable(b, dir);
                    self.set_vi_base(r, b);
                    let i = self.vi_index(r);
                    let i = self.p5_easily_loadable(i, dir);
                    self.set_vi_index(r, i);
                } else { do_bo = true }
            }
            _ => do_bo = true,
        }
        if do_bo {
            let bor = self.p5_make_bo(r);
            let b = self.vi_base(bor);
            let b = self.p5_easily_loadable(b, dir);
            self.set_vi_base(bor, b);
            first = bor;
        }
        let next = self.p5_copy_var_item(first);
        (first, next)
    }

    /// StackSpareAddr: no excess stack depth required to load address of r.
    pub fn p5_stack_spare_addr(&mut self, r: VarIndex) -> bool {
        match self.vi_tag(r) {
            vt::O => {
                let vv = self.vi_var(r);
                match vv.tag {
                    vs::CODE => true,
                    vs::LINKUP | vs::FRAMEUP => vv.delta == 0,
                    vs::FRAME => in_byte(vv.wd),
                    _ => false,
                }
            }
            vt::BO => {
                let oo = self.vi_offset(r);
                if (oo.tag == vs::FRAME || oo.tag == vs::CODE) && oo.wd != 0 { return false }
                let base = self.vi_base(r);
                let br = self.p5_o_var_item(base);
                let op_free = self.p5_stack_spare_load(br);
                self.p5_release_var_item(br);
                op_free
            }
            _ => false,
        }
    }

    /// StackSpareLoad: no excess stack depth required to load r.
    pub fn p5_stack_spare_load(&mut self, r: VarIndex) -> bool {
        match self.vi_tag(r) {
            vt::O => {
                let vv = self.vi_var(r);
                match vv.tag {
                    vs::CODE | vs::CADDR | vs::CONST | vs::PDESC | vs::LINKUP | vs::FRAMEUP => true,
                    vs::FRAME | vs::FADDR => in_byte(vv.wd),
                    vs::LFADDR => if vv.level == LG && !self.data.switch('o') { in_byte(vv.wd) } else { false },
                    vs::STACK => vv.wd == 0 && vv.bd == 0 && vv.b_size == 0,
                    _ => false,
                }
            }
            vt::BO => {
                let oo = self.vi_offset(r);
                if (oo.tag == vs::FRAME || oo.tag == vs::CODE) && !in_byte(oo.wd) { return false }
                let base = self.vi_base(r);
                let br = self.p5_o_var_item(base);
                let op_free = self.p5_stack_spare_load(br);
                self.p5_release_var_item(br);
                op_free
            }
            _ => false,
        }
    }

    pub fn p5_tos_addr_lex(&mut self, size: u32, long: bool) -> Lexeme {
        let r = self.p5_gen_var_item(vt::BO);
        let base = self.p5_tos_component(if long { 2 } else { 1 });
        if size == 0 { panic!("TOSAddrLex") }
        self.p5vu_set_header(r, vt::BO);
        self.set_vi_base(r, base);
        self.set_vi_offset(r, VarComponent { w_size: size, ..VarComponent::new(vs::FRAME) });
        Lexeme::Bdo(r)
    }

    pub fn p5_tos_code_addr_lex(&mut self, size: u32) -> Lexeme {
        let r = self.p5_gen_var_item(vt::BO);
        let base = self.p5_tos_component(1);
        if size == 0 { panic!("TOSCodeAddrLex") }
        self.p5vu_set_header(r, vt::BO);
        self.set_vi_base(r, base);
        self.set_vi_offset(r, VarComponent { w_size: size, ..VarComponent::new(vs::CODE) });
        Lexeme::Bdo(r)
    }

    pub fn p5_tos_component(&mut self, size: u32) -> VarComponent {
        if size == 0 { panic!("TOSComponent") }
        let sti = self.p5_stk_top(size);
        VarComponent { w_size: size, sti, ..VarComponent::new(vs::STACK) }
    }

    pub fn p5_tos_lex(&mut self, size: u32) -> Lexeme {
        match size {
            0 => panic!("TOSLex"),
            1 => return Lexeme::Stack(self.p5_stk_top(1)),
            _ => {}
        }
        let r = self.p5_gen_var_item(vt::O);
        let sti = self.p5_stk_top(size);
        self.p5vu_set_header(r, vt::O);
        self.set_vi_var(r, VarComponent { w_size: size, sti, ..VarComponent::new(vs::STACK) });
        Lexeme::Bdo(r)
    }

    pub fn p5_var_address_easy(&mut self, r: VarIndex) -> bool {
        match self.vi_tag(r) {
            vt::O => {
                let vv = self.vi_var(r);
                let cl = self.p5.curctxlvl;
                match vv.tag {
                    vs::CODE => true,
                    vs::LINKUP => vv.delta == 0,
                    vs::FRAME => vv.level == LG || vv.level == cl,
                    vs::FRAMEUP => vv.delta == 0 && (vv.level == LG || vv.level == cl),
                    _ => false,
                }
            }
            vt::BO => {
                let oo = self.vi_offset(r);
                let base = self.vi_base(r);
                match oo.tag {
                    vs::FRAME if oo.wd == 0 && oo.level == LZ => self.p5_easy_to_load(base, md::STORE),
                    vs::CODE if oo.wd == 0 => self.p5_easy_to_load(base, md::STORE),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// VarAlignment: (bd, bSize, wSize).
    pub fn p5_var_alignment(&mut self, r: VarIndex, dir: u32) -> (u32, u32, u32) {
        let bd;
        let c;
        if self.vi_tag(r) == vt::O {
            c = self.vi_var(r);
            match c.tag {
                vs::FRAME => bd = c.bd,
                vs::CODE | vs::STACK | vs::CONST => { if dir == md::STORE { panic!("VarAlignment") } bd = c.bd }
                _ => { if dir == md::STORE { panic!("VarAlignment") } bd = 0 }
            }
        } else {
            c = self.vi_offset(r);
            match c.tag {
                vs::FRAME => bd = c.bd,
                vs::CODE => { if dir == md::STORE { panic!("VarAlignment") } bd = c.bd }
                _ => panic!("VarAlignment"),
            }
        }
        (bd, c.b_size, c.w_size)
    }

    pub fn p5_var_final(&mut self) {
        self.p5.vu.pending_free = [VAR_NULL; PF_SIZE]; // don't bother to free, tables reset next
    }

    pub fn p5_var_for_lex(&mut self, l: Lexeme) -> VarIndex {
        let var = match l {
            Lexeme::Bdo(r) => return r,
            _ => self.p5_component_for_lex(l, false),
        };
        self.p5_o_var_item(var)
    }

    /// VarStackWords: number of words on the virtual stack.
    pub fn p5_var_stack_words(&mut self, r: VarIndex) -> u32 {
        let mut n_w = 0;
        let mut add = |c: &Compiler, v: VarComponent| if v.tag == vs::STACK { n_w += c.p5_words(v.w_size, v.b_size) };
        match self.vi_tag(r) {
            vt::O => add(self, self.vi_var(r)),
            vt::BO => add(self, self.vi_base(r)),
            vt::BDO => { add(self, self.vi_base(r)); add(self, self.vi_disp(r)) }
            vt::IND => { add(self, self.vi_base(r)); add(self, self.vi_index(r)) }
            _ => {}
        }
        n_w
    }
}
