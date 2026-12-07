//! VarBasics (P5L): addresses, base+offset forms, and VarVarAssign.

use super::*;
use crate::mesac::symtab::lit;

/// PrincOps.framelink, localbase.
pub const FRAMELINK: u32 = 0;
pub const LOCALBASE: u32 = 0;

/// PrincOps.FieldDescriptor [offset: BYTE, posn: [0..16), size: [1..16]].
pub fn field_descriptor(offset: u32, posn: u32, size: u32) -> u32 {
    ((offset & 0xFF) << 8) | ((posn & 0xF) << 4) | (size.wrapping_sub(1) & 0xF)
}

impl Compiler {
    pub fn p5_addr_component(&mut self, var: VarComponent) -> VarComponent {
        match var.tag {
            vs::CODE => return VarComponent { w_size: 1, wd: var.wd, ..VarComponent::new(vs::CADDR) },
            vs::FRAME => {
                if var.level != LG || self.data.switch('o') {
                    return VarComponent { w_size: 1, level: var.level, wd: var.wd, ..VarComponent::new(vs::FADDR) };
                }
                return VarComponent { w_size: 2, level: LG, wd: var.wd, op: aop::PAD, ..VarComponent::new(vs::LFADDR) };
            }
            vs::FRAMEUP => {
                let base = VarComponent { w_size: var.pw_size, wd: var.wd, level: var.level, immutable: var.immutable, ..VarComponent::new(vs::FRAME) };
                if var.delta == 0 { return base }
                self.p5_load_component(base);
                self.p5_gen_add(var.delta, base.w_size > 1);
                return self.p5_tos_component(base.w_size);
            }
            vs::LINKUP => {
                if var.delta == 0 { return VarComponent { w_size: 2, wd: var.wd, ..VarComponent::new(vs::LINK) } }
                self.p5_out1(fop::qLLK, var.wd);
                self.p5_gen_add(var.delta, true);
                return self.p5_tos_component(2);
            }
            vs::STACK => {
                if var.wd == 0 && var.bd == 0 {
                    let loc = self.p5_stk_loc(var.sti, var.w_size);
                    if let StackLocRec::Contig { place } = loc {
                        if place.where_ == sbl::FRAME {
                            self.p5_stk_forget(var.sti, var.w_size);
                            return VarComponent { w_size: 1, level: place.t_level, wd: place.t_offset, ..VarComponent::new(vs::FADDR) };
                        }
                    }
                }
            }
            vs::CADDR => panic!("AddrComponent: caddr"), // nobody should be taking the address of a code address
            _ => {} // faddr, link, const, pdesc
        }
        // put it in a temp, generate addr of temp
        let r = self.p5_o_var_item(var);
        let t = self.p5_copy_to_temp(r, ISE_NULL).0;
        self.p5_addr_component(t)
    }

    pub fn p5_addr_for_var(&mut self, r: VarIndex, code_ok: bool) -> VarComponent {
        let avar;
        let mut load_it = false;
        match self.vi_tag(r) {
            vt::O => {
                let v = self.vi_var(r);
                if !code_ok && v.tag == vs::CODE { panic!("AddrForVar: code") }
                avar = self.p5_addr_component(v);
            }
            vt::BO => {
                let oo = self.vi_offset(r);
                let mut vv = self.vi_base(r);
                match oo.tag {
                    vs::FRAME => {
                        if oo.level == LZ && oo.wd == 0 { avar = vv }
                        else {
                            match vv.tag {
                                vs::FADDR => { vv.wd += oo.wd; self.set_vi_base(r, vv); avar = vv }
                                vs::LFADDR if !self.data.switch('o') && vv.level == LG => { vv.wd += oo.wd; self.set_vi_base(r, vv); avar = vv }
                                _ => { load_it = true; avar = vv }
                            }
                        }
                    }
                    vs::CODE => { if code_ok && oo.wd == 0 { avar = vv } else { load_it = true; avar = vv } }
                    _ => panic!("AddrForVar: offset"),
                }
            }
            _ => { load_it = true; avar = VarComponent::new(vs::FRAME) }
        }
        if load_it {
            let long = self.p5_load_address(r, code_ok);
            return self.p5_tos_component(if long { 2 } else { 1 });
        }
        self.p5_release_var_item(r);
        avar
    }

    pub fn p5_base_component(&mut self, lvl: u32) -> VarComponent {
        let cl = self.p5.curctxlvl;
        if lvl >= cl { panic!("BaseComponent") }
        if lvl + 1 == cl {
            return VarComponent { w_size: 1, immutable: true, wd: FRAMELINK, level: cl, ..VarComponent::new(vs::FRAME) };
        }
        self.p5_out1(fop::qLL, FRAMELINK);
        for _ in lvl + 1..cl { self.p5_out1(fop::qR, FRAMELINK - LOCALBASE) }
        self.p5_tos_component(1)
    }

    pub fn p5_gen_add(&mut self, delta: u32, long: bool) {
        let n = if long { 2 } else { 1 };
        let t = self.p5_stk_top(n);
        self.p5_stk_load(t, n);
        self.p5_out1(fop::qLI, delta & 0xFFFF);
        self.p5_out0(if long { fop::qADC } else { fop::qADD });
    }

    pub fn p5_gen_and(&mut self, delta: u32) {
        self.p5_out1(fop::qLI, delta & 0xFFFF);
        self.p5_out0(fop::qAND);
    }

    pub fn p5_gen_rfc(&mut self, wd: u32, bd: u32, len: u32) {
        let mut wd = wd;
        if bd == 0 && len == 16 {
            if wd > 255 { self.p5_gen_add(wd - 255, false); wd = 255 }
            self.p5_out1(fop::qRC, wd);
        } else {
            if wd > 255 { self.p5_gen_add(wd - 255, false); wd = 255 }
            self.p5_out1(fop::qLI, field_descriptor(wd, bd, len));
            self.p5_out0(fop::qRCFS);
        }
    }

    pub fn p5_gen_shift(&mut self, delta: i32) {
        let d = delta as u16 as i16;
        if (-15..=15).contains(&d) { self.p5_out1(fop::qSHIFTSB, (delta as u32) & 0xFFFF) }
        else { self.p5_out0(fop::qDIS); self.p5_out1(fop::qLI, 0) }
    }

    pub fn p5_load_address(&mut self, r: VarIndex, code_ok: bool) -> bool {
        if self.vi_tag(r) == vt::O {
            let v = self.vi_var(r);
            let avar = self.p5_addr_component(v);
            let long = avar.tag == vs::LFADDR && avar.level == LG && !self.data.switch('o');
            self.p5_release_var_item(r);
            if avar.tag == vs::CADDR && !code_ok { panic!("LoadAddress: caddr") }
            self.p5_load_component(avar);
            return long;
        }
        let bor = self.p5_make_bo(r);
        if bor == VAR_NULL { self.p5_code_not_implemented() }
        let mut base = self.vi_base(bor);
        let offset = self.vi_offset(bor);
        self.p5_release_var_item(bor);
        let long = self.p5_words(base.w_size, base.b_size) > 1;
        let mut owd;
        match offset.tag {
            vs::FRAME => {
                if offset.level != LZ { self.p5_code_not_implemented() }
                owd = offset.wd;
            }
            vs::CODE => {
                if !code_ok || long { panic!("LoadAddress: code") }
                owd = offset.wd;
            }
            _ => panic!("LoadAddress: offset"),
        }
        match base.tag {
            vs::FADDR => if base.wd + owd <= 255 { base.wd += owd; owd = 0 },
            vs::LFADDR => if base.level == LG && self.data.switch('o') && base.wd + owd <= 255 { base.wd += owd; owd = 0 },
            _ => {}
        }
        self.p5_load_component(base);
        if owd != 0 { self.p5_gen_add(owd, long) }
        long
    }

    pub fn p5_load_both(&mut self, at_c1: &mut VarComponent, at_c2: &mut VarComponent, abelian: bool) {
        self.p5vb_load_both_internal(at_c1, at_c2, abelian);
    }

    fn p5vb_load_both_internal(&mut self, at_c1: &mut VarComponent, at_c2: &mut VarComponent, abelian: bool) -> (u32, u32) {
        let c1 = *at_c1;
        let mut c2 = *at_c2;
        let (mut c1_loaded, mut c2_loaded) = (false, false);
        let (mut c1_depth, mut c2_depth) = (0, 0);
        let c1_size = self.p5_words(c1.w_size, c1.b_size);
        let c2_size = self.p5_words(c2.w_size, c2.b_size);
        if c1.tag == vs::STACK && c1.bd == 0 && c1.b_size == 0 {
            if let StackLocRec::OnStack { depth } = self.p5_stk_loc(c1.sti, c1_size) { c1_depth = depth; c1_loaded = true }
        }
        if c2.tag == vs::STACK && c2.bd == 0 && c2.b_size == 0 {
            if let StackLocRec::OnStack { depth } = self.p5_stk_loc(c2.sti, c2_size) { c2_depth = depth; c2_loaded = true }
        }
        let load_both = 'b: {
            if !(c1_loaded || c2_loaded) { break 'b true }
            if c1_loaded && c2_loaded {
                if c1_depth == c2_size && c2_depth == 0 { return (c1_size, c2_size) }
                if abelian && c2_depth == c1_size && c1_depth == 0 { return (c2_size, c1_size) }
                break 'b true; // considered unlikely
            }
            if c1_loaded {
                if c1_depth != 0 { self.p5_load_component(c1) }
                self.p5_load_component(c2);
                return (c1_size, c2_size);
            }
            // c2Loaded
            if c2_depth != 0 { self.p5_load_component(c2); c2 = self.p5_tos_component(c2_size) }
            if !abelian && (c1_size > 1 || c2_size > 1) { c2 = self.p5_stk_temp_store(c2_size) }
            self.p5_load_component(c1);
            if !abelian { self.p5_load_component(c2) }
            return if abelian { (c2_size, c1_size) } else { (c1_size, c2_size) };
        };
        let _ = load_both;
        self.p5_load_component(c1);
        self.p5_load_component(c2);
        (c1_size, c2_size)
    }

    /// LoadSum: atB and atD are of size IN [1..2].
    pub fn p5_load_sum(&mut self, at_b: &mut VarComponent, at_d: &mut VarComponent) -> u32 {
        const ADD_OP: [[Byte; 2]; 2] = [[fop::qADD, fop::qACD], [fop::qADC, fop::qDADD]];
        let (s1, s2) = self.p5vb_load_both_internal(at_b, at_d, true);
        self.p5_out0(ADD_OP[s1 as usize - 1][s2 as usize - 1]);
        s1.max(s2)
    }

    pub fn p5_make_bo(&mut self, r: VarIndex) -> VarIndex {
        if self.vi_tag(r) == vt::BO { return r }
        let bor = self.p5_gen_var_item(vt::BO);
        self.p5vu_set_header(bor, vt::BO); // set tag
        let mut base; let mut disp; let mut offset;
        match self.vi_tag(r) {
            vt::O => {
                let mut var = self.vi_var(r);
                let vb_size = var.b_size;
                let vw_size = var.w_size;
                let w_s = self.p5_words(vw_size, vb_size);
                self.p5_release_var_item(r);
                // the offset's wSize and bSize are NULL until set below
                let mut off;
                match var.tag {
                    vs::FRAMEUP => {
                        self.set_vi_base(bor, VarComponent { w_size: var.pw_size, wd: var.wd, level: var.level, immutable: var.immutable, ..VarComponent::new(vs::FRAME) });
                        self.set_vi_offset(bor, VarComponent { w_size: vw_size, wd: var.delta, ..VarComponent::new(vs::FRAME) });
                        return bor;
                    }
                    vs::LINKUP => {
                        self.set_vi_base(bor, VarComponent { w_size: 2, wd: var.wd, ..VarComponent::new(vs::LINK) });
                        self.set_vi_offset(bor, VarComponent { w_size: vw_size, wd: var.delta, ..VarComponent::new(vs::FRAME) });
                        return bor;
                    }
                    vs::CODE => off = VarComponent { bd: var.bd, ..VarComponent::new(vs::CODE) },
                    vs::FRAME => off = VarComponent { bd: var.bd, ..VarComponent::new(vs::FRAME) },
                    vs::STACK => {
                        off = VarComponent { bd: var.bd, ..VarComponent::new(vs::FRAME) };
                        var.w_size = w_s; var.b_size = 0; var.bd = 0;
                    }
                    vs::CONST => {
                        if w_s == 1 {
                            off = VarComponent { bd: var.bd, ..VarComponent::new(vs::FRAME) }; // can't index packed in code anyway
                            var.w_size = w_s; var.b_size = 0; var.bd = 0;
                        } else { // wS = 2
                            let konst = [var.d1 as u16, var.d2 as u16];
                            off = VarComponent { bd: var.bd, ..VarComponent::new(vs::CODE) };
                            let lti = self.own.lit_find_descriptor(&konst);
                            if self.own.lt_kind(lti) != lit::LONG { panic!("MakeBo: literal") }
                            if self.own.lt_code_index(lti) == 0 {
                                let ci = self.p5_move_to_code_word();
                                self.own.set_lt_code_index(lti, ci);
                                self.p5_write_code_word(konst[0] as u32);
                                self.p5_write_code_word(konst[1] as u32);
                                self.p5_record_constant(ci, 2);
                            }
                            var = VarComponent { w_size: 2, wd: self.own.lt_code_index(lti), ..VarComponent::new(vs::CODE) };
                        }
                    }
                    _ => panic!("MakeBo: space"),
                }
                let b = self.p5_addr_component(var);
                self.set_vi_base(bor, b);
                off.w_size = vw_size;
                off.b_size = vb_size;
                self.set_vi_offset(bor, off);
                return bor;
            }
            vt::BDO => { disp = self.vi_disp(r); base = self.vi_base(r); offset = self.vi_offset(r) }
            vt::IND => {
                base = self.vi_base(r);
                disp = self.vi_index(r);
                offset = self.vi_offset(r);
                if self.vi_packtag(r) == ptag::PACKED { self.p5_release_var_item(bor); return VAR_NULL }
                let e_words = self.vi_ewords(r);
                if e_words != 1 {
                    if disp.tag == vs::CONST {
                        let ld = (disp.d1 & 0xFFFF) * e_words;
                        disp.d1 = ld & 0xFFFF;
                        if ld >> 16 != 0 { disp.w_size = 2; disp.d2 = ld >> 16 }
                    } else {
                        self.p5_load_component(disp);
                        self.p5_out1(fop::qLI, e_words);
                        if self.vi_simple(r) {
                            self.p5_out0(fop::qMUL);
                            disp = self.p5_tos_component(1);
                        } else {
                            self.p5_out0(fop::qAMUL);
                            self.p5_out0(fop::qREC);
                            disp = self.p5_tos_component(2);
                        }
                    }
                }
            }
            _ => panic!("MakeBo: tag"),
        }
        self.p5_release_var_item(r);
        if disp.tag == vs::CONST && disp.w_size == 1 && disp.b_size == 0 {
            let owd = match offset.tag { vs::FRAME | vs::CODE => offset.wd, _ => panic!("MakeBo: offset") };
            let ld = owd + (disp.d1 & 0xFFFF);
            if ld >> 16 == 0 {
                self.p5_mod_component(&mut offset, disp.d1 & 0xFFFF, 0);
                self.set_vi_base(bor, base);
                self.set_vi_offset(bor, offset);
                return bor;
            }
        }
        let bp_size = self.p5_load_sum(&mut base, &mut disp);
        let t = self.p5_tos_component(bp_size);
        self.set_vi_base(bor, t);
        self.set_vi_offset(bor, offset);
        bor
    }

    pub fn p5_make_component(&mut self, r: VarIndex, allow_fields: bool) -> VarComponent {
        let w_s;
        match self.vi_tag(r) {
            vt::O => { let v = self.vi_var(r); self.p5_release_var_item(r); return v }
            vt::BO => {
                let oo = self.vi_offset(r);
                let bb = self.vi_base(r);
                let mut var = None;
                match oo.tag {
                    vs::CODE => if bb.tag == vs::CADDR {
                        var = Some(VarComponent { w_size: oo.w_size, b_size: oo.b_size, wd: bb.wd + oo.wd, bd: oo.bd, ..VarComponent::new(vs::CODE) });
                    },
                    vs::FRAME => match bb.tag {
                        vs::FADDR => if bb.level == LG || bb.level == self.p5.curctxlvl {
                            if bb.level == LG && !self.data.switch('o') { panic!("MakeComponent: faddr lG") }
                            var = Some(VarComponent { w_size: oo.w_size, b_size: oo.b_size, level: bb.level, wd: bb.wd + oo.wd, bd: oo.bd, ..VarComponent::new(vs::FRAME) });
                        },
                        vs::LFADDR => if !self.data.switch('o') && bb.level == LG {
                            var = Some(VarComponent { w_size: oo.w_size, b_size: oo.b_size, level: bb.level, wd: bb.wd + oo.wd, bd: oo.bd, ..VarComponent::new(vs::FRAME) });
                        },
                        vs::FRAME => if !allow_fields && bb.b_size == 0 && (1..=2).contains(&bb.w_size) && oo.b_size == 0 && oo.w_size == 1 && oo.level == LZ {
                            var = Some(VarComponent { w_size: oo.w_size, level: bb.level, wd: bb.wd, pw_size: bb.w_size, delta: oo.wd, immutable: bb.immutable, ..VarComponent::new(vs::FRAMEUP) });
                        },
                        vs::LINK => if !allow_fields && oo.b_size == 0 && (1..=2).contains(&oo.w_size) && oo.level == LZ {
                            var = Some(VarComponent { w_size: oo.w_size, wd: bb.wd, delta: oo.wd, ..VarComponent::new(vs::LINKUP) });
                        },
                        _ => {}
                    },
                    _ => panic!("MakeComponent: offset"),
                }
                if let Some(v) = var { self.p5_release_var_item(r); return v }
                w_s = self.p5_words(oo.w_size, oo.b_size);
            }
            _ => { let oo = self.vi_offset(r); w_s = self.p5_words(oo.w_size, oo.b_size) }
        }
        if w_s > 2 { self.p5_copy_to_temp(r, ISE_NULL).0 }
        else { self.p5_load_var(r); self.p5_tos_component(w_s) }
    }

    pub fn p5_var_var_assign(&mut self, to: VarIndex, from: VarIndex, isexp: bool) -> Lexeme {
        let mut to = to;
        let mut from = from;
        let mut trash_on_stack = 0;
        let mut l = NULL_LEX;
        let (tbd, b_size, w_size) = self.p5_var_alignment(to, md::STORE);
        let w_s = self.p5_words(w_size, b_size);
        if self.vi_tag(from) == vt::O {
            let mut vv = self.vi_var(from);
            if vv.tag == vs::STACK && vv.wd != 0 {
                if isexp {
                    self.p5_load_var(from); // causing from to be freed
                    let t = self.p5_tos_component(w_s);
                    from = self.p5_o_var_item(t);
                } else {
                    trash_on_stack = vv.wd;
                    vv.wd = 0;
                    let mut tvar = vv; // to avoid passing address of chunk
                    self.p5_mod_component(&mut tvar, trash_on_stack, 0);
                    self.set_vi_var(from, tvar);
                }
            }
        }
        if w_s <= 2 { // it's 2 words at most
            let mut backup1 = StackBackup::NONE;
            let mut backup2 = StackBackup::NONE;
            if !self.p5_all_loaded(from, false) { // anything above it is part of "to"
                self.p5_load_var(from);
                let t = self.p5_tos_component(w_s);
                from = self.p5_o_var_item(t);
            }
            if isexp {
                // locate a backup site for stack model after PUSH
                if self.vi_tag(from) == vt::O {
                    let vv = self.vi_var(from);
                    if vv.tag == vs::STACK {
                        let vsti = self.p5_stk_data_index(vv.sti);
                        backup1 = self.si_backup(vsti);
                        if w_s == 2 {
                            let a = self.p5_stk_above(vsti, 1, false);
                            let nsti = self.p5_stk_data_index(a);
                            backup2 = self.si_backup(nsti);
                        }
                    }
                }
                if backup1.where_ == sbl::NONE || (w_s == 2 && backup2.where_ == sbl::NONE) {
                    if self.vi_tag(to) == vt::O {
                        let vv = self.vi_var(to);
                        if vv.tag == vs::FRAME && vv.b_size == 0 && vv.bd == 0 {
                            let level = vv.level;
                            if level == LG || level == self.p5.curctxlvl {
                                backup1 = StackBackup::frame(level, vv.wd);
                                backup2 = StackBackup::frame(level, vv.wd + 1);
                            }
                        }
                    }
                }
            }
            self.p5_release_var_item(from);
            self.p5_store_var(to);
            if isexp {
                self.p5_out0(fop::qREC);
                if backup1.where_ != sbl::NONE { self.p5_stk_also(backup1, 1) }
                if w_s == 2 {
                    self.p5_out0(fop::qREC);
                    if backup2.where_ != sbl::NONE { self.p5_stk_also(backup2, 1) }
                }
                l = self.p5_tos_lex(w_s);
            }
        } else if self.p5_all_loaded(from, false) { // large thing, all on stack
            if isexp {
                let (first, tr) = self.p5_reusable_copies(to, md::STORE, false, false);
                to = first;
                l = Lexeme::Bdo(tr);
            }
            self.p5_store_var(to);
        } else if b_size == 0 {
            #[derive(PartialEq)] enum Eb { Unknown, Source, Dest }
            let mut long_dest = self.p5_long_var_address(to);
            let long_source = self.p5_long_var_address(from);
            let mut exp_base = Eb::Unknown;
            const BLT_OP: [[Byte; 2]; 2] = [[fop::qBLT, fop::qBLTL], [fop::qBLTC, fop::qBLTCL]];
            let from_code = match self.vi_tag(from) {
                vt::O => self.vi_var(from).tag == vs::CODE,
                _ => self.vi_offset(from).tag == vs::CODE,
            };
            if isexp && long_dest == long_source && self.p5_var_address_easy(from) && !self.p5_var_address_easy(to) { exp_base = Eb::Source }
            let mut source_addr = self.p5_addr_for_var(from, true);
            if long_dest && !long_source {
                if isexp {
                    source_addr = self.p5_easily_loadable(source_addr, md::STORE);
                    exp_base = Eb::Source;
                }
                self.p5_load_component(source_addr);
                if !from_code { self.p5_out0(fop::qLP) }
            } else { self.p5_load_component(source_addr) }
            self.p5_out1(fop::qLI, w_size);
            let mut dest_addr = self.p5_addr_for_var(to, false);
            if long_source && !long_dest {
                if isexp {
                    dest_addr = self.p5_easily_loadable(dest_addr, md::STORE);
                    exp_base = Eb::Dest;
                }
                self.p5_load_component(dest_addr);
                self.p5_out0(fop::qLP);
                long_dest = true;
            } else {
                if isexp && exp_base == Eb::Unknown {
                    dest_addr = self.p5_easily_loadable(dest_addr, md::STORE);
                    exp_base = Eb::Dest;
                }
                self.p5_load_component(dest_addr);
            }
            self.p5_out0(BLT_OP[from_code as usize][long_dest as usize]);
            if isexp {
                let tr = self.p5_gen_var_item(vt::BO);
                match exp_base {
                    Eb::Source => {}
                    Eb::Dest => source_addr = dest_addr,
                    Eb::Unknown => panic!("VarVarAssign: expBase"),
                }
                self.p5vu_set_header(tr, vt::BO);
                self.set_vi_base(tr, source_addr);
                if exp_base == Eb::Source && from_code {
                    self.set_vi_offset(tr, VarComponent { w_size, wd: 0, ..VarComponent::new(vs::CODE) });
                } else {
                    self.set_vi_offset(tr, VarComponent { w_size, wd: 0, ..VarComponent::new(vs::FRAME) });
                }
                l = Lexeme::Bdo(tr);
            }
        } else {
            // vars are ragged on at most one end; i.e., if wSize # 0 and bSize # 0
            // then bd = 0 or bd+bSize = wordlength, also bd # 0 implies bSize # 0
            let (mut f_main, mut f_nub) = self.p5_reusable_copies(from, md::STORE, true, false);
            let (mut t_main, mut t_nub) = self.p5_reusable_copies(to, md::STORE, false, false);
            if tbd == 0 {
                let tr = t_main;
                t_main = t_nub; t_nub = tr;
                // (sic) Mesa: tr <- fMain; fMain <- fNub; fNub <- fMain;
                f_main = f_nub; f_nub = f_main;
            }
            if isexp { l = Lexeme::Bdo(self.p5_copy_var_item(t_main)) } // has been rendered reusable
            if tbd == 0 {
                self.p5_field_of_var(f_main, 0, 0, w_size, 0);
                self.p5_field_of_var(f_nub, w_size, 0, 0, b_size);
                self.p5_field_of_var(t_main, 0, 0, w_size, 0);
                self.p5_field_of_var(t_nub, w_size, 0, 0, b_size);
                self.p5_var_var_assign(t_nub, f_nub, false);
                self.p5_var_var_assign(t_main, f_main, false);
            } else {
                if tbd + b_size != WORD_LENGTH5 { panic!("VarVarAssign: ragged") }
                self.p5_field_of_var(f_main, 0, b_size, w_size, 0);
                self.p5_field_of_var(f_nub, 0, 0, 0, b_size);
                self.p5_field_of_var(t_main, 0, b_size, w_size, 0);
                self.p5_field_of_var(t_nub, 0, 0, 0, b_size);
                self.p5_var_var_assign(t_main, f_main, false);
                self.p5_var_var_assign(t_nub, f_nub, false);
            }
        }
        for _ in 0..trash_on_stack { self.p5_stk_pop(1) }
        l
    }

    pub fn p5_words(&self, w: u32, b: u32) -> u32 { w + (b + 15) / 16 }
}
