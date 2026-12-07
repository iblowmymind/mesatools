//! VarMove (P5L): loading and storing VarComponents and VarItems.

use super::*;
use super::varbasics::{field_descriptor, LOCALBASE};
use super::varutils::bitshift;
use crate::mesac::symtab::lit;

const MASK: [u32; 16] = [0o0, 0o1, 0o3, 0o7, 0o17, 0o37, 0o77, 0o177, 0o377, 0o777, 0o1777, 0o3777, 0o7777, 0o17777, 0o37777, 0o77777];

impl Compiler {
    /// Make a bo VarItem from base and offset (GenVarItem already done).
    fn p5vm_set_bo(&mut self, r: VarIndex, base: VarComponent, offset: VarComponent) {
        self.p5vu_set_header(r, vt::BO);
        self.set_vi_base(r, base);
        self.set_vi_offset(r, offset);
    }

    pub fn p5_load_component(&mut self, var: VarComponent) {
        let mut var = var;
        let w_s = self.p5_words(var.w_size, var.b_size);
        let cl = self.p5.curctxlvl;
        match var.tag {
            vs::FADDR => {
                let mut w = var.wd;
                let lvl = var.level;
                if lvl == LZ { panic!("LoadComponent: faddr lZ") }
                else if lvl == LG { if self.data.switch('o') { self.p5_out1(fop::qGA, w) } else { panic!("LoadComponent: faddr lG") } }
                else if lvl == cl { self.p5_out1(fop::qLA, w) }
                else {
                    let b = self.p5_base_component(lvl);
                    self.p5_load_component(b);
                    w -= LOCALBASE;
                    if w != 0 { self.p5_gen_add(w, false) }
                }
            }
            vs::LFADDR => {
                let mut w = var.wd;
                let lvl = var.level;
                if lvl == LZ { panic!("LoadComponent: lfaddr lZ") }
                else if lvl == LG { if self.data.switch('o') { self.p5_out1(fop::qGA, w) } else { self.p5_out1(fop::qLGA, w) } }
                else if lvl == cl { self.p5_out1(fop::qLA, w) }
                else {
                    let b = self.p5_base_component(lvl);
                    self.p5_load_component(b);
                    w -= LOCALBASE;
                    if w != 0 { self.p5_gen_add(w, false) }
                }
                if lvl != LG || self.data.switch('o') {
                    if var.op == aop::PAD { self.p5_out1(fop::qLI, 0) } else { self.p5_out0(fop::qLP) }
                }
            }
            vs::FRAME => {
                let w = var.wd;
                let b = var.bd;
                let lvl = var.level;
                let mut delta = 0;
                if b != 0 {
                    if self.p5_stk_room_for(2) && b + var.b_size == WORD_LENGTH5 {
                        self.p5_load_component(VarComponent { w_size: 1, wd: w, level: lvl, ..VarComponent::new(vs::FRAME) });
                        self.p5_gen_and(MASK[var.b_size as usize]);
                        var.b_size = 0;
                    } else {
                        let r = self.p5_gen_var_item(vt::BO);
                        if var.w_size != 0 { panic!("LoadComponent: frame") }
                        let base = self.p5_addr_component(var);
                        self.p5vm_set_bo(r, base, VarComponent { b_size: var.b_size, bd: b, ..VarComponent::new(vs::FRAME) });
                        self.p5vm_move_bo(r, md::LOAD);
                        return;
                    }
                    delta = 1;
                }
                const LF_OP: [[Byte; 2]; 2] = [[fop::qLL, fop::qLLD], [fop::qLG, fop::qLGD]];
                if var.w_size != 0 {
                    if lvl == LZ { panic!("LoadComponent: frame lZ") }
                    else if lvl == cl || lvl == LG {
                        let g = (lvl == LG) as usize;
                        if (1..=2).contains(&var.w_size) {
                            self.p5_out1(LF_OP[g][var.w_size as usize - 1], w + delta);
                            if var.immutable && self.p5.stking {
                                self.p5_stk_also(StackBackup::frame(lvl, w + delta), var.w_size);
                            }
                        } else {
                            for i in 0..var.w_size {
                                self.p5_out1(LF_OP[g][0], w + delta + i);
                                if var.immutable && self.p5.stking {
                                    self.p5_stk_also(StackBackup::frame(lvl, w + delta + i), 1);
                                }
                            }
                        }
                    } else {
                        let r = self.p5_gen_var_item(vt::BO);
                        let base = self.p5_base_component(lvl);
                        self.p5vm_set_bo(r, base, VarComponent { w_size: var.w_size, wd: w + delta - LOCALBASE, ..VarComponent::new(vs::FRAME) });
                        self.p5vm_move_bo(r, md::LOAD);
                    }
                }
                if var.b_size != 0 { // delta = 0 in this case
                    if self.p5_stk_room_for(2) {
                        self.p5_load_component(VarComponent { w_size: 1, wd: w + var.w_size, level: lvl, ..VarComponent::new(vs::FRAME) });
                        self.p5_gen_shift(var.b_size as i32 - WORD_LENGTH5 as i32);
                    } else {
                        let r = self.p5_gen_var_item(vt::BO);
                        let base = self.p5_addr_component(var);
                        self.p5vm_set_bo(r, base, VarComponent { b_size: var.b_size, wd: var.w_size, ..VarComponent::new(vs::FRAME) });
                        self.p5vm_move_bo(r, md::LOAD);
                    }
                }
            }
            vs::FRAMEUP => {
                let r = self.p5_gen_var_item(vt::BO);
                self.p5vm_set_bo(r,
                    VarComponent { w_size: var.pw_size, wd: var.wd, level: var.level, ..VarComponent::new(vs::FRAME) },
                    VarComponent { w_size: var.w_size, wd: var.delta, ..VarComponent::new(vs::FRAME) });
                self.p5vm_move_bo(r, md::LOAD);
            }
            vs::LINKUP => {
                if var.wd % 2 != 0 { panic!("LoadComponent: linkup") }
                self.p5_out1(fop::qLLK, var.wd / 2);
                self.p5_out1(if var.w_size == 2 { fop::qRDL } else { fop::qRL }, var.delta);
            }
            vs::CADDR => self.p5_out1(fop::qLCO, var.wd),
            vs::CODE => {
                let w = var.wd;
                let b = var.bd;
                let lti = var.lti;
                let mut delta = 0;
                if lti != LT_NULL {
                    let load_first = |c: &mut Compiler, var: &mut VarComponent, val: u32| {
                        let mut val = val;
                        if b != 0 {
                            if var.w_size != 0 && var.b_size + b != WORD_LENGTH5 { panic!("LoadComponent: code literal") }
                            val = bitshift(val, b as i32 + var.b_size as i32 - WORD_LENGTH5 as i32) & MASK[var.b_size as usize];
                            var.b_size = 0;
                        }
                        c.p5_out1(fop::qLI, val);
                    };
                    let load_last = |c: &mut Compiler, var: &mut VarComponent, val: u32| {
                        let mut val = val;
                        if var.b_size != 0 { val = bitshift(val, var.b_size as i32 - WORD_LENGTH5 as i32) }
                        c.p5_out1(fop::qLI, val);
                    };
                    match self.own.lt_kind(lti) {
                        lit::SHORT => { let v = self.own.lt_value(lti); load_first(self, &mut var, v) }
                        lit::LONG => {
                            let v0 = self.own.lt_long_value(lti, 0) as u32;
                            load_first(self, &mut var, v0);
                            for i in 1..w_s.saturating_sub(1) {
                                let v = self.own.lt_long_value(lti, i) as u32;
                                self.p5_out1(fop::qLI, v);
                            }
                            if w_s > 1 { let v = self.own.lt_long_value(lti, w_s - 1) as u32; load_last(self, &mut var, v) }
                        }
                        _ => panic!("LoadComponent: literal"),
                    }
                    return;
                }
                if b != 0 {
                    if var.w_size != 0 && var.b_size + b != WORD_LENGTH5 { panic!("LoadComponent: code") }
                    self.p5_out1(fop::qLCO, w);
                    self.p5_gen_rfc(0, b, var.b_size);
                    var.b_size = 0; delta = 1;
                }
                for i in 0..var.w_size {
                    self.p5_out1(fop::qLCO, w);
                    self.p5_gen_rfc(i + delta, 0, WORD_LENGTH5);
                }
                if var.b_size != 0 {
                    self.p5_out1(fop::qLCO, w);
                    self.p5_gen_rfc(var.w_size, 0, var.b_size);
                }
            }
            vs::LINK => {
                if var.wd % 2 != 0 { panic!("LoadComponent: link") }
                self.p5_out1(fop::qLLK, var.wd / 2);
            }
            vs::STACK => {
                let w = var.wd;
                let b = var.bd;
                if w != 0 {
                    'blk: {
                        if self.p5_stk_vdepth_of(var.sti) != w_s + w - 1 {
                            self.p5_stk_dump();
                            let nsti = self.p5_stk_above(var.sti, w, false);
                            self.p5_stk_forget(var.sti, w);
                            var.sti = nsti;
                            break 'blk; // notOnTop
                        }
                        if w_s > 1 {
                            let mut fvar = self.p5_stk_temp_store(w_s);
                            for _ in 0..w { self.p5_stk_pop(1) }
                            if fvar.tag == vs::FRAME {
                                fvar.bd = b;
                                if var.b_size != 0 { fvar.w_size -= 1; fvar.b_size = var.b_size }
                            }
                            self.p5_load_component(fvar);
                            return;
                        } else {
                            for _ in 0..w { self.p5_stk_exchange(); self.p5_stk_pop(1) }
                        }
                        var.sti = self.p5_stk_top(1);
                    }
                }
                if b != 0 {
                    let mut rest = STACK_NULL;
                    if var.w_size != 0 {
                        rest = self.p5_stk_above(var.sti, 1, false);
                        if b + var.b_size != WORD_LENGTH5 { panic!("LoadComponent: stack") }
                    }
                    self.p5_stk_load(var.sti, 1);
                    let t = b + var.b_size;
                    if t > WORD_LENGTH5 { panic!("LoadComponent: stack field") }
                    else if t < WORD_LENGTH5 { self.p5_gen_shift(t as i32 - WORD_LENGTH5 as i32) }
                    self.p5_gen_and(MASK[var.b_size as usize]);
                    var.b_size = 0;
                    if var.w_size != 0 { self.p5_stk_load(rest, var.w_size) }
                } else { self.p5_stk_load(var.sti, w_s) }
                if var.b_size != 0 { self.p5_gen_shift(var.b_size as i32 - WORD_LENGTH5 as i32) }
            }
            vs::CONST => {
                let mut v1 = var.d1;
                let b = var.bd;
                let nw = self.p5_words(var.w_size, var.b_size);
                if b != 0 { // Field taking machinery takes care of less than word case
                    if b + var.b_size != WORD_LENGTH5 { panic!("LoadComponent: const") }
                    v1 &= MASK[var.b_size as usize];
                    var.b_size = 0;
                }
                self.p5_out1(fop::qLI, v1);
                if nw == 2 {
                    let v2 = if var.b_size != 0 { bitshift(var.d2, var.b_size as i32 - WORD_LENGTH5 as i32) } else { var.d2 };
                    self.p5_out1(fop::qLI, v2);
                }
            }
            vs::PDESC => {
                let l = self.p5.initial_label[var.ep as usize];
                if self.data.switch('o') {
                    if var.part != pdp::LOW { self.p5_out1(fop::qGA, 1) }
                    if var.part != pdp::HIGH {
                        self.p5_out_jump(jt::JUMP_LIO, l);
                        self.p5_stk_incr(1); // account for the load of the pc
                    }
                } else {
                    self.p5_out_jump(jt::JUMP_DESC, l);
                    if var.part == pdp::HIGH { self.p5_out0(fop::qDIS) }
                    else if var.part == pdp::LOW { self.p5_out0(fop::qEXDIS) }
                    if var.part == pdp::ALL { self.p5_stk_incr(2) } else { self.p5_stk_incr(1) }
                }
            }
            vs::SIGDESC => {
                if self.data.switch('o') {
                    self.p5_out1(fop::qGA, 0);
                    self.p5_out1(fop::qLI, var.sig);
                } else { self.p5_out1(fop::qDESC, var.sig) } // this shouldn't be fixed by the packager!!!
            }
            _ => panic!("LoadComponent: space"),
        }
    }

    pub fn p5_load_var(&mut self, r: VarIndex) {
        match self.vi_tag(r) {
            vt::O => { let v = self.vi_var(r); self.p5_load_component(v); self.p5_release_var_item(r) }
            vt::BO => self.p5vm_move_bo(r, md::LOAD),
            vt::BDO => self.p5vm_move_bdo(r, md::LOAD),
            _ => self.p5vm_move_ind(r, md::LOAD),
        }
    }

    fn p5vm_move_bo(&mut self, r: VarIndex, dir: u32) {
        const RWF_OP: [[Byte; 2]; 2] = [[fop::qRF, fop::qRLF], [fop::qWF, fop::qWLF]];
        if self.vi_tag(r) != vt::BO { panic!("MoveBo") }
        let mut base = self.vi_base(r);
        let mut offset = self.vi_offset(r);
        self.p5_release_var_item(r);
        let d = dir as usize;
        // foffset is offset (a frame component)
        let move_initial_fragment = |c: &mut Compiler, base: VarComponent, offset: &mut VarComponent, psize: u32| {
            // let Peephole find RLIF, etc.
            let t = offset.bd + offset.b_size;
            if t < WORD_LENGTH5 { if offset.w_size != 0 { panic!("MoveInitialFragment") } }
            else if t > WORD_LENGTH5 { panic!("MoveInitialFragment") }
            c.p5_load_component(base);
            c.p5_out2(RWF_OP[d][psize as usize - 1], offset.wd, field_descriptor(0, offset.bd, offset.b_size));
            offset.b_size = 0;
        };
        let move_final_fragment = |c: &mut Compiler, base: VarComponent, offset: &mut VarComponent, psize: u32| {
            c.p5_load_component(base);
            c.p5_out2(RWF_OP[d][psize as usize - 1], offset.wd, field_descriptor(0, offset.bd, offset.b_size));
        };
        match offset.tag {
            vs::FRAME => {}
            vs::CODE => {
                if dir == md::STORE { panic!("MoveBo: store to code") }
                if offset.bd != 0 {
                    if offset.w_size != 0 {
                        if offset.bd + offset.b_size != WORD_LENGTH5 { panic!("MoveBo: code") }
                        else if offset.w_size != 0 { base = self.p5_easily_loadable(base, dir) }
                    }
                    self.p5_load_component(base);
                    self.p5_gen_rfc(offset.wd, offset.bd, offset.b_size);
                    offset.b_size = 0; offset.wd += 1;
                }
                if offset.w_size > 1 || (offset.w_size != 0 && offset.b_size != 0) {
                    base = self.p5_easily_loadable(base, dir);
                }
                for i in 0..offset.w_size {
                    self.p5_load_component(base);
                    self.p5_gen_rfc(offset.wd + i, 0, WORD_LENGTH5);
                }
                if offset.b_size != 0 {
                    self.p5_load_component(base);
                    self.p5_gen_rfc(offset.wd + offset.w_size, 0, offset.b_size);
                }
                return;
            }
            _ => panic!("MoveBo: offset"),
        }
        let psize = self.p5_words(base.w_size, base.b_size);
        if !(1..=2).contains(&psize) { panic!("MoveBo: psize") }
        match base.tag {
            vs::FADDR => {
                if base.level == LG || base.level == self.p5.curctxlvl {
                    if base.level == LG && !self.data.switch('o') { panic!("MoveBo: faddr lG") }
                    if (1..=2).contains(&offset.w_size) && offset.b_size == 0 && offset.bd == 0 {
                        const LSF_OP: [[[Byte; 2]; 2]; 2] = [[[fop::qLL, fop::qLG], [fop::qLLD, fop::qLGD]], [[fop::qSL, fop::qSG], [fop::qSLD, fop::qSGD]]];
                        self.p5_out1(LSF_OP[d][offset.w_size as usize - 1][(base.level == LG) as usize], base.wd + offset.wd);
                        return;
                    }
                } else {
                    let tr = self.p5_gen_var_item(vt::BO);
                    let b = self.p5_base_component(base.level);
                    self.p5vm_set_bo(tr, b, VarComponent { w_size: offset.w_size, b_size: offset.b_size, wd: base.wd - LOCALBASE + offset.wd, bd: offset.bd, ..VarComponent::new(vs::FRAME) });
                    self.p5vm_move_bo(tr, dir);
                    return;
                }
            }
            vs::LFADDR => {
                if base.level == LG && (1..=2).contains(&offset.w_size) && offset.b_size == 0 && offset.bd == 0 && self.data.switch('o') {
                    const LSF_OP: [[Byte; 2]; 2] = [[fop::qLG, fop::qLGD], [fop::qSG, fop::qSGD]];
                    self.p5_out1(LSF_OP[d][offset.w_size as usize - 1], base.wd + offset.wd);
                    return;
                }
            }
            vs::STACK => {
                if base.b_size == 0 && (1..=2).contains(&base.w_size) {
                    let loc = self.p5_stk_loc(base.sti, base.w_size);
                    if let StackLocRec::Contig { place } = loc {
                        if place.where_ == sbl::FRAME { // let recursive call check other criteria
                            let tr = self.p5_gen_var_item(vt::BO);
                            let b = self.p5_easily_loadable(base, dir);
                            self.p5vm_set_bo(tr, b, offset);
                            self.p5vm_move_bo(tr, dir);
                            return;
                        }
                    }
                }
            }
            _ => {}
        }
        if offset.bd != 0 || offset.b_size != 0 {
            if offset.w_size != 0 { base = self.p5_easily_loadable(base, dir) }
            if offset.bd != 0 {
                if dir == md::LOAD { move_initial_fragment(self, base, &mut offset, psize) }
                offset.wd += 1;
            } else if dir == md::STORE { move_final_fragment(self, base, &mut offset, psize) }
        }
        match offset.w_size {
            0 => {}
            n if n > MAX_PARMS_IN_STACK => panic!("MoveBo: too big"),
            1 | 2 => {
                const RW_OP: [[[Byte; 2]; 2]; 2] = [[[fop::qR, fop::qRL], [fop::qRD, fop::qRDL]], [[fop::qW, fop::qWL], [fop::qWD, fop::qWDL]]];
                self.p5_load_component(base);
                self.p5_out1(RW_OP[d][offset.w_size as usize - 1][psize as usize - 1], offset.wd);
            }
            _ => {
                base = self.p5_easily_loadable(base, dir);
                let mut n = offset.w_size;
                let mut s = n.min(2);
                let mut wo = if dir == md::LOAD { offset.wd } else { offset.wd + n - s };
                while n != 0 {
                    let tr = self.p5_gen_var_item(vt::BO);
                    self.p5vm_set_bo(tr, base, VarComponent { w_size: s, wd: wo, ..VarComponent::new(vs::FRAME) });
                    self.p5vm_move_bo(tr, dir);
                    n -= s;
                    if dir == md::LOAD { wo += s; s = n.min(2) } else { s = n.min(2); wo = wo.wrapping_sub(s) }
                }
            }
        }
        if offset.b_size != 0 {
            if offset.bd != 0 { offset.wd -= 1 }
            if dir == md::LOAD { move_final_fragment(self, base, &mut offset, psize) }
            else if offset.bd != 0 { move_initial_fragment(self, base, &mut offset, psize) }
        }
    }

    fn p5vm_move_bdo(&mut self, r: VarIndex, dir: u32) {
        if self.vi_tag(r) != vt::BDO { panic!("MoveBdo") }
        let mut base = self.vi_base(r);
        let mut disp = self.vi_disp(r);
        let mut offset = self.vi_offset(r);
        self.p5_release_var_item(r);
        // N.B. some of the following code is copied in MakeBo. Any bugs should
        // be fixed in both places.
        if disp.tag == vs::CONST && !(disp.w_size > 1 || disp.b_size != 0) {
            let owd = match offset.tag { vs::FRAME | vs::CODE => offset.wd, _ => panic!("MoveBdo: offset") };
            let ld = (disp.d1 & 0xFFFF) + owd;
            if ld >> 16 == 0 {
                self.p5_mod_component(&mut offset, disp.d1 & 0xFFFF, 0);
                let bor = self.p5_gen_var_item(vt::BO);
                self.p5vm_set_bo(bor, base, offset);
                self.p5vm_move_bo(bor, dir);
                return;
            }
        }
        let bp_size = self.p5_load_sum(&mut disp, &mut base);
        let tr = self.p5_gen_var_item(vt::BO);
        let t = self.p5_tos_component(bp_size);
        self.p5vm_set_bo(tr, t, offset);
        self.p5vm_move_bo(tr, dir);
    }

    fn p5vm_move_ind(&mut self, r: VarIndex, dir: u32) {
        if self.vi_tag(r) != vt::IND { panic!("MoveInd") }
        let mut base = self.vi_base(r);
        let mut index = self.vi_index(r);
        let offset = self.vi_offset(r);
        let simple = self.vi_simple(r);
        let packed = self.vi_packtag(r) == ptag::PACKED;
        let (grain, e_words) = if packed { (self.vi_grain(r), 0) } else { (0, self.vi_ewords(r)) };
        self.p5_release_var_item(r);
        if !packed {
            let tr = self.p5_gen_var_item(vt::BDO);
            self.p5vu_set_header(tr, vt::BDO);
            self.set_vi_base(tr, base);
            self.set_vi_offset(tr, offset);
            if e_words == 1 { self.set_vi_disp(tr, index) }
            else if index.tag == vs::CONST {
                let ld = (index.d1 & 0xFFFF) * e_words;
                index.d1 = ld & 0xFFFF;
                if ld >> 16 != 0 { index.w_size = 2; index.d2 = ld >> 16 }
                self.set_vi_disp(tr, index);
            } else {
                self.p5_load_component(index);
                self.p5_out1(fop::qLI, e_words);
                if simple {
                    self.p5_out0(fop::qMUL);
                    let t = self.p5_tos_component(1);
                    self.set_vi_disp(tr, t);
                } else {
                    self.p5_out0(fop::qAMUL);
                    self.p5_out0(fop::qREC);
                    let t = self.p5_tos_component(2);
                    self.set_vi_disp(tr, t);
                }
            }
            self.p5vm_move_bdo(tr, dir);
            return;
        }
        let shift: u32 = match grain { 1 => 4, 2 => 5, 4 => 6, 8 => 7, _ => panic!("MoveInd: grain") };
        const RWFS_OP: [Byte; 2] = [fop::qRLFS, fop::qWLFS];
        let (obd, owd, from_code) = match offset.tag {
            vs::CODE => (offset.bd, offset.wd, true),
            vs::FRAME => {
                if offset.level != LZ { panic!("MoveInd: level") }
                (offset.bd, offset.wd, false)
            }
            _ => panic!("MoveInd: offset"),
        };
        let fd = field_descriptor(0, obd, offset.b_size);
        let bp_size = self.p5_words(base.w_size, base.b_size);
        if !(1..=2).contains(&bp_size) || offset.w_size != 0 || offset.b_size == 0 { panic!("MoveInd: packed") }
        if !from_code && fd == field_descriptor(0, 0, 8) {
            const RWSTR_OP: [[Byte; 2]; 2] = [[fop::qRSTR, fop::qRSTRL], [fop::qWSTR, fop::qWSTRL]];
            let mut alpha = owd;
            self.p5_load_both(&mut base, &mut index, false);
            if alpha > 255 {
                self.p5_gen_add(alpha - 255, false);
                alpha = 255;
            }
            self.p5_out1(RWSTR_OP[dir as usize][bp_size as usize - 1], alpha);
            return;
        }
        if simple {
            self.p5_load_component(base);
            if !from_code && bp_size == 1 { self.p5_out0(fop::qLP) }
            self.p5_load_component(index);
            if owd != 0 { self.p5_gen_add(owd, false) }
        } else {
            const SMASK: [u32; 4] = [0o17, 0o7, 0o3, 0o1];
            if owd != 0 {
                self.p5_load_component(index);
                self.p5_gen_add(owd, false);
                index = self.p5_stk_temp_store(1);
            } else { index = self.p5_easily_loadable(index, md::LOAD) }
            self.p5_load_component(base);
            if !from_code && bp_size == 1 { self.p5_out0(fop::qLP) }
            self.p5_load_component(index);
            self.p5_gen_shift(shift as i32 - 8);
            if from_code { self.p5_out0(fop::qADD) } else { self.p5_out0(fop::qADC) }
            self.p5_load_component(index);
            self.p5_gen_and(SMASK[shift as usize - 4]);
        }
        self.p5_gen_shift(shift as i32);
        if fd != 0 { self.p5_gen_add(fd, false) }
        if from_code { self.p5_out0(fop::qRCFS) } else { self.p5_out0(RWFS_OP[dir as usize]) }
    }

    pub fn p5_store_component(&mut self, var: VarComponent) {
        let (w, b, lvl);
        match var.tag {
            vs::FRAME => { w = var.wd; b = var.bd; lvl = var.level }
            vs::FRAMEUP => {
                let r = self.p5_gen_var_item(vt::BO);
                self.p5vm_set_bo(r,
                    VarComponent { w_size: var.pw_size, wd: var.wd, level: var.level, ..VarComponent::new(vs::FRAME) },
                    VarComponent { w_size: var.w_size, wd: var.delta, ..VarComponent::new(vs::FRAME) });
                self.p5vm_move_bo(r, md::STORE);
                // Mesa falls through with w, b and lvl uninitialized.
                return;
            }
            vs::LINKUP => {
                let r = self.p5_gen_var_item(vt::BO);
                self.p5vm_set_bo(r,
                    VarComponent { w_size: 2, wd: var.wd, ..VarComponent::new(vs::LINK) },
                    VarComponent { w_size: var.w_size, wd: var.delta, ..VarComponent::new(vs::FRAME) });
                self.p5vm_move_bo(r, md::STORE);
                return; // as above
            }
            _ => panic!("StoreComponent: space"),
        }
        if b != 0 || var.b_size != 0 {
            let r = self.p5_gen_var_item(vt::BO);
            let base = self.p5_addr_component(var);
            self.p5vm_set_bo(r, base, VarComponent { w_size: var.w_size, b_size: var.b_size, bd: b, ..VarComponent::new(vs::FRAME) });
            self.p5vm_move_bo(r, md::STORE);
        } else {
            const SF_OP: [[Byte; 2]; 2] = [[fop::qSL, fop::qSLD], [fop::qSG, fop::qSGD]];
            if lvl == LZ { panic!("StoreComponent: lZ") }
            else if lvl == self.p5.curctxlvl || lvl == LG {
                let g = (lvl == LG) as usize;
                if (1..=2).contains(&var.w_size) { self.p5_out1(SF_OP[g][var.w_size as usize - 1], w) }
                else { for i in (0..var.w_size).rev() { self.p5_out1(SF_OP[g][0], w + i) } }
            } else {
                let r = self.p5_gen_var_item(vt::BO);
                let base = self.p5_base_component(lvl);
                self.p5vm_set_bo(r, base, VarComponent { w_size: var.w_size, wd: w - LOCALBASE, ..VarComponent::new(vs::FRAME) });
                self.p5vm_move_bo(r, md::STORE);
            }
        }
    }

    pub fn p5_store_var(&mut self, r: VarIndex) {
        match self.vi_tag(r) {
            vt::O => { let v = self.vi_var(r); self.p5_store_component(v); self.p5_release_var_item(r) }
            vt::BO => self.p5vm_move_bo(r, md::STORE),
            vt::BDO => self.p5vm_move_bdo(r, md::STORE),
            _ => self.p5vm_move_ind(r, md::STORE),
        }
    }
}
