//! Constructor: record, array (row and ALL) and variant construction in
//! memory, argument records built in a frame (TransferConstruct) and NEW.

use super::*;
use super::sdd;
use super::varbasics::field_descriptor;
use crate::mesac::symops::BitAddress;
use crate::mesac::L;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// cd: the destination of the construction in progress.
    pub cd: ConsDestination,
}

/// The field-address procedure MainConstruct is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fa { FnField, FieldAddress }

/// INTEGER[x] of a 16-bit CARDINAL.
fn int(x: u32) -> i32 { x as u16 as i16 as i32 }

/// CheckOver: a LONG CARDINAL that must fit in a CARDINAL.
fn check_over(lc: u32) -> u32 { if lc > 0xFFFF { panic!("CheckOver") } else { lc } }

/// [wSize: w, bSize: b, space: frame[]].
fn frame_var(w: u32, b: u32) -> VarComponent {
    let mut v = VarComponent::new(vs::FRAME);
    v.w_size = w;
    v.b_size = b;
    v
}

impl Compiler {
    fn p5cons_fa(&self, fa: Fa, sei: ISEIndex) -> (BitAddress, u32) {
        match fa {
            Fa::FnField => self.own.fn_field(sei),
            Fa::FieldAddress => self.p5_field_address(sei),
        }
    }

    /// SIGNAL ConstructionError (never caught).
    fn p5cons_construction_error(&self) -> ! { panic!("ConstructionError") }

    fn p5cons_set_cons_dest(&mut self, r: VarIndex, exp: bool) -> VarIndex {
        let mut r_val = VAR_NULL;
        self.p5.cons.cd.p_glob_addr = false;
        match self.vi_tag(r) {
            vt::O => {
                let vv = self.vi_var(r);
                match vv.tag {
                    vs::FRAME => if vv.level == LG || vv.level == self.p5.curctxlvl {
                        let o = self.data.switch('o');
                        let cd = &mut self.p5.cons.cd;
                        cd.bd = vv.bd;
                        cd.f_offset = vv.wd;
                        cd.f_level = vv.level;
                        cd.in_frame = true;
                        cd.p_glob_addr = vv.level == LG && !o;
                        cd.w_size = vv.w_size;
                        cd.b_size = vv.b_size;
                        if exp { r_val = r } else { self.p5_release_var_item(r) }
                        return r_val;
                    },
                    vs::FRAMEUP | vs::LINKUP => {}
                    _ => panic!("SetConsDest: var"),
                }
            }
            vt::BO | vt::BDO | vt::IND => {}
            _ => panic!("SetConsDest: tag"),
        }
        let mut bor = self.p5_make_bo(r);
        if bor == VAR_NULL { self.p5cons_construction_error() } // should be caught above
        if exp {
            let (r1, rv) = self.p5_reusable_copies(bor, md::STORE, false, false);
            r_val = rv;
            bor = self.p5_make_bo(r1);
        }
        let offset = self.vi_offset(bor);
        if offset.tag != vs::FRAME { panic!("SetConsDest: offset") }
        {
            let cd = &mut self.p5.cons.cd;
            cd.bd = offset.bd;
            cd.p_delta = -int(offset.wd);
            cd.w_size = offset.w_size;
            cd.b_size = offset.b_size;
        }
        let base = self.vi_base(bor);
        self.p5_release_var_item(bor); // we're finished with it now
        let curctxlvl = self.p5.curctxlvl;
        let o = self.data.switch('o');
        let load_it = match base.tag {
            vs::FRAME => {
                if base.b_size != 0 || !(base.level == LG || base.level == curctxlvl) { true }
                else {
                    self.p5.cons.cd.p_backup = StackBackup::frame(base.level, base.wd);
                    self.p5.cons.cd.p_length = base.w_size;
                    false
                }
            }
            vs::FADDR => {
                if !((base.level == LG && o) || base.level == curctxlvl) { true }
                else {
                    self.p5.cons.cd.p_backup = StackBackup::faddr(base.level, base.wd);
                    self.p5.cons.cd.p_length = base.w_size;
                    false
                }
            }
            vs::CONST => if base.w_size != 1 { true } else {
                self.p5.cons.cd.p_backup = StackBackup::konst(base.d1);
                self.p5.cons.cd.p_length = 1;
                false
            },
            _ => true,
        };
        if load_it {
            let w_s = self.p5_words(base.w_size, base.b_size);
            self.p5_load_component(base);
            self.p5.cons.cd.p_sti = self.p5_stk_top(w_s);
            self.p5_stk_also(StackBackup::NONE, w_s); // forget
            self.p5.cons.cd.p_loaded = true;
            self.p5.cons.cd.p_length = w_s;
        }
        r_val
    }

    /// GetPointer: exit invariant: cd.pLoaded => newOwd + cd.pDelta = owd.
    fn p5cons_get_pointer(&mut self, owd: u32) -> (VarComponent, u32) {
        let mut a_var;
        let mut new_owd = 0;
        let o = self.data.switch('o');
        let cd = self.p5.cons.cd;
        if cd.p_loaded {
            if cd.in_frame && int(owd) < cd.p_delta && ((cd.f_offset + owd) & 0xFFFF) <= 0xFF {
                self.p5cons_pop_pointer();
                let cd = &mut self.p5.cons.cd;
                cd.p_backup = StackBackup::NONE;
                cd.p_delta = int(owd);
                new_owd = 0;
                a_var = if cd.p_glob_addr {
                    let mut v = VarComponent::new(vs::LFADDR);
                    v.w_size = 2;
                    v.wd = (cd.f_offset + owd) & 0xFFFF;
                    v.level = cd.f_level;
                    v.op = aop::LENGTHEN;
                    v
                } else {
                    let mut v = VarComponent::new(vs::FADDR);
                    v.w_size = 1;
                    v.wd = (cd.f_offset + owd) & 0xFFFF;
                    v.level = cd.f_level;
                    v
                };
            } else {
                a_var = VarComponent::new(vs::STACK);
                a_var.w_size = cd.p_length;
                a_var.sti = cd.p_sti;
            }
        } else if cd.in_frame && cd.p_glob_addr && !o {
            let mut v = VarComponent::new(vs::LFADDR);
            v.w_size = 2;
            v.wd = (cd.f_offset + owd) & 0xFFFF;
            v.level = cd.f_level;
            v.op = aop::PAD; // ignored
            let cd = &mut self.p5.cons.cd;
            cd.p_length = 2;
            cd.p_delta = int(owd); // to be right if loaded
            cd.p_backup = StackBackup::faddr(cd.f_level, (cd.f_offset + owd) & 0xFFFF);
            return (v, 0);
        } else if cd.in_frame {
            let mut v = VarComponent::new(vs::FADDR);
            v.w_size = 1;
            v.wd = (cd.f_offset + owd) & 0xFFFF;
            v.level = cd.f_level;
            let cd = &mut self.p5.cons.cd;
            cd.p_length = 1;
            cd.p_delta = int(owd); // to be right if loaded
            cd.p_backup = StackBackup::faddr(cd.f_level, (cd.f_offset + owd) & 0xFFFF);
            return (v, 0);
        } else {
            // guaranteed not to be long gf address
            a_var = self.p5_stk_component_for_backup(cd.p_backup, 1);
            a_var.w_size = cd.p_length;
        }
        let cd = self.p5.cons.cd;
        if int(owd) >= cd.p_delta && int(owd) <= cd.p_delta + 0xFF {
            new_owd = (int(owd) - cd.p_delta) as u32;
        } else {
            self.p5_load_component(a_var);
            if int(owd) > cd.p_delta {
                self.p5_gen_add((int(owd) - cd.p_delta) as u32 & 0xFFFF, cd.p_length != 1);
            } else {
                self.p5_out1(fop::qLI, (cd.p_delta as u32).wrapping_sub(owd) & 0xFFFF);
                if cd.p_length != 1 {
                    self.p5_out1(fop::qLI, 0);
                    self.p5_out0(fop::qDSUB);
                } else { self.p5_out0(fop::qSUB) }
            }
            self.p5.cons.cd.p_delta = int(owd);
            let pl = self.p5.cons.cd.p_length;
            self.p5.cons.cd.p_sti = self.p5_stk_top(pl);
            new_owd = 0;
            self.p5.cons.cd.p_backup = StackBackup::NONE;
            a_var = VarComponent::new(vs::STACK);
            a_var.w_size = pl;
            a_var.sti = self.p5.cons.cd.p_sti;
            self.p5.cons.cd.p_loaded = true;
        }
        (a_var, new_owd)
    }

    fn p5cons_load_pointer(&mut self, owd: u32) -> u32 {
        let (a_var, new_owd) = self.p5cons_get_pointer(owd);
        self.p5_load_component(a_var);
        let pl = self.p5.cons.cd.p_length;
        self.p5.cons.cd.p_sti = self.p5_stk_top(pl);
        self.p5.cons.cd.p_loaded = true;
        new_owd
    }

    fn p5cons_dump_pointer(&mut self) {
        let cd = self.p5.cons.cd;
        if cd.p_loaded {
            if cd.p_backup.where_ != sbl::NONE || cd.in_frame { self.p5_stk_pop(cd.p_length) }
            else {
                let a_var = self.p5_stk_temp_store(cd.p_length);
                self.p5cons_set_cd_backup(a_var);
            }
            self.p5.cons.cd.p_loaded = false;
        }
    }

    fn p5cons_save_pointer(&mut self) {
        let cd = self.p5.cons.cd;
        if cd.p_loaded && cd.remaining != 0 && cd.p_backup.where_ == sbl::NONE {
            let a_var = self.p5_stk_temp_store(cd.p_length);
            self.p5cons_set_cd_backup(a_var);
            self.p5_load_component(a_var);
        }
    }

    fn p5cons_pop_pointer(&mut self) {
        if self.p5.cons.cd.p_loaded { let pl = self.p5.cons.cd.p_length; self.p5_stk_pop(pl) }
        self.p5.cons.cd.p_loaded = false;
    }

    fn p5cons_cons_assign(&mut self, _type: CSEIndex, at_o: VarComponent, t: Link, l: Lexeme) {
        let dest;
        let mut source;
        let mut offset = at_o;
        let cd = self.p5.cons.cd;
        let use_frame = cd.in_frame && (1..=2).contains(&offset.w_size)
            && offset.b_size == 0 && ((cd.f_offset + offset.wd) & 0xFFFF) <= 0xFF;
        let use_swapped = !use_frame
            && (offset.w_size == 0 || (offset.b_size == 0 && (1..=2).contains(&offset.w_size)));
        offset.bd += cd.bd;
        if cd.p_loaded {
            if use_frame { self.p5cons_pop_pointer() }
            else if !use_swapped { self.p5cons_dump_pointer() }
        }
        if use_swapped { offset.wd = self.p5cons_load_pointer(offset.wd) }
        let sl = if l != NULL_LEX { l } else {
            let e = if offset.w_size == 0 && self.own.op_name(t) == nn::MOD { self.p5_store_mod(t, offset.b_size) } else { t };
            self.p5_exp(e)
        };
        source = self.p5_var_for_lex(sl);
        if use_swapped {
            self.p5_load_var(source);
            let p_sti = self.p5.cons.cd.p_sti;
            let loc = self.p5_stk_loc(p_sti, 1);
            let base;
            match loc {
                StackLocRec::OnStack { .. } => {
                    const WS_OP: [[u32; 2]; 2] = [[fop::qWS, fop::qWSD], [fop::qWSL, fop::qWSDL]];
                    const WSF_OP: [u32; 2] = [fop::qWSF, fop::qWSLF];
                    const REC_OP: [u32; 2] = [fop::qREC, fop::qREC2];
                    let pl = self.p5.cons.cd.p_length as usize;
                    if offset.b_size == 0 {
                        self.p5_out1(WS_OP[pl - 1][offset.w_size as usize - 1], offset.wd);
                    } else {
                        self.p5_out2(WSF_OP[pl - 1], offset.wd, field_descriptor(0, offset.bd, offset.b_size));
                    }
                    if self.p5.cons.cd.remaining != 0 {
                        self.p5_out0(REC_OP[pl - 1]);
                        self.p5.cons.cd.p_sti = self.p5_stk_top(pl as u32);
                        if !self.p5.cons.cd.p_glob_addr || self.data.switch('o') {
                            let pb = self.p5.cons.cd.p_backup;
                            self.p5_stk_also(pb, pl as u32);
                        }
                    } else { self.p5.cons.cd.p_loaded = false }
                    return;
                }
                StackLocRec::Contig { place } => {
                    self.p5.cons.cd.p_backup = place;
                    let pl = self.p5.cons.cd.p_length;
                    base = match place.where_ {
                        sbl::FRAME => {
                            let mut v = VarComponent::new(vs::FRAME);
                            v.w_size = pl;
                            v.wd = place.t_offset;
                            v.level = place.t_level;
                            v.immutable = true;
                            v
                        }
                        sbl::CONST => {
                            let mut v = VarComponent::new(vs::CONST);
                            v.w_size = 1;
                            v.d1 = place.value;
                            v
                        }
                        sbl::FADDR => {
                            let mut v = VarComponent::new(vs::FADDR);
                            v.w_size = pl;
                            v.wd = place.t_offset;
                            v.level = place.t_level;
                            v
                        }
                        _ => panic!("ConsAssign: backup"),
                    };
                }
                _ => panic!("ConsAssign: loc"),
            }
            // would have used swap but pointer got dumped when evaluating field
            let (p_sti, pl) = (self.p5.cons.cd.p_sti, self.p5.cons.cd.p_length);
            self.p5_stk_forget(p_sti, pl);
            self.p5.cons.cd.p_loaded = false;
            let n = self.p5_words(offset.w_size, offset.b_size);
            let tl = self.p5_tos_lex(n);
            source = self.p5_var_for_lex(tl);
            dest = self.p5_gen_var_item(vt::BO);
            self.p5vu_set_header(dest, vt::BO);
            self.set_vi_base(dest, base);
            self.set_vi_offset(dest, offset);
        } else if use_frame {
            offset.wd = (offset.wd + self.p5.cons.cd.f_offset) & 0xFFFF;
            offset.level = self.p5.cons.cd.f_level;
            dest = self.p5_o_var_item(offset);
        } else {
            let (mut base, nw) = self.p5cons_get_pointer(offset.wd);
            offset.wd = nw;
            if self.p5.cons.cd.p_loaded && self.p5.cons.cd.remaining != 0 {
                self.p5cons_dump_pointer();
                // guaranteed not to be a long gf address
                let (pb, pl) = (self.p5.cons.cd.p_backup, self.p5.cons.cd.p_length);
                base = self.p5_stk_component_for_backup(pb, pl);
            }
            dest = self.p5_gen_var_item(vt::BO);
            self.p5vu_set_header(dest, vt::BO);
            self.set_vi_base(dest, base);
            self.set_vi_offset(dest, offset);
        }
        self.p5_var_var_assign(dest, source, false);
        self.p5.cons.cd.p_loaded = false;
    }

    fn p5cons_vanilla_cons(&mut self, t: Link) -> bool {
        let mut vanilla = true;
        fn check_item(c: &mut Compiler, t: Link, vanilla: &mut bool) {
            match c.own.op_name(t) {
                nn::ROWCONS | nn::CONSTRUCT | nn::ALL | nn::UNION => *vanilla = false,
                nn::CAST | nn::PAD => { let s = c.own.nth_son(t, 1); check_item(c, s, vanilla) }
                _ => {}
            }
        }
        self.scan_list(t, &mut |c, t| check_item(c, t, &mut vanilla));
        vanilla
    }

    fn p5cons_count_dups(&mut self, t: Link) -> Link {
        let mut v = t; // normal case (see safen)
        if t != TREE_NULL {
            match t.kind() {
                L::Subtree(node) => match self.own.tn_name(node) {
                    nn::ROWCONS | nn::CONSTRUCT => {
                        // NFS: test for 'o switch matches test in procedure Row.
                        if self.own.tn_name(node) == nn::ROWCONS && self.own.tn_attr1(node) && self.data.switch('o') {
                            self.p5.cons.cd.remaining += 1;
                        } else {
                            let s2 = self.own.son(node, 2);
                            let s2 = self.update_list(s2, &mut |c, t| c.p5cons_count_dups(t));
                            self.own.set_son(node, 2, s2);
                        }
                    }
                    nn::ALL => {
                        let a_sei = self.own.tn_info(node);
                        let ct = self.own.arr_component_type(a_sei);
                        let packed = self.own.arr_packed(a_sei);
                        if self.own.bits_per_element(ct, packed) < WORD_LENGTH && self.own.son(node, 1) != TREE_NULL {
                            self.p5.cons.cd.remaining += 1;
                        } else {
                            let s1 = self.own.son(node, 1);
                            let s1 = self.p5cons_count_dups(s1);
                            self.own.set_son(node, 1, s1);
                        }
                    }
                    nn::UNION => {
                        if self.own.tn_attr2(node) { self.p5.cons.cd.remaining += 1 }
                        let s2 = self.own.son(node, 2);
                        let s2 = self.update_list(s2, &mut |c, t| c.p5cons_count_dups(t));
                        self.own.set_son(node, 2, s2);
                    }
                    nn::CAST | nn::PAD => {
                        let s1 = self.own.son(node, 1);
                        let s1 = self.p5cons_count_dups(s1);
                        self.own.set_son(node, 1, s1);
                    }
                    nn::SAFEN => if self.p5.cons.cd.ignore_safen {
                        let s1 = self.own.son(node, 1);
                        v = self.p5cons_count_dups(s1);
                        self.own.set_son(node, 1, TREE_NULL);
                        self.own.free_node(node);
                    } else {
                        let s1 = self.own.son(node, 1);
                        let l = self.p5_exp(s1);
                        let r = self.p5_var_for_lex(l);
                        let sei = self.p5_copy_to_temp(r, ISE_NULL).1;
                        let it = self.own.tn_info(node);
                        self.own.set_id_type(sei, it);
                        v = Link::symbol(sei);
                        self.p5.cons.cd.remaining += 1;
                        self.own.free_node(node);
                    },
                    _ => self.p5.cons.cd.remaining += 1,
                },
                _ => self.p5.cons.cd.remaining += 1,
            }
        }
        v
    }

    fn p5cons_construct_count_down(&mut self) {
        if self.p5.cons.cd.remaining == 0 { self.p5cons_construction_error() }
        self.p5.cons.cd.remaining -= 1;
    }

    fn p5cons_constant_fill(&mut self, typ: CSEIndex, at_o: VarComponent, t: Link) {
        self.p5cons_construct_count_down();
        // (the MultiZero/FillZeros special case is commented out in Mesa)
        self.p5cons_cons_assign(typ, at_o, t, NULL_LEX);
    }

    /// FillZeros: only its (commented out) caller in ConstantFill used it.
    fn p5cons_fill_zeros(&mut self, _at_o: VarComponent, nwords: u32) {
        let p_sti = self.p5.cons.cd.p_sti;
        match self.p5_stk_loc(p_sti, 1) {
            StackLocRec::OnStack { .. } => {
                if self.p5.cons.cd.p_length != 2 {
                    self.p5cons_save_pointer();
                    self.p5_out0(fop::qLP);
                }
                self.p5_push_lit_val(nwords);
                if self.p5.cons.cd.remaining != 0 && self.p5.cons.cd.p_length == 2 {
                    let pl = self.p5.cons.cd.p_length;
                    self.p5.cons.cd.p_sti = self.p5_stk_top(pl);
                    if !self.p5.cons.cd.p_glob_addr || self.data.switch('o') {
                        let pb = self.p5.cons.cd.p_backup;
                        self.p5_stk_also(pb, pl);
                    }
                } else {
                    self.p5_stk_pop(2);
                    self.p5.cons.cd.p_loaded = false;
                }
            }
            _ => panic!("FillZeros"),
        }
    }

    /// Strip pad and cast nodes ("until we get to something interesting");
    /// a pad sets offset to the size of its operand.
    fn p5cons_strip(&mut self, t: Link, offset: &mut VarComponent) -> Link {
        let mut t = t;
        loop {
            match self.own.op_name(t) {
                nn::PAD => {
                    t = self.own.nth_son(t, 1);
                    offset.w_size = self.p5_words_for_operand(t);
                    offset.b_size = 0;
                }
                nn::CAST => t = self.own.nth_son(t, 1),
                _ => return t,
            }
        }
    }

    /// MainConstruct: workhorse subroutine for construction in memory.
    fn p5cons_main_construct(&mut self, maint: Link, r_sei: CSEIndex, fa: Fa, at_o: VarComponent, field_sei: ISEIndex) {
        let t_offset = at_o;
        let total_bits = (t_offset.w_size * WORD_LENGTH + t_offset.b_size) & 0xFFFF;
        let rc_sei;
        let mut field_sei = field_sei;
        if field_sei == ISE_NULL {
            if self.own.se_is_cons(r_sei) && self.own.cons_tag(r_sei) == tc::RECORD {
                rc_sei = self.own.record_root(r_sei);
                field_sei = self.p5_next_var(self.own.first_ctx_se(self.own.rec_field_ctx(rc_sei)));
            } else { self.p5_error(589) }
        } else { rc_sei = r_sei }
        self.scan_list(maint, &mut |c, t| {
            // AssignField
            let mut t = t;
            let field_type = c.own.under_type(c.own.id_type(field_sei));
            if t != TREE_NULL {
                let (rep, res) = c.p5cons_fa(fa, field_sei);
                let mut offset = t_offset;
                c.p5_field_of_component(&mut offset, rep.wd, rep.bd, res / WORD_LENGTH, res % WORD_LENGTH);
                if fa != Fa::FnField && total_bits <= WORD_LENGTH {
                    c.p5_adjust_component(&mut offset, rc_sei, field_sei, total_bits);
                }
                t = c.p5cons_strip(t, &mut offset);
                match c.own.op_name(t) {
                    nn::CONSTRUCT => {
                        let s2 = c.own.nth_son(t, 2);
                        let ot = c.p5_operand_type(t);
                        c.p5cons_main_construct(s2, ot, Fa::FieldAddress, offset, ISE_NULL);
                    }
                    nn::UNION => { let n = c.own.get_node(t); c.p5cons_union_construct(n, rc_sei, at_o) }
                    nn::ROWCONS => { let n = c.own.get_node(t); c.p5cons_row(n, offset) }
                    nn::ALL => { let n = c.own.get_node(t); c.p5cons_all_construct(n, offset, 1); }
                    nn::MWCONST => c.p5cons_constant_fill(field_type, offset, t),
                    _ => { c.p5cons_construct_count_down(); c.p5cons_cons_assign(field_type, offset, t, NULL_LEX) }
                }
            }
            field_sei = c.p5_next_var(c.own.next_se(field_sei));
        });
    }

    /// Row: handles ARRAY construction.
    fn p5cons_row(&mut self, node: TreeIndex, at_o: VarComponent) {
        let a_sei = self.own.tn_info(node);
        if self.own.cons_tag(a_sei) != tc::ARRAY { self.p5_error(580) }
        if self.own.tn_attr1(node) && self.data.switch('o') {
            // row of string literals
            let c = self.p5_move_to_code_word();
            let mut n = 0u32;
            let mut local_text = false;
            let mut global_text = false;
            if self.p5.cons.cd.p_loaded { self.p5cons_save_pointer(); self.p5cons_pop_pointer() }
            let s2 = self.own.son(node, 2);
            self.scan_list(s2, &mut |c, t| {
                // TextItem
                match t.kind() {
                    L::Str(index) => {
                        let msti = c.own.master_string(index);
                        if c.own.st_local(msti) { local_text = true } else { global_text = true }
                        let info = c.own.st_info(msti);
                        c.p5_write_code_word(info);
                    }
                    L::Lit(_) => c.p5_error(577),
                    _ => c.p5_error(578),
                }
                n += 1;
            });
            self.p5cons_construct_count_down();
            self.p5_stk_dump();
            self.p5_stk_mark();
            self.p5_out1(fop::qLCO, c);
            self.p5_push_lit_val(n);
            self.p5_record_constant(c, n);
            if local_text && global_text || self.p5.cons.cd.remaining != 0 && !self.p5.cons.cd.in_frame {
                self.p5_code_not_implemented();
            }
            self.p5_out1(if local_text { fop::qLA } else { fop::qGA }, 0);
            let delta = self.p5cons_load_pointer(at_o.wd);
            if self.p5.cons.cd.p_length != 1 {
                // does a long pointer to array of short strings make any sense?
                self.p5_code_not_implemented();
            }
            if delta != 0 { self.p5_gen_add(delta, false) }
            self.p5_sys_call(sdd::S_STRING_INIT);
            self.p5.cons.cd.p_loaded = false;
        } else {
            // not all string literals
            let mut offset = at_o;
            let e_w_size;
            let e_b_size;
            let c_sei = self.own.under_type(self.own.arr_component_type(a_sei));
            let total_bits = (at_o.w_size * WORD_LENGTH + at_o.b_size) & 0xFFFF;
            // totalBits could overflow, but that would be a very large constructor
            let ct = self.own.arr_component_type(a_sei);
            let packed_flag = self.own.arr_packed(a_sei);
            let grain = check_over(self.own.bits_per_element(ct, packed_flag));
            let mut fill_bits;
            if grain >= WORD_LENGTH {
                fill_bits = 0;
                e_b_size = 0;
                e_w_size = check_over(self.own.words_for_type(ct));
            } else {
                let card = self.own.cardinality(self.own.under_type(self.own.arr_index_type(a_sei)));
                fill_bits = total_bits.wrapping_sub(check_over(card * grain)) & 0xFFFF;
                if fill_bits != 0 && total_bits > WORD_LENGTH { self.p5.cons.cd.remaining += 1 }
                e_w_size = 0;
                e_b_size = grain;
            }
            if fill_bits != 0 && total_bits <= WORD_LENGTH {
                let bs = e_b_size + fill_bits;
                offset.w_size = bs / WORD_LENGTH;
                offset.b_size = bs % WORD_LENGTH;
                fill_bits = 0;
            } else { offset.w_size = e_w_size; offset.b_size = e_b_size }
            let s2 = self.own.son(node, 2);
            self.scan_list(s2, &mut |c, t| {
                // AssignElement
                let t = c.p5cons_strip(t, &mut offset);
                match c.own.op_name(t) {
                    nn::ROWCONS => { let n = c.own.get_node(t); c.p5cons_row(n, offset) }
                    nn::CONSTRUCT => {
                        let s2 = c.own.nth_son(t, 2);
                        let ot = c.p5_operand_type(t);
                        c.p5cons_main_construct(s2, ot, Fa::FieldAddress, offset, ISE_NULL);
                    }
                    nn::ALL => { let n = c.own.get_node(t); c.p5cons_all_construct(n, offset, 1); } // convert this later
                    nn::MWCONST => c.p5cons_constant_fill(c_sei, offset, t),
                    _ => if t != TREE_NULL {
                        c.p5cons_construct_count_down();
                        c.p5cons_cons_assign(c_sei, offset, t, NULL_LEX);
                    },
                }
                let bd = offset.b_size;
                c.p5_mod_component(&mut offset, e_w_size, bd);
                offset.w_size = e_w_size;
                offset.b_size = e_b_size;
            });
            if fill_bits != 0 {
                offset.w_size = 0;
                offset.b_size = fill_bits;
                self.p5cons_construct_count_down();
                let tc0 = self.data.t_c0;
                self.p5cons_cons_assign(TYPE_ANY, offset, tc0, NULL_LEX);
            }
        }
    }

    /// UnionConstruct: construct a union part, atO is offset of beginning
    /// of record.
    fn p5cons_union_construct(&mut self, node: TreeIndex, root_sei: RecordSEIndex, at_o: VarComponent) {
        let t_offset = at_o;
        let mut offset = at_o;
        let u_sei = self.own.tn_info(node);
        let t_bits = (t_offset.w_size * WORD_LENGTH + t_offset.b_size) & 0xFFFF;
        if !(self.own.se_is_cons(u_sei) && self.own.cons_tag(u_sei) == tc::UNION) { panic!("UnionConstruct") }
        let tagged = self.own.union_controlled(u_sei);
        if tagged {
            let tag_sei = self.own.union_tag_sei(u_sei);
            let tag_addr = BitAddress::from_unspec(self.own.id_value(tag_sei));
            let tag_size = self.own.id_info(tag_sei);
            self.p5_field_of_component(&mut offset, tag_addr.wd, tag_addr.bd, tag_size / WORD_LENGTH, tag_size % WORD_LENGTH);
            if t_bits <= WORD_LENGTH {
                self.p5_adjust_component(&mut offset, root_sei, tag_sei, t_bits);
            }
        }
        let t_sei = self.own.get_se(self.own.son(node, 1));
        let mut tag_value = self.own.id_value(t_sei) as u32;
        let rc_sei = self.own.under_type(t_sei);
        let v_ctx = self.own.rec_field_ctx(rc_sei);
        let mut field_sei = self.p5_next_var(self.own.first_ctx_se(v_ctx));
        if tagged {
            if field_sei != ISE_NULL && self.own.id_ctx(field_sei) != v_ctx {
                // a dummy fill field
                let fill_size = self.own.id_info(field_sei);
                let b = offset.b_size + fill_size;
                tag_value = (tag_value << fill_size) & 0xFFFF;
                offset.b_size = b % WORD_LENGTH;
                offset.w_size = b / WORD_LENGTH;
                field_sei = self.p5_next_var(self.own.next_se(field_sei));
            }
            self.p5cons_construct_count_down();
            let lit = self.p5_make_tree_literal(tag_value);
            self.p5cons_cons_assign(TYPE_ANY, offset, lit, NULL_LEX);
        } else if field_sei != ISE_NULL && self.own.id_ctx(field_sei) != v_ctx {
            // no tag, but a fill field anyway
            let fill_size = self.own.id_info(field_sei);
            let fill_addr = BitAddress::from_unspec(self.own.id_value(field_sei)); // can't be full word
            self.p5_field_of_component(&mut offset, fill_addr.wd, fill_addr.bd, 0, fill_size);
            if t_bits <= WORD_LENGTH {
                self.p5_adjust_component(&mut offset, root_sei, field_sei, t_bits);
            }
            let tc0 = self.data.t_c0;
            self.p5cons_cons_assign(TYPE_ANY, offset, tc0, NULL_LEX);
            field_sei = self.p5_next_var(self.own.next_se(field_sei));
        }
        if field_sei != ISE_NULL {
            let s2 = self.own.son(node, 2);
            self.p5cons_main_construct(s2, root_sei, Fa::FieldAddress, at_o, field_sei);
        }
    }

    /// AllConstruct: reexamine when packed arrays of packed arrays.
    fn p5cons_all_construct(&mut self, node: TreeIndex, at_o: VarComponent, repl_count: u32) -> u32 {
        let a_sei = self.own.tn_info(node);
        let t_offset = at_o;
        let mut offset = at_o;
        let csei = self.own.under_type(self.own.arr_component_type(a_sei));
        let e_w_size;
        let e_b_size;
        let mut t1 = self.own.son(node, 1);
        // totalBits: LONG CARDINAL
        let total_bits = t_offset.w_size * WORD_LENGTH + t_offset.b_size;
        let ct = self.own.arr_component_type(a_sei);
        let packed_flag = self.own.arr_packed(a_sei);
        let grain = check_over(self.own.bits_per_element(ct, packed_flag));
        let packed;
        let mut fill_bits;
        let mut e_count = 0u32;
        let e2_offset;
        let mut words_filled = self.p5_words(t_offset.w_size, t_offset.b_size);
        if grain >= WORD_LENGTH {
            packed = false;
            fill_bits = 0;
            e_b_size = 0;
            e_w_size = check_over(self.own.words_for_type(ct));
        } else {
            packed = true;
            e_count = check_over(self.own.cardinality(self.own.under_type(self.own.arr_index_type(a_sei))));
            fill_bits = total_bits.wrapping_sub(e_count * grain) & 0xFFFF;
            if fill_bits != 0 && total_bits > WORD_LENGTH { self.p5.cons.cd.remaining += 1 }
            e_w_size = 0;
            e_b_size = grain;
        }
        offset.w_size = e_w_size;
        offset.b_size = e_b_size;
        if fill_bits != 0 && total_bits <= WORD_LENGTH {
            let bs = e_b_size + fill_bits;
            offset.w_size = bs / WORD_LENGTH;
            offset.b_size = bs % WORD_LENGTH;
            fill_bits = 0;
        }
        if fill_bits == 0 { words_filled = (words_filled * repl_count) & 0xFFFF }
        if t1 == TREE_NULL { return words_filled }
        t1 = self.p5cons_strip(t1, &mut offset);
        if packed {
            let e_per_word = WORD_LENGTH / grain;
            let fold = self.p5_tree_literal(t1);
            let mut v: u32 = 0;
            if self.p5.cons.cd.p_loaded && !fold { self.p5cons_dump_pointer() }
            if fold { v = self.p5_tree_literal_value(t1) }
            else if grain == 1 { v = 1; self.p5_push_rhs(t1) }
            else { self.p5_push_rhs(t1) }
            for _ in 1..e_per_word.min(e_count) {
                if fold || grain == 1 { v = ((v << grain) | v) & 0xFFFF }
                else {
                    self.p5_out0(fop::qDUP);
                    self.p5_push_lit_val(grain);
                    self.p5_out0(fop::qSHIFT);
                    self.p5_out0(fop::qIOR);
                }
            }
            if !fold && grain == 1 {
                let tlabel = self.p5_label_alloc();
                let elabel = self.p5_label_alloc();
                self.p5_push_lit_val(0);
                self.p5_out_jump(jt::JUMP_E, tlabel);
                self.p5_push_lit_val(v);
                self.p5_out_jump(jt::JUMP, elabel);
                self.p5_insert_label(tlabel);
                self.p5_stk_decr(1);
                self.p5_out0(fop::qREC);
                self.p5_insert_label(elabel);
            }
            if total_bits < WORD_LENGTH { offset.w_size = 0; offset.b_size = total_bits & 0xFFFF }
            else { offset.w_size = 1; offset.b_size = 0 }
            if fold {
                let lit = self.p5_make_tree_literal(v);
                self.p5cons_cons_assign(TYPE_ANY, offset, lit, NULL_LEX);
            } else {
                let l = self.p5_tos_lex(1);
                self.p5cons_cons_assign(TYPE_ANY, offset, TREE_NULL, l);
            }
            let bd = if e_count > e_per_word { WORD_LENGTH } else { offset.b_size };
            self.p5_mod_component(&mut offset, 0, bd);
            if words_filled <= 1 {
                // all in one word case
                self.p5cons_construct_count_down();
                if self.p5.cons.cd.remaining == 0 { self.p5cons_pop_pointer() }
            }
            e2_offset = 1;
        } else if self.own.op_name(t1) == nn::ALL {
            // ~packed, set all elements in recursive call
            e_count = check_over(self.own.cardinality(self.own.under_type(self.own.arr_index_type(a_sei))));
            let n = self.own.get_node(t1);
            e2_offset = self.p5cons_all_construct(n, offset, (repl_count * e_count) & 0xFFFF);
            // wordsFilled > e2Offset => cd.remaining has been incremented
        } else {
            // ~packed
            if words_filled > e_w_size { self.p5.cons.cd.remaining += 1 } // so only pointer isn't lost
            match self.own.op_name(t1) {
                // set first element
                nn::CONSTRUCT => {
                    let s2 = self.own.nth_son(t1, 2);
                    let ot = self.p5_operand_type(t1);
                    self.p5cons_main_construct(s2, ot, Fa::FieldAddress, offset, ISE_NULL);
                }
                nn::ROWCONS => { let n = self.own.get_node(t1); self.p5cons_row(n, offset) }
                _ => { self.p5cons_construct_count_down(); self.p5cons_cons_assign(csei, offset, t1, NULL_LEX) }
            }
            e2_offset = e_w_size;
        }
        if words_filled > e2_offset {
            let b_words = words_filled - e2_offset;
            offset = t_offset;
            const BLT_OP: [u32; 2] = [fop::qBLT, fop::qBLTL];
            let mut owd = self.p5cons_load_pointer(t_offset.wd); // load address of first
            self.p5cons_save_pointer();
            self.p5cons_construct_count_down();
            self.p5.cons.cd.p_loaded = false;
            if owd != 0 { let pl = self.p5.cons.cd.p_length; self.p5_gen_add(owd, pl != 1) }
            self.p5_out1(fop::qLI, b_words);
            owd = self.p5cons_load_pointer((t_offset.wd + e2_offset) & 0xFFFF); // load address of second
            self.p5.cons.cd.p_loaded = false;
            if owd != 0 { let pl = self.p5.cons.cd.p_length; self.p5_gen_add(owd, pl != 1) }
            let pl = self.p5.cons.cd.p_length as usize;
            self.p5_out0(BLT_OP[pl - 1]);
            if fill_bits != 0 {
                let used_bits = (e_count * grain) & 0xFFFF;
                offset = t_offset;
                self.p5_field_of_component(&mut offset, used_bits / WORD_LENGTH, used_bits % WORD_LENGTH, 0, fill_bits);
                offset.b_size = fill_bits; // FieldOfComponent won't make bigger
                // in case more than half of word is filled
                if repl_count > 1 { self.p5.cons.cd.remaining += 1 } // caller replicates
                self.p5cons_construct_count_down();
                let tc0 = self.data.t_c0;
                self.p5cons_cons_assign(TYPE_ANY, offset, tc0, NULL_LEX);
            }
        }
        words_filled
    }

    fn p5cons_set_cd_backup(&mut self, tvar: VarComponent) {
        self.p5.cons.cd.p_backup = match tvar.tag {
            vs::FRAME => StackBackup::frame(tvar.level, tvar.wd),
            vs::FADDR => StackBackup::faddr(tvar.level, tvar.wd),
            vs::CONST => StackBackup::konst(tvar.d1),
            _ => panic!("SetCDBackup"),
        };
    }

    /// cd _ [options: options, ignoreSafen: ignore_safen] (+ defaults).
    fn p5cons_new_cd(&mut self, options: StoreOptions, ignore_safen: bool) {
        let mut cd = ConsDestination::new();
        cd.options = options;
        cd.ignore_safen = ignore_safen;
        self.p5.cons.cd = cd;
    }

    /// Is the VarItem an ind VarItem of the packed variety?
    fn p5cons_ind_packed(&self, r: VarIndex) -> bool {
        self.vi_tag(r) == vt::IND && self.vi_packtag(r) == ptag::PACKED
    }

    // public entries

    pub fn p5_all(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme {
        let save_cd = self.p5.cons.cd;
        let a_sei = self.own.tn_info(node);
        let a_words = check_over(self.own.words_for_type(a_sei));
        let is_sym = matches!(t.kind(), L::Symbol(_));
        self.p5cons_new_cd(options, t == TREE_NULL || is_sym);
        let ct = self.own.arr_component_type(a_sei);
        let packed = self.own.arr_packed(a_sei);
        if self.own.bits_per_element(ct, packed) < WORD_LENGTH { self.p5.cons.cd.remaining = 1 }
        else {
            let s1 = self.own.son(node, 1);
            let s1 = self.p5cons_count_dups(s1);
            self.own.set_son(node, 1, s1);
        }
        let l = if t == TREE_NULL { self.p5_gen_temp_lex(a_words) } else { self.p5_exp(t) };
        let r = self.p5_var_for_lex(l);
        let rr = self.p5cons_set_cons_dest(r, options.expr);
        let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
        self.p5cons_all_construct(node, offset, 1);
        if self.p5.cons.cd.remaining != 0 { self.p5cons_construction_error() }
        self.p5.cons.cd = save_cd;
        Lexeme::Bdo(rr)
    }

    pub fn p5_construct(&mut self, t: Link, node: TreeIndex, options: StoreOptions) {
        let tsei = self.own.tn_info(node);
        let save_cd = self.p5.cons.cd;
        let fa = if self.own.rec_argument(tsei) { Fa::FnField } else { Fa::FieldAddress };
        let mut packed_dest = VAR_NULL;
        let is_sym = matches!(t.kind(), L::Symbol(_));
        self.p5cons_new_cd(options, is_sym);
        let s2 = self.own.son(node, 2);
        let s2 = self.update_list(s2, &mut |c, t| c.p5cons_count_dups(t));
        self.own.set_son(node, 2, s2);
        let mut rr = VAR_NULL;
        if self.p5.cons.cd.remaining != 0 {
            let l = self.p5_exp(t);
            let mut r = self.p5_var_for_lex(l);
            if self.p5cons_ind_packed(r) {
                let tl = self.p5_gen_temp_lex(1);
                let var = self.p5_component_for_lex(tl, false);
                packed_dest = r;
                r = self.p5_o_var_item(var);
            }
            rr = self.p5cons_set_cons_dest(r, packed_dest != VAR_NULL);
            let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
            let s2 = self.own.son(node, 2);
            self.p5cons_main_construct(s2, tsei, fa, offset, ISE_NULL);
        }
        if self.p5.cons.cd.remaining != 0 { self.p5cons_construction_error() }
        if packed_dest != VAR_NULL {
            // not RC
            self.p5_var_var_assign(packed_dest, rr, false);
        }
        self.p5.cons.cd = save_cd;
    }

    /// ConstructExp: generate code for constructor expression.
    pub fn p5_construct_exp(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme {
        let tsei = self.own.tn_info(node);
        let nwords = check_over(self.own.words_for_type(tsei));
        let wa = self.p5_word_aligned(tsei);
        let fa = if self.own.rec_argument(tsei) { Fa::FnField } else { Fa::FieldAddress };
        let save_cd = self.p5.cons.cd;
        let mut packed_dest = VAR_NULL;
        if t == TREE_NULL && wa && nwords <= MAX_PARMS_IN_STACK {
            let s2 = self.own.son(node, 2);
            if self.p5cons_vanilla_cons(s2) {
                // can build in stack
                self.p5_construct_on_stack(s2, tsei);
                return self.p5_tos_lex(nwords);
            }
        }
        let is_sym = matches!(t.kind(), L::Symbol(_));
        self.p5cons_new_cd(options, t == TREE_NULL || is_sym);
        let s2 = self.own.son(node, 2);
        let s2 = self.update_list(s2, &mut |c, t| c.p5cons_count_dups(t));
        self.own.set_son(node, 2, s2);
        let l = if t == TREE_NULL { self.p5_gen_temp_lex(nwords) } else { self.p5_exp(t) };
        let mut r = self.p5_var_for_lex(l);
        if self.p5cons_ind_packed(r) {
            let tl = self.p5_gen_temp_lex(1);
            let var = self.p5_component_for_lex(tl, false);
            packed_dest = r;
            r = self.p5_o_var_item(var);
        }
        let rr = self.p5cons_set_cons_dest(r, true);
        let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
        let s2 = self.own.son(node, 2);
        self.p5cons_main_construct(s2, tsei, fa, offset, ISE_NULL);
        if self.p5.cons.cd.remaining != 0 { self.p5cons_construction_error() }
        if packed_dest != VAR_NULL {
            // not RC
            let c = self.p5_copy_var_item(rr);
            self.p5_var_var_assign(packed_dest, c, false);
        }
        self.p5.cons.cd = save_cd;
        Lexeme::Bdo(rr)
    }

    /// RowCons: array (expression) construction.
    pub fn p5_row_cons(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme {
        let a_sei = self.own.tn_info(node);
        let a_words = check_over(self.own.words_for_type(a_sei));
        let save_cd = self.p5.cons.cd;
        let is_sym = matches!(t.kind(), L::Symbol(_));
        self.p5cons_new_cd(options, t == TREE_NULL || is_sym);
        if self.own.tn_attr1(node) && self.data.switch('o') { self.p5.cons.cd.remaining = 1 }
        else {
            let s2 = self.own.son(node, 2);
            let s2 = self.update_list(s2, &mut |c, t| c.p5cons_count_dups(t));
            self.own.set_son(node, 2, s2);
        }
        let l = if t == TREE_NULL { self.p5_gen_temp_lex(a_words) } else { self.p5_exp(t) };
        let r = self.p5_var_for_lex(l);
        let rr = self.p5cons_set_cons_dest(r, options.expr);
        let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
        self.p5cons_row(node, offset);
        if self.p5.cons.cd.remaining != 0 { self.p5cons_construction_error() }
        self.p5.cons.cd = save_cd;
        Lexeme::Bdo(rr)
    }

    /// TransferConstruct: generate code for construct statement.
    pub fn p5_transfer_construct(&mut self, nparms: u32, resident: bool, t: Link, tsei: CSEIndex) {
        let mut t = t;
        let save_cd = self.p5.cons.cd;
        // SIZE[PrincOps.LocalOverhead] is added here and again in
        // ComputeFrameSize, as in Mesa
        let mut fs = self.p5_compute_frame_size(nparms + super::cgenutil::LOCAL_OVERHEAD);
        self.p5cons_new_cd(StoreOptions::default(), false);
        if self.own.op_name(t) == nn::SAFEN {
            // CountDups would free t
            let node = self.own.get_node(t);
            let s1 = self.own.son(node, 1);
            let l = self.p5_exp(s1);
            let r = self.p5_var_for_lex(l);
            let sei = self.p5_copy_to_temp(r, ISE_NULL).1;
            let it = self.own.tn_info(node);
            self.own.set_id_type(sei, it);
            t = Link::symbol(sei);
        }
        t = self.update_list(t, &mut |c, t| c.p5cons_count_dups(t));
        if resident { fs += AV_HEAP_SIZE }
        self.p5_push_lit_val(fs);
        self.p5_out0(fop::qAF);
        self.p5.cons.cd.remaining += 1;
        if self.p5.cons.cd.remaining != 1 {
            let lex = self.p5_tos_addr_lex(nparms, false);
            let r = self.p5_var_for_lex(lex);
            self.p5cons_set_cons_dest(r, false);
            let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
            self.p5cons_main_construct(t, tsei, Fa::FnField, offset, ISE_NULL);
            self.p5cons_load_pointer(0);
        }
        if self.p5.cons.cd.remaining != 1 { self.p5cons_construction_error() }
        self.p5.cons.cd = save_cd;
    }

    pub fn p5_variant_construct(&mut self, t1: Link, t2: Link, options: StoreOptions) {
        let save_cd = self.p5.cons.cd;
        let t1 = self.own.nth_son(t1, 1);
        let is_sym = matches!(t1.kind(), L::Symbol(_));
        self.p5cons_new_cd(options, is_sym);
        let t2 = self.update_list(t2, &mut |c, t| c.p5cons_count_dups(t));
        if self.p5.cons.cd.remaining != 0 {
            let ot = self.p5_operand_type(t1);
            let root_sei = self.own.record_root(ot);
            let l = self.p5_exp(t1);
            let r = self.p5_var_for_lex(l);
            if self.p5cons_ind_packed(r) { self.p5_code_not_implemented() }
            self.p5cons_set_cons_dest(r, false);
            let offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
            let n = self.own.get_node(t2);
            self.p5cons_union_construct(n, root_sei, offset);
        }
        if self.p5.cons.cd.remaining != 0 { self.p5cons_construction_error() }
        self.p5.cons.cd = save_cd;
    }

    pub fn p5_new(&mut self, node: TreeIndex) -> Lexeme {
        let long = self.own.tn_attr2(node);
        let p_length = check_over(self.own.words_for_type(self.own.tn_info(node)));
        let type_tree = self.own.son(node, 2);
        let over_type = self.p5_type_for_tree(type_tree);
        let typ = self.own.under_type(over_type);
        let catch_tree = if self.own.tn_n_sons(node) == 4 { self.own.son(node, 4) } else { TREE_NULL };
        let mut tag = ISE_NULL;
        let mut seq_length = VarComponent::new(vs::CONST);
        let computed_type = self.own.op_name(type_tree) == nn::APPLY;

        let zone_tree = self.own.son(node, 1);
        let save_cd = self.p5.cons.cd;
        self.p5cons_new_cd(StoreOptions { init: true, counted: false, ..Default::default() }, false);
        self.p5.cons.cd.remaining = 1;
        let s3 = self.own.son(node, 3);
        let s3 = self.p5cons_count_dups(s3);
        self.own.set_son(node, 3, s3);

        {
            let mut push_new_size = |c: &mut Compiler| {
                let nw = check_over(c.own.words_for_type(typ));
                if computed_type {
                    let sub_node = c.own.get_node(type_tree);
                    let v_sei = c.own.variant_field(typ);
                    let bits_per_item;
                    if v_sei != ISE_NULL {
                        let v_type = c.own.under_type(c.own.id_type(v_sei));
                        if !(c.own.se_is_cons(v_type) && c.own.cons_tag(v_type) == tc::SEQUENCE) { panic!("New: sequence") }
                        tag = if c.own.seq_controlled(v_type) { c.own.seq_tag_sei(v_type) } else { ISE_NULL };
                        let ct = c.own.seq_component_type(v_type);
                        let pk = c.own.seq_packed(v_type);
                        bits_per_item = check_over(c.own.bits_per_element(ct, pk));
                    } else {
                        // must be StringBody, fudge it
                        tag = c.own.next_se(c.own.first_ctx_se(c.own.rec_field_ctx(typ)));
                        bits_per_item = 8; // Environment.bitsPerCharacter
                    }
                    let s2 = c.own.son(sub_node, 2);
                    let l = c.p5_exp(s2);
                    seq_length = c.p5_component_for_lex(l, false);
                    if tag != ISE_NULL {
                        let dir = if c.own.son(node, 3) != TREE_NULL { md::STORE } else { md::LOAD };
                        seq_length = c.p5_easily_loadable(seq_length, dir);
                    }
                    if bits_per_item >= WORD_LENGTH {
                        let n = bits_per_item / WORD_LENGTH;
                        if seq_length.tag == vs::CONST {
                            c.p5_push_lit_val(nw.wrapping_add(n.wrapping_mul(seq_length.d1)));
                        } else {
                            c.p5_load_component(seq_length);
                            if n != 1 { c.p5_push_lit_val(n); c.p5_out0(fop::qMUL) }
                            c.p5_push_lit_val(nw);
                            c.p5_out0(fop::qADD);
                        }
                    } else {
                        let n = WORD_LENGTH / bits_per_item;
                        if seq_length.tag == vs::CONST {
                            c.p5_push_lit_val(nw.wrapping_add(((seq_length.d1 + (n - 1)) & 0xFFFF) / n));
                        } else {
                            c.p5_load_component(seq_length);
                            c.p5_push_lit_val(n - 1);
                            c.p5_out0(fop::qADD);
                            c.p5_push_lit_val(match n { 2 => 0xFFFF, 4 => 0xFFFE, 8 => 0xFFFD, _ => 0xFFFC });
                            c.p5_out0(fop::qSHIFT);
                            c.p5_push_lit_val(nw);
                            c.p5_out0(fop::qADD);
                        }
                    }
                } else { c.p5_push_lit_val(nw) }
            };
            self.p5_zone_op(zone_tree, 0, &mut push_new_size, catch_tree, long);
        }
        self.p5_stk_incr(p_length);
        if tag != ISE_NULL || self.own.son(node, 3) != TREE_NULL {
            let size = check_over(self.own.words_for_type(typ));
            let ptr_var = match self.p5_tos_addr_lex(size, long) { Lexeme::Bdo(r) => r, l => panic!("New: {l:?}") };
            self.p5cons_set_cons_dest(ptr_var, false);
            if tag != ISE_NULL {
                let offset = self.p5_component_for_se(tag);
                if offset.tag != vs::FRAME { panic!("New: tag") }
                let r = self.p5_o_var_item(seq_length);
                self.p5cons_cons_assign(TYPE_ANY, offset, TREE_NULL, Lexeme::Bdo(r));
            }
            if self.own.son(node, 3) != TREE_NULL {
                let mut offset = frame_var(self.p5.cons.cd.w_size, self.p5.cons.cd.b_size);
                let init_tree = self.own.son(node, 3);
                let init_tree = self.p5cons_strip(init_tree, &mut offset);
                match self.own.op_name(init_tree) {
                    nn::CONSTRUCT => {
                        let s2 = self.own.nth_son(init_tree, 2);
                        let ot = self.p5_operand_type(init_tree);
                        self.p5cons_main_construct(s2, ot, Fa::FieldAddress, offset, ISE_NULL);
                    }
                    nn::ROWCONS => { let n = self.own.get_node(init_tree); self.p5cons_row(n, offset) }
                    nn::ALL => { let n = self.own.get_node(init_tree); self.p5cons_all_construct(n, offset, 1); }
                    nn::MWCONST => self.p5cons_constant_fill(typ, offset, init_tree),
                    _ => {
                        self.p5cons_construct_count_down();
                        self.p5cons_cons_assign(typ, offset, init_tree, NULL_LEX);
                    }
                }
            }
            if self.p5.cons.cd.remaining != 1 { self.p5cons_construction_error() }
            self.p5cons_load_pointer(0);
        }
        self.p5.cons.cd = save_cd;
        self.p5_tos_lex(p_length)
    }
}

/// PrincOps.AVHeapSize.
const AV_HEAP_SIZE: u32 = 0o40;
