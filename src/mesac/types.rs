//! TypePack (Types interface): type equivalence and assignability, between
//! types of any two symbol tables.
//!
//! OWNER: agent A.
//!
//! TypePack's two signals, Matched and Resolved, break the recursion on
//! recursive record and type definitions: before comparing two records (or
//! two named types) it raises the signal, and a handler enabled around an
//! enclosing comparison of the same pair resumes it with TRUE; Equivalent1
//! and Assignable1 catch both and resume FALSE. Here the enabled handlers
//! are a stack (`Pend`), and raising a signal searches it from the top.

use super::symtab::*;
use super::{Compiler, H};

/// Types.Handle: RECORD [stb: SymbolTable.Handle, sei: CSEIndex]. Also
/// TypePack's SEHandle, RecordHandle and ISEHandle (an index of another kind).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle { pub stb: H, pub sei: CSEIndex }

impl Default for Handle {
    fn default() -> Handle { Handle { stb: H::Own, sei: SE_NULL } }
}

impl Compiler {
    /// Types.Assignable.
    pub fn types_assignable(&mut self, type_l: Handle, type_r: Handle) -> bool {
        Tp { c: self, pend: Vec::new() }.assignable1(type_l, type_r)
    }
    /// Types.Equivalent.
    pub fn types_equivalent(&mut self, type1: Handle, type2: Handle) -> bool {
        Tp { c: self, pend: Vec::new() }.equivalent1(type1, type2)
    }
}

/// An enabled catch phrase.
enum Pend {
    /// `! Resolved => RESUME [FALSE]; Matched => RESUME [FALSE]`.
    Barrier,
    /// `! Matched => {IF m1 = a AND m2 = b THEN RESUME [TRUE]}`.
    Matched(Handle, Handle),
    /// `! Resolved => {IF se1 = a AND se2 = b THEN RESUME [TRUE]}`.
    Resolved(Handle, Handle),
}

/// Mode: TYPE = {val, ref}.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode { Val, Ref }

fn h(stb: H, sei: u32) -> Handle { Handle { stb, sei } }

/// Symbols.StandardContext.
fn standard_context(ctx: CTXIndex) -> bool { (CTX_NULL + SIZE_CTX_SIMPLE..=CTX_NULL + 6 * SIZE_CTX_SIMPLE).contains(&ctx) }

struct Tp<'a> { c: &'a Compiler, pend: Vec<Pend> }

impl Tp<'_> {
    fn b(&self, stb: H) -> &SymTab { self.c.st(stb) }

    /// The type tag of a cons entry (an id entry reads as no tag).
    fn tag(&self, t: Handle) -> Option<u32> {
        let b = self.b(t.stb);
        if b.se_is_cons(t.sei) { Some(b.cons_tag(t.sei)) } else { None }
    }

    fn under(&self, stb: H, sei: SEIndex) -> Handle { h(stb, self.b(stb).under_type(sei)) }

    fn type_form(&self, stb: H, sei: SEIndex) -> u32 { self.b(stb).type_form(sei) }

    // the signals

    fn signal_matched(&self, m1: Handle, m2: Handle) -> bool {
        for p in self.pend.iter().rev() {
            match *p {
                Pend::Barrier => return false,
                Pend::Matched(a, b) if a == m1 && b == m2 => return true,
                _ => {}
            }
        }
        false
    }

    fn signal_resolved(&self, se1: Handle, se2: Handle) -> bool {
        for p in self.pend.iter().rev() {
            match *p {
                Pend::Barrier => return false,
                Pend::Resolved(a, b) if a == se1 && b == se2 => return true,
                _ => {}
            }
        }
        false
    }

    /// Call `f` with the catch phrase `p` enabled.
    fn enable(&mut self, p: Pend, f: impl FnOnce(&mut Self) -> bool) -> bool {
        self.pend.push(p);
        let r = f(self);
        self.pend.pop();
        r
    }

    // internal utilities

    fn equal_ids(&self, id1: (H, HTIndex), id2: (H, HTIndex)) -> bool {
        if id1 == id2 { return true }
        self.b(id1.0).ht_bytes(id1.1) == self.b(id2.0).ht_bytes(id2.1)
    }

    fn eq_contexts(&self, context1: (H, CTXIndex), context2: (H, CTXIndex)) -> bool {
        if context1 == context2 { return true }
        if standard_context(context1.1) { return context1.1 == context2.1 } // predefined types
        let side = |(stb, ctx): (H, CTXIndex)| -> (MDIndex, CTXIndex) {
            let b = self.b(stb);
            match b.ctx_tag(ctx) {
                ctx_tag::SIMPLE => (OWN_MDI, ctx),
                ctx_tag::INCLUDED => (b.ctx_module(ctx), b.ctx_map(ctx)),
                t => panic!("TypePack.EqContexts: context tag {t}"),
            }
        };
        let (mdi1, ctx1) = side(context1);
        let (mdi2, ctx2) = side(context2);
        ctx1 == ctx2 && self.b(context1.0).md_stamp(mdi1) == self.b(context2.0).md_stamp(mdi2)
    }

    fn opaque_value(&self, typ: Handle, base: H) -> Handle {
        let mut val = typ; // the default
        if self.tag(typ) == Some(tc::OPAQUE) {
            let b1 = self.b(typ.stb);
            let id = b1.opq_id(typ.sei);
            let c = b1.id_ctx(id);
            let mdi1 = match b1.ctx_tag(c) {
                ctx_tag::INCLUDED => b1.ctx_module(c),
                ctx_tag::IMPORTED => b1.ctx_module(b1.ctx_include_link(c)),
                _ => OWN_MDI,
            };
            let bb = self.b(base);
            let mdi2 = bb.find_mdi(b1.md_stamp(mdi1));
            if mdi2 != MD_NULL && bb.md_exported(mdi2) {
                let s = b1.ht_bytes(b1.id_hash(id));
                let sei2 = bb.search_context(bb.find_string(&s), bb.main_ctx);
                if sei2 != SE_NULL && bb.id_type(sei2) == TYPE_TYPE && bb.id_public(sei2) {
                    val = h(base, bb.under_type(sei2));
                }
            }
        }
        val
    }

    // type relations

    fn equivalent1(&mut self, type1: Handle, type2: Handle) -> bool {
        type1 == type2 || self.enable(Pend::Barrier, |s| s.equal_types(type1, type2))
    }

    fn equal_types(&mut self, mut type1: Handle, mut type2: Handle) -> bool {
        if type1 == type2 || type1.sei == TYPE_ANY || type2.sei == TYPE_ANY { return true }
        if (self.tag(type1) == Some(tc::OPAQUE)) != (self.tag(type2) == Some(tc::OPAQUE)) {
            type1 = self.opaque_value(type1, type2.stb);
            type2 = self.opaque_value(type2, type1.stb);
        }
        let (s1, s2) = (type1.stb, type2.stb);
        let (t1, t2) = (type1.sei, type2.sei);
        let (Some(tag1), tag2) = (self.tag(type1), self.tag(type2)) else { return false };
        if tag1 != tc::NIL && tag2 != Some(tag1) { return false }
        let (b1, b2) = (self.b(s1), self.b(s2));
        match tag1 {
            tc::BASIC => b1.basic_code(t1) == b2.basic_code(t2),
            tc::ENUMERATED => {
                if !b1.enum_unpainted(t1) {
                    !b2.enum_unpainted(t2) && self.eq_contexts((s1, b1.enum_value_ctx(t1)), (s2, b2.enum_value_ctx(t2)))
                } else {
                    b2.enum_unpainted(t2) && self.match_constants((s1, b1.enum_value_ctx(t1)), (s2, b2.enum_value_ctx(t2)))
                }
            }
            tc::RECORD => {
                if b1.rec_painted(t1) {
                    b2.rec_painted(t2) && self.eq_contexts((s1, b1.rec_field_ctx(t1)), (s2, b2.rec_field_ctx(t2)))
                } else {
                    !b2.rec_painted(t2) && b1.rec_argument(t1) == b2.rec_argument(t2)
                        && (self.signal_matched(type1, type2)
                            || self.enable(Pend::Matched(type1, type2), |s| s.match_fields(type1, type2)))
                }
            }
            tc::REF => {
                let (r1, r2) = (b1.ref_type(t1), b2.ref_type(t2));
                b1.ref_counted(t1) == b2.ref_counted(t2) && b1.ref_var(t1) == b2.ref_var(t2)
                    && b1.ref_read_only(t1) == b2.ref_read_only(t2) && b1.ref_ordered(t1) == b2.ref_ordered(t2)
                    && self.equal(h(s1, r1), h(s2, r2))
            }
            tc::ARRAY => {
                let (c1, c2, i1, i2) = (b1.arr_component_type(t1), b2.arr_component_type(t2), b1.arr_index_type(t1), b2.arr_index_type(t2));
                b1.arr_packed(t1) == b2.arr_packed(t2) && self.equal(h(s1, c1), h(s2, c2)) && self.equal(h(s1, i1), h(s2, i2))
            }
            tc::ARRAYDESC => {
                let (d1, d2) = (b1.ad_described_type(t1), b2.ad_described_type(t2));
                b1.ad_read_only(t1) == b2.ad_read_only(t2) && self.equal(h(s1, d1), h(s2, d2))
            }
            tc::TRANSFER => {
                let (i1, i2, o1, o2) = (b1.xfer_type_in(t1), b2.xfer_type_in(t2), b1.xfer_type_out(t1), b2.xfer_type_out(t2));
                b1.xfer_mode_of(t1) == b2.xfer_mode_of(t2) && b1.xfer_safe(t1) == b2.xfer_safe(t2)
                    && self.equal_types(h(s2, i2), h(s1, i1))
                    && self.equal_types(h(s1, o1), h(s2, o2))
            }
            tc::UNION => self.eq_contexts((s1, b1.union_case_ctx(t1)), (s2, b2.union_case_ctx(t2))),
            tc::SEQUENCE => {
                let (c1, c2, g1, g2) = (b1.seq_component_type(t1), b2.seq_component_type(t2), b1.seq_tag_sei(t1), b2.seq_tag_sei(t2));
                b1.seq_packed(t1) == b2.seq_packed(t2) && b1.seq_controlled(t1) == b2.seq_controlled(t2)
                    && self.equal(h(s1, c1), h(s2, c2)) && self.match_tags(h(s1, g1), h(s2, g2))
            }
            tc::RELATIVE => {
                let (x1, x2, f1, f2) = (b1.rel_base_type(t1), b2.rel_base_type(t2), b1.rel_offset_type(t1), b2.rel_offset_type(t2));
                self.equal(h(s1, x1), h(s2, x2)) && self.equal(h(s1, f1), h(s2, f2))
            }
            tc::OPAQUE => {
                let (id1, id2) = (b1.opq_id(t1), b2.opq_id(t2));
                self.eq_contexts((s1, b1.id_ctx(id1)), (s2, b2.id_ctx(id2)))
                    && self.equal_ids((s1, b1.id_hash(id1)), (s2, b2.id_hash(id2)))
            }
            tc::ZONE => b1.zone_mds(t1) == b2.zone_mds(t2) && b1.zone_counted(t1) == b2.zone_counted(t2),
            tc::SUBRANGE => {
                let (r1, r2) = (b1.sub_range_type(t1), b2.sub_range_type(t2));
                let (f1, f2) = (b1.sub_filled(t1), b2.sub_filled(t2));
                let (o1, o2, e1, e2, n1, n2) = (b1.sub_origin(t1), b2.sub_origin(t2), b1.sub_empty(t1), b2.sub_empty(t2), b1.sub_range(t1), b2.sub_range(t2));
                self.equal(h(s1, r1), h(s2, r2)) && (!f1 || !f2 || (o1 == o2 && e1 == e2 && (e1 || n1 == n2)))
            }
            tc::LONG => { let (r1, r2) = (b1.long_range_type(t1), b2.long_range_type(t2)); self.equal(h(s1, r1), h(s2, r2)) }
            tc::REAL | tc::ANY => true,
            tc::NIL => t1 == t2,
            _ => false,
        }
    }

    fn equal(&mut self, type1: Handle, type2: Handle) -> bool {
        if type1 == type2 { return true }
        let ids = !self.b(type1.stb).se_is_cons(type1.sei) && !self.b(type2.stb).se_is_cons(type2.sei);
        let (u1, u2) = (self.under(type1.stb, type1.sei), self.under(type2.stb, type2.sei));
        if ids {
            self.signal_resolved(type1, type2) || self.enable(Pend::Resolved(type1, type2), |s| s.equal_types(u1, u2))
        } else { self.equal_types(u1, u2) }
    }

    fn assignable1(&mut self, type_l: Handle, type_r: Handle) -> bool {
        self.enable(Pend::Barrier, |s| {
            if type_l == type_r || type_l.sei == TYPE_ANY || type_r.sei == TYPE_ANY { return true }
            s.free_assignable(type_l, type_r, Mode::Val)
                || match s.type_form(type_l.stb, type_l.sei) {
                    tc::RECORD | tc::OPAQUE => s.conforming_variant(type_l, type_r),
                    _ => { let (l, r) = (s.full_range_type(type_l), s.full_range_type(type_r)); s.free_assignable(l, r, Mode::Val) }
                }
        })
    }

    fn free_assignable(&mut self, mut type_l: Handle, mut type_r: Handle, mode: Mode) -> bool {
        if type_l == type_r || type_l.sei == TYPE_ANY || type_r.sei == TYPE_ANY { return true }
        if (self.tag(type_l) == Some(tc::OPAQUE)) != (self.tag(type_r) == Some(tc::OPAQUE)) {
            type_l = self.opaque_value(type_l, type_r.stb);
            type_r = self.opaque_value(type_r, type_l.stb);
        }
        let (sl, sr) = (type_l.stb, type_r.stb);
        let (tl, tr) = (type_l.sei, type_r.sei);
        let (tag_l, tag_r) = (self.tag(type_l), self.tag(type_r));
        let (bl, br) = (self.b(sl), self.b(sr));
        match tag_r {
            Some(tc::RECORD) => {
                if tag_l != Some(tc::RECORD) { return false }
                if bl.rec_painted(tl) || br.rec_painted(tr) { self.equivalent1(type_l, type_r) }
                else {
                    bl.rec_argument(tl) == br.rec_argument(tr)
                        && (self.signal_matched(type_l, type_r)
                            || self.enable(Pend::Matched(type_l, type_r), |s| s.check_fields(type_l, type_r, mode)))
                }
            }
            Some(tc::REF) => {
                if tag_l != Some(tc::REF) { return false }
                let (rl, rr) = (bl.ref_type(tl), br.ref_type(tr));
                let l_read_only = bl.ref_read_only(tl);
                if !(bl.ref_counted(tl) == br.ref_counted(tr) && bl.ref_var(tl) == br.ref_var(tr)
                    && (!bl.ref_ordered(tl) || br.ref_ordered(tr)) && (!br.ref_read_only(tr) || l_read_only)) { return false }
                match self.type_form(sl, rl) {
                    tc::RECORD | tc::OPAQUE => {
                        // assumes immutability
                        let (ul, ur) = (self.under(sl, rl), self.under(sr, rr));
                        self.conforming_variant(ul, ur) || (l_read_only && self.conformable(h(sl, rl), h(sr, rr), Mode::Ref))
                    }
                    tc::ANY => true,
                    _ => {
                        if !l_read_only { let (ul, ur) = (self.under(sl, rl), self.under(sr, rr)); self.equivalent1(ul, ur) }
                        else { self.conformable(h(sl, rl), h(sr, rr), Mode::Ref) }
                    }
                }
            }
            Some(tc::ARRAY) => {
                if tag_l != Some(tc::ARRAY) { return false }
                let packed = bl.arr_packed(tl);
                let (il, ir, cl, cr) = (bl.arr_index_type(tl), br.arr_index_type(tr), bl.arr_component_type(tl), br.arr_component_type(tr));
                if packed != br.arr_packed(tr) { return false }
                let (uil, uir) = (self.under(sl, il), self.under(sr, ir));
                self.equivalent1(uil, uir)
                    && if packed { let (ucl, ucr) = (self.under(sl, cl), self.under(sr, cr)); self.equivalent1(ucl, ucr) }
                       else { self.conformable(h(sl, cl), h(sr, cr), mode) }
            }
            Some(tc::ARRAYDESC) => {
                if tag_l != Some(tc::ARRAYDESC) { return false }
                let (dl, dr) = (bl.ad_described_type(tl), br.ad_described_type(tr));
                (bl.ad_read_only(tl) || !br.ad_read_only(tr)) && {
                    let (ul, ur) = (self.under(sl, dl), self.under(sr, dr));
                    self.covering(ul, ur)
                }
            }
            Some(tc::TRANSFER) => {
                if tag_l != Some(tc::TRANSFER) { return false }
                let (ml, mr) = (bl.xfer_mode_of(tl), br.xfer_mode_of(tr));
                let (il, ir, ol, or) = (bl.xfer_type_in(tl), br.xfer_type_in(tr), bl.xfer_type_out(tl), br.xfer_type_out(tr));
                (ml == mr || (ml == xm::ERROR && mr == xm::SIGNAL))
                    && (!bl.xfer_safe(tl) || br.xfer_safe(tr))
                    && (self.free_assignable(h(sr, ir), h(sl, il), mode) || self.type_form(sl, il) == tc::ANY)
                    && (self.free_assignable(h(sl, ol), h(sr, or), mode) || self.type_form(sl, ol) == tc::ANY)
            }
            Some(tc::RELATIVE) => {
                if tag_l != Some(tc::RELATIVE) { return false }
                let (xl, xr, fl, fr) = (bl.rel_base_type(tl), br.rel_base_type(tr), bl.rel_offset_type(tl), br.rel_offset_type(tr));
                let (ul, ur) = (self.under(sl, xl), self.under(sr, xr));
                self.equivalent1(ul, ur) && {
                    let (ol, or) = (self.under(sl, fl), self.under(sr, fr));
                    let (ol, or) = (self.full_range_type(ol), self.full_range_type(or));
                    self.free_assignable(ol, or, mode)
                }
            }
            Some(tc::SUBRANGE) => {
                let (fl, fr) = (self.full_range_type(type_l), self.full_range_type(type_r));
                let (filled_r, origin_r, empty_r, range_r) = (br.sub_filled(tr), br.sub_origin(tr), br.sub_empty(tr), br.sub_range(tr));
                let l = if tag_l == Some(tc::SUBRANGE) {
                    Some((bl.sub_filled(tl), bl.sub_origin(tl), bl.sub_empty(tl), bl.sub_range(tl)))
                } else { None };
                self.free_assignable(fl, fr, mode) && match l {
                    Some((filled_l, origin_l, empty_l, range_l)) => !filled_l || !filled_r
                        || (origin_l == origin_r && (empty_r || (!empty_l && range_l >= range_r))),
                    None => !filled_r || origin_r == 0,
                }
            }
            Some(tc::LONG) => match tag_l {
                Some(tc::LONG) => {
                    let (rl, rr) = (bl.long_range_type(tl), br.long_range_type(tr));
                    let (ul, ur) = (self.under(sl, rl), self.under(sr, rr));
                    let (fl, fr) = (self.full_range_type(ul), self.full_range_type(ur));
                    self.free_assignable(fl, fr, mode)
                }
                Some(tc::REAL) => br.under_type(br.long_range_type(tr)) == TYPE_ANY,
                _ => false,
            },
            Some(tc::REAL) => match tag_l {
                Some(tc::REAL) => true,
                Some(tc::LONG) => bl.under_type(bl.long_range_type(tl)) == TYPE_ANY,
                _ => false,
            },
            _ => self.equivalent1(type_l, type_r),
        }
    }

    fn conformable(&mut self, type1: Handle, type2: Handle, mode: Mode) -> bool {
        if type1 == type2 { return true }
        let ids = !self.b(type1.stb).se_is_cons(type1.sei) && !self.b(type2.stb).se_is_cons(type2.sei);
        let (u1, u2) = (self.under(type1.stb, type1.sei), self.under(type2.stb, type2.sei));
        if ids {
            self.signal_resolved(type1, type2)
                || self.enable(Pend::Resolved(type1, type2), |s| s.free_assignable(u1, u2, mode))
        } else { self.free_assignable(u1, u2, mode) }
    }

    fn conforming_variant(&mut self, type_l: Handle, type_r: Handle) -> bool {
        self.equivalent1(type_l, type_r) || {
            let br = self.b(type_r.stb);
            if self.tag(type_r) == Some(tc::RECORD) && br.rec_linked(type_r.sei) {
                let next = self.under(type_r.stb, br.rec_link_type(type_r.sei));
                self.conforming_variant(type_l, next)
            } else { false }
        }
    }

    // auxiliary predicates

    fn match_fields(&mut self, rec1: Handle, rec2: Handle) -> bool {
        if rec1.sei == SE_NULL || rec2.sei == SE_NULL { return rec1.sei == rec2.sei }
        let (s1, s2) = (rec1.stb, rec2.stb);
        let (c1, c2) = (self.b(s1).rec_field_ctx(rec1.sei), self.b(s2).rec_field_ctx(rec2.sei));
        if self.eq_contexts((s1, c1), (s2, c2)) { return true }
        let mut sei1 = self.b(s1).first_ctx_se(c1);
        let mut sei2 = self.b(s2).first_ctx_se(c2);
        while sei1 != SE_NULL && sei2 != SE_NULL {
            let (ty1, ty2) = (self.b(s1).id_type(sei1), self.b(s2).id_type(sei2));
            if !(self.equal(h(s1, ty1), h(s2, ty2))
                && self.equal_ids((s1, self.b(s1).id_hash(sei1)), (s2, self.b(s2).id_hash(sei2)))) { return false }
            sei1 = self.b(s1).next_se(sei1);
            sei2 = self.b(s2).next_se(sei2);
        }
        sei1 == sei2
    }

    fn check_fields(&mut self, rec1: Handle, rec2: Handle, mode: Mode) -> bool {
        if rec1.sei == SE_NULL || rec2.sei == SE_NULL { return rec1.sei == rec2.sei }
        let (s1, s2) = (rec1.stb, rec2.stb);
        let (c1, c2) = (self.b(s1).rec_field_ctx(rec1.sei), self.b(s2).rec_field_ctx(rec2.sei));
        if self.eq_contexts((s1, c1), (s2, c2)) { return true }
        let check_ids = !(self.b(s1).rec_unifield(rec1.sei) || self.b(s2).rec_unifield(rec2.sei));
        let mut sei1 = self.b(s1).first_ctx_se(c1);
        let mut sei2 = self.b(s2).first_ctx_se(c2);
        while sei1 != SE_NULL && sei2 != SE_NULL {
            let (ty1, ty2) = (self.b(s1).id_type(sei1), self.b(s2).id_type(sei2));
            let (hash1, hash2) = (self.b(s1).id_hash(sei1), self.b(s2).id_hash(sei2));
            if !self.conformable(h(s1, ty1), h(s2, ty2), mode)
                || (check_ids && hash1 != HT_NULL && hash2 != HT_NULL && !self.equal_ids((s1, hash1), (s2, hash2))) { return false }
            sei1 = self.b(s1).next_se(sei1);
            sei2 = self.b(s2).next_se(sei2);
        }
        sei1 == sei2
    }

    fn match_constants(&self, context1: (H, CTXIndex), context2: (H, CTXIndex)) -> bool {
        if self.eq_contexts(context1, context2) { return true }
        let (b1, b2) = (self.b(context1.0), self.b(context2.0));
        let mut sei1 = b1.first_ctx_se(context1.1);
        let mut sei2 = b2.first_ctx_se(context2.1);
        while sei1 != SE_NULL && sei2 != SE_NULL {
            if !self.equal_ids((context1.0, b1.id_hash(sei1)), (context2.0, b2.id_hash(sei2))) { return false }
            sei1 = b1.next_se(sei1);
            sei2 = b2.next_se(sei2);
        }
        sei1 == sei2
    }

    fn match_tags(&mut self, tag1: Handle, tag2: Handle) -> bool {
        let (s1, s2) = (tag1.stb, tag2.stb);
        self.equal_ids((s1, self.b(s1).id_hash(tag1.sei)), (s2, self.b(s2).id_hash(tag2.sei))) && {
            let (ty1, ty2) = (self.b(s1).id_type(tag1.sei), self.b(s2).id_type(tag2.sei));
            self.equal(h(s1, ty1), h(s2, ty2))
        }
    }

    fn covering(&mut self, type_l: Handle, type_r: Handle) -> bool {
        if type_l == type_r { return true }
        if self.tag(type_l) == Some(tc::ARRAY) {
            if self.tag(type_r) != Some(tc::ARRAY) { return false }
            let (sl, sr) = (type_l.stb, type_r.stb);
            let (bl, br) = (self.b(sl), self.b(sr));
            let (cl, cr, il, ir) = (bl.arr_component_type(type_l.sei), br.arr_component_type(type_r.sei), bl.arr_index_type(type_l.sei), br.arr_index_type(type_r.sei));
            if bl.arr_packed(type_l.sei) != br.arr_packed(type_r.sei) { return false }
            let (ul, ur) = (self.under(sl, cl), self.under(sr, cr));
            self.equivalent1(ul, ur) && self.conformable(h(sl, il), h(sr, ir), Mode::Val)
        } else { self.equivalent1(type_l, type_r) }
    }

    fn full_range_type(&self, typ: Handle) -> Handle {
        let mut sei = typ.sei;
        while self.tag(h(typ.stb, sei)) == Some(tc::SUBRANGE) {
            sei = self.b(typ.stb).under_type(self.b(typ.stb).sub_range_type(sei));
        }
        h(typ.stb, sei)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ty(c: &Compiler, name: &str) -> Handle {
        let hti = c.own.find_string(name.as_bytes());
        let sei = c.own.search_context(hti, c.data.outer_ctx);
        assert_ne!(sei, ISE_NULL, "{name}");
        h(H::Own, c.own.under_type(sei))
    }

    #[test]
    fn types_predeclared() {
        let mut c = super::super::adapter::tests::prefilled(b"");
        let (int, card, nat, ch, b, word, unspec) = (ty(&c, "INTEGER"), ty(&c, "CARDINAL"), ty(&c, "NAT"), ty(&c, "CHARACTER"),
            ty(&c, "BOOLEAN"), ty(&c, "WORD"), ty(&c, "UNSPECIFIED"));
        assert!(c.types_equivalent(int, int));
        assert!(c.types_equivalent(card, word));
        assert!(!c.types_equivalent(int, ch));
        assert!(!c.types_equivalent(b, int));
        assert!(!c.types_equivalent(card, nat));
        // a subrange is assignable to its range and to a wider subrange
        assert!(c.types_assignable(int, card));
        assert!(c.types_assignable(card, nat));
        // a narrower one is not by FreeAssignable, but Assignable1 then
        // accepts the full ranges (the bounds are checked at run time)
        assert!(!Tp { c: &c, pend: Vec::new() }.free_assignable(nat, card, Mode::Val));
        assert!(c.types_assignable(nat, card));
        assert!(!c.types_assignable(ch, int));
        assert!(c.types_assignable(unspec, unspec));
        assert!(c.types_assignable(h(H::Own, TYPE_ANY), ch));
        // STRING is a ref to the record StringBody
        let s = ty(&c, "STRING");
        assert!(c.types_equivalent(s, s));
        assert!(!c.types_assignable(s, int));
    }
}
