//! SymbolCopierA: copying symbols, types, contexts and bodies of included
//! tables into the own table.

use super::super::alloc::{BODY, CTX, MD};
use super::super::log::ec;
use super::super::symtab::*;
use super::super::{Compiler, H};
use super::{SEToken, MEMO_CACHE_SIZE, NULL_SE_TOKEN, TYPE_CACHE_SIZE};

/// Symbols.StandardContext.
fn standard_context(ctx: CTXIndex) -> bool { (CTX_NULL + SIZE_CTX_SIMPLE..=CTX_NULL + 6 * SIZE_CTX_SIMPLE).contains(&ctx) }

/// An SEIndex is 14 bits: once the table passes that the indices no longer
/// fit, so the table is full (Alloc.Failure).
fn se_overflow(t: &SymTab) { if t.a.top(super::super::alloc::SE) > 0x4000 { panic!("Alloc.Failure[seType]") } }

/// SymbolCopierA.TypeHash (a CARDINAL product, modulo 2^16).
fn type_hash(mdi: MDIndex, i_sei: SEIndex) -> usize { ((mdi.wrapping_mul(i_sei)) & 0xFFFF) as usize % TYPE_CACHE_SIZE as usize }

impl Compiler {
    /// h.iHandle's table.
    pub(super) fn ih(&self) -> &SymTab { self.st(self.copier.i_handle.expect("Copier: no included table open")) }

    // initialization/finalization

    pub fn copier_copier_init(&mut self, co_pilot: bool) {
        self.copier.i_handle = None;
        self.copier.in_debugger = co_pilot;
        if self.copier.use_memo {
            self.copier.memo_cache = Some(vec![(HT_NULL, CTX_NULL); MEMO_CACHE_SIZE as usize]);
            self.copier.type_cache = Some(vec![(MD_NULL, SE_NULL, SE_NULL); TYPE_CACHE_SIZE as usize]);
        } else {
            self.copier.memo_cache = None;
            self.copier.type_cache = None;
        }
    }

    fn sca_reset_caches(&mut self) {
        self.copier.type_cache = None;
        self.copier.memo_cache = None;
    }

    pub fn copier_copier_reset(&mut self) {
        self.sca_reset_include_contexts();
        if self.copier.in_debugger && self.copier.i_handle.is_some() { self.sca_close_included_table() }
    }

    // manipulation of symbol tokens (without copying)

    pub fn copier_ctx_value(&mut self, ctx: CTXIndex, value: u32) -> SEToken {
        let (mdi, i_ctx) = self.sca_inverse_map_ctx(ctx);
        if self.sca_open_included_table(mdi) {
            let t = SEToken(self.ih().sei_for_value(value, i_ctx));
            self.sca_close_included_table();
            t
        } else { NULL_SE_TOKEN }
    }

    pub fn copier_ctx_first(&mut self, ctx: CTXIndex) -> SEToken {
        let (mdi, i_ctx) = self.sca_inverse_map_ctx(ctx);
        if self.sca_open_included_table(mdi) {
            let t = SEToken(self.ih().first_ctx_se(i_ctx));
            self.sca_close_included_table();
            t
        } else { NULL_SE_TOKEN }
    }

    pub fn copier_ctx_next(&mut self, ctx: CTXIndex, t: SEToken) -> SEToken {
        let (mdi, _) = self.sca_inverse_map_ctx(ctx);
        if t != NULL_SE_TOKEN && self.sca_open_included_table(mdi) {
            let next = SEToken(self.ih().next_se(t.0));
            self.sca_close_included_table();
            next
        } else { NULL_SE_TOKEN }
    }

    pub fn copier_token_hash(&mut self, ctx: CTXIndex, t: SEToken) -> HTIndex {
        let mdi = self.sca_inverse_map_ctx(ctx).0;
        if t != NULL_SE_TOKEN && self.sca_open_included_table(mdi) {
            let i_hti = self.ih().id_hash(t.0);
            let hti = self.copier_map_hti(i_hti);
            self.sca_close_included_table();
            hti
        } else { HT_NULL }
    }

    pub fn copier_token_value(&mut self, ctx: CTXIndex, t: SEToken) -> u32 {
        let mdi = self.sca_inverse_map_ctx(ctx).0;
        if t != NULL_SE_TOKEN && self.sca_open_included_table(mdi) {
            let v = self.ih().id_value(t.0);
            self.sca_close_included_table();
            v
        } else { 0 }
    }

    pub fn copier_token_symbol(&mut self, ctx: CTXIndex, t: SEToken) -> ISEIndex {
        let mdi = self.sca_inverse_map_ctx(ctx).0;
        if mdi == OWN_MDI { t.0 }
        else if self.sca_open_included_table(mdi) {
            let sei = self.copier_copy_included_symbol(t.0, mdi);
            self.sca_close_included_table();
            sei
        } else { ISE_NULL }
    }

    // copying across table boundaries

    pub fn copier_search_file_ctx(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) {
        let mdi = self.own.ctx_module(ctx);
        let s = self.own.ht_bytes(hti);
        let hash = ((hti * ctx) % MEMO_CACHE_SIZE) as usize;
        if let Some(m) = &self.copier.memo_cache { if m[hash] == (hti, ctx) { return (false, ISE_NULL) } }
        let (mut found, mut sei) = (false, ISE_NULL);
        if self.sca_open_included_table(mdi) {
            let i_hti = self.ih().find_string(&s);
            if i_hti != HT_NULL && (self.ih().ht_public(i_hti) || self.copier.in_debugger || self.ih().ht_internal(i_hti)) {
                let i_sei = self.ih().search_context(i_hti, self.own.ctx_map(ctx));
                found = i_sei != SE_NULL;
                if found { sei = self.sca_copy_ctx_se(i_sei, hti, ctx, mdi) }
            }
            self.sca_close_included_table();
        }
        if !found { if let Some(m) = self.copier.memo_cache.as_mut() { m[hash] = (hti, ctx) } }
        (found, sei)
    }

    pub fn copier_delink(&mut self, sei: ISEIndex) {
        let o = &mut self.own;
        let ctx = o.id_ctx(sei); // assumed not reset
        let mut prev = o.ctx_se_list(ctx);
        loop {
            let next = o.next_se(prev);
            if next == sei { break }
            if next == o.ctx_se_list(ctx) || next == ISE_NULL { panic!("Copier.Delink") }
            prev = next;
        }
        if o.next_se(sei) == sei { o.set_ctx_se_list(ctx, ISE_NULL) }
        else {
            if sei == o.ctx_se_list(ctx) { o.set_ctx_se_list(ctx, prev) }
            let n = o.next_se(sei);
            o.set_se_link(prev, n);
        }
        o.set_se_link(sei, ISE_NULL);
    }

    pub fn copier_copy_symbol(&mut self, mdi: MDIndex, i_sei: SEIndex, depth: u32) -> SEIndex {
        if mdi == OWN_MDI { i_sei }
        else if self.sca_open_included_table(mdi) {
            let sei = self.copier_copy_included_symbol(i_sei, mdi);
            if !self.own.se_is_cons(sei) {
                let t = self.own.id_type(sei);
                self.sca_complete_type(t, mdi, depth);
                if self.own.id_type(sei) == TYPE_TYPE { let i = self.own.id_info(sei); self.sca_complete_type(i, mdi, depth) }
            } else { self.sca_complete_type(sei, mdi, depth) }
            self.sca_close_included_table();
            sei
        } else { SE_NULL }
    }

    // context completion

    pub fn copier_complete_context(&mut self, ctx: CTXIndex, depth: u32) {
        if self.own.ctx_copied(ctx) < depth && self.sca_open_included_table(self.own.ctx_module(ctx)) {
            self.sca_fill_context(ctx, depth);
            self.sca_close_included_table();
        }
    }

    pub fn copier_augment_context(&mut self, ctx: CTXIndex, mdi: MDIndex) {
        let (md_root, target) = self.sca_inverse_map_ctx(ctx);
        if !self.own.ctx_reset(ctx) && self.sca_open_included_table(mdi) {
            let new_mdi = self.ih().find_mdi(self.own.md_stamp(md_root));
            if new_mdi != MD_NULL {
                let mut i_ctx = self.ih().md_ctx(new_mdi);
                while i_ctx != CTX_NULL {
                    if self.ih().ctx_map(i_ctx) == target {
                        self.sca_copy_ctx_entries(ctx, i_ctx, mdi, closure::UNIT);
                        if !self.ih().ctx_complete(i_ctx) {
                            self.own.set_ctx_complete(ctx, false);
                            self.own.set_ctx_copied(ctx, closure::NONE);
                        }
                        if self.own.ctx_complete(ctx) { self.sca_reset_ctx(ctx) }
                        break;
                    }
                    i_ctx = self.ih().ctx_chain(i_ctx);
                }
            }
            self.sca_close_included_table();
        }
    }

    fn sca_fill_context(&mut self, ctx: CTXIndex, depth: u32) {
        let mdi = self.own.ctx_module(ctx);
        let map = self.own.ctx_map(ctx);
        self.sca_copy_ctx_entries(ctx, map, mdi, depth);
        self.sca_reset_ctx(ctx);
    }

    fn sca_copy_context(&mut self, ctx: CTXIndex, i_ctx: CTXIndex, mdi: MDIndex, depth: u32) {
        if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED
            && self.own.ctx_copied(ctx) < depth && (!self.own.ctx_closed(ctx) || depth > closure::UNIT) {
            self.own.set_ctx_closed(ctx, true);
            self.sca_copy_ctx_entries(ctx, i_ctx, mdi, depth);
            self.sca_reset_ctx(ctx);
        }
    }

    fn sca_copy_ctx_entries(&mut self, ctx: CTXIndex, i_ctx: CTXIndex, mdi: MDIndex, depth: u32) {
        if self.own.ctx_copied(ctx) < depth {
            let mut p_sei = ISE_NULL;
            self.own.set_ctx_copied(ctx, depth);
            let mut i_sei = self.ih().first_ctx_se(i_ctx);
            while i_sei != SE_NULL {
                let hti = { let h = self.ih().id_hash(i_sei); self.copier_map_hti(h) };
                let mut sei = if hti == HT_NULL && self.own.ctx_reset(ctx) { self.own.first_ctx_se(ctx) }
                    else { self.own.search_context(hti, ctx) };
                if !self.own.ctx_reset(ctx) {
                    if sei == SE_NULL { sei = self.sca_copy_ctx_se(i_sei, hti, ctx, mdi) }
                    if p_sei != SE_NULL && self.own.next_se(p_sei) != sei {
                        self.copier_delink(sei);
                        let n = self.own.next_se(p_sei);
                        self.own.set_se_link(sei, n);
                        self.own.set_se_link(p_sei, sei);
                    }
                    self.own.set_ctx_se_list(ctx, sei);
                    p_sei = sei;
                }
                if depth > closure::UNIT && sei != SE_NULL {
                    let is_type = self.own.id_type(sei) == TYPE_TYPE;
                    let sub_type = self.own.under_type(if is_type { sei } else { self.own.id_type(sei) });
                    if (depth == closure::RC && self.own.rc_type(sub_type) != ref_class::NONE) || depth > closure::RC {
                        if is_type { self.sca_complete_variant(sei, mdi, depth) }
                        else { self.sca_complete_type(sub_type, mdi, depth) }
                    }
                }
                i_sei = self.ih().next_se(i_sei);
            }
            self.own.set_ctx_complete(ctx, true);
        }
    }

    // recursive type completion

    /// `WITH t: h.seb[sei] SELECT FROM <tag> =>` on a cons entry.
    fn sca_is(&self, sei: SEIndex, tag: u32) -> bool { self.own.se_is_cons(sei) && self.own.cons_tag(sei) == tag }

    fn sca_complete_type(&mut self, sei: SEIndex, mdi: MDIndex, depth: u32) {
        // N.B.  still incomplete if depth > rc
        let typ = self.own.under_type(sei);
        if !self.own.se_is_cons(typ) { return }
        let o = &self.own;
        match o.cons_tag(typ) {
            tc::ENUMERATED => if depth > closure::RC { self.sca_complete_enumeration(typ, mdi, depth) },
            tc::RECORD => self.copier_complete_record(typ, mdi, true, depth),
            tc::REF => if depth > closure::RC { let r = o.ref_type(typ); self.sca_complete_type(r, mdi, depth) },
            tc::ARRAY => {
                let (i, c) = (o.arr_index_type(typ), o.arr_component_type(typ));
                self.sca_complete_type(i, mdi, depth);
                self.sca_complete_type(c, mdi, depth);
            }
            tc::ARRAYDESC => if depth > closure::RC { let d = o.ad_described_type(typ); self.sca_complete_type(d, mdi, depth) },
            tc::TRANSFER | tc::DEFINITION => {} // *** temporary ***
            tc::UNION => self.sca_complete_union(typ, mdi, depth),
            tc::SEQUENCE => {
                let t = o.id_type(o.seq_tag_sei(typ));
                let c = o.seq_component_type(typ);
                self.sca_complete_type(t, mdi, depth);
                self.sca_complete_type(c, mdi, depth);
            }
            tc::RELATIVE => {
                let (b, f) = (o.rel_base_type(typ), o.rel_offset_type(typ));
                self.sca_complete_type(b, mdi, depth);
                self.sca_complete_type(f, mdi, depth);
            }
            tc::SUBRANGE => { let r = o.sub_range_type(typ); self.sca_complete_type(r, mdi, depth) }
            tc::LONG => { let r = o.long_range_type(typ); self.sca_complete_type(r, mdi, depth) }
            tc::REAL => { let r = o.real_range_type(typ); self.sca_complete_type(r, mdi, depth) }
            _ => {}
        }
    }

    /// The common tail of CompleteEnumeration, CompleteRecord and
    /// CompleteUnion: complete an included context of the type.
    fn sca_complete_included(&mut self, ctx: CTXIndex, mdi: MDIndex, depth: u32) {
        if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED && self.own.ctx_copied(ctx) < depth {
            if self.own.ctx_module(ctx) == mdi { self.sca_fill_context(ctx, depth) }
            else {
                self.sca_close_included_table();
                self.copier_complete_context(ctx, depth);
                self.sca_open_included_table(mdi);
            }
        }
    }

    fn sca_complete_enumeration(&mut self, sei: CSEIndex, mdi: MDIndex, depth: u32) {
        if self.sca_is(sei, tc::ENUMERATED) {
            let ctx = self.own.enum_value_ctx(sei);
            self.sca_complete_included(ctx, mdi, depth);
        }
    }

    pub fn copier_complete_record(&mut self, sei: CSEIndex, mdi: MDIndex, do_link: bool, depth: u32) {
        if self.sca_is(sei, tc::RECORD) {
            if self.own.rec_linked(sei) && do_link {
                let l = self.own.under_type(self.own.rec_link_type(sei));
                self.copier_complete_record(l, mdi, true, depth);
            }
            let ctx = self.own.rec_field_ctx(sei);
            self.sca_complete_included(ctx, mdi, depth);
        }
    }

    fn sca_complete_union(&mut self, sei: CSEIndex, mdi: MDIndex, depth: u32) {
        if self.sca_is(sei, tc::UNION) {
            let t = self.own.id_type(self.own.union_tag_sei(sei));
            self.sca_complete_type(t, mdi, depth);
            let ctx = self.own.union_case_ctx(sei);
            self.sca_complete_included(ctx, mdi, depth);
        }
    }

    fn sca_complete_variant(&mut self, sei: ISEIndex, mdi: MDIndex, depth: u32) {
        let typ = self.own.under_type(sei);
        if self.sca_is(typ, tc::RECORD) { self.copier_complete_record(typ, mdi, false, depth) }
    }

    // variant copying

    pub fn copier_copy_union(&mut self, ctx: CTXIndex, depth: u32) {
        if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED && !self.own.ctx_reset(ctx)
            && self.sca_open_included_table(self.own.ctx_module(ctx)) {
            self.sca_fill_union_part(ctx, depth);
            self.sca_close_included_table();
        }
    }

    fn sca_fill_union_part(&mut self, ctx: CTXIndex, depth: u32) {
        let i_root = self.ih().ctx_se_list(self.own.ctx_map(ctx));
        let mut i_sei = i_root;
        loop {
            if i_sei == SE_NULL { break }
            let form = { let ih = self.ih(); ih.type_form(ih.id_type(i_sei)) };
            if form == tc::UNION || form == tc::SEQUENCE {
                if self.ih().id_hash(i_sei) != HT_NULL {
                    let m = self.own.ctx_module(ctx);
                    self.copier_copy_included_symbol(i_sei, m);
                } else { self.sca_fill_context(ctx, closure::UNIT.max(depth)) }
                break;
            }
            i_sei = self.ih().next_se(i_sei);
            if i_sei == i_root { break }
        }
    }

    pub fn copier_fill_union(&mut self, sei: CSEIndex, mdi: MDIndex) {
        if self.sca_is(sei, tc::RECORD) {
            let ctx = self.own.rec_field_ctx(sei);
            if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED && !self.own.ctx_reset(ctx) {
                if self.own.ctx_module(ctx) == mdi { self.sca_fill_union_part(ctx, closure::NONE) }
                else {
                    self.sca_close_included_table();
                    self.copier_copy_union(ctx, closure::NONE);
                    self.sca_open_included_table(mdi);
                }
            }
        }
    }

    // mappings

    pub fn copier_map_hti(&mut self, i_hti: HTIndex) -> HTIndex {
        if i_hti == HT_NULL { HT_NULL }
        else { let s = self.ih().ht_bytes(i_hti); self.own.enter_string(&s) }
    }

    /// InverseMapHti; None where Mesa raised MissingHti.
    fn sca_inverse_map_hti(&self, hti: HTIndex) -> Option<HTIndex> {
        if hti == HT_NULL { return Some(HT_NULL) }
        let i_hti = self.ih().find_string(&self.own.ht_bytes(hti));
        if i_hti == HT_NULL { None } else { Some(i_hti) }
    }

    pub fn copier_find_external_ctx(&mut self, mdi: MDIndex, i_ctx: CTXIndex) -> CTXIndex {
        if mdi != MD_NULL && self.sca_open_included_table(mdi) {
            let ctx = self.copier_map_ctx(mdi, i_ctx);
            self.sca_close_included_table();
            ctx
        } else { CTX_NULL }
    }

    pub fn copier_map_ctx(&mut self, mdi: MDIndex, i_ctx: CTXIndex) -> CTXIndex {
        let (md_root, target);
        if i_ctx == CTX_NULL { md_root = mdi; target = CTX_NULL }
        else {
            match self.ih().ctx_tag(i_ctx) {
                ctx_tag::INCLUDED => (md_root, target) = self.sca_included_targets(i_ctx),
                ctx_tag::IMPORTED => {
                    if self.copier.in_debugger { md_root = mdi; target = i_ctx }
                    else {
                        let link = self.ih().ctx_include_link(i_ctx);
                        if self.ih().md_default_import(self.ih().ctx_module(link)) != i_ctx { panic!("Copier.MapCtx: imported") }
                        (md_root, target) = self.sca_included_targets(link);
                    }
                }
                _ => { md_root = mdi; target = i_ctx }
            }
        }
        let mut last = CTX_NULL;
        let mut ctx = self.own.md_ctx(md_root);
        while ctx != CTX_NULL {
            if self.own.ctx_map(ctx) == target && target != CTX_NULL { return ctx }
            last = ctx;
            ctx = self.own.ctx_chain(ctx);
        }
        let ctx = self.own.a.words(CTX, SIZE_CTX_INCLUDED);
        if ctx > 2047 { panic!("Alloc.Failure[ctxType]") }
        let level = if i_ctx == CTX_NULL { LZ } else { self.ih().ctx_level(i_ctx) };
        let o = &mut self.own;
        o.zero(CTX, ctx, SIZE_CTX_INCLUDED);
        o.set_ctx_mark(ctx, false); o.set_ctx_var_updated(ctx, false);
        o.set_ctx_se_list(ctx, ISE_NULL);
        o.set_ctx_level(ctx, level);
        o.set_ctx_tag(ctx, ctx_tag::INCLUDED);
        o.set_ctx_chain(ctx, CTX_NULL);
        o.set_ctx_copied(ctx, closure::NONE);
        o.set_ctx_module(ctx, md_root);
        o.set_ctx_map(ctx, target);
        o.set_ctx_restricted(ctx, false); o.set_ctx_complete(ctx, false);
        o.set_ctx_closed(ctx, false); o.set_ctx_reset(ctx, false);
        if last == CTX_NULL { o.set_md_ctx(md_root, ctx) } else { o.set_ctx_chain(last, ctx) }
        ctx
    }

    fn sca_inverse_map_ctx(&self, ctx: CTXIndex) -> (MDIndex, CTXIndex) {
        match self.own.ctx_tag(ctx) {
            ctx_tag::INCLUDED => (self.own.ctx_module(ctx), self.own.ctx_map(ctx)),
            ctx_tag::IMPORTED => self.sca_inverse_map_ctx(self.own.ctx_include_link(ctx)),
            _ => (OWN_MDI, ctx),
        }
    }

    fn sca_included_targets(&mut self, i_ctx: CTXIndex) -> (MDIndex, CTXIndex) {
        let old_mdi = self.ih().ctx_module(i_ctx);
        let (module_id, stamp, file_id) = { let ih = self.ih(); (ih.md_module_id(old_mdi), ih.md_stamp(old_mdi), ih.md_file_id(old_mdi)) };
        // Mesa 14 enters an included module's name before its file's; the
        // earlier compilers entered the file's first (it shows in the hash table)
        let (id, file) = if self.opts.predates(crate::mesac::compilers::MESA_14) {
            let file = self.copier_map_hti(file_id);
            (self.copier_map_hti(module_id), file)
        } else {
            let id = self.copier_map_hti(module_id);
            (id, self.copier_map_hti(file_id))
        };
        let mdi = self.copier_find_md_entry(id, stamp, file);
        (mdi, self.ih().ctx_map(i_ctx))
    }

    pub fn copier_fill_module(&mut self, sei: ISEIndex, type_id: HTIndex, mdi: MDIndex) {
        if mdi == MD_NULL || !self.sca_open_included_table(mdi) { self.sca_dummy_ctx_se(sei) }
        else {
            let found = (|| {
                let i_hti = self.sca_inverse_map_hti(type_id)?;
                let ih = self.ih();
                if ih.header.is_empty() { return None }
                let i_sei = ih.search_context(i_hti, sth_directory_ctx(&ih.header));
                if i_sei == ISE_NULL || !ih.id_public(i_sei) { return None }
                Some(i_sei)
            })();
            match found {
                Some(i_sei) => {
                    self.sca_copy_ctx_se_info(sei, i_sei, mdi);
                    self.own.set_id_public(sei, false);
                }
                None => {
                    // SIGNAL UnknownModule: Pass3B logs moduleId and resumes
                    let hti = self.own.id_hash(sei);
                    self.log_error_hti(ec::MODULE_ID, hti);
                    self.sca_dummy_ctx_se(sei);
                }
            }
            self.sca_close_included_table();
        }
    }

    fn sca_dummy_ctx_se(&mut self, sei: ISEIndex) {
        let o = &mut self.own;
        o.set_id_type(sei, TYPE_ANY);
        o.set_id_value(sei, 0); o.set_id_info(sei, 0);
        o.set_id_extended(sei, false); o.set_id_public(sei, false); o.set_id_link_space(sei, false);
        o.set_id_immutable(sei, true); o.set_id_constant(sei, true);
        o.set_se_mark3(sei, true); o.set_se_mark4(sei, true);
    }

    // caching of (cons) types

    fn sca_cache_type(&mut self, mdi: MDIndex, i_sei: SEIndex, sei: SEIndex) {
        if let Some(t) = self.copier.type_cache.as_mut() { t[type_hash(mdi, i_sei)] = (mdi, i_sei, sei) }
    }

    // copying symbols

    pub fn copier_copy_included_symbol(&mut self, i_sei: SEIndex, mdi: MDIndex) -> SEIndex {
        if i_sei == SE_NULL { return SE_NULL }
        if !self.ih().se_is_cons(i_sei) {
            let (i_hash, i_ctx) = (self.ih().id_hash(i_sei), self.ih().id_ctx(i_sei));
            let hti = self.copier_map_hti(i_hash);
            if standard_context(i_ctx) {
                let sei = self.own.search_context(hti, i_ctx);
                if sei == SE_NULL { panic!("Copier.CopyIncludedSymbol: standard") }
                return sei;
            }
            let ctx = self.copier_map_ctx(mdi, i_ctx);
            let t_sei = self.own.search_context(hti, ctx);
            if t_sei != SE_NULL { self.own.set_id_ctx(t_sei, ctx); return t_sei }
            let mut i_mdi = self.own.ctx_module(ctx);
            let defs = { let ih = self.ih(); !ih.header.is_empty() && sth_definitions_file(&ih.header) };
            if i_mdi == mdi || self.copier.in_debugger
                || ((!self.ih().id_extended(i_sei) || defs) && !self.own.md_shared(i_mdi)) {
                self.sca_copy_ctx_se(i_sei, hti, ctx, mdi)
            } else {
                self.sca_close_included_table();
                let mut i_sei = i_sei;
                if self.sca_open_included_table(i_mdi) {
                    let i_hti = self.sca_inverse_map_hti(hti).expect("Copier.MissingHti");
                    i_sei = self.ih().search_context(i_hti, self.own.ctx_map(ctx));
                } else { i_mdi = mdi; self.sca_open_included_table(i_mdi); }
                let sei = self.sca_copy_ctx_se(i_sei, hti, ctx, i_mdi);
                self.sca_close_included_table();
                self.sca_open_included_table(mdi);
                sei
            }
        } else {
            match self.ih().cons_tag(i_sei) {
                tc::MODE => TYPE_TYPE,
                tc::BASIC => { let code = self.ih().basic_code(i_sei); self.sca_map_basic_type(code) }
                _ => {
                    let i = type_hash(mdi, i_sei);
                    match &self.copier.type_cache {
                        Some(t) if t[i].1 == i_sei && t[i].0 == mdi => t[i].2,
                        _ => self.sca_copy_non_ctx_se(i_sei, mdi),
                    }
                }
            }
        }
    }

    pub(super) fn sca_copy_ctx_se(&mut self, i_sei: ISEIndex, hti: HTIndex, ctx: CTXIndex, mdi: MDIndex) -> ISEIndex {
        let sei = self.own.make_ctx_se(hti, ctx);
        se_overflow(&self.own);
        self.sca_copy_ctx_se_info(sei, i_sei, mdi);
        sei
    }

    fn sca_copy_ctx_se_info(&mut self, sei: ISEIndex, i_sei: ISEIndex, mdi: MDIndex) {
        if self.ih().id_ctx(i_sei) == CTX_NULL { self.own.set_id_ctx(sei, CTX_NULL) }
        let (ext, public, immutable, constant, link_space, i_type) = {
            let ih = self.ih();
            (ih.id_extended(i_sei), ih.id_public(i_sei), ih.id_immutable(i_sei), ih.id_constant(i_sei),
             ih.id_link_space(i_sei), ih.id_type(i_sei))
        };
        self.own.set_id_extended(sei, ext);
        self.own.set_id_public(sei, public);
        self.own.set_id_immutable(sei, immutable);
        self.own.set_id_constant(sei, constant);
        self.own.set_id_link_space(sei, link_space);
        let t = self.copier_copy_included_symbol(i_type, mdi);
        self.own.set_id_type(sei, t);
        let i_info = self.ih().id_info(i_sei);
        if self.ih().id_type(i_sei) == TYPE_TYPE {
            let v = self.copier_copy_included_symbol(i_info, mdi);
            self.own.set_id_info(sei, v);
        } else if self.ih().id_constant(i_sei)
            && matches!({ let ih = self.ih(); ih.xfer_mode(ih.id_type(i_sei)) }, xm::PROC | xm::PROGRAM) {
            let v = self.copier_copy_included_body(i_info, sei, mdi);
            self.own.set_id_info(sei, v);
        } else { self.own.set_id_info(sei, i_info) }
        let v = self.ih().id_value(i_sei);
        self.own.set_id_value(sei, v);
        self.own.set_se_mark3(sei, true); self.own.set_se_mark4(sei, true);
        if self.own.id_extended(sei) { self.copier_copy_extension(sei, i_sei, mdi) }
        else if self.own.id_link_space(sei) && !self.copier.in_debugger { self.own.set_id_info(sei, 0) }
    }

    pub fn copier_copy_external_body(&mut self, mdi: MDIndex, i_bti: CBTIndex) -> CBTIndex {
        if i_bti != CBT_NULL && mdi != MD_NULL && self.sca_open_included_table(mdi) {
            let i_sei = self.ih().bb_id(i_bti);
            let bti = if i_sei != ISE_NULL {
                let sei = self.copier_copy_included_symbol(i_sei, mdi);
                if self.ih().bb_nesting(i_bti) == body::CATCH { self.copier_copy_included_body(i_bti, sei, mdi) }
                else { self.own.id_info(sei) }
            } else { self.copier_copy_included_body(i_bti, ISE_NULL, mdi) };
            self.sca_close_included_table();
            bti
        } else { CBT_NULL }
    }

    pub fn copier_copy_included_body(&mut self, i_bti: CBTIndex, sei: ISEIndex, mdi: MDIndex) -> CBTIndex {
        if i_bti == BT_NULL { return CBT_NULL }
        let i_ctx = self.ih().bb_local_ctx(i_bti);
        if self.ih().bb_kind(i_bti) != body::CALLABLE { panic!("Copier.CopyIncludedBody: not callable") }
        let (catch, size) = match self.ih().bb_nesting(i_bti) {
            body::OUTER => (false, SIZE_BODY_OUTER),
            body::INNER => (false, SIZE_BODY_INNER),
            body::CATCH => (true, SIZE_BODY_CATCH),
            _ => panic!("Copier.CopyIncludedBody"),
        };
        let bti = self.own.a.words(BODY, size);
        let words: Vec<u16> = (0..size).map(|k| self.ih().word(BODY, i_bti + k)).collect();
        for (k, w) in words.into_iter().enumerate() { self.own.set_word(BODY, bti + k as u32, w) }
        self.own.set_bb_link_which(bti, body::PARENT); self.own.set_bb_link_index(bti, BT_NULL);
        self.own.set_bb_first_son(bti, BT_NULL);
        self.own.set_bb_id(bti, sei);
        if i_ctx == CTX_NULL {
            self.own.set_bb_local_ctx(bti, CTX_NULL);
            self.own.set_bb_type(bti, RECORD_SE_NULL);
        } else {
            let ctx = self.copier_map_ctx(mdi, i_ctx);
            self.own.set_bb_local_ctx(bti, ctx);
            let i_type = self.ih().bb_type(i_bti);
            let t = self.copier_copy_included_symbol(i_type, mdi);
            self.own.set_bb_type(bti, t);
        }
        if catch { self.own.set_bb_io_type(bti, CSE_NULL) }
        else if self.ih().bb_inline(i_bti) {
            let io = self.ih().bb_io_type(i_bti);
            let t = self.sca_copy_body_type(io, mdi);
            self.own.set_bb_io_type(bti, t);
            if self.own.bb_info_mark(bti) == body::INTERNAL { self.own.set_bb_thread(bti, 0); self.own.set_bb_body_tree(bti, 0) }
        } else {
            let t = if sei == ISE_NULL || !self.own.se_is_cons(self.own.id_type(sei)) {
                let io = self.ih().bb_io_type(i_bti);
                self.sca_copy_body_type(io, mdi)
            } else { self.own.under_type(self.own.id_type(sei)) };
            self.own.set_bb_io_type(bti, t);
        }
        bti
    }

    fn sca_map_basic_type(&self, code: u32) -> CSEIndex {
        let o = &self.own;
        let mut sei = o.first_ctx_se(CTX_NULL + SIZE_CTX_SIMPLE);
        while sei != ISE_NULL {
            if o.id_type(sei) == TYPE_TYPE {
                let t = o.under_type(sei);
                if o.se_is_cons(t) && o.cons_tag(t) == tc::BASIC && o.basic_code(t) == code { return t }
            }
            sei = o.next_se(sei);
        }
        panic!("Copier.MapBasicType")
    }

    fn sca_copy_non_ctx_se(&mut self, i_sei: CSEIndex, mdi: MDIndex) -> CSEIndex {
        let sei;
        let ih = self.ih();
        match ih.cons_tag(i_sei) {
            tc::ENUMERATED => {
                let (ordered, md, unpainted, sparse, value_ctx, n_values) = (ih.enum_ordered(i_sei), ih.enum_machine_dep(i_sei),
                    ih.enum_unpainted(i_sei), ih.enum_sparse(i_sei), ih.enum_value_ctx(i_sei), ih.enum_n_values(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_ENUMERATED);
                let t_ctx = if standard_context(value_ctx) { value_ctx }
                    else { self.sca_copy_included_values(unpainted, value_ctx, mdi, sei) };
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::ENUMERATED);
                o.set_enum_ordered(sei, ordered); o.set_enum_machine_dep(sei, md);
                o.set_enum_unpainted(sei, unpainted); o.set_enum_sparse(sei, sparse);
                o.set_enum_value_ctx(sei, t_ctx); o.set_enum_n_values(sei, n_values);
                self.sca_cache_type(mdi, i_sei, sei);
            }
            tc::RECORD => {
                let (md, painted, argument, hints, field_ctx, length, monitored, linked, link_type) = (ih.rec_machine_dep(i_sei),
                    ih.rec_painted(i_sei), ih.rec_argument(i_sei), ih.rec_hints(i_sei), ih.rec_field_ctx(i_sei),
                    ih.rec_length(i_sei), ih.rec_monitored(i_sei), ih.rec_linked(i_sei), ih.rec_link_type(i_sei));
                let (ref_field, unifield) = (ih.rec_ref_field(i_sei), ih.rec_unifield(i_sei));
                let t_ctx = if standard_context(field_ctx) { field_ctx } else { self.copier_map_ctx(mdi, field_ctx) };
                let mut t1 = SE_NULL;
                if !linked {
                    sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
                    self.sca_cache_type(mdi, i_sei, sei);
                } else {
                    sei = self.own.make_non_ctx_se(SIZE_RECORD_LINKED);
                    self.sca_cache_type(mdi, i_sei, sei);
                    t1 = self.copier_copy_included_symbol(link_type, mdi);
                }
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::RECORD);
                o.set_rec_machine_dep(sei, md); o.set_rec_painted(sei, painted); o.set_rec_argument(sei, argument);
                o.set_rec_hints(sei, hints); o.set_rec_field_ctx(sei, t_ctx); o.set_rec_length(sei, length);
                o.set_rec_monitored(sei, monitored);
                o.set_rec_link_tag(sei, linked as u32);
                if linked { o.set_rec_link_type(sei, t1) }
                if !painted || (ref_field && unifield) { self.sca_copy_context(t_ctx, field_ctx, mdi, closure::UNIT) }
            }
            tc::REF => {
                let (ref_type, counted, var, read_only, ordered, list, basing) = (ih.ref_type(i_sei), ih.ref_counted(i_sei),
                    ih.ref_var(i_sei), ih.ref_read_only(i_sei), ih.ref_ordered(i_sei), ih.ref_list(i_sei), ih.ref_basing(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_REF);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(ref_type, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::REF);
                o.set_ref_type(sei, t1); o.set_ref_counted(sei, counted); o.set_ref_var(sei, var);
                o.set_ref_read_only(sei, read_only); o.set_ref_ordered(sei, ordered); o.set_ref_list(sei, list);
                o.set_ref_basing(sei, basing);
            }
            tc::ARRAY => {
                let (packed, index, component) = (ih.arr_packed(i_sei), ih.arr_index_type(i_sei), ih.arr_component_type(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_ARRAY);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(index, mdi);
                let t2 = self.copier_copy_included_symbol(component, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::ARRAY);
                o.set_arr_packed(sei, packed); o.set_arr_index_type(sei, t1); o.set_arr_component_type(sei, t2);
            }
            tc::ARRAYDESC => {
                let (read_only, var, described) = (ih.ad_read_only(i_sei), ih.ad_var(i_sei), ih.ad_described_type(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_ARRAYDESC);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(described, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::ARRAYDESC);
                o.set_ad_read_only(sei, read_only); o.set_ad_var(sei, var); o.set_ad_described_type(sei, t1);
            }
            tc::TRANSFER => { // do not use cache (in case of importing)
                let (mode, safe, type_in, type_out) = (ih.xfer_mode_of(i_sei), ih.xfer_safe(i_sei), ih.xfer_type_in(i_sei), ih.xfer_type_out(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_TRANSFER);
                let a1 = self.sca_copy_args(type_in, mdi, false);
                let a2 = self.sca_copy_args(type_out, mdi, false);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::TRANSFER);
                o.set_xfer_mode_of(sei, mode); o.set_xfer_safe(sei, safe);
                o.set_xfer_type_in(sei, a1); o.set_xfer_type_out(sei, a2);
            }
            tc::DEFINITION => {
                let (named, def_ctx) = (ih.def_named(i_sei), ih.def_ctx(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_DEFINITION);
                let c = self.copier_map_ctx(mdi, def_ctx);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::DEFINITION);
                o.set_def_named(sei, named); o.set_def_ctx(sei, c);
            }
            tc::UNION => {
                let (case_ctx, md, overlaid, controlled, tag_sei, hints) = (ih.union_case_ctx(i_sei), ih.union_machine_dep(i_sei),
                    ih.union_overlaid(i_sei), ih.union_controlled(i_sei), ih.union_tag_sei(i_sei), ih.union_hints(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_UNION);
                self.sca_cache_type(mdi, i_sei, sei);
                let t_ctx = self.copier_map_ctx(mdi, case_ctx);
                let h = { let x = self.ih().id_hash(tag_sei); self.copier_map_hti(x) };
                let tag = self.sca_copy_ctx_se(tag_sei, h, CTX_NULL, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::UNION);
                o.set_union_case_ctx(sei, t_ctx); o.set_union_machine_dep(sei, md); o.set_union_overlaid(sei, overlaid);
                o.set_union_controlled(sei, controlled); o.set_union_tag_sei(sei, tag); o.set_union_hints(sei, hints);
            }
            tc::SEQUENCE => {
                let (packed, controlled, md, tag_sei, component) = (ih.seq_packed(i_sei), ih.seq_controlled(i_sei),
                    ih.seq_machine_dep(i_sei), ih.seq_tag_sei(i_sei), ih.seq_component_type(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_SEQUENCE);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(component, mdi);
                let h = { let x = self.ih().id_hash(tag_sei); self.copier_map_hti(x) };
                let tag = self.sca_copy_ctx_se(tag_sei, h, CTX_NULL, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::SEQUENCE);
                o.set_seq_packed(sei, packed); o.set_seq_controlled(sei, controlled); o.set_seq_machine_dep(sei, md);
                o.set_seq_tag_sei(sei, tag); o.set_seq_component_type(sei, t1);
            }
            tc::RELATIVE => {
                let (base, offset, result) = (ih.rel_base_type(i_sei), ih.rel_offset_type(i_sei), ih.rel_result_type(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_RELATIVE);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(base, mdi);
                let t2 = self.copier_copy_included_symbol(offset, mdi);
                let t3 = if result == offset { t2 } else { self.copier_copy_included_symbol(result, mdi) };
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::RELATIVE);
                o.set_rel_base_type(sei, t1); o.set_rel_offset_type(sei, t2); o.set_rel_result_type(sei, t3);
            }
            tc::OPAQUE => {
                let (known, length, id) = (ih.opq_length_known(i_sei), ih.opq_length(i_sei), ih.opq_id(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_OPAQUE);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(id, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::OPAQUE);
                o.set_opq_length_known(sei, known); o.set_opq_length(sei, length); o.set_opq_id(sei, t1);
            }
            tc::ZONE => {
                let (mds, counted) = (ih.zone_mds(i_sei), ih.zone_counted(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_ZONE);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::ZONE);
                o.set_zone_mds(sei, mds); o.set_zone_counted(sei, counted);
                self.sca_cache_type(mdi, i_sei, sei);
            }
            tc::SUBRANGE => {
                let (filled, empty, range_type, origin, range) = (ih.sub_filled(i_sei), ih.sub_empty(i_sei),
                    ih.sub_range_type(i_sei), ih.sub_origin(i_sei), ih.sub_range(i_sei));
                sei = self.own.make_non_ctx_se(SIZE_SUBRANGE);
                let t1 = self.copier_copy_included_symbol(range_type, mdi);
                let o = &mut self.own;
                o.set_cons_tag(sei, tc::SUBRANGE);
                o.set_sub_filled(sei, filled); o.set_sub_empty(sei, empty); o.set_sub_range_type(sei, t1);
                o.set_sub_origin(sei, origin); o.set_sub_range(sei, range);
                self.sca_cache_type(mdi, i_sei, sei);
            }
            tc::LONG | tc::REAL => {
                let tag = ih.cons_tag(i_sei);
                let range_type = ih.long_range_type(i_sei);
                sei = self.own.make_non_ctx_se(SIZE_LONG);
                self.sca_cache_type(mdi, i_sei, sei);
                let t1 = self.copier_copy_included_symbol(range_type, mdi);
                self.own.set_cons_tag(sei, tag);
                self.own.set_long_range_type(sei, t1);
            }
            tc::ANY => {
                sei = self.own.make_non_ctx_se(SIZE_ANY);
                self.own.set_cons_tag(sei, tc::ANY);
                self.sca_cache_type(mdi, i_sei, sei);
            }
            t => panic!("Copier.CopyNonCtxSe: type class {t}"),
        }
        se_overflow(&self.own);
        self.own.set_se_mark3(sei, true); self.own.set_se_mark4(sei, true);
        sei
    }

    fn sca_copy_body_type(&mut self, i_sei: CSEIndex, mdi: MDIndex) -> CSEIndex {
        let ih = self.ih();
        if !(ih.se_is_cons(i_sei) && ih.cons_tag(i_sei) == tc::TRANSFER) { panic!("Copier.CopyBodyType") }
        let (mode, safe, type_in, type_out) = (ih.xfer_mode_of(i_sei), ih.xfer_safe(i_sei), ih.xfer_type_in(i_sei), ih.xfer_type_out(i_sei));
        let sei = self.own.make_non_ctx_se(SIZE_TRANSFER);
        se_overflow(&self.own);
        let a1 = self.sca_copy_args(type_in, mdi, true);
        let a2 = self.sca_copy_args(type_out, mdi, true);
        let o = &mut self.own;
        o.set_cons_tag(sei, tc::TRANSFER);
        o.set_xfer_mode_of(sei, mode); o.set_xfer_safe(sei, safe);
        o.set_xfer_type_in(sei, a1); o.set_xfer_type_out(sei, a2);
        o.set_se_mark3(sei, true); o.set_se_mark4(sei, true);
        sei
    }

    fn sca_copy_args(&mut self, iarg_sei: CSEIndex, mdi: MDIndex, mapped: bool) -> CSEIndex {
        if iarg_sei == CSE_NULL { return CSE_NULL }
        let is_record = { let ih = self.ih(); ih.se_is_cons(iarg_sei) && ih.cons_tag(iarg_sei) == tc::RECORD };
        if !is_record { return self.sca_copy_non_ctx_se(iarg_sei, mdi) }
        let i_ctx = self.ih().rec_field_ctx(iarg_sei);
        let arg_sei = self.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
        se_overflow(&self.own);
        let ctx = if !mapped { let l = self.ih().ctx_level(i_ctx); self.own.new_ctx(l) }
            else {
                let t_ctx = self.copier_map_ctx(mdi, i_ctx);
                self.own.set_ctx_complete(t_ctx, true);
                self.sca_reset_ctx(t_ctx);
                t_ctx
            };
        if self.own.ctx_se_list(ctx) == ISE_NULL {
            let n = self.ih().ctx_entries(i_ctx);
            let mut se_chain = self.own.make_se_chain(ctx, n, false);
            se_overflow(&self.own);
            self.own.set_ctx_se_list(ctx, se_chain);
            let mut i_sei = self.ih().ctx_se_list(i_ctx);
            while i_sei != ISE_NULL {
                let sei = se_chain;
                se_chain = self.own.next_se(se_chain);
                let h = { let x = self.ih().id_hash(i_sei); self.copier_map_hti(x) };
                self.own.set_id_hash(sei, h);
                self.sca_copy_ctx_se_info(sei, i_sei, mdi);
                i_sei = self.ih().next_se(i_sei);
            }
        }
        let (hints, length) = (self.ih().rec_hints(iarg_sei), self.ih().rec_length(iarg_sei));
        let o = &mut self.own;
        o.zero(super::super::alloc::SE, arg_sei, SIZE_RECORD_NOT_LINKED);
        o.set_se_mark3(arg_sei, true); o.set_se_mark4(arg_sei, true);
        o.set_se_is_cons(arg_sei, true);
        o.set_cons_tag(arg_sei, tc::RECORD);
        o.set_rec_machine_dep(arg_sei, false); o.set_rec_painted(arg_sei, false); o.set_rec_argument(arg_sei, true);
        o.set_rec_hints(arg_sei, hints); o.set_rec_field_ctx(arg_sei, ctx); o.set_rec_length(arg_sei, length);
        o.set_rec_monitored(arg_sei, false); o.set_rec_link_tag(arg_sei, 0);
        if let Some(t) = self.copier.type_cache.as_mut() { t[type_hash(mdi, iarg_sei)] = (mdi, iarg_sei, arg_sei) }
        arg_sei
    }

    fn sca_copy_included_values(&mut self, full: bool, i_ctx: CTXIndex, mdi: MDIndex, typ: SEIndex) -> CTXIndex {
        let ctx = self.copier_map_ctx(mdi, i_ctx);
        let mut i_sei = self.ih().ctx_se_list(i_ctx);
        if full || (i_sei != SE_NULL && { let ih = self.ih(); ih.se_is_cons(ih.id_type(i_sei)) }) {
            let n = self.ih().ctx_entries(i_ctx);
            let mut se_chain = self.own.make_se_chain(ctx, n, false);
            se_overflow(&self.own);
            self.own.set_ctx_se_list(ctx, se_chain);
            self.own.set_ctx_closed(ctx, true); self.own.set_ctx_reset(ctx, true);
            while i_sei != SE_NULL {
                let sei = se_chain;
                se_chain = self.own.next_se(se_chain);
                let h = { let x = self.ih().id_hash(i_sei); self.copier_map_hti(x) };
                let (public, value) = (self.ih().id_public(i_sei), self.ih().id_value(i_sei));
                let o = &mut self.own;
                o.set_id_hash(sei, h);
                o.set_id_extended(sei, false); o.set_id_link_space(sei, false);
                o.set_id_immutable(sei, true); o.set_id_constant(sei, true);
                o.set_id_public(sei, public);
                o.set_id_type(sei, typ);
                o.set_id_info(sei, 0);
                o.set_id_value(sei, value);
                o.set_se_mark3(sei, true); o.set_se_mark4(sei, true);
                i_sei = self.ih().next_se(i_sei);
            }
            // copied ← full: the Closure value (the enumeration's own element is
            // found before the BOOLEAN parameter of the same name)
            self.own.set_ctx_copied(ctx, closure::FULL);
            self.own.set_ctx_complete(ctx, true);
        }
        ctx
    }

    // included module accounting

    fn sca_reset_ctx(&mut self, ctx: CTXIndex) {
        if !self.own.ctx_reset(ctx) {
            self.own.reset_ctx_list(ctx);
            self.own.set_ctx_closed(ctx, true); self.own.set_ctx_reset(ctx, true);
        }
    }

    fn sca_reset_include_contexts(&mut self) {
        let limit = self.own.a.top(MD);
        let mut mdi = 0;
        while mdi != limit {
            let mut ctx = self.own.md_ctx(mdi);
            while ctx != CTX_NULL {
                self.own.set_ctx_copied(ctx, closure::NONE); // clear bits (**** until bootstrap ****)
                self.sca_reset_ctx(ctx);
                ctx = self.own.ctx_chain(ctx);
            }
            mdi += SIZE_MD;
        }
        self.sca_reset_caches();
    }

    pub fn copier_outer(&mut self, mdi: MDIndex, inner: &mut dyn FnMut(&mut Compiler, H)) {
        if self.copier.in_debugger && mdi == OWN_MDI { panic!("Copier.WrongTable") }
        if mdi != MD_NULL && self.sca_open_included_table(mdi) {
            let h = self.copier.i_handle.unwrap();
            inner(self, h);
            self.sca_close_included_table();
        }
    }

    pub(super) fn sca_open_included_table(&mut self, mdi: MDIndex) -> bool {
        let handle = if mdi == OWN_MDI { Some(H::Own) } else { self.copier_get_symbol_table(mdi).map(H::Ext) };
        match handle { Some(h) => { self.copier.i_handle = Some(h); true } None => false }
    }

    pub(super) fn sca_close_included_table(&mut self) {
        if let Some(H::Ext(i)) = self.copier.i_handle { self.copier_free_symbol_table(i) }
        self.copier.i_handle = None;
    }
}
