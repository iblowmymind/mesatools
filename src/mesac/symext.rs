//! SymbolPackExt: making symbol table entries (Create, EnterString, contexts,
//! SE chains, extensions, body links).

use super::alloc::{self, BODY, CTX, EXT, HT, MD, SE, SS};
use super::symops::hash_value;
use super::symtab::*;

pub const LAST_CONTEXT_LEVEL: u32 = 7;

impl SymTab {
    /// SymbolOps.Create on a fresh Alloc (tree and code tables already chunkified).
    pub fn create(&mut self) {
        self.hash_vec = [0; HV_LENGTH];
        self.md_limit = 0;
        self.ext_limit = 0;
        self.main_ctx = CTX_NULL;
        self.source_file.clear();
        self.ht_len = 0;
        self.ssw = self.a.words(SS, SIZE_STRING_BODY0) + SIZE_STRING_BODY0;
        self.set_ss_length(0);
        self.set_ss_maxlength(0);
        if self.allocate_hash() != HT_NULL { panic!("Create: hash") }
        self.init_fixed_entries();
    }

    fn init_fixed_entries(&mut self) {
        if self.make_non_ctx_se(SIZE_NIL) != SE_NULL { panic!("Create: nil type") }
        self.set_cons_tag(CSE_NULL, tc::NIL);
        if self.make_non_ctx_se(SIZE_MODE) != TYPE_TYPE { panic!("Create: typeTYPE") }
        self.set_se_mark3(TYPE_TYPE, true);
        self.set_se_mark4(TYPE_TYPE, true);
        self.set_cons_tag(TYPE_TYPE, tc::MODE);
        if self.a.words(CTX, SIZE_CTX_NIL) != CTX_NULL { panic!("Create: nil ctx") }
        self.zero(CTX, CTX_NULL, SIZE_CTX_NIL);
        self.set_ctx_tag(CTX_NULL, ctx_tag::NIL);
        self.lit_initialize();
        self.tree_initialize();
    }

    /// SymbolOps.Reset: rebuild the hash chains of the tables now in `a`
    /// and re-enter the fixed entries.
    pub fn reset(&mut self) {
        let nc = (self.a.top(SS) - SIZE_STRING_BODY0) * 2;
        let ht_limit = self.a.top(HT) / SIZE_HT;
        self.ht_len = ht_limit;
        self.hash_vec = [0; HV_LENGTH];
        if ht_limit == 0 {
            self.ssw = self.a.words(SS, SIZE_STRING_BODY0) + SIZE_STRING_BODY0;
            self.set_ss_length(0);
            self.set_ss_maxlength(0);
            if self.allocate_hash() != HT_NULL { panic!("Reset: hash") }
        } else {
            self.ssw = self.a.top(SS);
            let len = self.ht_ss_index(ht_limit - 1);
            self.set_ss_length(len);
            self.set_ss_maxlength(nc);
            for hti in 1..ht_limit {
                let hvi = hash_value(&self.ht_bytes(hti));
                self.set_ht_link(hti, self.hash_vec[hvi] as u32);
                self.hash_vec[hvi] = hti as u16;
                self.set_ht_internal(hti, false);
                self.set_ht_public(hti, false);
            }
        }
        self.md_limit = self.a.top(MD);
        self.ext_limit = self.a.top(EXT);
        self.init_fixed_entries();
    }

    pub fn enter_string(&mut self, s: &[u8]) -> HTIndex {
        let hvi = hash_value(s);
        let mut hti = self.hash_vec[hvi] as u32;
        while hti != HT_NULL {
            if self.ht_bytes(hti) == s { return hti }
            hti = self.ht_link(hti);
        }
        let offset = self.ss_length();
        let length = s.len() as u32;
        let need = offset + length + 1;
        let nw = if need > self.ss_maxlength() { (need - self.ss_maxlength()) / 2 } else { 0 };
        if nw != 0 {
            if self.a.words(SS, nw) != self.ssw { panic!("EnterString: ss not contiguous") }
            self.ssw += nw;
            let ml = self.ss_maxlength() + nw * 2;
            self.set_ss_maxlength(ml);
        }
        for (k, &c) in s.iter().enumerate() { self.set_ss_char(offset + k as u32, c) }
        self.set_ss_length(offset + length);
        let hti = self.allocate_hash();
        self.set_ht_link(hti, self.hash_vec[hvi] as u32);
        self.hash_vec[hvi] = hti as u16;
        hti
    }

    fn allocate_hash(&mut self) -> HTIndex {
        let hti = self.ht_len;
        let w = self.a.words(HT, SIZE_HT);
        debug_assert_eq!(w, hti * SIZE_HT);
        self.ht_len += 1;
        self.zero(HT, w, SIZE_HT);
        self.set_ht_link(hti, HT_NULL);
        let ssi = self.ss_length();
        self.set_ht_ss_index(hti, ssi);
        hti
    }

    /// NextLevel: the next context level, and whether StaticNestError was raised.
    pub fn next_level(&self, cl: u32) -> (u32, bool) {
        if cl < LAST_CONTEXT_LEVEL { (cl + 1, false) } else { (cl, true) }
    }
    /// SymbolOps.BlockLevel.
    pub fn block_level(cl: u32) -> u32 { if cl == LG { LL } else { cl } }
    fn circular(&self, ctx: CTXIndex) -> bool {
        self.ctx_tag(ctx) == ctx_tag::INCLUDED && !self.ctx_reset(ctx)
    }
    pub fn new_ctx(&mut self, level: u32) -> CTXIndex {
        let ctx = self.a.words(CTX, SIZE_CTX_SIMPLE);
        self.zero(CTX, ctx, SIZE_CTX_SIMPLE);
        self.set_ctx_se_list(ctx, ISE_NULL);
        self.set_ctx_level(ctx, level);
        self.set_ctx_tag(ctx, ctx_tag::SIMPLE);
        self.set_ctx_new(ctx, CTX_NULL);
        ctx
    }
    pub fn set_main_ctx(&mut self, ctx: CTXIndex) { self.main_ctx = ctx }
    pub fn reset_ctx_list(&mut self, ctx: CTXIndex) {
        let sei = self.ctx_se_list(ctx);
        if sei != ISE_NULL { let n = self.next_se(sei); self.set_ctx_se_list(ctx, n); self.set_se_link(sei, ISE_NULL) }
    }
    pub fn first_visible_se(&self, ctx: CTXIndex) -> ISEIndex {
        let mut sei = self.ctx_se_list(ctx);
        while sei != ISE_NULL && self.id_ctx(sei) != ctx { sei = self.next_se(sei) }
        sei
    }
    pub fn next_visible_se(&self, sei: ISEIndex) -> ISEIndex {
        let mut next = sei;
        if next != ISE_NULL {
            loop { next = self.next_se(next); if next == ISE_NULL || self.id_ctx(next) == self.id_ctx(sei) { break } }
        }
        next
    }
    pub fn visible_ctx_entries(&self, ctx: CTXIndex) -> u32 {
        if ctx == CTX_NULL || self.circular(ctx) { return 0 }
        let mut n = 0;
        let mut sei = self.first_ctx_se(ctx);
        while sei != ISE_NULL { if self.id_ctx(sei) == ctx { n += 1 } sei = self.next_se(sei) }
        n
    }
    pub fn context_variant(&self, ctx: CTXIndex) -> ISEIndex {
        let mut sei = self.first_ctx_se(ctx);
        while sei != ISE_NULL { if self.type_form(self.id_type(sei)) == tc::UNION { return sei } sei = self.next_se(sei) }
        ISE_NULL
    }

    pub fn make_se_chain(&mut self, ctx: CTXIndex, n: u32, linked: bool) -> ISEIndex {
        if n == 0 { return ISE_NULL }
        let total = (n - 1) * SIZE_ID_SEQUENTIAL + if linked { SIZE_ID_LINKED } else { SIZE_ID_TERMINAL };
        let se_chain = self.a.words(SE, total);
        self.zero(SE, se_chain, total);
        let mut sei = se_chain;
        for _ in 1..n {
            self.set_id_ctx(sei, ctx);
            self.set_id_hash(sei, HT_NULL);
            self.set_id_link_tag(sei, link_tag::SEQUENTIAL);
            sei += SIZE_ID_SEQUENTIAL;
        }
        self.set_id_ctx(sei, ctx);
        self.set_id_hash(sei, HT_NULL);
        if linked { self.set_id_link_tag(sei, link_tag::LINKED); self.set_id_link(sei, ISE_NULL) }
        else { self.set_id_link_tag(sei, link_tag::TERMINAL) }
        se_chain
    }

    pub fn make_ctx_se(&mut self, hti: HTIndex, ctx: CTXIndex) -> ISEIndex {
        let sei = self.a.words(SE, SIZE_ID_LINKED);
        let next;
        if ctx == CTX_NULL { next = ISE_NULL }
        else if self.circular(ctx) {
            let p_sei = self.ctx_se_list(ctx);
            if p_sei == ISE_NULL { next = sei } else { next = self.next_se(p_sei); self.set_se_link(p_sei, sei) }
            self.set_ctx_se_list(ctx, sei);
        } else {
            let mut p_sei = self.ctx_se_list(ctx);
            if p_sei == ISE_NULL { next = ISE_NULL; self.set_ctx_se_list(ctx, sei) }
            else {
                loop { let n = self.next_se(p_sei); if n == ISE_NULL { break } p_sei = n }
                next = ISE_NULL;
                self.set_se_link(p_sei, sei);
            }
        }
        self.zero(SE, sei, SIZE_ID_LINKED);
        self.set_id_ctx(sei, ctx);
        self.set_id_hash(sei, hti);
        self.set_id_link_tag(sei, link_tag::LINKED);
        self.set_id_link(sei, next);
        sei
    }

    /// FillCtxSe; returns true where Mesa raised NameClash[h, hti] (the
    /// caller reports it and the fill is complete either way).
    pub fn fill_ctx_se(&mut self, sei: ISEIndex, hti: HTIndex, public: bool) -> bool {
        let ctx = self.id_ctx(sei);
        self.set_id_hash(sei, hti);
        let mut clash = false;
        if hti != HT_NULL {
            if self.ht_internal(hti) && ctx != CTX_NULL {
                let mut p = self.first_ctx_se(ctx);
                while p != sei {
                    if self.id_hash(p) == hti { clash = true; break }
                    p = self.next_se(p);
                }
            }
            self.set_ht_internal(hti, true);
            if public { self.set_ht_public(hti, true) }
        }
        clash
    }

    pub fn enter_extension(&mut self, sei: ISEIndex, typ: u32, tree: Link) {
        let limit = self.ext_limit;
        let mut exti = 0;
        let mut found = false;
        while exti != limit { if self.ext_sei(exti) == sei { found = true; break } exti += SIZE_EXT }
        if found {
            self.set_ext_sei(exti, sei); self.set_ext_type(exti, typ); self.set_ext_tree(exti, tree);
        } else if tree != TREE_NULL {
            let e = self.a.words(EXT, SIZE_EXT);
            self.ext_limit += SIZE_EXT;
            self.set_ext_sei(e, sei); self.set_ext_type(e, typ); self.set_ext_tree(e, tree);
        }
        self.set_id_extended(sei, true);
    }
    pub fn set_se_link(&mut self, sei: ISEIndex, next: ISEIndex) {
        if self.id_link_tag(sei) != link_tag::LINKED { panic!("SetSeLink: not linked") }
        self.set_id_link(sei, next)
    }
    pub fn make_non_ctx_se(&mut self, size: u32) -> CSEIndex {
        let sei = self.a.words(SE, size);
        self.zero(SE, sei, size);
        self.set_se_is_cons(sei, true);
        sei
    }
    pub fn copy_basic_type(&mut self, typ: CSEIndex) -> CSEIndex {
        if self.cons_tag(typ) != tc::BASIC { return TYPE_ANY }
        let copy = self.make_non_ctx_se(SIZE_BASIC);
        let (m3, m4, code, ord, len) = (self.se_mark3(typ), self.se_mark4(typ), self.basic_code(typ), self.basic_ordered(typ), self.basic_length(typ));
        self.set_se_mark3(copy, m3); self.set_se_mark4(copy, m4);
        self.set_cons_tag(copy, tc::BASIC);
        self.set_basic_code(copy, code); self.set_basic_ordered(copy, ord); self.set_basic_length(copy, len);
        copy
    }
    pub fn copy_xfer_type(&mut self, typ: CSEIndex) -> CSEIndex {
        if self.cons_tag(typ) != tc::TRANSFER { return TYPE_ANY }
        let copy = self.make_non_ctx_se(SIZE_TRANSFER);
        let (m3, m4, mode, safe) = (self.se_mark3(typ), self.se_mark4(typ), self.xfer_mode_of(typ), self.xfer_safe(typ));
        let tin = self.copy_args(self.xfer_type_in(typ), false);
        let tout = self.copy_args(self.xfer_type_out(typ), true);
        self.set_se_mark3(copy, m3); self.set_se_mark4(copy, m4);
        self.set_cons_tag(copy, tc::TRANSFER);
        self.set_xfer_mode_of(copy, mode); self.set_xfer_safe(copy, safe);
        self.set_xfer_type_in(copy, tin); self.set_xfer_type_out(copy, tout);
        copy
    }
    pub fn copy_arg_se(&mut self, copy: ISEIndex, master: ISEIndex) { self.copy_arg(copy, master, false) }
    fn copy_args(&mut self, arg_sei: CSEIndex, copy_ext: bool) -> CSEIndex {
        if arg_sei == CSE_NULL { return CSE_NULL }
        match self.cons_tag(arg_sei) {
            tc::RECORD => {
                let ctx1 = self.rec_field_ctx(arg_sei);
                let ctx2 = self.new_ctx(self.ctx_level(ctx1));
                let n = self.ctx_entries(ctx1);
                let se_chain = self.make_se_chain(ctx2, n, false);
                let mut sei1 = self.ctx_se_list(ctx1);
                self.set_ctx_se_list(ctx2, se_chain);
                let mut sei2 = se_chain;
                while sei1 != ISE_NULL {
                    self.copy_arg(sei2, sei1, copy_ext);
                    sei1 = self.next_se(sei1); sei2 = self.next_se(sei2);
                }
                let copy = self.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
                let (m3, m4, painted, hints, length) = (self.se_mark3(arg_sei), self.se_mark4(arg_sei), self.rec_painted(arg_sei), self.rec_hints(arg_sei), self.rec_length(arg_sei));
                self.set_se_mark3(copy, m3); self.set_se_mark4(copy, m4);
                self.set_cons_tag(copy, tc::RECORD);
                self.set_rec_machine_dep(copy, false);
                self.set_rec_painted(copy, painted);
                self.set_rec_argument(copy, true);
                self.set_rec_hints(copy, hints);
                self.set_rec_field_ctx(copy, ctx2);
                self.set_rec_length(copy, length);
                self.set_rec_monitored(copy, false);
                self.set_rec_link_tag(copy, 0);
                copy
            }
            tc::ANY => {
                let copy = self.make_non_ctx_se(SIZE_ANY);
                let (m3, m4) = (self.se_mark3(arg_sei), self.se_mark4(arg_sei));
                self.set_se_mark3(copy, m3); self.set_se_mark4(copy, m4);
                self.set_cons_tag(copy, tc::ANY);
                copy
            }
            t => panic!("CopyArgs: type class {t}"),
        }
    }
    fn copy_arg(&mut self, copy: ISEIndex, master: ISEIndex, copy_ext: bool) {
        let v = (self.id_hash(master), self.id_public(master), self.id_immutable(master), self.id_constant(master),
                 self.id_type(master), self.id_info(master), self.id_value(master), self.se_mark3(master), self.se_mark4(master));
        self.set_id_hash(copy, v.0);
        self.set_id_public(copy, v.1);
        self.set_id_immutable(copy, v.2);
        self.set_id_constant(copy, v.3);
        self.set_id_type(copy, v.4);
        self.set_id_info(copy, v.5);
        self.set_id_value(copy, v.6);
        self.set_id_link_space(copy, false);
        self.set_se_mark3(copy, v.7); self.set_se_mark4(copy, v.8);
        if copy_ext && self.id_extended(master) {
            let (typ, t) = self.find_extension(master);
            let t2 = self.identity_map(t);
            self.enter_extension(copy, typ, t2);
        } else {
            self.set_id_extended(copy, false);
        }
    }
    pub fn link_bti(&mut self, bti: BTIndex, parent: BTIndex) {
        if parent != BT_NULL {
            let mut prev = self.bb_first_son(parent);
            if prev == BT_NULL { self.set_bb_first_son(parent, bti) }
            else {
                while self.bb_link_which(prev) != body::PARENT { prev = self.bb_link_index(prev) }
                self.set_bb_link_which(prev, body::SIBLING); self.set_bb_link_index(prev, bti);
            }
        }
        self.set_bb_link_which(bti, body::PARENT); self.set_bb_link_index(bti, parent);
    }
    pub fn delink_bti(&mut self, bti: BTIndex) {
        let parent = self.parent_bti(bti);
        if parent != BT_NULL {
            let mut prev = self.bb_first_son(parent);
            if prev == bti {
                let v = if self.bb_link_which(bti) == body::PARENT { BT_NULL } else { self.bb_link_index(bti) };
                self.set_bb_first_son(parent, v);
            } else {
                let mut next;
                loop { next = self.bb_link_index(prev); if next == bti { break } prev = next }
                let (w, i) = (self.bb_link_which(next), self.bb_link_index(next));
                self.set_bb_link_which(prev, w); self.set_bb_link_index(prev, i);
            }
        }
        self.set_bb_link_which(bti, body::PARENT); self.set_bb_link_index(bti, BT_NULL);
    }
    pub fn constant_id(&self, sei: ISEIndex) -> bool {
        if !self.id_constant(sei) { return false }
        match self.xfer_mode(self.id_type(sei)) {
            xm::PROC | xm::SIGNAL | xm::ERROR | xm::PROGRAM => self.se_mark4(sei) && self.id_info(sei) == BT_NULL,
            _ => true,
        }
    }
    pub fn set_source(&mut self, source_file: &str) {
        self.enter_string(source_file.as_bytes());
        self.source_file = source_file.to_string();
    }
}

#[allow(dead_code)]
const _: usize = alloc::N_TABLES + BODY;

#[cfg(test)]
mod tests {
    use super::super::alloc::{CODE, TREE};
    use super::*;

    fn fresh() -> SymTab {
        let mut s = SymTab::default();
        s.a.chunkify(TREE);
        s.a.chunkify(CODE);
        s.create();
        s
    }

    #[test]
    fn create_and_enter() {
        let mut s = fresh();
        assert_eq!(s.ht_len, 1);
        assert_eq!(s.a.top(SE), 2);
        assert!(s.se_mark3(TYPE_TYPE) && s.se_is_cons(TYPE_TYPE) && s.cons_tag(TYPE_TYPE) == tc::MODE);
        assert_eq!(s.cons_tag(0), tc::NIL);
        let a = s.enter_string(b"INTEGER");
        let b = s.enter_string(b"x");
        assert_eq!((a, b), (1, 2));
        assert_eq!(s.enter_string(b"INTEGER"), 1);
        assert_eq!(s.ht_name(1), "INTEGER");
        assert_eq!(s.ht_name(2), "x");
        assert_eq!(s.find_string(b"x"), 2);
        assert_eq!(s.ss_length(), 8);
        assert_eq!(s.ss_maxlength(), 8);
        // the tree's null node is at 0
        assert_eq!(s.tn_name(0), nn::NONE);
        s.push_hash(a);
        s.push_hash(b);
        s.push_node(nn::APPLY, 2);
        let t = s.pop_tree();
        assert_eq!(s.op_name(t), nn::APPLY);
        assert_eq!(s.nth_son(t, 2), Link::hash(b));
    }

    #[test]
    fn contexts_and_ses() {
        let mut s = fresh();
        let ctx = s.new_ctx(LG);
        let chain = s.make_se_chain(ctx, 3, false);
        s.set_ctx_se_list(ctx, chain);
        assert_eq!(s.ctx_entries(ctx), 3);
        let h = s.enter_string(b"foo");
        assert!(!s.fill_ctx_se(chain, h, true));
        assert!(s.fill_ctx_se(chain + SIZE_ID_SEQUENTIAL, h, false));
        assert_eq!(s.search_context(h, ctx), chain);
        let l1 = s.lit_find(42);
        assert_eq!(s.lit_find(42), l1);
        let l2 = s.lit_find_multi_word(&[1, 2]);
        assert_eq!(s.lit_words(l2), vec![1, 2]);
        let st = s.lit_find_string(b"abc");
        assert_eq!(s.string_value(st), b"abc");
        assert_eq!(s.lit_find_string(b"abc"), st);
    }
}
