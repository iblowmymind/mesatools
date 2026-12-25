//! The symbol table as the decompiler asks it: types by size and shape, the
//! path to a field, names qualified as this module writes them, and the text
//! of types, defaults and constants.

use crate::mesac::alloc;
use crate::mesac::symops::BitAddress;
use crate::mesac::symtab::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub type Ty = SEIndex;

pub struct Sym<'a> {
    pub st: &'a SymTab,
    /// Module table entry to the name the DIRECTORY gives it.
    alias: Rc<BTreeMap<MDIndex, String>>,
    /// The type LONG STRING (0: the module doesn't have it).
    pub long_string: Ty,
    /// Import context to the name of the import.
    import_names: Rc<BTreeMap<CTXIndex, String>>,
    /// Modules the text names (they go in the DIRECTORY).
    pub used: RefCell<BTreeSet<String>>,
    /// The record types that have names: whether they are another module's, their words.
    records: std::cell::OnceCell<Vec<(bool, u32, Ty)>>,
    /// Modules of which the text names a private item (they go in SHARES).
    pub shares: RefCell<BTreeSet<String>>,
    /// Names declared in the module's outer block, which hide nothing else.
    globals: Rc<BTreeMap<String, SEIndex>>,
    /// Modules that go by another name in the text, and theirs: OPENs.
    pub opened: Rc<Vec<(String, String)>>,
    /// Where interfaces' BCDs may be, and those looked up.
    pub search: Vec<std::path::PathBuf>,
    pub others: Rc<RefCell<Others>>,
    /// The imports by the number of their link.
    links: std::cell::OnceCell<std::collections::HashMap<usize, SEIndex>>,
    /// The names in an included context, in their interface's order.
    orders: RefCell<BTreeMap<CTXIndex, Vec<String>>>,
    /// For an interface's own symbols: what the module that uses it calls it.
    home: Option<String>,
}

/// The interfaces that a module uses, as far as they were looked up.
#[derive(Default)]
pub struct Others {
    tables: BTreeMap<MDIndex, Option<Rc<Other>>>,
    /// Included ids to what they are in their interface.
    ids: std::collections::HashMap<SEIndex, Option<SEIndex>>,
    /// The constants whose names the module's text has, by type (its module
    /// and name; none for numbers) and words.
    consts: Option<Rc<Consts>>,
}
type Consts = std::collections::HashMap<(String, String, Vec<u16>), Vec<String>>;
pub struct Other { st: SymTab, names: Names }
impl Other { pub fn sym(&self) -> Sym<'_> { Sym::with(&self.st, self.names.clone()) } }
/// What `Sym::new` finds out about a symbol table.
#[derive(Clone)]
struct Names { alias: Rc<BTreeMap<MDIndex, String>>, import_names: Rc<BTreeMap<CTXIndex, String>>, globals: Rc<BTreeMap<String, SEIndex>>, opened: Rc<Vec<(String, String)>>, long_string: Ty }

/// One id of a context that has storage.
#[derive(Clone, Debug)]
pub struct Field { pub sei: SEIndex, pub name: String, pub bit: u32, pub bits: u32, pub ty: Ty }

impl<'a> Sym<'a> {
    fn with(st: &'a SymTab, n: Names) -> Sym<'a> {
        Sym { st, alias: n.alias, import_names: n.import_names, used: Default::default(), records: Default::default(), shares: Default::default(), globals: n.globals, long_string: n.long_string, opened: n.opened, search: vec![], others: Default::default(), links: Default::default(), orders: Default::default(), home: None }
    }
    fn names(&self) -> Names { Names { alias: self.alias.clone(), import_names: self.import_names.clone(), globals: self.globals.clone(), opened: self.opened.clone(), long_string: self.long_string } }
    pub fn new(st: &'a SymTab) -> Sym<'a> {
        let mut s = Sym::with(st, Names { alias: Default::default(), import_names: Default::default(), globals: Default::default(), opened: Default::default(), long_string: 0 });
        if st.header.len() > sth::IMPORT_CTX as usize {
            for id in s.ids(sth_directory_ctx(&st.header)) {
                let u = s.under(st.id_type(id));
                if u == 0 || st.cons_tag(u) != tc::DEFINITION { continue; }
                let c = st.def_ctx(u);
                if s.ctx_ok(c) && st.ctx_tag(c) == ctx_tag::INCLUDED { { let n = s.id(id); Rc::make_mut(&mut s.alias).insert(st.ctx_module(c), n); } }
            }
            for id in s.ids(st.header[sth::IMPORT_CTX as usize] as u32) {
                let u = s.under(st.id_type(id));
                if u != 0 && st.cons_tag(u) == tc::DEFINITION { let c = st.def_ctx(u); { let n = s.id(id); Rc::make_mut(&mut s.import_names).insert(c, n); } }
                else if u != 0 && st.cons_tag(u) == tc::TRANSFER { }
            }
            for id in s.ids(s.outer_ctx()) { let n = s.id(id); Rc::make_mut(&mut s.globals).insert(n, id); }
            // a module whose name something of this one hides goes by another
            let taken: BTreeSet<String> = s.globals.keys().chain(s.alias.values()).chain(s.import_names.values()).cloned().collect();
            let own: Vec<String> = s.alias.values().filter(|n| s.globals.contains_key(*n)).cloned().collect();
            for n in own {
                let mut new = format!("{n}Defs");
                while taken.contains(&new) { new.push('x'); }
                for a in Rc::make_mut(&mut s.alias).values_mut() { if *a == n { *a = new.clone(); } }
                if !s.opened.iter().any(|o| o.0 == new) { Rc::make_mut(&mut s.opened).push((new, n)); }
            }
            // LONG STRING, if the module has it
            let mut t = SE_NULL + 1;
            let top = st.a.top[alloc::SE];
            while t + 1 < top {
                if !st.se_is_cons(t) { t += st.id_size(t).max(1); continue; }
                if st.cons_tag(t) == tc::LONG && s.under(st.long_range_type(t)) == s.under(T_STRING) { s.long_string = t; break; }
                t += st.cons_size(t).max(1);
            }
        }
        s
    }
    /// A pointer type to record `r`, 0 if the module has none.
    pub fn pointer_to(&self, r: Ty, long: bool) -> Ty {
        let (st, r) = (&self.st, self.under(r));
        let (mut t, top) = (SE_NULL + 1, st.a.top[alloc::SE]);
        while t + 1 < top {
            if !st.se_is_cons(t) { t += st.id_size(t).max(1); continue; }
            if matches!(st.cons_tag(t), tc::LONG | tc::REF) && self.referent(t).is_some_and(|(q, _)| self.under(q) == r) && (st.cons_tag(t) == tc::LONG) == long { return t; }
            t += st.cons_size(t).max(1);
        }
        0
    }
    pub fn outer_ctx(&self) -> CTXIndex { self.st.header.get(sth::OUTER_CTX as usize).copied().unwrap_or(0) as u32 }
    pub fn import_ctx(&self) -> CTXIndex { self.st.header.get(sth::IMPORT_CTX as usize).copied().unwrap_or(0) as u32 }
    pub fn directory_ctx(&self) -> CTXIndex { sth_directory_ctx(&self.st.header) }

    fn se_ok(&self, t: SEIndex) -> bool { t != 0 && t + 1 < self.st.a.top[alloc::SE] }
    fn ctx_ok(&self, c: CTXIndex) -> bool { c != 0 && c < self.st.a.top[alloc::CTX] }

    /// The words of a constant record or array that the symbols keep.
    pub fn const_lit(&self, id: SEIndex) -> Option<Vec<u16>> {
        let st = self.st;
        if !st.id_extended(id) { return None; }
        let (k, mut t) = st.find_extension(id);
        if k != ext_type::VALUE { return None; }
        for _ in 0..8 {
            match t.kind() {
                L::Lit(i) => return Some(st.lit_words(i)).filter(|w| w.len() as u32 == self.words(st.id_type(id))),
                L::Subtree(n) if n != 0 && matches!(st.tn_name(n), nn::MWCONST | nn::CAST) => t = st.son(n, 1),
                _ => return None,
            }
        }
        None
    }
    /// Every constant with words in the code, the module's own or another's.
    pub fn const_tables(&self) -> Vec<(SEIndex, Vec<u16>)> {
        let mut v = vec![];
        let mut c = crate::mesac::symtab::SIZE_CTX_NIL;
        while self.ctx_ok(c) {
            for id in self.ids(c) { if self.st.id_constant(id) && !self.id(id).is_empty() { if let Some(w) = self.const_lit(id) { if w.len() > 1 { v.push((id, w)); } } } }
            c += self.st.ctx_size(c).max(1);
        }
        v
    }

    /// Every record type with a name and of `n` words, the module's own first.
    pub fn records(&self, n: u32) -> Vec<Ty> {
        let all = self.records.get_or_init(|| {
            let mut v = vec![];
            let mut c = crate::mesac::symtab::SIZE_CTX_NIL;
            while self.ctx_ok(c) {
                let own = self.st.ctx_tag(c) != ctx_tag::INCLUDED;
                for id in self.ids(c) { if self.is_type_id(id) && !self.id(id).is_empty() && self.tag(id) == tc::RECORD && !(self.st.rec_linked(self.under(id)) && self.is_case_id(id, self.under(id))) && !self.is_string_body(id) { v.push((!own, self.words(id), id)); } }
                c += self.st.ctx_size(c).max(1);
            }
            v.sort_by_key(|x| x.0);
            v
        });
        all.iter().filter(|x| x.1 == n).map(|x| x.2).collect()
    }

    /// The constant that is a pointer to an array at this place, with elements of
    /// `n` words counted from 0, and their type.
    pub fn table_at(&self, at: u16, n: u32) -> Option<(SEIndex, Ty)> {
        let mut c = crate::mesac::symtab::SIZE_CTX_NIL;
        while self.ctx_ok(c) {
            for id in self.ids(c) {
                if !self.st.id_constant(id) || self.is_type_id(id) || self.st.id_extended(id) || self.st.id_value(id) as u16 != at { continue; }
                let Some((a, false)) = self.referent(self.st.id_type(id)) else { continue };
                if self.tag(a) != tc::ARRAY || self.st.arr_packed(self.under(a)) || self.origin(self.st.arr_index_type(self.under(a))) != 0 { continue; }
                let of = self.st.arr_component_type(self.under(a));
                if self.words(of) == n { return Some((id, of)); }
            }
            c += self.st.ctx_size(c).max(1);
        }
        None
    }

    pub fn ids(&self, ctx: CTXIndex) -> Vec<SEIndex> {
        let mut v = Vec::new();
        if !self.ctx_ok(ctx) { return v; }
        let first = self.st.ctx_se_list(ctx);
        let mut s = first;
        while self.se_ok(s) && !self.st.se_is_cons(s) && v.len() < 5000 {
            v.push(s);
            s = self.st.next_se(s);
            if s == first { break; }
        }
        v
    }
    pub fn id(&self, sei: SEIndex) -> String { if self.se_ok(sei) { self.st.ht_name(self.st.id_hash(sei)) } else { String::new() } }
    pub fn is_type_id(&self, sei: SEIndex) -> bool { self.st.id_type(sei) == TYPE_TYPE }

    pub fn under(&self, t: Ty) -> Ty {
        let mut t = t;
        for _ in 0..64 {
            if !self.se_ok(t) { return 0; }
            if self.st.se_is_cons(t) { return t; }
            if self.st.id_type(t) != TYPE_TYPE { return 0; }
            t = self.st.id_info(t);
        }
        0
    }
    pub fn tag(&self, t: Ty) -> u32 { let u = self.under(t); if u == 0 { 99 } else { self.st.cons_tag(u) } }
    pub fn words(&self, t: Ty) -> u32 { if self.under(t) == 0 { 0 } else { self.st.words_for_type(t) } }
    pub fn bits(&self, t: Ty) -> u32 { if self.under(t) == 0 { 0 } else { self.st.bits_for_type(t) } }

    /// The ids of a context that occupy storage, in declaration order.
    pub fn vars(&self, ctx: CTXIndex) -> Vec<Field> {
        let mut v: Vec<Field> = self.ids(ctx).into_iter().filter(|&s| !self.st.id_constant(s) && !self.is_type_id(s) && !self.filler(s)).map(|s| {
            let a = BitAddress::from_unspec(self.st.id_value(s));
            Field { sei: s, name: self.id(s), bit: a.wd * 16 + a.bd, bits: self.st.id_info(s), ty: self.st.id_type(s) }
        }).collect();
        // only what the module uses of another's record is here, as it came
        if self.ctx_ok(ctx) && self.st.ctx_tag(ctx) == ctx_tag::INCLUDED {
            v.sort_by_key(|f| (f.bit, f.bits));
            // the order in which the interface declares them
            if v.len() > 1 && v.iter().all(|f| !f.name.is_empty()) {
                let mut m = self.orders.borrow_mut();
                let o = m.entry(ctx).or_insert_with(|| self.abroad(v[0].sei, |t, i| t.ids(t.st.id_ctx(i)).into_iter().map(|k| t.id(k)).collect()).unwrap_or_default());
                if v.iter().all(|f| o.contains(&f.name)) { v.sort_by_key(|f| o.iter().position(|n| *n == f.name)); }
            }
        }
        v
    }
    /// What the compiler puts before the fields of a variant that don't
    /// start next to the tag.
    fn filler(&self, s: SEIndex) -> bool { self.st.id_hash(s) == 0 && self.st.id_info(s) < 16 && self.is_unspec(self.st.id_type(s)) }
    /// The fields of a record, those of the records it is a variant of first.
    pub fn fields(&self, rec: Ty) -> Vec<Field> {
        let u = self.under(rec);
        if u == 0 || self.st.cons_tag(u) != tc::RECORD { return vec![]; }
        let mut v = if self.st.rec_linked(u) && self.st.rec_link_type(u) != rec { self.fields(self.st.rec_link_type(u)) } else { vec![] };
        if self.st.rec_linked(u) { v.retain(|f| self.tag(f.ty) != tc::UNION); }
        let mut own = self.vars(self.st.rec_field_ctx(u));
        if self.st.rec_argument(u) {
            // argument records are laid out by words
            let mut w = 0;
            for f in own.iter_mut() { let n = self.words(f.ty); f.bit = w * 16; f.bits = n * 16; w += n; }
        }
        v.extend(own);
        v
    }
    /// Whether all fields of a record are known: only those that the module
    /// uses are, of another module's.
    pub fn complete(&self, rec: Ty) -> bool {
        let mut v: Vec<(u32, u32)> = self.fields(rec).iter().map(|f| (f.bit, if matches!(self.tag(f.ty), tc::UNION | tc::SEQUENCE) { u32::MAX } else { f.bit + f.bits })).collect();
        v.sort();
        let mut at = 0;
        let n = self.bits(rec);
        // packed fields of an included record leave no holes
        let part = { let u = self.under(rec); u != 0 && self.ctx_ok(self.st.rec_field_ctx(u)) && self.st.ctx_tag(self.st.rec_field_ctx(u)) == ctx_tag::INCLUDED };
        for (lo, hi) in v { if lo >= at + 16 || part && lo > at && lo % 16 != 0 { return false; } at = at.max(hi); }
        if part && n < 16 && at < n { return false; }
        at >= n || at / 16 + 1 >= n.div_ceil(16) && n % 16 != 0 || n - at < 16 && at % 16 != 0
    }
    /// Whether a constructor can name all the fields of a record, or of a
    /// variant, that have to be named: those not known have defaults.
    pub fn enough(&self, t: Ty) -> bool {
        let u = self.under(t);
        if u == 0 || self.st.cons_tag(u) != tc::RECORD { return false; }
        let c = self.st.rec_field_ctx(u);
        if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { return true; }
        if self.st.se_is_cons(t) { return self.complete(t); }
        let ours: Vec<String> = self.vars(c).into_iter().map(|f| f.name).collect();
        self.abroad(t, |o, i| {
            let u = o.under(i);
            u != 0 && o.st.cons_tag(u) == tc::RECORD && o.vars(o.st.rec_field_ctx(u)).iter().all(|f| ours.contains(&f.name) || !o.default_text(f.sei).is_empty() || !o.type_default_known(f.ty).is_empty())
        }).unwrap_or_else(|| self.complete(t))
    }
    /// Whether a variant has nothing after its tag, which ends at bit `at`: the
    /// record ends with the word that the tag is in.
    pub fn only_tag(&self, c: Ty, at: u32) -> bool { self.vars(self.st.rec_field_ctx(self.under(c))).is_empty() && self.bits(c) <= at.div_ceil(16) * 16 }
    /// Parameter or result fields of a transfer type.
    pub fn args(&self, t: Ty, out: bool) -> Option<Vec<Field>> {
        let u = self.under(t);
        if u == 0 || self.st.cons_tag(u) != tc::TRANSFER { return None; }
        let r = if out { self.st.xfer_type_out(u) } else { self.st.xfer_type_in(u) };
        if r == 0 { return Some(vec![]); }
        let ru = self.under(r);
        if ru == 0 || self.st.cons_tag(ru) != tc::RECORD { return None; }
        let mut v = self.vars(self.st.rec_field_ctx(ru));
        let mut w = 0;
        for f in v.iter_mut() { let n = self.words(f.ty); f.bit = w * 16; f.bits = n * 16; w += n; }
        Some(v)
    }
    pub fn mode(&self, t: Ty) -> u32 { let u = self.under(t); if u != 0 && self.st.cons_tag(u) == tc::TRANSFER { self.st.xfer_mode_of(u) } else { xm::NONE } }

    // -------------------------------------------------- classification

    /// A BASE POINTER.
    pub fn is_base(&self, t: Ty) -> bool {
        let u = self.under(t);
        if u == 0 { return false; }
        match self.st.cons_tag(u) { tc::REF => self.st.ref_basing(u), tc::LONG => self.is_base(self.st.long_range_type(u)), _ => false }
    }
    /// A record of one field as large as it (`RECORD [Handle]`) stands for that field.
    pub fn bare(&self, mut t: Ty) -> Ty {
        while self.tag(t) == tc::RECORD { match &self.fields(t)[..] { [f] if f.bit == 0 && self.words(f.ty) == self.words(t) => t = f.ty, _ => break } }
        t
    }
    /// What a pointer type points to, and whether it is long.
    pub fn referent(&self, t: Ty) -> Option<(Ty, bool)> {
        let u = self.under(t);
        if u == 0 { return None; }
        match self.st.cons_tag(u) {
            tc::REF => Some((self.st.ref_type(u), false)),
            tc::LONG => { let r = self.under(self.st.long_range_type(u)); (r != 0 && self.st.cons_tag(r) == tc::REF).then(|| (self.st.ref_type(r), true)) }
            _ => None,
        }
    }
    pub fn is_basing(&self, t: Ty) -> bool {
        let u = self.under(t);
        if u == 0 { return false }
        let r = if self.st.cons_tag(u) == tc::LONG { self.under(self.st.long_range_type(u)) } else { u };
        r != 0 && self.st.cons_tag(r) == tc::REF && self.st.ref_basing(r)
    }
    /// An array descriptor: the array it describes, and whether it is long.
    /// A pointer that may not be stored through.
    pub fn read_only(&self, t: Ty) -> bool {
        let u = self.under(t);
        if u == 0 { return false; }
        match self.st.cons_tag(u) { tc::REF => self.st.ref_read_only(u), tc::LONG => self.read_only(self.st.long_range_type(u)), _ => false }
    }
    pub fn descriptor(&self, t: Ty) -> Option<(Ty, bool)> {
        let u = self.under(t);
        if u == 0 { return None; }
        match self.st.cons_tag(u) {
            tc::ARRAYDESC => Some((self.st.ad_described_type(u), false)),
            tc::LONG => { let r = self.under(self.st.long_range_type(u)); (r != 0 && self.st.cons_tag(r) == tc::ARRAYDESC).then(|| (self.st.ad_described_type(r), true)) }
            _ => None,
        }
    }
    pub fn is_bool(&self, t: Ty) -> bool { let u = self.under(t); u != 0 && u == self.under(T_BOOL) }
    pub fn is_char(&self, t: Ty) -> bool { let r = self.range_root(t); r != 0 && self.st.cons_tag(r) == tc::BASIC && self.st.basic_code(r) == CODE_CHAR }
    pub fn is_unspec(&self, t: Ty) -> bool { let u = self.under(t); u != 0 && self.st.cons_tag(u) == tc::BASIC && self.st.basic_code(u) == CODE_ANY }
    /// The unused bits before a record of less than a word, when it has the
    /// word to itself.
    pub fn pad(&self, t: Ty) -> u32 { if self.tag(t) == tc::RECORD && self.words(t) == 1 { 16u32.saturating_sub(self.bits(t).max(1)) } else { 0 } }
    /// The fields stored in such a word as those of the record: the first one
    /// was stored with the unused bits.
    pub fn unpad<V>(&self, t: Ty, st: Vec<(u32, u32, V)>) -> Vec<(u32, u32, V)> {
        let pad = self.pad(t);
        if pad == 0 || !st.iter().all(|f| if f.0 == 0 { f.1 > pad } else { f.0 > pad }) { return st; }
        let fs = self.fields(t);
        if !st.iter().all(|f| fs.iter().any(|g| g.bit == f.0.saturating_sub(pad) && (f.0 > 0 || g.bits == f.1 - pad))) && (st.len() < 2 || st.iter().map(|f| f.0 + f.1).max() != Some(16)) { return st; }
        st.into_iter().map(|(b, n, v)| if b == 0 { (0, n - pad, v) } else { (b - pad, n, v) }).collect()
    }
    /// UNSPECIFIED or LONG UNSPECIFIED.
    pub fn is_any(&self, t: Ty) -> bool { self.is_unspec(t) || self.tag(t) == tc::LONG && self.is_unspec(self.st.long_range_type(self.under(t))) }
    pub fn is_real(&self, t: Ty) -> bool { self.tag(t) == tc::REAL }
    pub fn is_string_body(&self, t: Ty) -> bool { let u = self.under(t); u != 0 && u == self.under(T_STRINGBODY) }
    /// The type a subrange is of, at the bottom.
    pub fn range_root(&self, t: Ty) -> Ty {
        let mut u = self.under(t);
        for _ in 0..32 { if u != 0 && self.st.cons_tag(u) == tc::SUBRANGE { u = self.under(self.st.sub_range_type(u)); } else { break; } }
        u
    }
    /// The low bound that values of a subrange are stored less.
    pub fn origin(&self, t: Ty) -> u16 { let u = self.under(t); if u != 0 && self.st.cons_tag(u) == tc::SUBRANGE { self.st.sub_origin(u) as u16 } else { 0 } }
    pub fn is_rel(&self, t: Ty) -> bool { let r = self.range_root(t); r != 0 && self.st.cons_tag(r) == tc::RELATIVE }
    /// A numeric type: one word (INTEGER, CARDINAL and their subranges) or LONG.
    pub fn is_num(&self, t: Ty) -> bool {
        let r = self.range_root(t);
        if r == 0 { return false; }
        match self.st.cons_tag(r) {
            tc::BASIC => self.st.basic_code(r) != CODE_CHAR,
            tc::LONG => self.is_num(self.st.long_range_type(r)),
            _ => false,
        }
    }
    /// INTEGER-like: the values may be negative.
    pub fn is_signed(&self, t: Ty) -> bool {
        let u = self.under(t);
        if u == 0 { return false; }
        match self.st.cons_tag(u) {
            tc::BASIC => self.st.basic_code(u) == CODE_INT,
            tc::SUBRANGE => (self.st.sub_origin(u) as u16 as i16) < 0,
            tc::LONG => self.is_signed(self.st.long_range_type(u)),
            _ => false,
        }
    }
    /// A subrange that INTEGER and CARDINAL both hold.
    pub fn is_nat(&self, t: Ty) -> bool {
        let u = self.under(t);
        u != 0 && self.st.cons_tag(u) == tc::SUBRANGE && (self.st.sub_origin(u) as u16 as i16) >= 0 && self.st.sub_origin(u) + self.st.sub_range(u) < 0x8000
    }

    /// For an ORDERED pointer or offset: whether it is always below 100000B.
    pub fn ordered(&self, t: Ty) -> Option<bool> {
        let mut u = self.under(t);
        let mut low = false;
        for _ in 0..6 {
            if u == 0 { return None; }
            match self.st.cons_tag(u) {
                tc::RELATIVE => u = self.under(self.st.rel_offset_type(u)),
                tc::SUBRANGE => { low |= self.is_nat(u); u = self.under(self.st.sub_range_type(u)); }
                tc::LONG => u = self.under(self.st.long_range_type(u)),
                tc::REF => return self.st.ref_ordered(u).then_some(low),
                _ => return None,
            }
        }
        None
    }

    /// An interface's opaque type beside another type: what this module, which
    /// exports it, says it is.
    fn exported(&self, a: Ty, b: Ty) -> (Ty, Ty) {
        let opaque = |t: Ty| t != 0 && self.st.cons_tag(t) == tc::OPAQUE;
        if opaque(a) == opaque(b) { return (a, b); }
        let own = |t: Ty| -> Ty {
            if !opaque(t) { return t; }
            let id = self.st.opq_id(t);
            let c = self.st.id_ctx(id);
            if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED || !self.st.md_exported(self.st.ctx_module(c)) { return t; }
            self.global(&self.id(id)).filter(|&g| self.is_type_id(g) && self.st.id_public(g)).map_or(t, |g| self.under(g))
        };
        (own(a), own(b))
    }

    /// Whether a value of type `r` can stand where `l` is wanted, without a
    /// LOOPHOLE.  Says no when in doubt.
    pub fn assignable(&self, l: Ty, r: Ty) -> bool { self.assign_n(l, r, 0) }
    fn assign_n(&self, l: Ty, r: Ty, d: u32) -> bool {
        let (a, b) = self.exported(self.under(l), self.under(r));
        if a == 0 || b == 0 || d > 6 { return false; }
        if a == b { return true; }
        let st = self.st;
        if self.is_unspec(a) { return self.words(b) == 1 && !matches!(st.cons_tag(b), tc::RECORD | tc::ARRAY); }
        if self.is_unspec(b) { return self.words(a) == 1 && !matches!(st.cons_tag(a), tc::RECORD | tc::ARRAY); }
        if self.is_num(a) && self.is_num(b) { return self.words(a) >= self.words(b); }
        if self.is_char(a) && self.is_char(b) { return true; }
        let (ta, tb) = (st.cons_tag(a), st.cons_tag(b));
        if ta == tc::SUBRANGE || tb == tc::SUBRANGE { let (x, y) = (self.range_root(a), self.range_root(b)); return (x != a || y != b) && self.assign_n(x, y, d + 1); }
        if ta != tb { return false; }
        match ta {
            tc::LONG => self.assign_n(st.long_range_type(a), st.long_range_type(b), d + 1),
            tc::REF => {
                if st.ref_read_only(b) && !st.ref_read_only(a) || st.ref_basing(a) != st.ref_basing(b) || st.ref_ordered(a) && !st.ref_ordered(b) { return false; }
                let (x, y) = (st.ref_type(a), st.ref_type(b));
                self.is_unspec(x) || self.is_unspec(y) || self.same_n(x, y, d + 1) || self.variant_of(y, x)
            }
            tc::ENUMERATED => st.enum_value_ctx(a) == st.enum_value_ctx(b),
            tc::RECORD => st.rec_field_ctx(a) == st.rec_field_ctx(b) || self.variant_of(b, a),
            tc::REAL => true,
            _ => self.same_n(a, b, d + 1),
        }
    }
    pub fn same(&self, a: Ty, b: Ty) -> bool { self.same_n(a, b, 0) }
    fn same_n(&self, l: Ty, r: Ty, d: u32) -> bool {
        let (a, b) = self.exported(self.under(l), self.under(r));
        if a == 0 || b == 0 || d > 8 { return false; }
        if a == b { return true; }
        let st = self.st;
        if st.cons_tag(a) != st.cons_tag(b) { return false; }
        match st.cons_tag(a) {
            tc::BASIC => st.basic_code(a) == st.basic_code(b),
            tc::ENUMERATED => st.enum_value_ctx(a) == st.enum_value_ctx(b),
            tc::RECORD => st.rec_field_ctx(a) == st.rec_field_ctx(b),
            tc::REF => st.ref_read_only(a) == st.ref_read_only(b) && st.ref_basing(a) == st.ref_basing(b) && self.same_n(st.ref_type(a), st.ref_type(b), d + 1),
            tc::LONG => self.same_n(st.long_range_type(a), st.long_range_type(b), d + 1),
            tc::REAL => true,
            tc::ARRAY => st.arr_packed(a) == st.arr_packed(b) && self.same_n(st.arr_index_type(a), st.arr_index_type(b), d + 1) && self.same_n(st.arr_component_type(a), st.arr_component_type(b), d + 1),
            tc::ARRAYDESC => self.same_n(st.ad_described_type(a), st.ad_described_type(b), d + 1),
            tc::SUBRANGE => st.sub_origin(a) == st.sub_origin(b) && st.sub_range(a) == st.sub_range(b) && self.same_n(st.sub_range_type(a), st.sub_range_type(b), d + 1),
            tc::ZONE => st.zone_mds(a) == st.zone_mds(b) && st.zone_counted(a) == st.zone_counted(b),
            tc::OPAQUE => st.opq_id(a) == st.opq_id(b),
            tc::RELATIVE => self.same_n(st.rel_base_type(a), st.rel_base_type(b), d + 1) && self.same_n(st.rel_offset_type(a), st.rel_offset_type(b), d + 1),
            tc::TRANSFER => {
                if st.xfer_mode_of(a) != st.xfer_mode_of(b) { return false; }
                [false, true].iter().all(|&o| match (self.args(a, o), self.args(b, o)) {
                    (Some(x), Some(y)) => x.len() == y.len() && x.iter().zip(&y).all(|(p, q)| self.same_n(p.ty, q.ty, d + 1)),
                    _ => false,
                })
            }
            _ => false,
        }
    }
    /// `v` is a variant (or a variant of a variant) of record `r`.
    pub fn variant_of(&self, v: Ty, r: Ty) -> bool {
        let (mut u, r) = (self.under(v), self.under(r));
        for _ in 0..8 {
            if u == 0 || r == 0 || self.st.cons_tag(u) != tc::RECORD || self.st.cons_tag(r) != tc::RECORD { return false; }
            if !self.st.rec_linked(u) { return false; }
            u = self.under(self.st.rec_link_type(u));
            if u == r { return true; }
        }
        false
    }

    // -------------------------------------------------- names

    fn module_name(&self, md: MDIndex) -> String {
        let n = self.alias.get(&md).cloned().unwrap_or_else(|| self.st.ht_name(self.st.md_module_id(md)));
        self.used.borrow_mut().insert(n.clone());
        n
    }
    /// An id as this module's text names it: `Heap.Create`, `Handle`.
    pub fn qualified(&self, sei: SEIndex) -> String {
        let (n, c) = (self.id(sei), self.st.id_ctx(sei));
        if !self.ctx_ok(c) { return n; }
        // (an interface's name in another's DIRECTORY)
        if !self.is_type_id(sei) && self.tag(self.st.id_type(sei)) == tc::DEFINITION { if self.home.is_none() { self.used.borrow_mut().insert(n.clone()); } return n; }
        let q = match self.st.ctx_tag(c) {
            // a variable of an INLINE procedure that was expanded here
            ctx_tag::INCLUDED if !self.st.id_constant(sei) && !self.is_type_id(sei) && !self.st.id_link_space(sei) => return n,
            ctx_tag::INCLUDED => {
                let n = self.module_name(self.st.ctx_module(c));
                // (an INLINE procedure must come from the import)
                let old = self.before(&n);
                if old != n && !self.is_type_id(sei) && self.import_names.values().any(|i| *i == old) { old } else { n }
            }
            ctx_tag::IMPORTED => {
                let m = self.module_name(self.st.ctx_module(self.st.ctx_include_link(c)));
                self.import_names.get(&c).cloned().unwrap_or(m)
            }
            _ => match &self.home { Some(h) if c == self.outer_ctx() => h.clone(), _ => return n },
        };
        if !self.st.id_public(sei) { self.shares.borrow_mut().insert(q.clone()); }
        format!("{q}.{n}")
    }
    /// A private field of another module's record needs SHARES.
    pub fn share(&self, sei: SEIndex) {
        let c = self.st.id_ctx(sei);
        if self.ctx_ok(c) && self.st.ctx_tag(c) == ctx_tag::INCLUDED && !self.st.id_public(sei) { let m = self.module_name(self.st.ctx_module(c)); self.shares.borrow_mut().insert(m); }
    }
    /// The name the DIRECTORY gives an included module's context.
    pub fn dir_name(&self, c: CTXIndex) -> Option<String> { if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { return None; } self.alias.get(&self.st.ctx_module(c)).cloned() }
    /// What the DIRECTORY calls the module that the text calls `n`.
    pub fn before(&self, n: &str) -> String { self.opened.iter().find(|o| o.0 == n).map_or(n, |o| &o.1).to_string() }
    /// The module whose global frame a context is.
    pub fn frame_module(&self, c: CTXIndex) -> Option<String> { if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { return None; } Some(self.module_name(self.st.ctx_module(c))) }
    /// The name here of the module really called `name`.
    pub fn module_alias(&self, name: &str) -> String {
        self.alias.iter().find(|(&m, _)| self.st.ht_name(self.st.md_module_id(m)).eq_ignore_ascii_case(name)).map_or(name.to_string(), |a| a.1.clone())
    }
    /// The file of the module that the DIRECTORY calls `n`, if it isn't its name.
    pub fn file_of(&self, n: &str) -> Option<String> {
        let (&m, _) = self.alias.iter().find(|a| a.1 == n)?;
        let file = self.st.ht_name(self.st.md_file_id(m));
        let file = file.split('.').next().unwrap_or("");
        (!file.is_empty() && !file.eq_ignore_ascii_case(n)).then(|| file.to_string())
    }
    /// The imports in the order the compiler counts them in.
    pub fn import_order(&self) -> Vec<String> {
        let import = |c: CTXIndex| self.ids(c).into_iter().filter(|&s| !self.st.id_constant(s)).map(|s| self.st.mentioned(s).0).collect::<Vec<_>>();
        self.ids(self.import_ctx()).into_iter().flat_map(|s| {
            if !self.st.id_constant(s) { return vec![self.st.mentioned(s).0]; }
            let u = self.under(self.st.id_type(s));
            if u != 0 && self.st.cons_tag(u) == tc::DEFINITION { import(self.st.def_ctx(u)) } else { vec![] }
        }).collect()
    }
    /// The import that has link `n`.
    pub fn link_id(&self, n: usize) -> Option<SEIndex> {
        self.links.get_or_init(|| {
            let mut m = std::collections::HashMap::new();
            // a module imported as a whole comes last
            for c in self.import_names.keys().copied().chain([self.import_ctx()]) {
                for s in self.ids(c) {
                    if !self.st.id_link_space(s) || self.st.id_constant(s) { continue; }
                    let wd = BitAddress::from_unspec(self.st.id_value(s)).wd as usize;
                    if wd % 2 == 0 { m.entry(wd / 2).or_insert(s); }
                }
            }
            m
        }).get(&n).copied()
    }
    pub fn global(&self, name: &str) -> Option<SEIndex> { self.globals.get(name).copied() }
    /// An id named `name` in the outer context of an included module, if the
    /// symbols hold it: (qualified name, id).
    pub fn included(&self, module: &str, name: &str) -> Option<SEIndex> {
        for id in self.ids(self.directory_ctx()) {
            let u = self.under(self.st.id_type(id));
            if u == 0 || self.st.cons_tag(u) != tc::DEFINITION { continue; }
            let c = self.st.def_ctx(u);
            if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { continue; }
            if !self.st.ht_name(self.st.md_module_id(self.st.ctx_module(c))).eq_ignore_ascii_case(module) { continue; }
            return self.ids(c).into_iter().find(|&s| self.id(s) == name);
        }
        None
    }

    // -------------------------------------------------- types as text

    pub fn type_text(&self, t: Ty) -> String { self.type_n(t, 0) }

    fn type_n(&self, t: Ty, d: u32) -> String {
        if !self.se_ok(t) || d > 12 { return "UNSPECIFIED".into(); }
        if !self.st.se_is_cons(t) {
            let n = self.id(t);
            if n.is_empty() { return self.type_n(self.st.id_info(t), d + 1); }
            // a variant's name is an adjective of the record's
            let u = self.under(t);
            if u != 0 && self.st.cons_tag(u) == tc::RECORD && self.st.rec_linked(u) && self.is_case_id(t, u) {
                return format!("{n} {}", self.type_n(self.st.rec_link_type(u), d + 1));
            }
            return self.qualified(t);
        }
        let st = self.st;
        match st.cons_tag(t) {
            tc::MODE => "TYPE".into(),
            tc::BASIC => match st.basic_code(t) { CODE_INT => "INTEGER".into(), CODE_CHAR => "CHARACTER".into(), _ => "UNSPECIFIED".into() },
            tc::ENUMERATED => {
                if t == self.under(T_BOOL) { return "BOOLEAN".into(); }
                let ids = self.ids(st.enum_value_ctx(t));
                let seq = ids.iter().enumerate().all(|(k, &s)| st.id_value(s) == k as u32) && ids.len() as u32 == st.enum_n_values(t);
                let mut next = 0;
                let mut items: Vec<String> = ids.iter().map(|&s| {
                    let v = st.id_value(s);
                    let r = if v == next && seq { self.id(s) } else { format!("{}({v})", self.id(s)) };
                    next = v + 1;
                    r
                }).collect();
                if !seq && next < st.enum_n_values(t) { items.push(format!("({})", st.enum_n_values(t) - 1)); }
                format!("{}{{{}}}", if seq && !st.enum_machine_dep(t) { "" } else { "MACHINE DEPENDENT " }, items.join(", "))
            }
            tc::RECORD => self.record_text(t, d),
            tc::REF => {
                let r = st.ref_type(t);
                let ro = if st.ref_read_only(t) { "READONLY " } else { "" };
                if r == T_STRINGBODY && !st.ref_read_only(t) { return "STRING".into(); }
                let to = if self.is_unspec(r) && st.se_is_cons(r) { String::new() } else { format!(" TO {ro}{}", self.type_n(r, d + 1)) };
                if st.ref_counted(t) { return if self.tag(r) == tc::ANY { "REF".into() } else { format!("REF {ro}{}", self.type_n(r, d + 1)) }; }
                format!("{}{}POINTER{to}", if st.ref_ordered(t) { "ORDERED " } else { "" }, if st.ref_basing(t) { "BASE " } else { "" })
            }
            tc::ARRAY => format!("{}ARRAY {} OF {}", if st.arr_packed(t) { "PACKED " } else { "" }, self.type_n(st.arr_index_type(t), d + 1), self.type_n(st.arr_component_type(t), d + 1)),
            tc::ARRAYDESC => format!("DESCRIPTOR FOR {}{}", if st.ad_read_only(t) { "READONLY " } else { "" }, self.type_n(st.ad_described_type(t), d + 1)),
            tc::TRANSFER => {
                let m = ["PROCEDURE", "PORT", "SIGNAL", "ERROR", "PROCESS", "PROGRAM", "PROCEDURE"][st.xfer_mode_of(t).min(6) as usize];
                format!("{m}{}", self.signature(t, d))
            }
            tc::DEFINITION => "DEFINITIONS".into(),
            tc::UNION => self.union_text(t, 0, d, false),
            tc::SEQUENCE => {
                let tag = st.seq_tag_sei(t);
                let tt = self.type_n(st.id_type(tag), d + 1);
                let c = if st.seq_controlled(t) { format!("{}: {tt}", self.id(tag)) } else { format!("COMPUTED {tt}") };
                format!("{}SEQUENCE {c} OF {}", if st.seq_packed(t) { "PACKED " } else { "" }, self.type_n(st.seq_component_type(t), d + 1))
            }
            tc::RELATIVE => format!("{} RELATIVE {}", self.type_n(st.rel_base_type(t), d + 1), self.type_n(st.rel_offset_type(t), d + 1)),
            tc::SUBRANGE => {
                let (o, r) = (st.sub_origin(t), st.sub_range(t));
                if o == 0 && r == 0xFFFF && self.referent(st.sub_range_type(t)).is_none() { return "CARDINAL".into(); }
                let of = st.sub_range_type(t);
                let b = |v: u32| -> String { if self.is_num(of) || self.under(of) == 0 { signed_dec(v as u16, (o as u16 as i16) < 0) } else { self.const_text(of, v as u16) } };
                let base = self.type_n(of, d + 1);
                let base = if base == "INTEGER" { String::new() } else { base };
                if st.sub_empty(t) { return format!("{base}[{}..{})", b(o), b(o)); }
                // a pointer's range stands inside its type
                if self.under(of) != 0 && st.cons_tag(self.under(of)) == tc::REF && base.contains("POINTER TO ") {
                    let n = |v: u32| if v < 8 { v.to_string() } else { format!("{v:o}B") };
                    return base.replacen("POINTER TO ", &format!("POINTER [{}..{}] TO ", n(o), n((o + r) & 0xFFFF)), 1);
                }
                format!("{base}[{}..{}]", b(o), b((o + r) & 0xFFFF))
            }
            tc::LONG => format!("LONG {}", self.type_n(st.long_range_type(t), d + 1)),
            tc::REAL => "REAL".into(),
            tc::OPAQUE => if st.opq_length_known(t) { format!("TYPE[{}]", st.opq_length(t).div_ceil(16)) } else { "TYPE".into() },
            tc::ZONE => if st.zone_counted(t) { "ZONE".into() } else if st.zone_mds(t) { "MDSZone".into() } else { "UNCOUNTED ZONE".into() },
            tc::ANY => "ANY".into(),
            _ => "UNSPECIFIED".into(),
        }
    }

    /// `t` names a case of a union (its record type `u` is linked).
    fn is_case_id(&self, t: SEIndex, u: Ty) -> bool {
        let link = self.under(self.st.rec_link_type(u));
        // (the declaration of the record of a variant is in the union)
        self.st.se_is_cons(self.st.id_info(t)) || self.union_of(link).is_some_and(|un| self.ids(self.st.union_case_ctx(un)).iter().any(|&c| c == t || self.st.id_hash(c) == self.st.id_hash(t)))
    }
    /// The union in a record's variant part.
    pub fn union_of(&self, rec: Ty) -> Option<Ty> {
        let u = self.under(rec);
        if u == 0 || self.st.cons_tag(u) != tc::RECORD { return None; }
        self.vars(self.st.rec_field_ctx(u)).into_iter().map(|f| self.under(f.ty)).find(|&x| x != 0 && self.st.cons_tag(x) == tc::UNION)
    }
    /// The case of `un` with tag value `v`.
    pub fn case_for(&self, un: Ty, v: u32) -> Option<SEIndex> {
        self.ids(self.st.union_case_ctx(un)).into_iter().find(|&s| self.is_type_id(s) && self.st.id_value(s) == v)
    }

    /// The case of a union with no tag that the type of one variant is of.
    pub fn case_of(&self, un: Ty, t: Ty) -> Option<SEIndex> {
        let u = self.under(t);
        if u == 0 { return None; }
        let all: Vec<SEIndex> = self.ids(self.st.union_case_ctx(un)).into_iter().filter(|&s| self.is_type_id(s) && self.under(s) == u).collect();
        all.iter().copied().find(|&s| s == t).or(all.first().copied())
    }

    pub fn signature(&self, t: Ty, d: u32) -> String {
        let u = self.under(t);
        if u == 0 { return String::new(); }
        let mut s = String::new();
        let r = |x: Ty| self.under(x);
        let (i, o) = (self.st.xfer_type_in(u), self.st.xfer_type_out(u));
        if i != 0 { s += &if self.tag(i) == tc::ANY { " ANY".to_string() } else { format!(" [{}]", self.arg_text(r(i), d)) }; }
        if o != 0 { s += &if self.tag(o) == tc::ANY { " RETURNS ANY".to_string() } else { format!(" RETURNS [{}]", self.arg_text(r(o), d)) }; }
        s
    }
    fn arg_text(&self, rec: Ty, d: u32) -> String {
        if rec == 0 || self.st.cons_tag(rec) != tc::RECORD { return "UNSPECIFIED".into(); }
        let ids = self.ids(self.st.rec_field_ctx(rec));
        let anon = ids.iter().any(|&s| self.id(s).is_empty());
        self.group(ids.iter().map(|&s| {
            let ty = format!("{}{}", self.type_n(self.st.id_type(s), d + 1), self.default_text(s));
            (if anon { String::new() } else { self.id(s) }, ty)
        }).collect()).join(", ")
    }
    /// `a, b: T` for neighbours of the same type.
    pub fn group(&self, v: Vec<(String, String)>) -> Vec<String> {
        let mut out: Vec<(Vec<String>, String)> = Vec::new();
        for (n, t) in v {
            match out.last_mut() { Some((ns, lt)) if *lt == t && !n.is_empty() => ns.push(n), _ => out.push((vec![n], t)) }
        }
        out.into_iter().map(|(ns, t)| if ns[0].is_empty() { t } else { format!("{}: {t}", ns.join(", ")) }).collect()
    }

    fn position(&self, bit: u32, bits: u32) -> String {
        let (w, b) = (bit / 16, bit % 16);
        if b == 0 && bits % 16 == 0 { format!("({w})") } else { format!("({w}:{b}..{})", b + bits.max(1) - 1) }
    }
    fn record_text(&self, t: Ty, d: u32) -> String {
        let st = self.st;
        // the frame of a program
        let c = st.rec_field_ctx(t);
        if self.ctx_ok(c) && st.ctx_level(c) == 1 { if let Some(m) = self.frame_module(c) { return format!("FRAME [{m}]"); } }
        // or of the module itself or one of its procedures
        if self.ctx_ok(c) && st.ctx_tag(c) != ctx_tag::INCLUDED {
            for b in super::lift::bodies(self) { if st.bb_kind(b) == body::CALLABLE && st.bb_local_ctx(b) == c && st.bb_id(b) != 0 { return format!("FRAME [{}]", self.id(st.bb_id(b))); } }
        }
        let md = st.rec_machine_dep(t);
        let ind = "  ".repeat(d as usize + 2);
        // a variant part without a tag shows no positions: none were given
        let at = md && !self.ids(st.rec_field_ctx(t)).iter().any(|&s| self.id(s).is_empty() && self.tag(st.id_type(s)) == tc::UNION && !st.union_controlled(self.under(st.id_type(s))));
        let mut fs = self.field_list(st.rec_field_ctx(t), at, 0, d);
        if st.rec_monitored(t) && fs.first().is_some_and(|f| f.starts_with("LOCK: ")) { fs.remove(0); }
        let pre = if st.rec_monitored(t) { "MONITORED " } else if md { "MACHINE DEPENDENT " } else { "" };
        let one = fs.join(", ");
        if one.len() < 72 && !one.contains('\n') { format!("{pre}RECORD [{one}]") } else { format!("{pre}RECORD [\n{ind}{}]", fs.join(&format!(",\n{ind}"))) }
    }
    fn field_list(&self, ctx: CTXIndex, md: bool, from: u32, d: u32) -> Vec<String> {
        let mut v = Vec::new();
        let mut end = from;
        for s in self.ids(ctx) {
            if self.filler(s) { continue; }
            let n = self.id(s);
            let ty = self.st.id_type(s);
            let a = BitAddress::from_unspec(self.st.id_value(s));
            let bits = self.st.id_info(s);
            // fields that nothing used were left out of the symbols
            if md && !n.is_empty() {
                let at = a.wd * 16 + a.bd;
                if end < at && v.is_empty() && at < 16 { v.push(format!("unused{}: {}", self.position(end, at - end), if at == 16 { "UNSPECIFIED".to_string() } else { format!("[0..{}]", (1u32 << at) - 1) })); }
                end = at + bits;
            }
            let text = if self.tag(ty) == tc::UNION { self.union_text(self.under(ty), a.wd * 16 + a.bd, d + 1, md) }
                else if md && self.tag(ty) == tc::SEQUENCE { self.seq_text(self.under(ty), d + 1) }
                else { self.type_n(ty, d + 1) };
            let p = if md && !n.is_empty() {
                // a sequence's or union's extent ends where its record does
                if self.tag(ty) == tc::SEQUENCE { self.position(a.wd * 16 + a.bd, bits) } else { self.position(a.wd * 16 + a.bd, bits) }
            } else { String::new() };
            let text = format!("{text}{}", self.default_text(s));
            v.push(if n.is_empty() { text } else { (format!("{n}{p}"), text).join() });
        }
        v
    }
    fn seq_text(&self, t: Ty, d: u32) -> String {
        let st = self.st;
        let tag = st.seq_tag_sei(t);
        let tt = self.type_n(st.id_type(tag), d + 1);
        let a = BitAddress::from_unspec(st.id_value(tag));
        let c = if st.seq_controlled(t) { format!("{}{}: {tt}", self.id(tag), self.position(a.wd * 16 + a.bd, st.id_info(tag))) } else { format!("COMPUTED {tt}") };
        format!("{}SEQUENCE {c} OF {}", if st.seq_packed(t) { "PACKED " } else { "" }, self.type_n(st.seq_component_type(t), d + 1))
    }
    fn union_text(&self, t: Ty, from: u32, d: u32, md: bool) -> String {
        let st = self.st;
        let tag = st.union_tag_sei(t);
        let tty = st.id_type(tag);
        // the tag's own enumeration, made by `SELECT tag: *`
        let own_enum = {
            let u = self.under(tty);
            st.se_is_cons(tty) && u != 0 && st.cons_tag(u) == tc::ENUMERATED && {
                let (a, b) = (self.ids(st.enum_value_ctx(u)), self.ids(st.union_case_ctx(t)));
                a.len() == b.len() && a.iter().zip(&b).all(|(&x, &y)| st.id_hash(x) == st.id_hash(y))
            }
        };
        let from = if st.union_controlled(t) { from + st.id_info(tag) } else { from };
        let tt = if own_enum { "*".to_string() } else { self.type_n(tty, d + 1) };
        let head = if st.union_controlled(t) {
            let a = BitAddress::from_unspec(st.id_value(tag));
            format!("{}{}: {tt}", self.id(tag), if md { self.position(a.wd * 16 + a.bd, st.id_info(tag)) } else { String::new() })
        } else { format!("{} {tt}", if st.union_overlaid(t) { "OVERLAID" } else { "COMPUTED" }) };
        let ind = "  ".repeat(d as usize + 2);
        let mut s = format!("SELECT {head} FROM\n");
        let mut arms: Vec<(Vec<String>, String)> = Vec::new();
        for c in self.ids(st.union_case_ctx(t)) {
            let u = self.under(c);
            let fs = if u != 0 && st.cons_tag(u) == tc::RECORD { self.field_list(st.rec_field_ctx(u), md, from, d + 1).join(", ") } else { String::new() };
            let same = u != 0 && !st.se_is_cons(st.id_info(c)); // `a, b => [...]` equates b to a
            match arms.last_mut() { Some((n, _)) if same => n.push(self.id(c)), _ => arms.push((vec![self.id(c)], fs)) }
        }
        for (n, f) in arms { s += &format!("{ind}{} => [{f}],\n", n.join(", ")); }
        s + &format!("{ind}ENDCASE")
    }

    // -------------------------------------------------- defaults and constants

    /// The interfaces in the DIRECTORY that can be found: their names here,
    /// their own names and their symbols.
    pub fn interfaces(&self) -> Vec<(String, String, Rc<Other>)> {
        self.alias.iter().filter_map(|(&m, n)| Some((n.clone(), self.st.ht_name(self.st.md_module_id(m)), self.other(m)?))).collect()
    }
    pub fn includes(&self, n: &str) -> bool { self.alias.keys().any(|&m| self.st.ht_name(self.st.md_module_id(m)) == n) }
    pub fn imported(&self, n: &str) -> bool { self.import_names.values().any(|i| i == n || *i == self.before(n)) }
    /// The included context of what the IMPORTS list names.
    fn of_import(&self, c: CTXIndex) -> CTXIndex { if self.ctx_ok(c) && self.st.ctx_tag(c) == ctx_tag::IMPORTED { self.st.ctx_include_link(c) } else { c } }
    /// What the IMPORTS list calls the interface really called `real`.
    pub fn imported_as(&self, real: &str) -> Option<String> { self.import_names.iter().find(|(&c, _)| self.real_module(self.of_import(c)).as_deref() == Some(real)).map(|i| i.1.clone()) }
    /// What the DIRECTORY calls the interface imported as `n`.
    pub fn in_directory(&self, n: &str) -> String {
        if self.alias.values().any(|a| a == n) { return n.into(); }
        self.import_names.iter().find(|i| i.1 == n).and_then(|(&c, _)| self.dir_name(self.of_import(c))).unwrap_or(n.into())
    }
    pub fn set_home(&mut self, n: &str) { self.home = Some(n.into()); }
    /// The real name of the module an included context is from.
    pub fn real_module(&self, c: CTXIndex) -> Option<String> { if !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { return None; } Some(self.st.ht_name(self.st.md_module_id(self.st.ctx_module(c)))) }
    /// The names that the module can have taken from interface `real`.  Its
    /// symbols keep all names of its text in their order, even those of things
    /// that left nothing else, as INLINE procedures; those of a USING list
    /// come before the next name in the DIRECTORY.
    pub fn using(&self, real: &str) -> BTreeSet<String> {
        let all: Vec<String> = (1..self.st.ht_len).map(|h| self.st.ht_name(h)).collect();
        let place = |n: &str| all.iter().position(|a| a == n);
        let dir: Vec<String> = self.ids(self.directory_ctx()).into_iter().map(|i| self.id(i)).collect();
        let Some(k) = dir.iter().position(|n| n == real || self.alias.iter().any(|(&m, a)| a == n && self.st.ht_name(self.st.md_module_id(m)) == real)) else { return all.into_iter().collect() };
        let Some(at) = place(&dir[k]) else { return all.into_iter().collect() };
        let end = dir[k + 1..].iter().filter_map(|n| place(n)).find(|&p| p > at).unwrap_or(all.len());
        if end == at + 1 { return all.into_iter().collect(); }
        // (what INLINE procedures themselves call comes after the DIRECTORY)
        let last = dir.iter().filter_map(|n| place(n)).max().unwrap_or(end).max(end);
        all.into_iter().enumerate().filter(|(i, _)| *i < end || *i > last).map(|n| n.1).collect()
    }
    /// `Inline.LowHalf`, if the module's text can have had it.
    pub fn named(&self, module: &str, name: &str) -> Option<String> {
        let (&m, n) = self.alias.iter().find(|(&m, _)| self.st.ht_name(self.st.md_module_id(m)) == module)?;
        if !(1..self.st.ht_len).any(|h| self.st.ht_name(h) == name) { return None; }
        let o = self.other(m)?;
        let t = o.sym();
        if !t.ids(t.outer_ctx()).into_iter().any(|i| t.id(i) == name) { return None; }
        self.used.borrow_mut().insert(n.clone());
        Some(format!("{n}.{name}"))
    }
    /// Where a variable is, in words.
    pub fn word_of(&self, i: SEIndex) -> u32 { BitAddress::from_unspec(self.st.id_value(i)).wd as u32 }
    /// An import by its interface's own name and its own.
    pub fn link_name(&self, n: usize) -> Option<String> {
        let i = self.link_id(n)?;
        let c = self.st.id_ctx(i);
        let c = if self.ctx_ok(c) && self.st.ctx_tag(c) == ctx_tag::IMPORTED { self.st.ctx_include_link(c) } else { c };
        Some(format!("{}.{}", self.real_module(c)?, self.id(i)))
    }
    fn other(&self, m: MDIndex) -> Option<Rc<Other>> {
        if let Some(o) = self.others.borrow().tables.get(&m) { return o.clone(); }
        let w = self.st.md_stamp(m).to_words();
        let o = super::input::interface(&self.search, &self.st.ht_name(self.st.md_file_id(m)), crate::bcd::Stamp([w[0], w[1], w[2]])).map(|st| { let names = Sym::new(&st).names(); Rc::new(Other { st, names }) });
        self.others.borrow_mut().tables.insert(m, o.clone());
        o
    }

    /// ` ← NIL` after an id's type, if it has a default.
    /// What `f` finds in the interface that an included id is from.
    pub fn abroad<T>(&self, s: SEIndex, f: impl Fn(&Sym, SEIndex) -> T) -> Option<T> {
        let c = self.st.id_ctx(s);
        if self.search.is_empty() || !self.ctx_ok(c) || self.st.ctx_tag(c) != ctx_tag::INCLUDED { return None; }
        let m = self.st.ctx_module(c);
        let o = self.other(m)?;
        let mut t = o.sym();
        t.home = Some(self.module_name(m));
        let known = self.others.borrow().ids.get(&s).copied();
        let i = known.unwrap_or_else(|| {
            let n = self.id(s);
            let i = t.ids(self.st.ctx_map(c)).into_iter().find(|&i| t.id(i) == n);
            self.others.borrow_mut().ids.insert(s, i);
            i
        })?;
        Some(f(&t, i))
    }
    /// Whether `NULL` is among the values a default gives (None: no default).
    fn void_item(&self, s: SEIndex) -> Option<bool> {
        if self.st.se_is_cons(s) || !self.st.id_extended(s) { return None; }
        let (k, t) = self.st.find_extension(s);
        if k != ext_type::DEFAULT { return None; }
        let void = |t: Link| matches!(t.kind(), L::Subtree(n) if n != 0 && self.st.tn_name(n) == nn::VOID);
        Some(void(t) || matches!(t.kind(), L::Subtree(n) if n != 0 && self.st.tn_name(n) == nn::LIST && (1..=self.st.son_count(n)).any(|i| void(self.st.son(n, i)))))
    }
    /// Whether storage of this type can be left without a value.
    pub fn voidable(&self, t: Ty) -> bool {
        let mut t = t;
        for _ in 0..32 {
            if t == 0 { return true; }
            if !self.st.se_is_cons(t) {
                if let Some(v) = self.void_item(t).or_else(|| self.abroad(t, |s, i| s.void_item(i)).flatten()) { return v; }
                t = self.st.id_info(t);
                continue;
            }
            t = match self.st.cons_tag(t) {
                tc::REF => return !self.st.ref_counted(t),
                tc::ARRAY => self.st.arr_component_type(t),
                tc::RECORD => return self.st.rec_voidable(t),
                tc::UNION => return self.st.union_voidable(t),
                tc::LONG => self.st.long_range_type(t),
                tc::ZONE => return !self.st.zone_counted(t),
                _ => return true,
            };
        }
        true
    }
    /// The same for a field, whose own default says more than its type's.
    pub fn field_voidable(&self, f: &Field) -> bool {
        self.void_item(f.sei).or_else(|| self.abroad(f.sei, |s, i| s.void_item(i)).flatten()).unwrap_or_else(|| self.voidable(f.ty))
    }
    /// The default of a field, parameter or result, also when only the
    /// interface that declares it tells.
    pub fn default_known(&self, s: SEIndex) -> String {
        let d = self.default_text(s);
        if d.is_empty() { self.abroad(s, |t, i| t.default_text(i)).unwrap_or_default() } else { d }
    }
    /// The same for the default of a type.
    pub fn type_default_known(&self, s: SEIndex) -> String {
        if self.st.se_is_cons(s) { return String::new(); }
        let d = self.type_default_text(s);
        let d = if d.is_empty() { self.abroad(s, |t, i| t.type_default_text(i)).unwrap_or_default() } else { d };
        // (another name for a type has its default)
        if d.is_empty() && self.se_ok(self.st.id_info(s)) && self.st.id_info(s) != s { self.type_default_known(self.st.id_info(s)) } else { d }
    }
    /// The words of a default that is a constant.
    pub fn default_words(&self, s: SEIndex) -> Option<Vec<u16>> {
        let own = |s: &Sym, i: SEIndex| -> Option<Vec<u16>> {
            if !s.st.id_extended(i) || s.st.id_constant(i) { return None; }
            let (k, t) = s.st.find_extension(i);
            if k != ext_type::DEFAULT && k != ext_type::VALUE { return None; }
            s.tree_words(t, s.st.id_type(i), 0)
        };
        own(self, s).or_else(|| self.abroad(s, own).flatten())
    }
    /// Whether a descriptor for array `b` can be one of the array `a`: both
    /// begin at 0 and have the same elements.
    pub fn alike(&self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.under(a), self.under(b));
        let st = self.st;
        if a == 0 || b == 0 || st.cons_tag(a) != tc::ARRAY || st.cons_tag(b) != tc::ARRAY { return false; }
        let from = |t: Ty| { let i = self.under(st.arr_index_type(t)); if i == 0 { None } else if st.cons_tag(i) == tc::SUBRANGE { Some((st.sub_origin(i), self.under(st.sub_range_type(i)))) } else { Some((0, i)) } };
        st.arr_packed(a) == st.arr_packed(b) && from(a).is_some() && from(a) == from(b) && self.same(st.arr_component_type(a), st.arr_component_type(b))
    }
    /// Where a variable begins in its frame.
    pub fn first_word(&self, s: SEIndex) -> u32 { BitAddress::from_unspec(self.st.id_value(s)).wd }
    /// The constant of these words that a type's own interface has, if it has
    /// just one: `NSFile.nullReference`.
    pub fn named_const(&self, t: Ty, w: &[u16]) -> Option<String> {
        if self.st.se_is_cons(t) { return None; }
        self.abroad(t, |s, i| {
            let st = s.st;
            let mut found = s.ids(s.outer_ctx()).into_iter().filter(|&c| {
                st.id_constant(c) && st.id_public(c) && !s.is_type_id(c) && st.id_type(c) == i
                    && if st.id_extended(c) { let (k, x) = st.find_extension(c); k == ext_type::VALUE && s.tree_words(x, i, 0).is_some_and(|v| v == w) } else { w.len() == 1 && st.id_value(c) as u16 == w[0] }
            });
            let c = found.next()?;
            if found.next().is_some() { return None; }
            Some(s.qualified(c))
        }).flatten()
    }
    /// The name of the only constant with this value that the module's text
    /// can have named, its own or an interface's.
    pub fn text_const(&self, t: Ty, w: &[u16]) -> Option<String> {
        let table = self.others.borrow().consts.clone();
        let table = table.unwrap_or_else(|| { let c = Rc::new(self.text_consts()); self.others.borrow_mut().consts = Some(c.clone()); c });
        let (m, n) = if t == 0 || self.is_num(t) { Default::default() } else { self.type_name(t)? };
        let [one] = &table.get(&(m, n, w.to_vec()))?[..] else { return None };
        if let Some((m, _)) = one.split_once('.') { self.used.borrow_mut().insert(m.to_string()); }
        Some(one.clone())
    }
    /// The module that declares a type, and its name there.
    fn type_name(&self, t: Ty) -> Option<(String, String)> {
        if t == 0 || self.st.se_is_cons(t) || !self.is_type_id(t) { return None; }
        let c = self.st.id_ctx(t);
        if !self.ctx_ok(c) { return None; }
        let m = match self.st.ctx_tag(c) { ctx_tag::INCLUDED => self.st.ctx_module(c), _ if c == self.outer_ctx() => 0, _ => return None };
        Some((self.st.ht_name(self.st.md_module_id(m)), self.id(t)))
    }
    fn text_consts(&self) -> Consts {
        let mut all = Consts::new();
        let text: std::collections::HashSet<String> = (1..self.st.ht_len).map(|h| self.st.ht_name(h)).collect();
        let mut add = |s: &Sym, of: Option<&str>| for c in s.ids(s.outer_ctx()) {
            let st = s.st;
            let name = s.id(c);
            if !st.id_constant(c) || s.is_type_id(c) || of.is_some() && !st.id_public(c) || name.is_empty() || !text.contains(&name) { continue; }
            let t = st.id_type(c);
            if matches!(s.tag(t), tc::TRANSFER | tc::DEFINITION | tc::REAL) { continue; }
            let w = if st.id_extended(c) { let (k, x) = st.find_extension(c); if k != ext_type::VALUE { continue; } match s.tree_words(x, t, 0) { Some(w) => w, None => continue } } else { vec![st.id_value(c) as u16] };
            // (a number of a range that doesn't begin at 0 is stored from its beginning)
            let w = if let ([k], true) = (&w[..], s.is_num(t)) { vec![k.wrapping_add(s.origin(t))] } else { w };
            let ty = if s.is_num(t) { if !telling(&w) { continue; } Default::default() } else { match s.type_name(t) { Some(n) => n, None => continue } };
            all.entry((ty.0, ty.1, w)).or_default().push(match of { Some(m) => format!("{m}.{name}"), None => name });
        };
        add(self, None);
        if !self.search.is_empty() { for (&m, alias) in self.alias.iter() { if let Some(o) = self.other(m) { add(&o.sym(), Some(alias)); } } }
        all
    }
    /// The same for the default of a type.
    pub fn type_default_words(&self, s: SEIndex) -> Option<Vec<u16>> {
        if self.st.se_is_cons(s) { return None; }
        let own = |s: &Sym, i: SEIndex| -> Option<Vec<u16>> {
            if !s.st.id_extended(i) { return None; }
            let (k, t) = s.st.find_extension(i);
            if k != ext_type::DEFAULT { return None; }
            s.tree_words(t, s.st.id_info(i), 0)
        };
        own(self, s).or_else(|| self.abroad(s, own).flatten())
    }
    fn tree_words(&self, t: Link, ty: Ty, d: u32) -> Option<Vec<u16>> {
        let st = self.st;
        if d > 8 { return None; }
        let v = match t.kind() {
            L::Lit(l) => st.lit_words(l).to_vec(),
            L::Symbol(c) if self.se_ok(c) && st.id_constant(c) && !matches!(self.tag(st.id_type(c)), tc::TRANSFER) => {
                if !st.id_extended(c) { vec![st.id_value(c) as u16] } else {
                    let (k, t) = st.find_extension(c);
                    if k != ext_type::VALUE { return None; }
                    self.tree_words(t, st.id_type(c), d + 1)?
                }
            }
            L::Subtree(n) if n != 0 => match st.tn_name(n) {
                nn::MWCONST | nn::CAST | nn::LOOPHOLE => self.tree_words(st.son(n, 1), ty, d + 1)?,
                nn::NIL => vec![0; self.words(ty) as usize],
                nn::LENGTHEN if matches!(st.son(n, 1).kind(), L::Subtree(m) if m != 0 && st.tn_name(m) == nn::NIL) => vec![0; self.words(ty) as usize],
                nn::ALL if self.tag(ty) == tc::ARRAY => {
                    let c = st.arr_component_type(self.under(ty));
                    let w = if self.words(c) == 0 { return None } else { self.tree_words(st.son(n, st.son_count(n).max(1)), c, d + 1)? };
                    if self.st.arr_packed(self.under(ty)) && w.iter().any(|&w| w != 0) { return None; }
                    if self.words(ty) as usize % w.len() != 0 { return None; }
                    w.iter().copied().cycle().take(self.words(ty) as usize).collect()
                }
                nn::CONSTRUCT => {
                    let fs = self.fields(ty);
                    let l = st.son(n, 2);
                    let items: Vec<Link> = match l.kind() { L::Subtree(m) if m != 0 && st.tn_name(m) == nn::LIST => (1..=st.son_count(m)).map(|i| st.son(m, i)).collect(), _ => vec![l] };
                    if items.len() != fs.len() { return None; }
                    let mut v = vec![0u16; self.words(ty) as usize];
                    for (f, x) in fs.iter().zip(items) {
                        let w = self.tree_words(x, f.ty, d + 1)?;
                        let at = f.bit as usize / 16;
                        if f.bits % 16 == 0 && f.bit % 16 == 0 { for (i, k) in w.iter().enumerate() { *v.get_mut(at + i)? = *k; } }
                        else if w.len() == 1 && f.bit % 16 + f.bits <= 16 { *v.get_mut(at)? |= w[0] << (16 - f.bit % 16 - f.bits); }
                        else { return None; }
                    }
                    v
                }
                _ => return None,
            },
            _ => return None,
        };
        (v.len() == self.words(ty) as usize).then_some(v)
    }
    /// The number of a default that is one constant.
    pub fn default_const(&self, s: SEIndex) -> Option<u16> {
        fn of(s: &Sym, i: SEIndex) -> Option<u16> {
            let st = s.st;
            if !st.id_extended(i) || st.id_constant(i) { return None; }
            let (k, mut t) = st.find_extension(i);
            if k != ext_type::DEFAULT && k != ext_type::VALUE { return None; }
            for _ in 0..8 {
                match t.kind() {
                    L::Symbol(c) if s.se_ok(c) && st.id_constant(c) && !st.id_extended(c) && !matches!(s.tag(st.id_type(c)), tc::TRANSFER) => return Some(st.id_value(c) as u16),
                    L::Lit(l) if st.lit_words(l).len() == 1 => return Some(st.lit_words(l)[0]),
                    L::Subtree(n) if n != 0 && matches!(st.tn_name(n), nn::MWCONST | nn::CAST) => t = st.son(n, 1),
                    _ => return None,
                }
            }
            None
        }
        of(self, s)
    }
    pub fn default_text(&self, s: SEIndex) -> String {
        if !self.st.id_extended(s) || self.st.id_constant(s) { return String::new(); }
        let (k, t) = self.st.find_extension(s);
        if k != ext_type::DEFAULT && k != ext_type::VALUE { return String::new(); }
        match self.tree_text(t, self.st.id_type(s), 0) { Some(x) if x.is_empty() => String::new(), Some(x) => format!(" ← {x}"), None => String::new() }
    }
    pub fn type_default_text(&self, s: SEIndex) -> String {
        if !self.st.id_extended(s) { return String::new(); }
        let (k, t) = self.st.find_extension(s);
        if k != ext_type::DEFAULT { return String::new(); }
        self.tree_text(t, self.st.id_info(s), 0).filter(|x| !x.is_empty()).map_or(String::new(), |x| format!(" ← {x}"))
    }
    /// An expression tree the symbols keep, as text (None: not one we print).
    pub fn tree_text(&self, t: Link, ty: Ty, d: u32) -> Option<String> {
        let st = self.st;
        if d > 12 { return None; }
        match t.kind() {
            L::Symbol(s) => { if !self.se_ok(s) { return None; } if self.enum_ctx(ty) == Some(st.id_ctx(s)) { return Some(self.id(s)); } Some(self.qualified(s)) }
            L::Hash(h) => Some(st.ht_name(h)),
            L::Lit(i) => {
                let w = st.lit_words(i);
                Some(match w.len() { 1 => self.const_text(ty, w[0]), 2 => self.const2_text(ty, w[0], w[1]), _ => return None })
            }
            // (one whose text the symbols don't have)
            L::Str(i) if i == crate::mesac::symtab::ST_NULL => None,
            L::Str(i) => Some(format!("{}{}", string_text(&st.string_value(i)), if i != st.master_string(i) { "L" } else { "" })),
            L::Subtree(0) => Some(String::new()),
            L::Subtree(n) => {
                let k = |i: u32, ty: Ty| self.tree_text(st.son(n, i), ty, d + 1);
                let info = st.tn_info(n);
                let bin = |op: &str| -> Option<String> { Some(format!("({} {op} {})", k(1, info)?, k(2, info)?)) };
                match st.tn_name(n) {
                    nn::NIL if self.words(ty) == 2 && (self.is_unspec(ty) || self.is_num(ty)) => Some("LONG[NIL]".into()),
                    nn::NIL => Some("NIL".into()),
                    nn::VOID => Some("NULL".into()),
                    nn::ALL => { let c = if self.tag(ty) == tc::ARRAY { st.arr_component_type(self.under(ty)) } else { 0 }; Some(format!("ALL[{}]", k(1, c)?)) }
                    nn::LIST => {
                        // the alternatives of a default: `T ← NULL | x`
                        let v: Option<Vec<String>> = (1..=st.son_count(n)).map(|i| k(i, ty)).collect();
                        Some(v?.join(" | "))
                    }
                    nn::CONSTRUCT => {
                        let fs = self.fields(ty);
                        let l = st.son(n, 2);
                        let items: Vec<Link> = match l.kind() { L::Subtree(m) if m != 0 && st.tn_name(m) == nn::LIST => (1..=st.son_count(m)).map(|i| st.son(m, i)).collect(), _ => vec![l] };
                        let v: Option<Vec<String>> = items.iter().enumerate().map(|(i, &x)| self.tree_text(x, fs.get(i).map_or(0, |f| f.ty), d + 1)).collect();
                        Some(format!("[{}]", v?.join(", ")))
                    }
                    // `[body: char[]]`
                    nn::UNION => match st.son(n, 1).kind() {
                        L::Symbol(s) if self.se_ok(s) => {
                            let fs = self.fields(s);
                            let l = st.son(n, 2);
                            let items: Vec<Link> = match l.kind() { L::Subtree(0) => vec![], L::Subtree(m) if st.tn_name(m) == nn::LIST => (1..=st.son_count(m)).map(|i| st.son(m, i)).collect(), _ => vec![l] };
                            let v: Option<Vec<String>> = items.iter().enumerate().map(|(i, &x)| self.tree_text(x, fs.get(i).map_or(0, |f| f.ty), d + 1)).collect();
                            Some(format!("{}[{}]", self.id(s), v?.join(", ")))
                        }
                        _ => None,
                    },
                    nn::ROWCONS => {
                        let c = if self.tag(ty) == tc::ARRAY { st.arr_component_type(self.under(ty)) } else { 0 };
                        let l = st.son(n, 2);
                        let items: Vec<Link> = match l.kind() { L::Subtree(m) if m != 0 && st.tn_name(m) == nn::LIST => (1..=st.son_count(m)).map(|i| st.son(m, i)).collect(), _ => vec![l] };
                        let v: Option<Vec<String>> = items.iter().map(|&x| self.tree_text(x, c, d + 1)).collect();
                        Some(format!("[{}]", v?.join(", ")))
                    }
                    nn::LENGTHEN => k(1, info).or_else(|| k(1, 0)).map(|t| if t == "NIL" && self.words(ty) == 2 && self.is_num(ty) { "LONG[NIL]".into() } else { t }),
                    nn::CAST | nn::PAD | nn::CHOP | nn::MWCONST => k(1, ty),
                    nn::LOOPHOLE => Some(format!("LOOPHOLE[{}]", k(1, 0)?)),
                    nn::PLUS | nn::MINUS if self.words(info) == 2 && self.referent(info).is_some() => {
                        // (what is added to a pointer is a number)
                        let p = k(1, info)?;
                        let p = if p.bytes().all(|c| c.is_ascii_digit()) { format!("LOOPHOLE[LONG[{p}], {}]", self.type_text(info)) } else { p };
                        Some(format!("({p} {} {})", if st.tn_name(n) == nn::PLUS { "+" } else { "-" }, k(2, 0)?))
                    }
                    nn::PLUS => bin("+"), nn::MINUS => bin("-"), nn::TIMES => bin("*"), nn::DIV => bin("/"), nn::MOD => bin("MOD"),
                    nn::UMINUS => Some(format!("-{}", k(1, ty)?)),
                    nn::CDOT | nn::DOLLAR | nn::DOT => match st.son(n, 2).kind() {
                        L::Symbol(s) => Some(format!("{}.{}", k(1, 0)?, self.id(s))),
                        // (a variable of an interface, which its link points to)
                        L::Subtree(m) if m != 0 && st.tn_name(m) == nn::UPARROW => match st.son(m, 1).kind() { L::Symbol(s) => Some(format!("{}.{}", k(1, 0)?, self.id(s))), _ => None },
                        _ => None,
                    },
                    nn::UPARROW => match st.son(n, 1).kind() { 
                        L::Symbol(s) if self.se_ok(s) => {
                            let t = self.under(st.id_type(s));
                            let far = self.tag(t) == tc::LONG && { let r = self.under(st.long_range_type(t)); self.tag(r) == tc::REF && st.ref_var(r) };
                            Some(self.qualified(s) + if far { "" } else { "^" })
                        }
                        _ => None,
                    },
                    nn::FIRST | nn::LAST => match st.son(n, 1).kind() { L::Symbol(s) if self.se_ok(s) => Some(format!("{}[{}]", if st.tn_name(n) == nn::FIRST { "FIRST" } else { "LAST" }, self.type_text(s))), _ => None },
                    nn::CLIT => k(1, T_CHAR),
                    nn::LLIT => k(1, ty),
                    _ => None,
                }
            }
        }
    }
    fn enum_ctx(&self, t: Ty) -> Option<CTXIndex> { let r = self.range_root(t); (r != 0 && self.st.cons_tag(r) == tc::ENUMERATED).then(|| self.st.enum_value_ctx(r)) }

    /// The name of an enumeration's value, from the interface it is in.
    fn far_name(&self, t: Ty, v: u16) -> Option<String> {
        let mut t = t;
        for _ in 0..8 {
            if t == 0 { return None; }
            if self.st.se_is_cons(t) { if self.st.cons_tag(t) != tc::SUBRANGE { return None; } t = self.st.sub_range_type(t); continue; }
            if let Some(Some((n, public))) = self.abroad(t, |s, i| {
                let r = s.range_root(i);
                if r == 0 || s.st.cons_tag(r) != tc::ENUMERATED { return None; }
                s.ids(s.st.enum_value_ctx(r)).into_iter().find(|&k| s.st.id_value(k) == v as u32).map(|k| (s.id(k), s.st.id_public(k))).filter(|n| !n.0.is_empty())
            }) {
                if !public { let m = self.module_name(self.st.ctx_module(self.st.id_ctx(t))); self.shares.borrow_mut().insert(m); }
                return Some(n);
            }
            t = self.st.id_info(t);
        }
        None
    }

    /// A one word constant where a `t` is expected.
    pub fn const_text(&self, t: Ty, v: u16) -> String {
        let r = self.range_root(t);
        if r == 0 { return if t != 0 { format!("LOOPHOLE[{}]", num(v)) } else { num(v) }; }
        let v = v.wrapping_add(self.origin(t));
        match self.st.cons_tag(r) {
            tc::ENUMERATED => {
                if self.is_bool(r) && v < 2 { return if v == 0 { "FALSE" } else { "TRUE" }.into(); }
                match self.ids(self.st.enum_value_ctx(r)).into_iter().find(|&s| self.st.id_value(s) == v as u32) {
                    Some(s) if !self.id(s).is_empty() => { self.share(s); self.id(s) }
                    // only the names that a module uses are in its symbols
                    _ => self.far_name(t, v).unwrap_or_else(|| format!("LOOPHOLE[{}, {}]", num(v), self.type_text(t))),
                }
            }
            tc::BASIC if self.st.basic_code(r) == CODE_CHAR => char_text(v),
            tc::BASIC if self.is_signed(t) => signed_dec(v, true),
            tc::BASIC => num(v),
            tc::REF if v == 0 => "NIL".into(),
            tc::ZONE if v == 0 => "NIL".into(),
            tc::TRANSFER if v == 0 && self.mode(t) == xm::PROCESS => "NIL".into(),
            tc::RECORD | tc::ARRAY | tc::REF | tc::RELATIVE | tc::TRANSFER | tc::OPAQUE => format!("LOOPHOLE[{}, {}]", num(v), self.type_text(t)),
            _ => num(v),
        }
    }
    /// A two word constant.
    pub fn const2_text(&self, t: Ty, lo: u16, hi: u16) -> String {
        let v = (hi as u32) << 16 | lo as u32;
        let u = self.under(t);
        if u == 0 { return num32(v); }
        match self.st.cons_tag(u) {
            tc::LONG if self.is_num(u) => if self.is_signed(u) && v == 1 << 31 { "FIRST[LONG INTEGER]".into() } else if self.is_signed(u) && (v as i32) < 0 { format!("{}", v as i32) } else { num32(v) },
            tc::LONG | tc::ARRAYDESC | tc::ZONE | tc::TRANSFER if v == 0 => "NIL".into(),
            tc::REAL => real_text(v),
            _ => format!("LOOPHOLE[{}, {}]", long_num(v), self.type_text(t)),
        }
    }
}

trait JoinPair { fn join(self) -> String; }
impl JoinPair for (String, String) { fn join(self) -> String { format!("{}: {}", self.0, self.1) } }

/// Predeclared types, at fixed places in every symbol table.
pub const T_UNSPEC: Ty = 4;
pub const T_INT: Ty = 9;
pub const T_CHAR: Ty = 14;
pub const T_BOOL: Ty = 19;
pub const T_CARD: Ty = 24;
pub const T_REAL: Ty = 34;
pub const T_STRING: Ty = 49;
pub const T_STRINGBODY: Ty = 54;

pub fn signed_dec(v: u16, signed: bool) -> String { if signed && v == 0x8000 { "FIRST[INTEGER]".into() } else if signed && (v as i16) < 0 { (v as i16).to_string() } else { num(v) } }
pub fn num(v: u16) -> String { if v < 1024 { v.to_string() } else { format!("{v:o}B") } }
pub fn num32(v: u32) -> String { if v < 100000 { v.to_string() } else { format!("{v:o}B") } }
/// A constant that is a LONG CARDINAL whatever its value.
pub fn long_num(v: u32) -> String { if v < 0x10000 { format!("LONG[{}]", num(v as u16)) } else { num32(v) } }
pub fn char_text(v: u16) -> String {
    match v as u8 { b'\\' if v < 256 => "'\\\\".into(), c @ 33..=126 if v < 256 => format!("'{}", c as char), _ => if v < 256 { format!("{v:o}C") } else { format!("LOOPHOLE[{v:o}B, CHARACTER]") } }
}
pub fn string_text(s: &[u8]) -> String {
    let mut r = String::from("\"");
    for &c in s {
        match c {
            b'"' => r += "\"\"",
            b'\\' => r += "\\\\",
            b'\r' => r += "\\n",
            b'\t' => r += "\\t",
            32..=126 => r.push(c as char),
            _ => r += &format!("\\{c:03o}"),
        }
    }
    r.push('"');
    r
}
pub fn real_text(v: u32) -> String {
    let f = f32::from_bits(v);
    if v == 0 { return "0.0".into(); }
    if !f.is_finite() || v == 0x8000_0000 { return format!("LOOPHOLE[{}, REAL]", long_num(v)); }
    let s = format!("{f}");
    let s = if s.len() > 14 || s.contains('e') { format!("{f:e}").replace('e', "E") } else { s };
    let s = if s.contains('.') { s } else if let Some((m, e)) = s.split_once('E') { format!("{m}.0E{e}") } else { format!("{s}.0") };
    s
}

/// Whether a number is hardly there twice by chance.
fn telling(w: &[u16]) -> bool {
    let v = match w { [a] => *a as u32, [a, b] => (*b as u32) << 16 | *a as u32, _ => return false };
    // (nor may a small number below 0 be another's name)
    v > 10 && !(w.len() == 1 && v >= 0xFF00) && !v.is_power_of_two() && !(v + (v < u32::MAX) as u32).is_power_of_two() && !matches!(v, 100 | 1000 | 10000)
}
