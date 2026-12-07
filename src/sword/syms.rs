//! Symbols for the debuggee's modules: the compiler's symbol segment
//! (SymbolSegment.STHeader) read into the mesac symbol table, procedure
//! names, local and global variables and their values.
//!
//! A loaded BCD in the debuggee's memory names, for every module, the file
//! of its symbol segment and the module's version stamp; Sword finds that
//! file in the search path (-I), checks the stamp and reads the segment.
//! Variables have a BitAddress (word, bit) and a size in bits: locals from
//! the local frame (PrincOps localbase 0), globals from the global frame.

use crate::bcd::{Bcd, Module, FT_NULL, FT_SELF, Stamp};
use crate::mesac::alloc;
use crate::mesac::symops::BitAddress;
use crate::mesac::symtab::{body, link_tag, sth, tc, CTXIndex, SEIndex, SymTab, BT_NULL, ROOT_BTI, TYPE_TYPE};
use crate::symbols::KNOWN_VERSIONS;
use crate::words::{to_words, WORDS_PER_PAGE};
use anyhow::{bail, Result};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub struct ModSyms {
    pub st: SymTab,
    pub names: BTreeMap<u16, String>,
    pub source: String,
}

/// Read a symbol segment (starting at its header) into a symbol table.
pub fn load_symtab(seg: &[u16]) -> Result<SymTab> {
    if seg.len() < 48 || !KNOWN_VERSIONS.contains(&seg[0]) { bail!("not a symbol segment (version {:?})", seg.first()); }
    let mut st = SymTab::default();
    st.header = seg[..48].to_vec();
    let blk = |w: u32| (seg[w as usize] as usize, seg[w as usize + 1] as usize);
    for (hdr, table) in [(sth::HT, alloc::HT), (sth::SS, alloc::SS), (sth::CONST, alloc::CONST), (sth::SE, alloc::SE), (sth::CTX, alloc::CTX),
        (sth::MD, alloc::MD), (sth::BODY, alloc::BODY), (sth::EXT, alloc::EXT), (sth::TREE, alloc::TREE), (sth::LIT, alloc::LT), (sth::SLIT, alloc::ST)] {
        let (off, size) = blk(hdr);
        let Some(w) = seg.get(off..off + size) else { bail!("symbol segment block at {off} (+{size}) is past the segment's end") };
        st.a.t[table] = w.to_vec();
        st.a.top[table] = size as u32;
    }
    let (hv, n) = blk(sth::HV);
    for k in 0..n.min(st.hash_vec.len()) { st.hash_vec[k] = seg.get(hv + k).copied().unwrap_or(0); }
    st.ht_len = (blk(sth::HT).1 / 2) as u32;
    st.pickled = true;
    Ok(st)
}

fn entry_names(st: &SymTab) -> BTreeMap<u16, String> {
    let mut m = BTreeMap::new();
    for bti in bodies(st) {
        if st.bb_kind(bti) != body::CALLABLE || st.bb_inline(bti) || st.bb_nesting(bti) == body::CATCH { continue; }
        let e = st.bb_entry_index(bti) as u16;
        let id = st.bb_id(bti);
        let name = if id == 0 { String::new() } else { st.ht_name(st.id_hash(id)) };
        m.entry(e).or_insert_with(|| if name.is_empty() { if e == 0 { "MAIN".to_string() } else { format!("entry{e}") } } else { name });
    }
    m
}

/// Every body index in preorder (bounded, so bad tables cannot loop).
pub fn bodies(st: &SymTab) -> Vec<u32> {
    let size = st.a.t[alloc::BODY].len() as u32;
    let mut v = Vec::new();
    let mut stack = vec![ROOT_BTI];
    while let Some(b) = stack.pop() {
        if b == BT_NULL || b + 9 > size || v.len() > 20000 || v.contains(&b) { continue; }
        v.push(b);
        let mut kids = Vec::new();
        let mut s = st.bb_first_son(b);
        while s != BT_NULL && s + 9 <= size && kids.len() < 10000 {
            kids.push(s);
            if st.bb_link_which(s) == body::PARENT { break; }
            s = st.bb_link_index(s);
        }
        stack.extend(kids.into_iter().rev());
    }
    v
}

#[derive(Clone, Debug)]
pub struct Var { pub name: String, pub ba: BitAddress, pub bits: u32, pub typ: SEIndex }

/// The ids of a context that occupy storage.
pub fn ctx_vars(st: &SymTab, ctx: CTXIndex) -> Vec<Var> {
    let mut v = Vec::new();
    if ctx == 0 || ctx as usize >= st.a.t[alloc::CTX].len() { return v; }
    let se_len = st.a.t[alloc::SE].len() as u32;
    let mut sei = st.ctx_se_list(ctx);
    let mut n = 0;
    while sei != 0 && sei + 5 <= se_len && n < 2000 {
        n += 1;
        if st.se_is_cons(sei) { break; }
        if !st.id_constant(sei) && st.id_type(sei) != TYPE_TYPE {
            let name = st.ht_name(st.id_hash(sei));
            let bits = st.id_info(sei);
            if bits > 0 && !name.is_empty() {
                v.push(Var { name, ba: BitAddress::from_unspec(st.id_value(sei)), bits, typ: st.id_type(sei) });
            }
        }
        sei = match st.id_link_tag(sei) {
            link_tag::SEQUENTIAL => sei + 5,
            link_tag::LINKED => st.id_link(sei),
            _ => 0,
        };
    }
    v
}

/// The callable body for entry `e`.
pub fn proc_body(st: &SymTab, e: u16) -> Option<u32> {
    bodies(st).into_iter().find(|&b| st.bb_kind(b) == body::CALLABLE && !st.bb_inline(b) && st.bb_nesting(b) != body::CATCH && st.bb_entry_index(b) == e as u32)
}

/// Variables of a procedure: its own context and its blocks' (not nested procedures').
pub fn proc_vars(st: &SymTab, bti: u32) -> Vec<Var> {
    // the module body's own context holds the globals, which are in the global frame
    let mut v = if bti == ROOT_BTI { vec![] } else { ctx_vars(st, st.bb_local_ctx(bti)) };
    let size = st.a.t[alloc::BODY].len() as u32;
    let mut stack = vec![st.bb_first_son(bti)];
    let mut guard = 0;
    while let Some(mut s) = stack.pop() {
        while s != BT_NULL && s + 9 <= size && guard < 5000 {
            guard += 1;
            if st.bb_kind(s) == body::OTHER {
                for x in ctx_vars(st, st.bb_local_ctx(s)) { if !v.iter().any(|y| y.name == x.name && y.ba.wd == x.ba.wd) { v.push(x); } }
                stack.push(st.bb_first_son(s));
            }
            if st.bb_link_which(s) == body::PARENT { break; }
            s = st.bb_link_index(s);
        }
    }
    v.sort_by_key(|x| (x.ba.wd, x.ba.bd));
    v
}

/// The module's global variables.
pub fn global_vars(st: &SymTab) -> Vec<Var> {
    let mut v = ctx_vars(st, st.bb_local_ctx(ROOT_BTI));
    if v.is_empty() { v = ctx_vars(st, st.header.get(sth::OUTER_CTX as usize).copied().unwrap_or(0) as u32); }
    v.sort_by_key(|x| (x.ba.wd, x.ba.bd));
    v
}

// ------------------------------------------------------------- values

/// Memory as the formatter reads it (None: unmapped).
pub type MemRead<'a> = &'a mut dyn FnMut(u32) -> Option<u16>;

pub struct Fmt<'a> { pub st: &'a SymTab, pub mds: u32 }

fn get_bits(w: &[u16], bd: u32, n: u32) -> u64 {
    let mut v: u64 = 0;
    for k in 0..n.min(64) {
        let b = bd + k;
        let word = w.get((b / 16) as usize).copied().unwrap_or(0);
        v = v << 1 | ((word >> (15 - b % 16)) & 1) as u64;
    }
    v
}

impl Fmt<'_> {
    fn under(&self, mut t: SEIndex) -> SEIndex {
        let len = self.st.a.t[alloc::SE].len() as u32;
        for _ in 0..64 {
            if t == 0 || t + 2 > len { return 0; }
            if self.st.se_is_cons(t) { return t; }
            if self.st.id_type(t) != TYPE_TYPE { return 0; }
            t = self.st.id_info(t);
        }
        0
    }

    fn id_name(&self, t: SEIndex) -> Option<String> {
        if t == 0 || t as usize + 5 > self.st.a.t[alloc::SE].len() || self.st.se_is_cons(t) { return None; }
        let n = self.st.ht_name(self.st.id_hash(t));
        (!n.is_empty()).then_some(n)
    }

    pub fn type_name(&self, t: SEIndex) -> String {
        if let Some(n) = self.id_name(t) { return n; }
        let u = self.under(t);
        if u == 0 { return "?".into(); }
        match self.st.cons_tag(u) {
            tc::BASIC => match self.st.basic_code(u) { 1 => "INTEGER".into(), 2 => "CHARACTER".into(), c => format!("BASIC{c}") },
            tc::ENUMERATED => "{...}".into(),
            tc::RECORD => "RECORD".into(),
            tc::REF => format!("POINTER TO {}", self.type_name(self.st.ref_type(u))),
            tc::ARRAY => format!("ARRAY OF {}", self.type_name(self.st.arr_component_type(u))),
            tc::ARRAYDESC => "DESCRIPTOR".into(),
            tc::TRANSFER => ["PROC", "PORT", "SIGNAL", "ERROR", "PROCESS", "PROGRAM", "NONE"].get(self.st.xfer_mode_of(u) as usize).unwrap_or(&"TRANSFER").to_string(),
            tc::SUBRANGE => {
                let o = self.st.sub_origin(u) as i16 as i32;
                format!("[{}..{}]", o, o + self.st.sub_range(u) as i32)
            }
            tc::LONG => format!("LONG {}", self.type_name(self.st.long_range_type(u))),
            tc::REAL => "REAL".into(),
            tc::RELATIVE => "RELATIVE".into(),
            tc::OPAQUE => "OPAQUE".into(),
            tc::ZONE => "ZONE".into(),
            tc::UNION | tc::SEQUENCE => "variant".into(),
            t => format!("type{t}"),
        }
    }

    /// The value of `n` bits at bit `bd` of `w`, with type `t`.
    pub fn value(&self, t: SEIndex, w: &[u16], bd: u32, n: u32, mem: MemRead, depth: u32) -> (String, Value) {
        let raw = get_bits(w, bd, n);
        let octal = || (crate::sword::world::oct(raw as u32), json!(raw));
        let named = self.id_name(t);
        let u = self.under(t);
        if u == 0 || n == 0 { return if n <= 32 { octal() } else { (format!("({n} bits)"), Value::Null) }; }
        match self.st.cons_tag(u) {
            tc::BASIC if self.st.basic_code(u) == 2 && n <= 16 => {
                let c = raw as u8;
                (if (32..127).contains(&c) { format!("'{}", c as char) } else { format!("{c:o}C") }, json!(raw))
            }
            tc::BASIC if self.st.basic_code(u) == 1 && n == 16 => { let v = raw as u16 as i16; (v.to_string(), json!(v)) }
            tc::SUBRANGE => {
                let o = self.st.sub_origin(u) as i16 as i64;
                let v = raw as i64 + o;
                if named.as_deref() == Some("BOOLEAN") || (o == 0 && self.st.sub_range(u) == 1 && named.as_deref() == Some("BOOL")) {
                    return ((raw != 0).to_string().to_uppercase(), json!(raw != 0));
                }
                (v.to_string(), json!(v))
            }
            tc::ENUMERATED => {
                let ctx = self.st.enum_value_ctx(u);
                let name = ctx_ids(self.st, ctx).into_iter().find(|&s| self.st.id_value(s) as u64 == raw).map(|s| self.st.ht_name(self.st.id_hash(s)));
                if named.as_deref() == Some("BOOLEAN") { return ((raw != 0).to_string().to_uppercase(), json!(raw != 0)); }
                match name { Some(nm) if !nm.is_empty() => (nm.clone(), json!(nm)), _ => octal() }
            }
            tc::REF => {
                if raw == 0 { return ("NIL".into(), Value::Null); }
                let referent = self.st.ref_type(u);
                if n == 16 && self.is_string(referent) {
                    if let Some(s) = self.string(self.mds | raw as u32, mem) { return (format!("{} ({:?})", crate::sword::world::oct(raw as u32), s), json!({"pointer": raw, "string": s})); }
                }
                (format!("^{}", crate::sword::world::oct(raw as u32)), json!({"pointer": raw}))
            }
            tc::LONG => {
                let r = self.under(self.st.long_range_type(u));
                // LONG values are stored low word first
                let lo = get_bits(w, bd, 16.min(n));
                let hi = if n > 16 { get_bits(w, bd + 16, n - 16) } else { 0 };
                let v = (hi << 16 | lo) as u32;
                if r != 0 && self.st.cons_tag(r) == tc::REF {
                    if v == 0 { return ("NIL".into(), Value::Null); }
                    if self.is_string(self.st.ref_type(r)) {
                        if let Some(s) = self.string(v, mem) { return (format!("{} ({:?})", crate::sword::world::oct(v), s), json!({"pointer": v, "string": s})); }
                    }
                    return (format!("^{}", crate::sword::world::oct(v)), json!({"pointer": v}));
                }
                let signed = r != 0 && self.st.cons_tag(r) == tc::BASIC && self.st.basic_code(r) == 1;
                if signed { (format!("{}", v as i32), json!(v as i32)) } else { (format!("{v}"), json!(v)) }
            }
            tc::REAL if n == 32 => {
                let lo = get_bits(w, bd, 16);
                let hi = get_bits(w, bd + 16, 16);
                let f = f32::from_bits((hi << 16 | lo) as u32);
                (format!("{f}"), json!(f))
            }
            tc::RECORD if depth < 3 => {
                let fields = ctx_vars(self.st, self.st.rec_field_ctx(u));
                if fields.is_empty() { return if n <= 32 { octal() } else { (format!("({n} bits)"), Value::Null) }; }
                let rec_bits = self.st.rec_length(u);
                let shift = if rec_bits < 16 && n >= rec_bits && rec_bits > 0 { n - rec_bits } else { 0 };
                let mut parts = Vec::new();
                let mut obj = serde_json::Map::new();
                for f in fields.iter().take(24) {
                    let fbd = bd + shift + f.ba.wd * 16 + f.ba.bd;
                    if fbd + f.bits > bd + n { continue; }
                    let (s, j) = self.value(f.typ, w, fbd, f.bits, mem, depth + 1);
                    parts.push(format!("{}: {s}", f.name));
                    obj.insert(f.name.clone(), j);
                }
                (format!("[{}]", parts.join(", ")), Value::Object(obj))
            }
            tc::ARRAY if depth < 3 => {
                let ct = self.st.arr_component_type(u);
                let packed = self.st.arr_packed(u);
                let cbits = self.elem_bits(ct, packed);
                if cbits == 0 || cbits > 64 { return (format!("({n} bits)"), Value::Null); }
                let count = n / cbits;
                let mut parts = Vec::new();
                let mut arr = Vec::new();
                for k in 0..count.min(16) {
                    let (s, j) = self.value(ct, w, bd + k * cbits, cbits, mem, depth + 1);
                    parts.push(s);
                    arr.push(j);
                }
                if count > 16 { parts.push(format!("... ({count} elements)")); }
                (format!("({})", parts.join(", ")), Value::Array(arr))
            }
            _ if n <= 32 => octal(),
            _ => {
                let words: Vec<String> = (0..n.div_ceil(16).min(8)).map(|k| crate::sword::world::oct(get_bits(w, bd + 16 * k, 16.min(n - 16 * k)) as u32)).collect();
                (format!("[{}]", words.join(" ")), json!(words))
            }
        }
    }

    fn elem_bits(&self, t: SEIndex, packed: bool) -> u32 {
        let u = self.under(t);
        if u == 0 { return 16; }
        let w = |b: u32| if packed && b <= 8 { if b <= 1 { 1 } else if b <= 2 { 2 } else if b <= 4 { 4 } else { 8 } } else { b.div_ceil(16) * 16 };
        match self.st.cons_tag(u) {
            tc::BASIC => w(16),
            tc::SUBRANGE => w(64 - (self.st.sub_range(u) as u64).leading_zeros().min(63)),
            tc::ENUMERATED => w(64 - (self.st.enum_n_values(u).saturating_sub(1) as u64).leading_zeros().min(63)),
            tc::LONG | tc::REAL => 32,
            tc::RECORD => w(self.st.rec_length(u)),
            tc::REF => 16,
            _ => 16,
        }
    }

    fn is_string(&self, t: SEIndex) -> bool {
        if self.id_name(t).as_deref() == Some("StringBody") { return true; }
        let u = self.under(t);
        u != 0 && self.st.cons_tag(u) == tc::RECORD && {
            let f = ctx_vars(self.st, self.st.rec_field_ctx(u));
            f.len() >= 3 && f[0].name == "length" && f[1].name == "maxlength" && f[2].name == "text"
        }
    }

    fn string(&self, va: u32, mem: MemRead) -> Option<String> {
        let len = mem(va)? as usize;
        let mut s = String::new();
        for k in 0..len.min(200).div_ceil(2) {
            let w = mem(va + 2 + k as u32)?;
            for c in w.to_be_bytes() { if s.len() < len.min(200) { s.push(if (32..127).contains(&c) { c as char } else { '?' }); } }
        }
        Some(s)
    }
}

fn ctx_ids(st: &SymTab, ctx: CTXIndex) -> Vec<SEIndex> {
    let mut v = Vec::new();
    if ctx == 0 || ctx as usize >= st.a.t[alloc::CTX].len() { return v; }
    let len = st.a.t[alloc::SE].len() as u32;
    let mut sei = st.ctx_se_list(ctx);
    while sei != 0 && sei + 5 <= len && v.len() < 5000 && !st.se_is_cons(sei) {
        v.push(sei);
        sei = match st.id_link_tag(sei) { link_tag::SEQUENTIAL => sei + 5, link_tag::LINKED => st.id_link(sei), _ => 0 };
    }
    v
}

// ------------------------------------------------------------- finding symbol files

pub struct SymPath {
    pub dirs: Vec<PathBuf>,
    files: HashMap<PathBuf, Option<Rc<Vec<u16>>>>,
    by_stamp: HashMap<[u16; 3], Option<Rc<ModSyms>>>,
    listing: Option<Vec<PathBuf>>,
}

impl SymPath {
    pub fn new(dirs: Vec<PathBuf>) -> SymPath { SymPath { dirs, files: HashMap::new(), by_stamp: HashMap::new(), listing: None } }

    fn file(&mut self, p: &Path) -> Option<Rc<Vec<u16>>> {
        self.files.entry(p.to_path_buf()).or_insert_with(|| std::fs::read(p).ok().map(|b| Rc::new(to_words(&b)))).clone()
    }

    /// All .bcd and .symbols files on the path (dirs, and files named directly).
    fn listing(&mut self) -> Vec<PathBuf> {
        if self.listing.is_none() {
            let mut v = Vec::new();
            for d in &self.dirs {
                if d.is_file() { v.push(d.clone()); continue; }
                let Ok(rd) = std::fs::read_dir(d) else { continue };
                let mut fs: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| {
                    let e = p.extension().and_then(|e| e.to_str()).unwrap_or("").to_ascii_lowercase();
                    e == "bcd" || e == "symbols"
                }).collect();
                fs.sort();
                v.extend(fs);
            }
            self.listing = Some(v);
        }
        self.listing.clone().unwrap()
    }

    /// Symbols for module `m` of loaded BCD `b`.
    pub fn for_module(&mut self, b: &Bcd, m: &Module) -> Option<Rc<ModSyms>> {
        let stamp = if m.file == FT_SELF || m.file == FT_NULL { b.version() } else { b.file(m.file)?.version };
        if let Some(s) = self.by_stamp.get(&stamp.0) { return s.clone(); }
        let mut want_names: Vec<String> = Vec::new();
        if let Some(sg) = b.segment(m.sseg) {
            if sg.file != FT_SELF && sg.file != FT_NULL { want_names.push(b.file_name(sg.file)); }
        }
        if m.file != FT_SELF && m.file != FT_NULL { want_names.push(b.file_name(m.file)); }
        want_names.push(b.name(m.name));
        let found = self.search(stamp, &want_names);
        self.by_stamp.insert(stamp.0, found.clone());
        found
    }

    fn search(&mut self, stamp: Stamp, names: &[String]) -> Option<Rc<ModSyms>> {
        let listing = self.listing();
        let stem = |p: &Path| p.file_stem().and_then(|s| s.to_str()).unwrap_or("").to_ascii_lowercase();
        let norm = |n: &str| n.trim_end_matches('.').to_ascii_lowercase().trim_end_matches(".bcd").trim_end_matches(".symbols").to_string();
        let wanted: Vec<String> = names.iter().map(|n| norm(n)).collect();
        // files with the right name first, then every file on the path
        let mut order: Vec<PathBuf> = listing.iter().filter(|p| wanted.contains(&stem(p))).cloned().collect();
        order.extend(listing.iter().filter(|p| !wanted.contains(&stem(p))).cloned());
        for p in order {
            let Some(words) = self.file(&p) else { continue };
            if let Some(off) = find_segment(&words, stamp) {
                match load_symtab(&words[off..]) {
                    Ok(st) => {
                        let names = entry_names(&st);
                        return Some(Rc::new(ModSyms { st, names, source: p.display().to_string() }));
                    }
                    Err(_) => continue,
                }
            }
        }
        None
    }
}

/// The word offset of the symbol segment for version `stamp` in a file.
pub fn find_segment(file: &[u16], stamp: Stamp) -> Option<usize> {
    (0..file.len()).step_by(WORDS_PER_PAGE).find(|&p| {
        file.get(p..p + 4).is_some_and(|h| KNOWN_VERSIONS.contains(&h[0]) && h[1..4] == stamp.0)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bits() {
        assert_eq!(get_bits(&[0x8000], 0, 1), 1);
        assert_eq!(get_bits(&[0x00F0, 0xF000], 8, 8), 0xF0);
        assert_eq!(get_bits(&[0x000F, 0xF000], 12, 8), 0xFF);
    }
}
