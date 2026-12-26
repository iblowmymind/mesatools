//! What the decompiler works from: one module's code, entry vector, links
//! and (when there are any) symbols, read from a BCD or from a listing that
//! `disassemble` wrote.

use crate::asm;
use crate::bcd::{Bcd, Stamp, Module, FT_NULL, FT_SELF};
use crate::disasm::{module_code, SymSource};
use crate::info::link_name;
use crate::mesac::copier::symtab_from_segment;
use crate::mesac::symtab::SymTab;
use crate::symbols::{SymbolTable, KNOWN_VERSIONS};
use crate::words::*;
use anyhow::{bail, Result};
use std::collections::{BTreeMap, HashMap};

/// A control link as the code names it: `EFCn` uses link n.
#[derive(Clone, Debug, Default)]
pub struct LinkRef {
    /// The interface or module it goes to ("Heap"), and the item in it.
    pub module: String,
    pub item: Option<u32>,
    /// It is one of the entries of a module, by the module's name.
    pub entry: bool,
    /// proc, signal, var or type
    pub kind: String,
}

impl Unit {
    /// Whether the XDE C compiler made this.
    pub fn is_c(&self) -> bool { self.source_file.ends_with(".c") }
    /// Whether the listing leaves out some of the `n` words of code from word `wd` on.
    pub fn hole(&self, wd: u32, n: u32) -> bool { let (a, b) = (wd as usize * 2, (wd + n) as usize * 2); self.holes.iter().any(|h| h.0 < b && a < h.1) }
    /// A procedure's name from a listing, or one made from its entry number.
    pub fn proc_name(&self, e: u32) -> String {
        match self.names.get(&(e as usize)) { Some(n) if !n.is_empty() && !n.starts_with('(') => n.clone(), _ => format!("Proc{e}") }
    }
    /// A control link's name that tells an interface's item from a module's.
pub fn link_key(&self, n: usize) -> String {
        match self.links.get(n) {
            Some(l) if l.item.is_some() => format!("{}{}", self.link_text(n), if l.entry { "." } else { "" }),
            // (one that isn't bound is another procedure in each module)
            _ => format!("{} link{n}", self.name),
        }
    }
    /// The item a control link goes to, by its number in the interface.
    pub fn link_text(&self, n: usize) -> String {
        match self.links.get(n) { Some(LinkRef { module, item: Some(i), .. }) => format!("{module}.item{i}"), Some(l) if !l.module.is_empty() => l.module.clone(), _ => format!("link{n}") }
    }
}

/// An interface the module exports: its name, and for each item the entry
/// of this module that implements it.
#[derive(Clone, Debug, Default)]
pub struct ExportRef { pub name: String }

pub struct Unit {
    pub name: String,
    /// The module's code from its code base on.
    pub code: Vec<u8>,
    /// The bytes of it that a listing leaves out, each stretch's start and end.
    pub holes: Vec<(usize, usize)>,
    /// Byte pcs of the procedures, by entry index.
    pub entries: Vec<usize>,
    /// Procedure names by entry index, where they are known without symbols.
    pub names: BTreeMap<usize, String>,
    pub links: Vec<LinkRef>,
    pub imports: Vec<String>,
    pub exports: Vec<ExportRef>,
    pub syms: Option<SymTab>,
    /// Where the code and the symbols came from, for the heading.
    pub source: String,
    pub sym_source: String,
    pub source_file: String,
    /// `@` of a global variable is a LONG POINTER (compiled without /o).
    pub long_globals: bool,
    /// Directories that may have the interfaces' BCDs.
    pub search: Vec<std::path::PathBuf>,
    /// The compiler it was made with, and the switches.
    pub compiler: u32,
    pub switches: Vec<(char, bool)>,
    /// Compiled from what was decompiled before: the names that come of
    /// decompiling are its own.
    pub again: bool,
    /// Other ways to write some procedures, by entry index (ways.rs).
    pub ways: std::cell::RefCell<HashMap<u32, super::ways::Way>>,
    /// Procedures that don't compile as they would be written, and why: their
    /// statements are given as comments.
    pub left: std::cell::RefCell<HashMap<u32, String>>,
    /// Those of them that go without the procedures declared in them.
    pub bare: std::cell::RefCell<std::collections::HashSet<u32>>,
    /// How many places a procedure had for the last of its ways.
    /// Whether its code checks that a value is in some range.
    pub checks: std::cell::Cell<bool>,
    /// The same, or that an index is.
    pub bounds: std::cell::Cell<bool>,
    pub places: std::cell::RefCell<HashMap<u32, u16>>,
    /// What writing it before has given, procedure by procedure.
    pub kept: std::cell::RefCell<super::emit::Kept>,
    /// What the modules of the same file say about each other's procedures.
    pub calls: std::rc::Rc<std::cell::RefCell<super::emit::Calls>>,
    /// What its own INLINE procedures do (own.rs).
    pub own: std::cell::RefCell<super::own::Own>,
    /// The LOCKS clause, once it has been looked for: the lock, and the name
    /// and type of what it is found with.
    pub lock: std::cell::RefCell<Option<Option<(String, String, String)>>>,
}

impl Unit {
    /// The characters of the StringBody at word `wd` of the code.
    pub fn string(&self, wd: usize) -> Option<Vec<u8>> {
        let w = |k: usize| Some((*self.code.get(k * 2)? as usize) << 8 | *self.code.get(k * 2 + 1)? as usize);
        let (len, max) = (w(wd)?, w(wd + 1)?);
        if len != max && (len + 1) & !1 != max { return None; }
        Some(self.code.get(wd * 2 + 4..wd * 2 + 4 + len)?.to_vec())
    }
}

/// `Heap[3] (proc)`, `Module.4 (proc)`, `NIL`: what `info::link_name` prints.
pub fn parse_link(s: &str) -> LinkRef {
    let s = s.trim();
    let (body, kind) = match s.rsplit_once(" (") { Some((b, k)) => (b.trim(), k.trim_end_matches(')').to_string()), None => (s, String::new()) };
    if let Some((m, i)) = body.strip_suffix(']').and_then(|b| b.split_once('[')) {
        return LinkRef { module: m.to_string(), item: i.trim().parse().ok(), entry: false, kind };
    }
    if let Some((m, i)) = body.rsplit_once('.') {
        if let Ok(i) = i.parse() { return LinkRef { module: m.to_string(), item: Some(i), entry: true, kind }; }
    }
    LinkRef { module: body.to_string(), item: None, entry: false, kind }
}

/// A symbol table in which every procedure has a name: one that is the first
/// value of a variable (`Filter: Token.FilterProcType ← {...}`) has none, and
/// gets one made from its entry number.
fn named(mut st: SymTab) -> SymTab {
    use crate::mesac::symtab::*;
    for b in crate::sword::syms::bodies(&st) {
        if b == ROOT_BTI || st.bb_kind(b) != body::CALLABLE || st.bb_inline(b) || st.bb_nesting(b) == body::CATCH || st.bb_id(b) != 0 || st.bb_entry_index(b) == 0 { continue; }
        st.ssw = st.a.top(crate::mesac::alloc::SS);
        let hti = st.enter_string(format!("Proc{}", st.bb_entry_index(b)).as_bytes());
        let id = st.make_ctx_se(hti, CTX_NULL);
        let t = st.bb_io_type(b);
        st.set_id_type(id, t);
        st.set_id_constant(id, true);
        st.set_id_immutable(id, true);
        st.set_se_mark3(id, true);
        st.set_se_mark4(id, true);
        st.set_bb_id(b, id);
        // (one of the module's own is declared with what the module declares)
        let main = st.bb_local_ctx(ROOT_BTI);
        if st.bb_nesting(b) == body::OUTER && main != CTX_NULL {
            let first = st.ctx_se_list(main);
            st.set_se_link(id, first);
            st.set_ctx_se_list(main, id);
        }
    }
    st
}

/// The words of module `m`'s symbol segment: its own, one of the same
/// version in the file, or one from the --symbols files.
fn symbols_for(b: &Bcd, m: &Module, syms: &[SymSource]) -> Option<(SymTab, String)> {
    let stamp = if m.file == FT_SELF || m.file == FT_NULL { Some(b.version()) } else { b.file(m.file).map(|f| f.version) };
    let own = || -> Option<&[u16]> {
        let sg = b.segment(m.sseg)?;
        b.segment_words(&sg)?;
        b.file.get((sg.base as usize).checked_sub(1)? * WORDS_PER_PAGE..)
    };
    if let Some(w) = own() {
        if let Some(st) = open(w) { return Some((st, "its own symbols".into())); }
    }
    if let Some(stamp) = stamp {
        if let Some(st) = crate::sword::syms::find_segment(&b.file, stamp).and_then(|p| open(&b.file[p..])) {
            return Some((st, "symbols in the same file".into()));
        }
        for s in syms {
            if let Some(st) = crate::sword::syms::find_segment(&s.words, stamp).and_then(|p| open(&s.words[p..])) {
                return Some((st, format!("symbols from {}", base_name(&s.name))));
            }
        }
    }
    symbols_by_name(&b.name(m.name), syms)
}

/// The symbols of a module called `name` in the --symbols files, whatever its version.
fn symbols_by_name(name: &str, syms: &[SymSource]) -> Option<(SymTab, String)> {
    for s in syms {
        let Some(sb) = &s.bcd else { continue };
        for sm in sb.modules() {
            if !sb.name(sm.name).eq_ignore_ascii_case(name) { continue; }
            let Some(sg) = sb.segment(sm.sseg) else { continue };
            if sb.segment_words(&sg).is_none() { continue; }
            if let Some(st) = sb.file.get((sg.base as usize - 1) * WORDS_PER_PAGE..).and_then(open) {
                return Some((st, format!("symbols from {}", base_name(&s.name))));
            }
        }
    }
    None
}

fn base_name(p: &str) -> String { p.rsplit(['/', '\\']).next().unwrap_or(p).to_string() }

/// Read a symbol segment, if it is one and its tables hold together.
/// The symbols of the interface in `file`, if it is one of `dirs` in the
/// version that `stamp` says.
pub fn interface(dirs: &[std::path::PathBuf], file: &str, stamp: Stamp) -> Option<SymTab> {
    let file = file.rsplit(['>', '/']).next()?.split('.').next()?.to_string();
    dirs.iter().find_map(|d| {
        let exact = d.join(format!("{file}.bcd"));
        let path = if exact.exists() { exact } else { std::fs::read_dir(d).ok()?.flatten().map(|e| e.path()).find(|p| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("bcd")) && p.file_stem().is_some_and(|s| s.to_string_lossy().eq_ignore_ascii_case(&file)))? };
        let b = Bcd::parse(&to_words(&std::fs::read(path).ok()?)).ok()?;
        if b.version() != stamp { return None; }
        let m = b.modules().into_iter().next()?;
        symbols_for(&b, &m, &[]).map(|s| s.0)
    })
}

fn open(seg: &[u16]) -> Option<SymTab> {
    if !KNOWN_VERSIONS.contains(seg.first()?) { return None; }
    SymbolTable::parse(seg).ok()?;
    Some(symtab_from_segment(seg))
}

/// The modules of a BCD (those named `want`, if given).  A module whose
/// code can't be read comes back as the reason.
pub fn from_bcd(b: &Bcd, file: &str, syms: &[SymSource], want: Option<&str>) -> Vec<(String, Result<Unit>)> {
    let mut v = Vec::new();
    for m in b.modules() {
        let name = b.name(m.name);
        if want.is_some_and(|w| !w.eq_ignore_ascii_case(&name)) { continue; }
        v.push((name.clone(), module_unit(b, &m, file, syms)));
    }
    v
}

/// Procedures that the entry vector doesn't have come after those it has.
fn undeclared(entries: &mut Vec<usize>, names: &mut BTreeMap<usize, String>, more: Vec<usize>) {
    for pc in more { names.insert(entries.len(), format!("ProcAt{pc:x}")); entries.push(pc); }
}

fn module_unit(b: &Bcd, m: &Module, file: &str, syms: &[SymSource]) -> Result<Unit> {
    let name = b.name(m.name);
    let (syms, sym_source) = match symbols_for(b, m, syms) { Some((s, n)) => (Some(named(s)), n), None => (None, "no symbols".into()) };
    if b.definitions() { bail!("{name} is a DEFINITIONS module: it has no code to decompile") }
    let mc = module_code(b, m)?;
    let nbytes = (mc.seg.len() - mc.base.min(mc.seg.len())) * 2;
    let len = if mc.length == 0 || mc.length > nbytes { nbytes } else { mc.length };
    let code = bytes_from(mc.seg, mc.base * 2, len);
    let raw = b.links(m.links);
    let links = raw.iter().rev().map(|l| parse_link(&link_name(b, *l))).collect();
    let gfi = b.module_gfi(m.off);
    let mut exports: Vec<ExportRef> = Vec::new();
    for e in b.exports() {
        if b.n_modules() > 1 && !e.links.iter().any(|l| l.gfi() == gfi && !l.is_null()) { continue; }
        exports.push(ExportRef { name: b.name(e.name) });
    }
    let source_file = b.file(b.source_file()).map(|f| b.name(f.name)).unwrap_or_default();
    let (mut entries, mut names) = (b.entries(m.entries).iter().map(|&p| p as usize).collect::<Vec<_>>(), BTreeMap::new());
    if syms.is_none() { let more = crate::disasm::undeclared(&code, &entries, true); undeclared(&mut entries, &mut names, more); }
    Ok(Unit {
        name, code, holes: vec![], links, syms, sym_source, exports,
        entries,
        names,
        imports: b.imports().iter().map(|i| b.name(i.name)).collect(),
        source: base_name(file),
        source_file,
        long_globals: m.flags & 0x0008 != 0,
        search: vec![],
        again: false,
        ways: Default::default(), own: Default::default(), calls: Default::default(), lock: Default::default(), places: Default::default(), checks: Default::default(), bounds: Default::default(), left: Default::default(), bare: Default::default(), kept: Default::default(),
        compiler: (b.creator().0[2] as u32) << 16 | b.creator().0[1] as u32,
        switches: { let f = m.flag_names(); vec![('b', f.contains(&"boundsChecks")), ('n', f.contains(&"nilChecks")), ('j', f.contains(&"crossJumped")), ('s', !f.contains(&"initial")), ('o', m.flags & 0x0008 == 0)] },
    })
}

/// The modules of a `disassemble` listing.  It holds the code, the links
/// and the procedure names, but no types or variable names; `syms` can add them.
pub fn from_listing(text: &str, file: &str, syms: &[SymSource], want: Option<&str>, octal: bool) -> Result<Vec<(String, Result<Unit>)>> {
    let mods = asm::parse_listing(text, file, octal)?;
    if mods.is_empty() { bail!("{file} has no module code: it is not a BCD, nor a listing written by `disassemble`") }
    let lines: Vec<&str> = text.lines().collect();
    let mut v = Vec::new();
    for (i, m) in mods.iter().enumerate() {
        if want.is_some_and(|w| !w.eq_ignore_ascii_case(&m.name)) { continue; }
        let end = mods.get(i + 1).map_or(lines.len(), |n| n.lineno.saturating_sub(2));
        let mut code = vec![0u8; m.length.unwrap_or(0)];
        for l in &m.lines {
            if code.len() < l.pc + l.bytes.len() { code.resize(l.pc + l.bytes.len(), 0); }
            code[l.pc..l.pc + l.bytes.len()].copy_from_slice(&l.bytes);
        }
        let mut told: Vec<(usize, usize)> = m.lines.iter().map(|l| (l.pc, l.pc + l.bytes.len())).collect();
        told.sort_unstable();
        told.push((code.len(), code.len()));
        let (mut holes, mut to) = (vec![], 0);
        for (a, b) in told { if a > to { holes.push((to, a)); } to = to.max(b); }
        let (mut entries, mut names, mut links) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
        let (mut in_links, mut more) = (false, Vec::new());
        for l in &lines[m.lineno.min(lines.len())..end.max(m.lineno).min(lines.len())] {
            let t = l.trim();
            if t.starts_with("-- links") { in_links = true; continue; }
            if in_links {
                let link = t.strip_prefix("--").and_then(|r| r.split_once(':')).filter(|(k, _)| k.trim().parse::<usize>().is_ok());
                match link { Some((_, n)) => { links.push(parse_link(n)); continue }, None => in_links = false }
            }
            // entry 2: Insert   (fsi 1)   (pc 0xe)
            // procedure 0x746   (fsi 3)   (pc 0x746): one that the entry vector doesn't have
            if let Some(pc) = t.strip_prefix("procedure 0x").and_then(|r| usize::from_str_radix(r.split(' ').next()?, 16).ok()) { more.push(pc); continue; }
            let Some((k, rest)) = t.strip_prefix("entry ").and_then(|r| r.split_once(": ")) else { continue };
            let Ok(k) = k.parse::<usize>() else { continue };
            let name = rest.split_whitespace().next().unwrap_or("").to_string();
            let pc = rest.rsplit_once("(pc 0x").and_then(|(_, p)| usize::from_str_radix(p.trim_end_matches(')'), 16).ok());
            if let Some(pc) = pc { entries.insert(k, pc); names.insert(k, name); }
        }
        let n = entries.keys().next_back().map_or(0, |k| k + 1);
        let mut imports: Vec<String> = Vec::new();
        for l in &links { if l.item.is_some() && !imports.contains(&l.module) { imports.push(l.module.clone()); } }
        let (st, sym_source) = match symbols_by_name(&m.name, syms) { Some((s, n)) => (Some(named(s)), n), None => (None, "no symbols".into()) };
        let mut entries: Vec<usize> = (0..n).map(|k| entries.get(&k).copied().unwrap_or(0)).collect();
        if st.is_none() { undeclared(&mut entries, &mut names, more); }
        v.push((m.name.clone(), Ok(Unit {
            name: m.name.clone(), code, holes, links, imports, syms: st, sym_source,
            entries,
            names,
            exports: Vec::new(),
            source: base_name(file),
            source_file: String::new(),
            long_globals: false,
            search: vec![],
            again: false,
            ways: Default::default(), own: Default::default(), calls: Default::default(), lock: Default::default(), places: Default::default(), checks: Default::default(), bounds: Default::default(), left: Default::default(), bare: Default::default(), kept: Default::default(),
            compiler: 0,
            switches: vec![],
        })));
    }
    Ok(v)
}
