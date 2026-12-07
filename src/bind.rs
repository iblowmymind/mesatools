//! `mesatools bind`: the Binder.  Links module BCDs into a configuration
//! BCD as a C/Mesa `.config` describes.
//!
//! This is a port of the Mesa 14 Binder (AMesa/14.0/Binder), pass by pass:
//!
//! - BcdScan and BcdParse/BcdTreeBuild: scanner and parser.  The LALR
//!   tables are replaced by recursive descent that builds the same trees
//!   (with the same single-element-list and LINKS/EXPORTS ALL rules).
//! - BcdSEBuild: semantic entries (symbol table and contexts).
//! - BcdLoad: loading the component BCDs into the binder's tables.
//! - BcdBind: assigning imports and relocating link fragments.
//! - BcdWrite: building and writing the output BCD, copying code (and
//!   symbols) into it.
//! - BcdUtilities and BcdTab: the shared table and string-table routines.
//!
//! Tables are kept as word arrays indexed by word offset, exactly as the
//! Binder's Alloc tables are, so the output has the same layout, order and
//! string-table offsets as the original.

use crate::words::*;
use anyhow::{bail, Context, Result};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

const NULL: u16 = 0xFFFF;
const FT_SELF: u16 = 0xFFFE;
const VERSION_ID: u16 = 6103;
const GFT_VERSION_ID: u16 = 6104; // BcdDefsExtras.GFTVersionID
const HEADER_WORDS: usize = 48;
const CT_WORDS: u16 = 4;
const MT_WORDS: u16 = 12;
const IMP_WORDS: u16 = 4;
const EXP_WORDS: u16 = 3;
const SG_WORDS: u16 = 3;
const FT_WORDS: u16 = 4;
const NT_WORDS: u16 = 3;
const TYP_WORDS: u16 = 4;
const TM_WORDS: u16 = 5;
const ALIGNMENT: u16 = 4;

pub type Stamp = [u16; 3];
const NULL_VERSION: Stamp = [0, 0, 0];

// ---------------------------------------------------------------------------
// String table (BcdTab)

/// A packed string table: a StringBody whose text is a series of
/// (length byte, characters).  A name (NameRecord) is the byte offset of a
/// string's first character, so its length byte is at `name - 1`.
#[derive(Clone)]
pub struct Ss { text: Vec<u8>, names: Vec<u16> }

impl Ss {
    fn new() -> Ss {
        let mut s = Ss { text: Vec::new(), names: Vec::new() };
        s.enter(b"");
        s
    }
    fn get(&self, n: u16) -> &[u8] {
        let i = n as usize - 1;
        let l = self.text[i] as usize;
        &self.text[i + 1..i + 1 + l]
    }
    /// Lookup goes down a hash chain from the newest entry.
    fn find(&self, s: &[u8]) -> Option<u16> { self.names.iter().rev().copied().find(|&n| self.get(n) == s) }
    fn find_equivalent(&self, s: &[u8]) -> Option<u16> {
        self.names.iter().rev().copied().find(|&n| self.get(n).eq_ignore_ascii_case(s))
    }
    fn enter(&mut self, s: &[u8]) -> u16 {
        if let Some(n) = self.find(s) { return n; }
        let n = self.text.len() as u16 + 1;
        self.text.push(s.len() as u8);
        self.text.extend_from_slice(s);
        self.names.push(n);
        n
    }
    fn words(&self) -> Vec<u16> { self.words_over(None) }
    /// The table's words.  BcdTab.Reset reuses the old table's storage, so
    /// the pad byte of an odd-length table is whatever the old table had there.
    fn words_over(&self, old: Option<&Ss>) -> Vec<u16> {
        let len = self.text.len();
        let max = len + (len & 1);
        let mut b = self.text.clone();
        if max > len { b.push(old.and_then(|o| o.text.get(len).copied()).unwrap_or(0)); }

        let mut w = vec![len as u16, max as u16];
        w.extend(to_words(&b));
        w
    }
    fn str(&self, n: u16) -> String { String::from_utf8_lossy(self.get(n)).into_owned() }
}

// ---------------------------------------------------------------------------
// Scanner (BcdScan)

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Id(Vec<u8>), Str(Vec<u8>), P(u8),
    Directory, From, Pack, Configuration, Config, Imports, Exports, Control,
    Begin, End, Plus, Then, Links, Code, Frame, All, Eof,
    /// A scan error; reported only if the parser gets this far (the
    /// Binder scans on demand, so text after the final '.' is never read).
    Bad(String),
}

fn keyword(s: &[u8]) -> Option<Tok> {
    Some(match s {
        b"DIRECTORY" => Tok::Directory, b"FROM" => Tok::From, b"PACK" => Tok::Pack,
        b"CONFIGURATION" => Tok::Configuration, b"CONFIG" => Tok::Config,
        b"IMPORTS" => Tok::Imports, b"EXPORTS" => Tok::Exports, b"CONTROL" => Tok::Control,
        b"BEGIN" => Tok::Begin, b"END" => Tok::End, b"PLUS" => Tok::Plus, b"THEN" => Tok::Then,
        b"LINKS" => Tok::Links, b"CODE" => Tok::Code, b"FRAME" => Tok::Frame, b"ALL" => Tok::All,
        _ => return None,
    })
}

fn scan(src: &[u8]) -> Result<Vec<(Tok, usize)>> {
    let mut out = Vec::new();
    let mut i = 0;
    let at = |i: usize| -> u8 { src.get(i).copied().unwrap_or(0) };
    loop {
        // white space, control characters, ^Z trailers (Bravo formatting)
        while i < src.len() && src[i] <= b' ' {
            if src[i] == 0x1A {
                while i < src.len() && src[i] != b'\r' && src[i] != b'\n' { i += 1; }
            } else { i += 1; }
        }
        if i >= src.len() { out.push((Tok::Eof, i)); return Ok(out); }
        let start = i;
        let c = src[i];
        match c {
            b'a'..=b'z' | b'A'..=b'Z' => {
                while i < src.len() && src[i].is_ascii_alphanumeric() { i += 1; }
                let s = &src[start..i];
                let t = if s.iter().all(|c| c.is_ascii_uppercase()) { keyword(s) } else { None };
                out.push((t.unwrap_or_else(|| Tok::Id(s.to_vec())), start));
            }
            b',' | b';' | b':' | b'_' | b'=' | b'.' | b'[' | b']' | b'{' | b'}' => { out.push((Tok::P(c), start)); i += 1; }
            0xAC => { out.push((Tok::P(b'_'), start)); i += 1; } // left arrow
            b'"' => {
                let mut s = Vec::new();
                i += 1;
                loop {
                    if i >= src.len() { out.push((Tok::Bad(format!("unterminated string at byte {start}")), start)); out.push((Tok::Eof, i)); return Ok(out); }
                    if src[i] == b'"' {
                        if at(i + 1) == b'"' { s.push(b'"'); i += 2; continue; }
                        i += 1;
                        break;
                    }
                    s.push(src[i]);
                    i += 1;
                }
                out.push((Tok::Str(s), start));
            }
            b'-' if at(i + 1) == b'-' => {
                // comment: to the end of the line or the next "--"
                i += 2;
                let mut prev = 0u8;
                while i < src.len() {
                    let ch = src[i];
                    i += 1;
                    if ch == b'\r' || ch == b'\n' { break; }
                    if ch == b'-' && prev == b'-' { break; }
                    prev = if ch == b'-' && prev != b'-' { b'-' } else { 0 };
                }
            }
            b'<' if at(i + 1) == b'<' => { i = skip_brocket_comment(src, i + 2)?; }
            0xAB => { i = skip_brocket_comment(src, i + 1)?; }
            _ => { out.push((Tok::Bad(format!("invalid character {:?} at byte {start}", c as char)), start)); out.push((Tok::Eof, start)); return Ok(out); }
        }
    }
}

fn skip_brocket_comment(src: &[u8], mut i: usize) -> Result<usize> {
    #[derive(PartialEq)]
    enum S { Plain, Left, Right }
    let mut state = S::Plain;
    let mut nest = 1;
    while i < src.len() {
        let c = src[i];
        i += 1;
        match c {
            b'>' => if state == S::Right { state = S::Plain; nest -= 1; if nest == 0 { return Ok(i); } } else { state = S::Right },
            b'<' => if state == S::Left { state = S::Plain; nest += 1 } else { state = S::Left },
            0xAB => { state = S::Plain; nest += 1; }
            0xBB => { state = S::Plain; nest -= 1; if nest == 0 { return Ok(i); } }
            _ => state = S::Plain,
        }
    }
    Ok(i)
}

// ---------------------------------------------------------------------------
// Trees (BcdTree)

#[derive(Clone, Copy, Debug, PartialEq)]
enum Tl { Null, Hash(u16), Sym(usize), Sub(usize) }

#[derive(Clone, Copy, Debug, PartialEq)]
enum Nn { List, Item, Config, Assign, Plus, Then, Module, Source }

#[derive(Clone, Debug)]
struct Node { name: Nn, son: Vec<Tl>, attr1: bool, attr2: bool, attr3: bool }

#[derive(Clone, Copy, Debug, PartialEq)]
enum LinkLoc { Frame = 0, Code = 1, DontCare = 2 }

// ---------------------------------------------------------------------------
// Parser (BcdParse + BcdTreeBuild)

struct Parser<'a> {
    toks: Vec<(Tok, usize)>,
    p: usize,
    b: &'a mut Binder,
    links: LinkLoc,
    exports_all: bool,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &Tok { &self.toks[self.p].0 }
    fn peek2(&self) -> &Tok { &self.toks[(self.p + 1).min(self.toks.len() - 1)].0 }
    fn next(&mut self) -> Tok { let t = self.toks[self.p].0.clone(); if self.p + 1 < self.toks.len() { self.p += 1; } t }
    fn err<T>(&self, what: &str) -> Result<T> {
        if let Tok::Bad(m) = &self.toks[self.p].0 { bail!("{m}"); }
        bail!("syntax error at byte {}: expected {what}, found {:?}", self.toks[self.p].1, self.toks[self.p].0)
    }
    fn expect_p(&mut self, c: u8) -> Result<()> {
        if *self.peek() == Tok::P(c) { self.next(); Ok(()) } else { self.err(&format!("'{}'", c as char)) }
    }
    fn is_p(&self, c: u8) -> bool { *self.peek() == Tok::P(c) }
    fn id(&mut self) -> Result<u16> {
        match self.next() {
            Tok::Id(s) => Ok(self.b.ss.enter(&s)),
            _ => { self.p -= 1; self.err("an identifier") }
        }
    }
    fn node(&mut self, name: Nn, son: Vec<Tl>) -> Tl {
        self.b.tree.push(Node { name, son, attr1: false, attr2: false, attr3: false });
        Tl::Sub(self.b.tree.len() - 1)
    }
    fn list(&mut self, v: Vec<Tl>) -> Tl {
        match v.len() { 0 => Tl::Null, 1 => v[0], _ => self.node(Nn::List, v) }
    }
    fn set_link_attributes(&mut self, t: Tl) {
        if let Tl::Sub(n) = t {
            let (a1, a3) = match self.links { LinkLoc::DontCare => (false, false), LinkLoc::Frame => (false, true), LinkLoc::Code => (true, false) };
            self.b.tree[n].attr1 = a1;
            self.b.tree[n].attr3 = a3;
        }
    }

    fn source(&mut self) -> Result<Tl> {
        // directory
        let dir = if *self.peek() == Tok::Directory {
            self.next();
            let mut v = Vec::new();
            loop {
                let id = self.id()?;
                self.expect_p(b':')?;
                if *self.peek() != Tok::From { return self.err("FROM"); }
                self.next();
                let s = match self.next() { Tok::Str(s) => s, _ => { self.p -= 1; return self.err("a string"); } };
                let file = self.b.ss.enter(&s);
                let it = self.node(Nn::Item, vec![Tl::Hash(id), Tl::Hash(file)]);
                v.push(it);
                if self.is_p(b',') { self.next(); } else { break; }
            }
            self.expect_p(b';')?;
            self.list(v)
        } else { Tl::Null };
        // packing
        let pack = if *self.peek() == Tok::Pack {
            let mut packs = Vec::new();
            while *self.peek() == Tok::Pack {
                self.next();
                let ids = self.idlist()?;
                let l = self.list(ids);
                packs.push(l);
                self.expect_p(b';')?;
            }
            self.list(packs)
        } else { Tl::Null };
        // init
        self.links = LinkLoc::DontCare;
        self.exports_all = false;
        let id = self.id()?;
        self.expect_p(b':')?;
        let cfg = self.config(id)?;
        self.expect_p(b'.')?;
        // The LALR parser reads one token past the final '.', and the
        // scanner enters an identifier or string into the string table.
        match self.peek().clone() {
            Tok::Id(s) | Tok::Str(s) => { self.b.ss.enter(&s); }
            _ => {}
        }
        Ok(self.node(Nn::Source, vec![dir, pack, cfg]))
    }

    fn idlist(&mut self) -> Result<Vec<Tl>> {
        let mut v = vec![Tl::Hash(self.id()?)];
        while self.is_p(b',') { self.next(); v.push(Tl::Hash(self.id()?)); }
        Ok(v)
    }

    fn item(&mut self) -> Result<Tl> {
        let a = self.id()?;
        let b = if self.is_p(b':') { self.next(); Tl::Hash(self.id()?) } else { Tl::Null };
        Ok(self.node(Nn::Item, vec![Tl::Hash(a), b]))
    }

    fn itemlist(&mut self) -> Result<Vec<Tl>> {
        let mut v = vec![self.item()?];
        while self.is_p(b',') { self.next(); v.push(self.item()?); }
        Ok(v)
    }

    /// links ::= | LINKS : CODE | LINKS : FRAME.  Sets `links`, returns the
    /// value to restore.
    fn links_clause(&mut self) -> Result<LinkLoc> {
        let old = self.links;
        if *self.peek() == Tok::Links {
            self.next();
            self.expect_p(b':')?;
            match self.next() {
                Tok::Code => self.links = LinkLoc::Code,
                Tok::Frame => self.links = LinkLoc::Frame,
                _ => { self.p -= 1; return self.err("CODE or FRAME"); }
            }
        }
        Ok(old)
    }

    /// After `id :` -- config ::= id : CONFIG[URATION] links imports exports control = body
    fn config(&mut self, id: u16) -> Result<Tl> {
        match self.next() {
            Tok::Config | Tok::Configuration => {}
            _ => { self.p -= 1; return self.err("CONFIGURATION"); }
        }
        let saved_links = self.links_clause()?;
        let imports = if *self.peek() == Tok::Imports { self.next(); let v = self.itemlist()?; self.list(v) } else { Tl::Null };
        let (exports, saved_all) = if *self.peek() == Tok::Exports {
            self.next();
            let saved = self.exports_all;
            self.exports_all = false;
            let mut v = Vec::new();
            loop {
                if *self.peek() == Tok::All { self.next(); self.exports_all = true; } else { v.push(self.item()?); }
                if self.is_p(b',') { self.next(); } else { break; }
            }
            (self.list(v), saved)
        } else { (Tl::Null, self.exports_all) };
        let control = if *self.peek() == Tok::Control { self.next(); let v = self.idlist()?; self.list(v) } else { Tl::Null };
        self.expect_p(b'=')?;
        let body = self.body()?;
        let t = self.node(Nn::Config, vec![imports, exports, control, Tl::Hash(id), body]);
        if let Tl::Sub(n) = t { self.b.tree[n].attr2 = self.exports_all; }
        self.links = saved_links;
        self.exports_all = saved_all;
        Ok(t)
    }

    fn body(&mut self) -> Result<Tl> {
        let close = match self.next() {
            Tok::Begin => Tok::End,
            Tok::P(b'{') => Tok::P(b'}'),
            _ => { self.p -= 1; return self.err("BEGIN or '{'"); }
        };
        let mut v = Vec::new();
        loop {
            while self.is_p(b';') { self.next(); }
            if *self.peek() == close { self.next(); break; }
            v.push(self.statement()?);
            if !self.is_p(b';') {
                if *self.peek() == close { self.next(); break; }
                return self.err("';' or the end of the body");
            }
        }
        Ok(self.list(v))
    }

    /// module ::= item [ ] links | item [ idlist ] links, after `item`.
    fn module_rest(&mut self, item: Tl, bracketed: bool) -> Result<Tl> {
        let params = if bracketed {
            self.expect_p(b'[')?;
            let p = if self.is_p(b']') { Tl::Null } else { let v = self.idlist()?; self.list(v) };
            self.expect_p(b']')?;
            p
        } else { Tl::Null };
        let saved = self.links_clause()?;
        self.set_link_attributes(item);
        let m = self.node(Nn::Module, vec![item, params]);
        self.set_link_attributes(m);
        self.links = saved;
        Ok(m)
    }

    fn statement(&mut self) -> Result<Tl> {
        if self.is_p(b'[') {
            self.next();
            let v = self.itemlist()?;
            self.expect_p(b']')?;
            let lhs = self.list(v);
            self.expect_p(b'_')?;
            return self.assign_rhs(lhs);
        }
        // a nested configuration?
        if matches!(self.peek(), Tok::Id(_)) && *self.peek2() == Tok::P(b':')
            && matches!(self.toks.get(self.p + 2).map(|t| &t.0), Some(Tok::Config) | Some(Tok::Configuration)) {
            let id = self.id()?;
            self.next();
            return self.config(id);
        }
        let item = self.item()?;
        if self.is_p(b'_') { self.next(); return self.assign_rhs(item); }
        let br = self.is_p(b'[');
        self.module_rest(item, br)
    }

    fn assign_rhs(&mut self, lhs: Tl) -> Result<Tl> {
        let id = self.id()?;
        let rhs = if self.is_p(b':') {
            self.next();
            let b = self.id()?;
            let item = self.node(Nn::Item, vec![Tl::Hash(id), Tl::Hash(b)]);
            self.module_rest(item, true)?
        } else if self.is_p(b'[') {
            let item = self.node(Nn::Item, vec![Tl::Hash(id), Tl::Null]);
            self.module_rest(item, true)?
        } else {
            let mut t = Tl::Hash(id);
            loop {
                let op = match self.peek() { Tok::Then => Nn::Then, Tok::Plus => Nn::Plus, _ => break };
                self.next();
                let r = Tl::Hash(self.id()?);
                t = self.node(op, vec![t, r]);
            }
            t
        };
        Ok(self.node(Nn::Assign, vec![lhs, rhs]))
    }
}

// ---------------------------------------------------------------------------
// Semantic entries (BcdSymbols)

#[derive(Clone, Copy, Debug, PartialEq)]
enum Map { Unknown, Config(u16), Module(u16), Interface(u16) }

#[derive(Clone, Copy, Debug, PartialEq)]
enum Ptr { File(u16), Instance(Option<usize>) }

#[derive(Clone, Copy, Debug, PartialEq)]
enum Body { Unknown, External { map: Map, ptr: Ptr }, Local { info: usize, context: usize, map: Map } }

#[derive(Clone, Debug)]
struct St {
    filename: bool, assigned: bool, imported: bool, exported: bool,
    hti: u16, impi: u16, impgfi: u16, body: Body,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum RelType { Outer, Inner, File }

#[derive(Clone, Debug)]
struct Rel {
    typ: RelType,
    firstgfi: u16, originalfirstdummy: u16, dummygfi: u16, lastgfi: u16,
    import: u16, module: u16, config: u16, import_limit: u16,
    context: Option<usize>, parentcx: Option<usize>,
    parameters: Tl,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Portable { Interface(u16), Module(u16), Unknown(u16) }

#[derive(Clone, Copy, PartialEq)]
enum Assigner { Verify, Normal, Assigned }

#[derive(Clone, Copy, PartialEq)]
enum Op { Plus, Then }

/// Table selectors.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Tb { Ct, Mt, Imp, Exp, En, Sg, Ft, Nt, Typ, Tm, Sp, Fp, Lf, At, Ap }
const NTB: usize = 15;
/// (offset, limit) word pair of each table in a BCD header.
fn header_pair(t: Tb) -> usize {
    match t {
        Tb::Ct => 18, Tb::Mt => 20, Tb::Imp => 22, Tb::Exp => 24, Tb::En => 26, Tb::Sg => 28,
        Tb::Ft => 30, Tb::Sp => 32, Tb::Nt => 34, Tb::Typ => 36, Tb::Tm => 38, Tb::Fp => 40,
        Tb::Lf => 42, Tb::At => 44, Tb::Ap => 46,
    }
}
const ALL_TB: [Tb; NTB] = [Tb::Ct, Tb::Mt, Tb::Imp, Tb::Exp, Tb::En, Tb::Sg, Tb::Ft, Tb::Nt, Tb::Typ, Tb::Tm, Tb::Sp, Tb::Fp, Tb::Lf, Tb::At, Tb::Ap];

/// A component BCD read from disk.
struct Loaded {
    w: Vec<u16>,
    off: [usize; NTB],
    lim: [u16; NTB],
    ss_off: usize,
}

impl Loaded {
    fn parse(w: Vec<u16>) -> Result<Loaded> {
        if w.len() < HEADER_WORDS { bail!("too short for a BCD"); }
        let mut off = [0; NTB];
        let mut lim = [0; NTB];
        for t in ALL_TB {
            let p = header_pair(t);
            off[t as usize] = w[p] as usize;
            lim[t as usize] = w[p + 1];
        }
        let ss_off = w[16] as usize;
        let need = off.iter().zip(lim.iter()).map(|(o, l)| o + *l as usize).max().unwrap_or(0).max(ss_off + w[17] as usize);
        if need > w.len() { bail!("tables run past the end of the file"); }
        Ok(Loaded { w, off, lim, ss_off })
    }
    fn get(&self, t: Tb, i: u16) -> u16 { self.w.get(self.off[t as usize] + i as usize).copied().unwrap_or(0) }
    fn name(&self, n: u16) -> Vec<u8> {
        let base = (self.ss_off + 2) * 2;
        let i = n as usize - 1;
        let l = byte_at(&self.w, base + i) as usize;
        bytes_from(&self.w, base + i + 1, l)
    }
    fn header(&self, i: usize) -> u16 { self.w[i] }
}

/// The BCD tables kept by BcdWrite.Initialize when it resets the binder's
/// export, import, file, name and string tables.
struct Saved { exp: Vec<u16>, imp: Vec<u16>, ft: Vec<u16>, nt: Vec<u16>, ss: Ss, sg: Option<Vec<u16>> }

/// What `bcd` points at: the binder's own tables, the BCD being loaded,
/// or (while writing) the saved tables.
#[derive(Clone, Copy, PartialEq)]
enum Src { Local, File, Saved }

/// Options and version stamps (BcdControl's BinderData).
pub struct Options {
    pub search: Vec<PathBuf>,
    pub copy_code: bool,
    pub copy_symbols: bool,
    /// Copy symbols into the output BCD itself (switch /a without a symbols file).
    pub copy_all: bool,
    pub code_name: Option<String>,
    pub symbol_name: Option<String>,
    pub bcd_name: String,
    pub source_name: String,
    pub source_version: Stamp,
    pub binder_version: Stamp,
    /// [net, host] of the output version stamp
    pub net: u8,
    pub host: u8,
    /// create time of the output file (Mesa seconds)
    pub time: u32,
    /// command-line `id: file` pairs, entered as DIRECTORY items
    pub args: Vec<(String, String)>,
}

pub struct Output {
    /// The output BCD (and copied code/symbols when they go into it).
    pub bcd: Vec<u16>,
    /// Separate code and symbol files, when named.
    pub code_file: Option<(String, Vec<u16>)>,
    pub symbol_file: Option<(String, Vec<u16>)>,
    pub log: String,
    pub errors: usize,
    pub warnings: usize,
    pub n_modules: u16,
    pub n_configs: u16,
    pub n_pages: u16,
}

struct Binder {
    opts: Options,
    ss: Ss,
    tree: Vec<Node>,
    st: Vec<St>,
    cx: Vec<Vec<usize>>,
    t: [Vec<u16>; NTB],
    // BcdUtilities
    next_gfi: u16,
    next_dummy_gfi: u16,
    // control data
    output_fti: u16,
    type_exported: bool,
    n_modules: u16,
    log: String,
    errors: usize,
    warnings: usize,
    file_cache: HashMap<PathBuf, Vec<(String, PathBuf)>>,
    // SEBuild
    current_ctx: usize,
    directory_ctx: usize,
    // Load
    bcd: Option<Loaded>,
    bcd_fti: u16,
    file_map: Vec<u16>,
    cur_cx: Option<usize>,
    load_cx: Option<usize>,
    load_tree: Option<usize>,
    load_expi: u16,
    pack_sti: Option<usize>,
    current_cti: u16,
    current_op: Op,
    current_parms: Tl,
    exports_all: bool,
    any_type_exporting: bool,
    process_exports: Assigner,
    lhs: Tl,
    current_item_links: LinkLoc,
    next_local_gfi: u16,
    rels: Vec<Rel>,
    rel: usize,
    // Bind
    final_first_dummy: u16,
    gf_map: Vec<(GfLink, u16)>,
    rel_map: Vec<u16>,
    // Write
    saved: Option<Saved>,
}

#[derive(Clone, Copy, PartialEq)]
enum GfLink { Gfi(u16), Import(u16) }

fn link_gfi(w0: u16) -> u16 { w0 & 0x3FFF }
fn link_tag(w0: u16) -> u16 { w0 >> 14 }
const TAG_PROC: u16 = 0;
const TAG_SIGNAL: u16 = 1;
const TAG_VAR: u16 = 2;
const TAG_TYPE: u16 = 3;

impl Binder {
    // ----- table access -----------------------------------------------------

    fn tb(&mut self, t: Tb) -> &mut Vec<u16> { &mut self.t[t as usize] }
    fn tget(&self, t: Tb, i: u16) -> u16 { self.t[t as usize][i as usize] }
    fn tset(&mut self, t: Tb, i: u16, v: u16) { self.t[t as usize][i as usize] = v; }
    fn size(&self, t: Tb) -> u16 { self.t[t as usize].len() as u16 }
    fn words(&mut self, t: Tb, n: u16) -> u16 {
        let v = self.tb(t);
        let at = v.len();
        v.resize(at + n as usize, 0);
        at as u16
    }

    /// Word `k` of record `i` of table `t` in `src`.
    fn rd(&self, src: Src, t: Tb, i: u16) -> u16 {
        match src {
            Src::Local => self.tget(t, i),
            Src::File => self.bcd.as_ref().unwrap().get(t, i),
            Src::Saved => {
                let s = self.saved.as_ref().unwrap();
                match t {
                    Tb::Exp => s.exp[i as usize],
                    Tb::Imp => s.imp[i as usize],
                    Tb::Ft => s.ft[i as usize],
                    Tb::Nt => s.nt[i as usize],
                    Tb::Sg if s.sg.is_some() => s.sg.as_ref().unwrap()[i as usize],
                    _ => self.tget(t, i),
                }
            }
        }
    }
    fn rd_range(&self, src: Src, t: Tb, i: u16, n: u16) -> Vec<u16> { (0..n).map(|k| self.rd(src, t, i + k)).collect() }
    fn limit(&self, src: Src, t: Tb) -> u16 {
        match src {
            Src::File => self.bcd.as_ref().unwrap().lim[t as usize],
            Src::Local => self.size(t),
            Src::Saved => {
                let s = self.saved.as_ref().unwrap();
                match t {
                    Tb::Exp => s.exp.len() as u16, Tb::Imp => s.imp.len() as u16,
                    Tb::Ft => s.ft.len() as u16, Tb::Nt => s.nt.len() as u16,
                    Tb::Sg if s.sg.is_some() => s.sg.as_ref().unwrap().len() as u16,
                    _ => self.size(t),
                }
            }
        }
    }
    fn src_name(&self, src: Src, n: u16) -> Vec<u8> {
        match src {
            Src::Local => self.ss.get(n).to_vec(),
            Src::File => self.bcd.as_ref().unwrap().name(n),
            Src::Saved => self.saved.as_ref().unwrap().ss.get(n).to_vec(),
        }
    }
    /// The `bcd` of BcdLoad: the file being loaded, or the binder's own tables.
    fn cur(&self) -> Src { if self.bcd.is_some() { Src::File } else { Src::Local } }

    fn error(&mut self, s: String) { self.log.push_str(&format!("Error: {s}\n")); self.errors += 1; }
    fn warning(&mut self, s: String) { self.log.push_str(&format!("Warning: {s}\n")); self.warnings += 1; }

    fn hti_name(&self, h: u16) -> String { self.ss.str(h) }
    fn sti_name(&self, s: usize) -> String { self.ss.str(self.st[s].hti) }

    // ----- tree operations --------------------------------------------------

    fn list_items(&self, t: Tl) -> Vec<Tl> {
        match t {
            Tl::Null => vec![],
            Tl::Sub(n) if self.tree[n].name == Nn::List => self.tree[n].son.clone(),
            _ => vec![t],
        }
    }
    fn list_length(&self, t: Tl) -> u16 { self.list_items(t).len() as u16 }
    fn update_list(&mut self, t: Tl, f: &mut dyn FnMut(&mut Binder, Tl) -> Result<Tl>) -> Result<Tl> {
        match t {
            Tl::Null => Ok(Tl::Null),
            Tl::Sub(n) if self.tree[n].name == Nn::List => {
                for k in 0..self.tree[n].son.len() {
                    let s = self.tree[n].son[k];
                    let v = f(self, s)?;
                    self.tree[n].son[k] = v;
                }
                Ok(t)
            }
            _ => f(self, t),
        }
    }
    fn node_of(&self, t: Tl) -> Result<usize> { match t { Tl::Sub(n) => Ok(n), _ => bail!("internal error: expected a tree node, found {t:?}") } }

    // ----- BcdUtilities -----------------------------------------------------

    fn get_gfi(&mut self, n: u16) -> u16 { let g = self.next_gfi; self.next_gfi += n; g }
    fn get_dummy_gfi(&mut self, n: u16) -> u16 { let g = self.next_dummy_gfi; self.next_dummy_gfi += n; g }
    fn new_context(&mut self) -> usize { self.cx.push(Vec::new()); self.cx.len() - 1 }
    fn new_semantic_entry(&mut self, hti: u16) -> usize {
        self.st.push(St { filename: false, assigned: false, imported: false, exported: false, hti, impi: NULL, impgfi: 0, body: Body::Unknown });
        self.st.len() - 1
    }
    fn map_name(&mut self, src: Src, n: u16) -> u16 { let s = self.src_name(src, n); self.ss.enter(&s) }
    fn map_equivalent_name(&mut self, src: Src, n: u16) -> u16 {
        let s = self.src_name(src, n);
        self.ss.find(&s).or_else(|| self.ss.find_equivalent(&s)).unwrap_or_else(|| self.ss.enter(&s))
    }
    fn ft_version(&self, fti: u16) -> Stamp { [self.tget(Tb::Ft, fti + 1), self.tget(Tb::Ft, fti + 2), self.tget(Tb::Ft, fti + 3)] }
    fn set_ft_version(&mut self, fti: u16, v: Stamp) { for k in 0..3 { self.tset(Tb::Ft, fti + 1 + k, v[k as usize]); } }
    fn insert_file(&mut self, name: u16, version: Stamp) -> u16 {
        let mut mismatched = None;
        let mut fti = 0;
        while fti < self.size(Tb::Ft) {
            if self.tget(Tb::Ft, fti) == name {
                let v = self.ft_version(fti);
                if v == NULL_VERSION { self.set_ft_version(fti, version); return fti; }
                if v == version || version == NULL_VERSION { return fti; }
                mismatched = Some(v);
            }
            fti += FT_WORDS;
        }
        let fti = self.words(Tb::Ft, FT_WORDS);
        self.tset(Tb::Ft, fti, name);
        self.set_ft_version(fti, version);
        if let Some(other) = mismatched {
            let n = self.ss.str(name);
            self.warning(format!("{n} is referenced in two versions: {} and {}", stamp_text(version), stamp_text(other)));
        }
        fti
    }
    fn merge_file(&mut self, src: Src, old: u16) -> u16 {
        if old == FT_SELF || old == NULL { return old; }
        let fname = self.rd(src, Tb::Ft, old);
        let name = self.map_equivalent_name(src, fname);
        let v = [self.rd(src, Tb::Ft, old + 1), self.rd(src, Tb::Ft, old + 2), self.rd(src, Tb::Ft, old + 3)];
        self.insert_file(name, v)
    }
    fn enter_file(&mut self, name: &str) -> u16 {
        let mut s = name.as_bytes().to_vec();
        if s.last() == Some(&b'.') { s.pop(); }
        if s.len() > 4 && s[s.len() - 4..].eq_ignore_ascii_case(b".bcd") { s.truncate(s.len() - 4); }
        let n = self.ss.find(&s).or_else(|| self.ss.find_equivalent(&s)).unwrap_or_else(|| self.ss.enter(&s));
        self.insert_file(n, NULL_VERSION)
    }
    fn set_file_version(&mut self, fti: u16, v: Stamp) {
        let old = self.ft_version(fti);
        if old == NULL_VERSION { self.set_ft_version(fti, v); }
        else if old != v {
            let n = self.ss.str(self.tget(Tb::Ft, fti));
            self.warning(format!("{n} is referenced in two versions: {} and {}", stamp_text(v), stamp_text(old)));
        }
    }
    fn eq_versions(&self, a: u16, b: u16) -> bool { a == b || (a < FT_SELF && b < FT_SELF && self.ft_version(a) == self.ft_version(b)) }

    fn create_instance_name(&mut self, hti: u16, kind: u16, index: u16) {
        let nti = self.words(Tb::Nt, NT_WORDS);
        self.tset(Tb::Nt, nti, hti);
        self.tset(Tb::Nt, nti + 1, kind);
        self.tset(Tb::Nt, nti + 2, index);
    }
    fn instance_name(&self, kind: u16, index: u16) -> u16 {
        let mut nti = 0;
        while nti < self.size(Tb::Nt) {
            if self.tget(Tb::Nt, nti + 1) == kind && self.tget(Tb::Nt, nti + 2) == index { return self.tget(Tb::Nt, nti); }
            nti += NT_WORDS;
        }
        1 // NullName
    }
    fn copy_instance_name(&mut self, src: Src, kind: u16, old: u16, new: u16) {
        let nti = self.words(Tb::Nt, NT_WORDS);
        let lim = self.limit(src, Tb::Nt);
        let mut o = 0;
        while o < lim {
            if self.rd(src, Tb::Nt, o + 1) == kind && self.rd(src, Tb::Nt, o + 2) == old {
                let n = self.rd(src, Tb::Nt, o);
                let name = self.map_name(src, n);
                self.tset(Tb::Nt, nti, name);
                self.tset(Tb::Nt, nti + 1, kind);
                self.tset(Tb::Nt, nti + 2, new);
                return;
            }
            o += NT_WORDS;
        }
    }

    fn enter_config(&mut self, src: Src, old: u16, name: u16) -> u16 {
        let n = self.rd(src, Tb::Ct, old + 3) & 0x7FFF;
        let size = CT_WORDS + 2 * n;
        let rec = self.rd_range(src, Tb::Ct, old, size);
        let cti = self.words(Tb::Ct, size);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Ct, cti + k as u16, *w); }
        let nm = self.map_name(src, rec[0]);
        self.tset(Tb::Ct, cti, nm);
        if name != 0 {
            self.tset(Tb::Ct, cti + 3, self.tget(Tb::Ct, cti + 3) | 0x8000);
            self.create_instance_name(name, 0, cti);
        } else if rec[3] & 0x8000 != 0 {
            self.copy_instance_name(src, 0, old, cti);
        }
        cti
    }
    fn enter_module(&mut self, src: Src, old: u16, name: u16) -> Result<u16> {
        let rec = self.rd_range(src, Tb::Mt, old, MT_WORDS);
        let mti = self.words(Tb::Mt, MT_WORDS);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Mt, mti + k as u16, *w); }
        let nm = self.map_name(src, rec[0]);
        self.tset(Tb::Mt, mti, nm);
        if name != 0 {
            self.tset(Tb::Mt, mti + 8, self.tget(Tb::Mt, mti + 8) | 0x2000);
            self.create_instance_name(name, 1, mti);
        } else if rec[8] & 0x2000 != 0 {
            self.copy_instance_name(src, 1, old, mti);
        }
        if rec[11] != NULL { bail!("module {} has atoms, which the Binder does not support", self.ss.str(nm)); }
        let en = if rec[10] == NULL { NULL } else {
            let n = self.rd(src, Tb::En, rec[10]);
            let r = self.rd_range(src, Tb::En, rec[10], 1 + n);
            let e = self.words(Tb::En, 1 + n);
            for (k, w) in r.iter().enumerate() { self.tset(Tb::En, e + k as u16, *w); }
            e
        };
        self.tset(Tb::Mt, mti + 10, en);
        let lf = if rec[7] == NULL { NULL } else {
            let n = self.rd(src, Tb::Lf, rec[7]);
            let r = self.rd_range(src, Tb::Lf, rec[7], 1 + 2 * n);
            let l = self.words(Tb::Lf, 1 + 2 * n);
            for (k, w) in r.iter().enumerate() { self.tset(Tb::Lf, l + k as u16, *w); }
            l
        };
        self.tset(Tb::Mt, mti + 7, lf);
        Ok(mti)
    }
    fn enter_segment(&mut self, seg: [u16; 3]) -> u16 {
        let mut sgi = 0;
        while sgi < self.size(Tb::Sg) {
            if (0..3).all(|k| self.tget(Tb::Sg, sgi + k) == seg[k as usize]) { return sgi; }
            sgi += SG_WORDS;
        }
        let sgi = self.words(Tb::Sg, SG_WORDS);
        for k in 0..3 { self.tset(Tb::Sg, sgi + k, seg[k as usize]); }
        sgi
    }
    fn enter_import(&mut self, src: Src, old: u16, copy_name: bool) -> u16 {
        let rec = self.rd_range(src, Tb::Imp, old, IMP_WORDS);
        let iti = self.words(Tb::Imp, IMP_WORDS);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Imp, iti + k as u16, *w); }
        let nm = self.map_name(src, rec[0]);
        self.tset(Tb::Imp, iti, nm);
        // namedInstance is the word's last field, so it fills bits 1-15
        if copy_name && rec[1] & 0x7FFF != 0 { self.copy_instance_name(src, 2, old, iti); }
        else { self.tset(Tb::Imp, iti + 1, rec[1] & 0x8000); }
        iti
    }
    fn exp_size(&self, src: Src, e: u16) -> u16 { self.rd(src, Tb::Exp, e + 1) >> 8 }
    fn enter_export(&mut self, src: Src, old: u16, copy_name: bool) -> u16 {
        let size = self.exp_size(src, old);
        let rec = self.rd_range(src, Tb::Exp, old, EXP_WORDS);
        let eti = self.words(Tb::Exp, EXP_WORDS + 2 * size);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Exp, eti + k as u16, *w); }
        let nm = self.map_name(src, rec[0]);
        self.tset(Tb::Exp, eti, nm);
        if copy_name && rec[1] & 0x0040 != 0 { self.copy_instance_name(src, 3, old, eti); }
        else { self.tset(Tb::Exp, eti + 1, rec[1] & !0x0040); }
        eti
    }
    fn enter_type(&mut self, src: Src, old: u16) -> u16 {
        let rec = self.rd_range(src, Tb::Typ, old, TYP_WORDS);
        let mut typi = 0;
        while typi < self.size(Tb::Typ) {
            if (0..TYP_WORDS).all(|k| self.tget(Tb::Typ, typi + k) == rec[k as usize]) { return typi; }
            typi += TYP_WORDS;
        }
        let typi = self.words(Tb::Typ, TYP_WORDS);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Typ, typi + k as u16, *w); }
        typi
    }
    fn enter_type_map(&mut self, src: Src, old: u16) -> u16 {
        let rec = self.rd_range(src, Tb::Tm, old, TM_WORDS);
        let mut tmi = 0;
        while tmi < self.size(Tb::Tm) {
            if self.tget(Tb::Tm, tmi + 3) == rec[3] && (0..3).all(|k| self.tget(Tb::Tm, tmi + k) == rec[k as usize]) { return tmi; }
            tmi += TM_WORDS;
        }
        let tmi = self.words(Tb::Tm, TM_WORDS);
        for k in 0..4 { self.tset(Tb::Tm, tmi + k, rec[k as usize]); }
        self.tset(Tb::Tm, tmi + 4, NULL);
        tmi
    }
    fn enter_space(&mut self, src: Src, old: u16) -> u16 {
        let n = self.rd(src, Tb::Sp, old + 2);
        let size = 3 + 2 * n;
        let rec = self.rd_range(src, Tb::Sp, old, size);
        let spi = self.words(Tb::Sp, size);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Sp, spi + k as u16, *w); }
        for i in 0..n {
            let nm = self.map_name(src, rec[3 + 2 * i as usize]);
            self.tset(Tb::Sp, spi + 3 + 2 * i, nm);
        }
        spi
    }
    fn enter_frame_pack(&mut self, src: Src, old: u16) -> u16 {
        let n = self.rd(src, Tb::Fp, old + 1);
        let size = 2 + n;
        let rec = self.rd_range(src, Tb::Fp, old, size);
        let fpi = self.words(Tb::Fp, size);
        for (k, w) in rec.iter().enumerate() { self.tset(Tb::Fp, fpi + k as u16, *w); }
        let nm = self.map_name(src, rec[0]);
        self.tset(Tb::Fp, fpi, nm);
        fpi
    }

    // ----- BcdSEBuild -------------------------------------------------------

    fn semantic_entry(&mut self, tl: Tl) -> Result<Tl> {
        match tl {
            Tl::Sym(_) => Ok(tl),
            Tl::Hash(h) => {
                if let Some(&s) = self.cx[self.current_ctx].iter().find(|&&s| self.st[s].hti == h) { return Ok(Tl::Sym(s)); }
                let dir = self.cx[self.directory_ctx].iter().copied().find(|&s| self.st[s].hti == h);
                let sti = self.new_semantic_entry(h);
                let c = self.current_ctx;
                self.cx[c].push(sti);
                if let Some(d) = dir { self.st[sti] = self.st[d].clone(); }
                Ok(Tl::Sym(sti))
            }
            _ => bail!("internal error in BuildSemanticEntries"),
        }
    }
    fn sym(t: Tl) -> usize { match t { Tl::Sym(s) => s, _ => usize::MAX } }

    fn build_semantic_entries(&mut self, root: Tl) -> Result<()> {
        let node = self.node_of(root)?;
        self.directory_ctx = self.new_context();
        self.current_ctx = self.directory_ctx;
        for (lhs, rhs) in self.opts.args.clone() {
            let h = self.ss.enter(lhs.as_bytes());
            if self.cx[self.directory_ctx].iter().any(|&s| self.st[s].hti == h) { continue; }
            let sti = self.new_semantic_entry(h);
            let d = self.directory_ctx;
            self.cx[d].push(sti);
            let fti = self.enter_file(&rhs);
            self.st[sti].body = Body::External { map: Map::Unknown, ptr: Ptr::File(fti) };
        }
        let s1 = self.tree[node].son[0];
        let v = self.update_list(s1, &mut |b, t| b.dir_item(t))?;
        self.tree[node].son[0] = v;
        self.current_ctx = self.new_context();
        let s2 = self.tree[node].son[1];
        let v = self.update_list(s2, &mut |b, t| b.pack_id(t))?;
        self.tree[node].son[1] = v;
        self.current_ctx = self.new_context();
        let s3 = self.tree[node].son[2];
        let v = self.stmt(s3)?;
        self.tree[node].son[2] = v;
        // EnterFileNames
        for sti in 0..self.st.len() {
            if let Body::External { ptr: Ptr::File(NULL), map } = self.st[sti].body {
                let fti = self.add_file(self.st[sti].hti);
                self.st[sti].body = Body::External { ptr: Ptr::File(fti), map };
            }
        }
        Ok(())
    }
    fn add_file(&mut self, hti: u16) -> u16 {
        let mut fti = 0;
        while fti < self.size(Tb::Ft) {
            if self.tget(Tb::Ft, fti) == hti { return fti; }
            fti += FT_WORDS;
        }
        let fti = self.words(Tb::Ft, FT_WORDS);
        self.tset(Tb::Ft, fti, hti);
        fti
    }
    fn dir_item(&mut self, t: Tl) -> Result<Tl> {
        let n = self.node_of(t)?;
        let lhs = self.tree[n].son[0];
        let Tl::Hash(h) = lhs else { bail!("internal error: DIRECTORY item") };
        if self.cx[self.directory_ctx].iter().any(|&s| self.st[s].hti == h) { return Ok(t); }
        let sti = Self::sym(self.semantic_entry(lhs)?);
        let Tl::Hash(f) = self.tree[n].son[1] else { bail!("internal error: DIRECTORY item") };
        let fname = self.ss.str(f);
        let fti = self.enter_file(&fname);
        self.st[sti].body = Body::External { map: Map::Unknown, ptr: Ptr::File(fti) };
        Ok(t)
    }
    fn pack_id(&mut self, t: Tl) -> Result<Tl> {
        match t {
            Tl::Hash(_) => self.semantic_entry(t),
            Tl::Sub(_) => self.update_list(t, &mut |b, t| b.pack_id(t)),
            _ => bail!("internal error: PACK"),
        }
    }
    fn stmt(&mut self, t: Tl) -> Result<Tl> {
        match t {
            Tl::Hash(_) | Tl::Sym(_) => self.item_se(t),
            Tl::Sub(n) => match self.tree[n].name {
                Nn::List => self.update_list(t, &mut |b, t| b.stmt(t)),
                Nn::Item => self.item_se(t),
                Nn::Config => self.config_se(n),
                Nn::Assign => {
                    let s1 = self.tree[n].son[0];
                    let v = self.update_list(s1, &mut |b, t| b.assign_item(t))?;
                    self.tree[n].son[0] = v;
                    let s2 = self.tree[n].son[1];
                    let v = self.expression(s2)?;
                    self.tree[n].son[1] = v;
                    Ok(t)
                }
                Nn::Plus | Nn::Then => self.expression(t),
                Nn::Module => self.module_se(n),
                Nn::Source => bail!("internal error: nested source"),
            },
            Tl::Null => Ok(t),
        }
    }
    fn item_se(&mut self, t: Tl) -> Result<Tl> {
        let (v, s1, s2) = self.process_item(t)?;
        self.set_filename(s2.unwrap_or(s1));
        Ok(v)
    }
    fn process_item(&mut self, t: Tl) -> Result<(Tl, usize, Option<usize>)> {
        match t {
            Tl::Sym(s) => Ok((t, s, None)),
            Tl::Hash(_) => { let s = self.semantic_entry(t)?; Ok((s, Self::sym(s), None)) }
            Tl::Sub(n) => {
                let a = self.semantic_entry(self.tree[n].son[0])?;
                self.tree[n].son[0] = a;
                let st1 = Self::sym(a);
                let mut st2 = None;
                if self.tree[n].son[1] != Tl::Null {
                    self.st[st1].filename = false;
                    let b = self.semantic_entry(self.tree[n].son[1])?;
                    self.tree[n].son[1] = b;
                    st2 = Some(Self::sym(b));
                    self.st[st1].body = Body::External { ptr: Ptr::Instance(st2), map: Map::Unknown };
                }
                Ok((t, st1, st2))
            }
            Tl::Null => bail!("internal error: empty item"),
        }
    }
    fn set_filename(&mut self, sti: usize) {
        if !self.st[sti].filename && self.st[sti].body == Body::Unknown {
            self.st[sti].filename = true;
            self.st[sti].body = Body::External { ptr: Ptr::File(NULL), map: Map::Unknown };
        }
    }
    fn config_se(&mut self, node: usize) -> Result<Tl> {
        let save_cx = self.current_ctx;
        // EnterConfig
        let s4 = self.semantic_entry(self.tree[node].son[3])?;
        self.tree[node].son[3] = s4;
        let sti = Self::sym(s4);
        self.st[sti].filename = false;
        self.current_ctx = self.new_context();
        if self.st[sti].body == Body::Unknown {
            self.st[sti].body = Body::Local { info: node, context: self.current_ctx, map: Map::Unknown };
        } else {
            bail!("{} is already declared (a configuration's name must be new)", self.sti_name(sti));
        }
        let s = self.tree[node].son[0];
        let v = self.update_list(s, &mut |b, t| { let (v, s1, _) = b.process_item(t)?; b.st[s1].imported = true; Ok(v) })?;
        self.tree[node].son[0] = v;
        let s = self.tree[node].son[1];
        let v = self.update_list(s, &mut |b, t| { let (v, s1, _) = b.process_item(t)?; b.st[s1].exported = true; Ok(v) })?;
        self.tree[node].son[1] = v;
        let s = self.tree[node].son[2];
        let v = self.update_list(s, &mut |b, t| b.semantic_entry(t))?;
        self.tree[node].son[2] = v;
        let s = self.tree[node].son[4];
        let v = self.update_list(s, &mut |b, t| b.stmt(t))?;
        self.tree[node].son[4] = v;
        self.current_ctx = save_cx;
        Ok(Tl::Sub(node))
    }
    fn assign_item(&mut self, t: Tl) -> Result<Tl> {
        let (v, st1, st2) = self.process_item(t)?;
        self.st[st1].assigned = true;
        if self.st[st1].filename {
            self.st[st1].filename = false;
            self.st[st1].body = Body::External { ptr: Ptr::Instance(st2), map: Map::Unknown };
        }
        if let Some(s2) = st2 {
            self.st[s2].assigned = true;
            self.st[s2].filename = false;
            match self.st[s2].body {
                Body::External { ptr: Ptr::File(_), .. } => {}
                Body::External { map, .. } => {
                    let h = self.st[s2].hti;
                    let dir = self.cx[self.directory_ctx].iter().copied().find(|&d| self.st[d].hti == h);
                    if let Some(d) = dir { self.st[st1] = self.st[d].clone(); }
                    else { self.st[s2].body = Body::External { ptr: Ptr::Instance(None), map }; }
                }
                _ => self.st[s2].body = Body::External { ptr: Ptr::Instance(None), map: Map::Unknown },
            }
        }
        Ok(v)
    }
    fn expression(&mut self, t: Tl) -> Result<Tl> {
        match t {
            Tl::Sym(_) | Tl::Hash(_) => Ok(self.process_item(t)?.0),
            Tl::Sub(n) => match self.tree[n].name {
                Nn::Item => Ok(self.process_item(t)?.0),
                Nn::Module => self.module_se(n),
                Nn::Plus | Nn::Then => {
                    let a = self.expression(self.tree[n].son[0])?;
                    self.tree[n].son[0] = a;
                    let b = self.expression(self.tree[n].son[1])?;
                    self.tree[n].son[1] = b;
                    Ok(t)
                }
                _ => bail!("internal error: expression"),
            },
            Tl::Null => bail!("internal error: expression"),
        }
    }
    fn module_se(&mut self, node: usize) -> Result<Tl> {
        let a = self.item_se(self.tree[node].son[0])?;
        self.tree[node].son[0] = a;
        let s = self.tree[node].son[1];
        let v = self.update_list(s, &mut |b, t| match t { Tl::Sym(_) => Ok(t), Tl::Hash(_) => b.semantic_entry(t), _ => bail!("internal error: module parameter") })?;
        self.tree[node].son[1] = v;
        Ok(Tl::Sub(node))
    }

    // ----- BcdLoad ----------------------------------------------------------

    fn find_sti(&self, t: Tl) -> Option<usize> {
        match t {
            Tl::Null => None,
            Tl::Sym(s) => Some(s),
            Tl::Sub(n) => self.find_sti(self.tree[n].son[0]),
            Tl::Hash(_) => None,
        }
    }
    fn context_for_tree(&self, t: Tl) -> Result<usize> {
        match t { Tl::Sym(s) => match self.st[s].body { Body::Local { context, .. } => Ok(context), _ => bail!("internal error: ContextForTree") }, _ => bail!("internal error: ContextForTree") }
    }

    fn load_root(&mut self, root: Tl) -> Result<()> {
        self.any_type_exporting = false;
        self.current_cti = NULL;
        self.current_op = Op::Plus;
        self.current_parms = Tl::Null;
        self.process_exports = Assigner::Verify;
        self.load_expi = NULL;
        self.load_tree = None;
        self.load_cx = None;
        self.exports_all = false;
        let node = self.node_of(root)?;
        self.pack_sti = self.find_sti(self.tree[node].son[1]);
        let cfg = self.node_of(self.tree[node].son[2])?;
        self.load_local_config(cfg, RelType::Outer, 0)?;
        self.type_exported = self.any_type_exporting;
        Ok(())
    }

    fn load_local_config(&mut self, node: usize, level: RelType, name: u16) -> Result<Map> {
        let save_cx = self.cur_cx;
        let save_cti = self.current_cti;
        let save_exports_all = self.exports_all;
        let save_lhs = self.lhs;
        let save_assigner = self.process_exports;
        let first_import = self.size(Tb::Imp);
        let n_controls = self.list_length(self.tree[node].son[2]);
        self.lhs = Tl::Null;
        self.process_exports = Assigner::Normal;
        self.cur_cx = Some(self.context_for_tree(self.tree[node].son[3])?);
        let new_cti = self.words(Tb::Ct, CT_WORDS + 2 * n_controls);
        self.current_cti = new_cti;
        let nm = match self.tree[node].son[3] { Tl::Sym(s) => self.st[s].hti, _ => 1 };
        self.tset(Tb::Ct, new_cti, nm);
        let mut w3 = n_controls & 0x7FFF;
        if name != 0 { w3 |= 0x8000; self.create_instance_name(name, 0, new_cti); }
        self.tset(Tb::Ct, new_cti + 1, FT_SELF);
        self.tset(Tb::Ct, new_cti + 2, save_cti);
        self.tset(Tb::Ct, new_cti + 3, w3);
        self.allocate_relocations(level);
        let local_rel = self.rel;
        self.rels[local_rel].parentcx = save_cx;
        let body = self.tree[node].son[4];
        self.body_walk(body)?;
        let controls = self.list_items(self.tree[node].son[2]);
        for (i, c) in controls.iter().enumerate() {
            let (k, idx) = self.control_for_tree_link(*c)?;
            self.tset(Tb::Ct, new_cti + CT_WORDS + 2 * i as u16, k);
            self.tset(Tb::Ct, new_cti + CT_WORDS + 2 * i as u16 + 1, idx);
        }
        self.lhs = save_lhs;
        self.process_exports = save_assigner;
        self.load_tree = Some(node);
        self.load_cx = self.cur_cx;
        self.cur_cx = save_cx;
        self.exports_all = self.tree[node].attr2;
        self.run_process_exports()?;
        self.cur_cx = self.load_cx;
        self.rels[local_rel].import = self.size(Tb::Imp);
        self.rels[local_rel].dummygfi = self.get_dummy_gfi(0);
        self.process_local_imports(first_import)?;
        self.rels[local_rel].import_limit = self.size(Tb::Imp);
        self.load_tree = None;
        self.load_cx = None;
        self.exports_all = save_exports_all;
        self.current_cti = save_cti;
        self.cur_cx = save_cx;
        Ok(Map::Config(new_cti))
    }

    fn body_walk(&mut self, t: Tl) -> Result<()> {
        match t {
            Tl::Sym(s) => self.load_sti(s, 0),
            Tl::Sub(n) => match self.tree[n].name {
                Nn::List => { for s in self.tree[n].son.clone() { self.body_walk(s)?; } Ok(()) }
                Nn::Item => self.load_item(t),
                Nn::Config => Ok(()),
                Nn::Assign => self.load_assign(t),
                Nn::Module => { self.current_parms = self.tree[n].son[1]; self.load_item(self.tree[n].son[0]) }
                _ => bail!("internal error: BodyWalk"),
            },
            Tl::Null => Ok(()),
            Tl::Hash(_) => bail!("internal error: BodyWalk"),
        }
    }

    fn control_for_tree_link(&mut self, t: Tl) -> Result<(u16, u16)> {
        let Tl::Sym(s) = t else { bail!("internal error: CONTROL") };
        let r = match self.st[s].body {
            Body::External { map: Map::Module(m), .. } => Some((1, m)),
            Body::External { map: Map::Config(c), .. } => Some((0, c)),
            Body::External { map: Map::Interface(e), .. } if e != NULL && self.tget(Tb::Exp, e + 1) & 0x80 == 0 => {
                let gfi = link_gfi(self.tget(Tb::Exp, e + 3));
                Some((1, (gfi - 1) * MT_WORDS))
            }
            Body::Local { map: Map::Config(c), .. } => Some((0, c)),
            _ => None,
        };
        match r {
            Some(x) => Ok(x),
            None => { let n = self.sti_name(s); self.error(format!("{n} is not valid as a CONTROL")); Ok((1, NULL)) }
        }
    }

    fn load_sti(&mut self, sti: usize, name: u16) -> Result<()> {
        match self.st[sti].body {
            Body::External { ptr: Ptr::File(_), .. } => {
                let m = self.load(sti, sti, name)?;
                if let Body::External { ref mut map, .. } = self.st[sti].body { *map = m; }
            }
            Body::External { ptr: Ptr::Instance(p), .. } => {
                let m = match p { Some(p) => self.load(p, sti, name)?, None => { self.not_loadable(sti); Map::Unknown } };
                if let Body::External { ref mut map, .. } = self.st[sti].body { *map = m; }
            }
            Body::Local { info, .. } => {
                let m = self.load_local_config(info, RelType::Inner, name)?;
                if let Body::Local { ref mut map, .. } = self.st[sti].body { *map = m; }
            }
            Body::Unknown => self.not_loadable(sti),
        }
        Ok(())
    }
    fn not_loadable(&mut self, sti: usize) {
        let n = self.sti_name(sti);
        self.error(format!("{n} is not loadable (probably needs \"[]\")"));
    }
    fn file_for_sti(&self, sti: Option<usize>) -> u16 {
        let Some(s) = sti else { return NULL };
        match self.st[s].body {
            Body::Unknown => NULL,
            Body::External { ptr: Ptr::File(f), .. } => f,
            Body::External { ptr: Ptr::Instance(p), .. } => self.file_for_sti(p),
            Body::Local { .. } => NULL,
        }
    }
    fn file_for_portable(&mut self, p: Portable) -> u16 {
        let src = self.cur();
        match p {
            Portable::Interface(e) => { let f = self.rd(src, Tb::Exp, e + 2); self.map_file(f) }
            Portable::Module(m) => { let f = self.rd(src, Tb::Mt, m + 1); self.map_file(f) }
            Portable::Unknown(_) => NULL,
        }
    }
    fn declare_portable(&mut self, sti: usize, p: Portable) -> Result<()> {
        match p {
            Portable::Interface(e) => self.declare_interface(sti, e, true),
            Portable::Module(m) => self.declare_module(sti, m, true),
            Portable::Unknown(_) => Ok(()),
        }
    }
    fn declare_interface(&mut self, sti: usize, eti: u16, set_map: bool) -> Result<()> {
        let src = self.cur();
        let f = self.rd(src, Tb::Exp, eti + 2);
        let fti = self.map_file(f);
        match self.st[sti].body {
            Body::External { map, ptr } => {
                let map = if set_map { Map::Interface(NULL) } else { map };
                match ptr {
                    Ptr::Instance(None) => {
                        let ok = self.ss.get(self.st[sti].hti) == self.ss.get(self.tget(Tb::Ft, fti));
                        if ok { self.st[sti].body = Body::External { map, ptr: Ptr::File(fti) }; }
                        else { self.st[sti].body = Body::External { map, ptr }; let n = self.sti_name(sti); self.error(format!("{n} is incorrect type")); }
                    }
                    Ptr::Instance(Some(p)) => { self.st[sti].body = Body::External { map, ptr }; self.declare_interface(p, eti, false)?; }
                    Ptr::File(_) => self.st[sti].body = Body::External { map, ptr: Ptr::File(fti) },
                }
            }
            Body::Unknown => self.st[sti].body = Body::External { ptr: Ptr::File(fti), map: if set_map { Map::Interface(NULL) } else { Map::Unknown } },
            Body::Local { .. } => bail!("internal error: DeclareInterface"),
        }
        Ok(())
    }
    fn declare_module(&mut self, sti: usize, mti: u16, set_map: bool) -> Result<()> {
        let src = self.cur();
        match self.st[sti].body {
            Body::External { map, ptr } => {
                let map = if set_map { Map::Module(NULL) } else { map };
                match ptr {
                    Ptr::Instance(Some(p)) => { self.st[sti].body = Body::External { map, ptr }; self.declare_module(p, mti, false)?; }
                    Ptr::Instance(None) => self.st[sti].body = Body::External { map, ptr },
                    Ptr::File(_) => { let f = self.rd(src, Tb::Mt, mti + 1); let f = self.map_file(f); self.st[sti].body = Body::External { map, ptr: Ptr::File(f) }; }
                }
            }
            Body::Unknown => {
                let f = self.rd(src, Tb::Mt, mti + 1);
                let fti = self.map_file(f);
                self.st[sti].body = Body::External { ptr: Ptr::File(fti), map: if set_map { Map::Module(NULL) } else { Map::Unknown } };
            }
            Body::Local { .. } => bail!("internal error: DeclareModule"),
        }
        Ok(())
    }

    fn load_item(&mut self, t: Tl) -> Result<()> {
        let n = self.node_of(t)?;
        if self.tree[n].name != Nn::Item { bail!("internal error: LoadItem"); }
        let Tl::Sym(sti) = self.tree[n].son[0] else { bail!("internal error: LoadItem") };
        self.current_item_links = match (self.tree[n].attr1, self.tree[n].attr3) {
            (true, true) => bail!("internal error: LINKS"),
            (true, false) => LinkLoc::Code,
            (false, true) => LinkLoc::Frame,
            _ => LinkLoc::DontCare,
        };
        let name = if self.tree[n].son[1] == Tl::Null { 0 } else { self.st[sti].hti };
        self.load_sti(sti, name)
    }

    fn map_file(&mut self, fti: u16) -> u16 {
        if self.bcd.is_none() { return fti; }
        if fti == FT_SELF { return self.bcd_fti; }
        if fti == NULL { return NULL; }
        let i = (fti / FT_WORDS) as usize;
        if i >= self.file_map.len() { return NULL; }
        if self.file_map[i] == NULL { self.file_map[i] = self.merge_file(Src::File, fti); }
        self.file_map[i]
    }

    fn allocate_relocations(&mut self, typ: RelType) {
        let mut r = Rel {
            typ, firstgfi: 0, originalfirstdummy: 0, dummygfi: 0, lastgfi: 0, import: 0, module: 0, config: 0,
            import_limit: 0, context: None, parentcx: None, parameters: Tl::Null,
        };
        match typ {
            RelType::File => {
                r.firstgfi = self.get_gfi(0);
                r.lastgfi = r.firstgfi;
                r.dummygfi = self.get_dummy_gfi(0);
                r.import = self.size(Tb::Imp);
                r.import_limit = r.import;
                r.module = self.size(Tb::Mt);
                r.config = self.size(Tb::Ct);
            }
            RelType::Outer | RelType::Inner => r.originalfirstdummy = 1,
        }
        r.context = self.cur_cx;
        r.parameters = self.current_parms;
        self.current_parms = Tl::Null;
        self.rels.push(r);
        self.rel = self.rels.len() - 1;
    }

    fn find_bcd_file(&mut self, name: &str) -> Option<PathBuf> {
        for cand in [format!("{name}.bcd"), name.to_string()] {
            for dir in self.opts.search.clone() {
                let list = self.file_cache.entry(dir.clone()).or_insert_with(|| {
                    std::fs::read_dir(&dir).map(|rd| rd.flatten().map(|e| (e.file_name().to_string_lossy().to_lowercase(), e.path())).collect()).unwrap_or_default()
                });
                let want = cand.to_lowercase();
                if let Some((_, p)) = list.iter().find(|(n, _)| *n == want) { if p.is_file() { return Some(p.clone()); } }
            }
        }
        None
    }

    fn load(&mut self, sti: usize, err_sti: usize, mut name: u16) -> Result<Map> {
        let fti = self.file_for_sti(Some(sti));
        if fti == NULL { self.not_loadable(err_sti); return Ok(Map::Unknown); }
        if fti == self.output_fti { self.error("Output file referenced as input".into()); }
        let fname = self.ss.str(self.tget(Tb::Ft, fti));
        let Some(path) = self.find_bcd_file(&fname) else {
            self.error(format!("{fname} cannot be opened"));
            return Ok(Map::Unknown);
        };
        let w = to_words(&std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?);
        let l = Loaded::parse(w).with_context(|| format!("{}", path.display()))?;
        let vid = l.header(0);
        if vid != VERSION_ID && vid != GFT_VERSION_ID { self.error(format!("{fname} has an incompatible version")); return Ok(Map::Unknown); }
        if l.header(13) & 0x80 != 0 { self.error(format!("{fname} is a definitions file")); return Ok(Map::Unknown); }
        // LoadBcd
        self.bcd_fti = fti;
        let version = [l.header(1), l.header(2), l.header(3)];
        let first_dummy = l.header(14);
        let type_exported = l.header(13) & 0x20 != 0;
        self.bcd = Some(l);
        self.set_file_version(fti, version);
        self.allocate_relocations(RelType::File);
        self.rels[self.rel].originalfirstdummy = first_dummy;
        // CheckInternalName
        let b = self.bcd.as_ref().unwrap();
        let iname = if b.lim[Tb::Ct as usize] == 0 { b.get(Tb::Mt, 0) } else { b.get(Tb::Ct, 0) };
        let inm = b.name(iname);
        let ihti = self.ss.enter(&inm);
        if ihti != self.st[sti].hti {
            let n = self.sti_name(err_sti);
            self.error(format!("{n} does not match the module or configuration name in the Bcd"));
        }
        self.any_type_exporting |= type_exported;
        let n_files = (self.bcd.as_ref().unwrap().lim[Tb::Ft as usize] / FT_WORDS) as usize;
        self.file_map = vec![NULL; n_files];
        let map;
        if self.bcd.as_ref().unwrap().lim[Tb::Ct as usize] != 0 {
            map = Map::Config(self.size(Tb::Ct));
            self.load_configs(name);
            name = 0;
        } else {
            map = Map::Module(self.size(Tb::Mt));
        }
        self.load_modules(name)?;
        self.process_type_map();
        self.run_process_exports()?;
        self.process_imports();
        self.load_spaces();
        self.load_frame_packs();
        self.rels[self.rel].lastgfi = self.get_gfi(0) - 1;
        self.rels[self.rel].import_limit = self.size(Tb::Imp);
        self.bcd = None;
        self.file_map.clear();
        Ok(map)
    }

    fn load_configs(&mut self, mut name: u16) {
        let lim = self.limit(Src::File, Tb::Ct);
        let mut cti = 0;
        while cti < lim {
            let next = cti + CT_WORDS + 2 * (self.rd(Src::File, Tb::Ct, cti + 3) & 0x7FFF);
            let new = self.enter_config(Src::File, cti, name);
            name = 0;
            let r = self.rels[self.rel].clone();
            let parent = self.tget(Tb::Ct, new + 2);
            self.tset(Tb::Ct, new + 2, if parent == NULL { self.current_cti } else { parent + r.config });
            let f = self.tget(Tb::Ct, new + 1);
            let f = self.map_file(f);
            self.tset(Tb::Ct, new + 1, f);
            let n = self.tget(Tb::Ct, new + 3) & 0x7FFF;
            for i in 0..n {
                let k = self.tget(Tb::Ct, new + CT_WORDS + 2 * i);
                let at = new + CT_WORDS + 2 * i + 1;
                let v = self.tget(Tb::Ct, at);
                match k & 3 { 1 => self.tset(Tb::Ct, at, v.wrapping_add(r.module)), 0 => self.tset(Tb::Ct, at, v.wrapping_add(r.config)), _ => {} }
            }
            cti = next;
        }
    }

    fn load_modules(&mut self, mut name: u16) -> Result<()> {
        let lim = self.limit(Src::File, Tb::Mt);
        let mut mti = 0;
        while mti < lim {
            let new = self.enter_module(Src::File, mti, name)?;
            name = 0;
            let parent = self.tget(Tb::Mt, new + 2);
            let rc = self.rels[self.rel].config;
            self.tset(Tb::Mt, new + 2, if parent == NULL { self.current_cti } else { parent + rc });
            self.get_gfi(1);
            let f = self.tget(Tb::Mt, new + 1);
            let f = self.map_file(f);
            self.tset(Tb::Mt, new + 1, f);
            let s = self.tget(Tb::Mt, new + 3);
            let s = self.map_segment(s);
            self.tset(Tb::Mt, new + 3, s);
            let s = self.tget(Tb::Mt, new + 6);
            let s = self.map_segment(s);
            self.tset(Tb::Mt, new + 6, s);
            self.check_packing(new);
            let flags = self.tget(Tb::Mt, new + 8);
            if flags >> 14 == LinkLoc::DontCare as u16 {
                self.tset(Tb::Mt, new + 8, (flags & 0x3FFF) | ((self.current_item_links as u16) << 14));
            }
            self.n_modules += 1;
            mti += MT_WORDS;
        }
        Ok(())
    }
    fn check_packing(&mut self, mti: u16) {
        let Some(first) = self.pack_sti else { return };
        let name = self.tget(Tb::Mt, mti);
        // the PACK context: pack_sti and the entries after it
        let ctx = self.cx.iter().position(|c| c.contains(&first)).unwrap_or(0);
        let start = self.cx[ctx].iter().position(|&s| s == first).unwrap_or(0);
        for &sti in &self.cx[ctx].clone()[start..] {
            if self.st[sti].hti == name {
                let f = self.tget(Tb::Mt, mti + 1);
                self.st[sti].body = Body::External { map: Map::Module(mti), ptr: Ptr::File(f) };
                break;
            }
        }
    }
    fn map_segment(&mut self, old: u16) -> u16 {
        if old == NULL { return NULL; }
        let mut seg = [self.rd(Src::File, Tb::Sg, old), self.rd(Src::File, Tb::Sg, old + 1), self.rd(Src::File, Tb::Sg, old + 2)];
        seg[0] = self.map_file(seg[0]);
        self.enter_segment(seg)
    }
    fn process_type_map(&mut self) {
        let lim = self.limit(Src::File, Tb::Tm);
        let mut tmi = 0;
        while tmi < lim {
            let m = self.rd(Src::File, Tb::Tm, tmi + 4);
            let new_typi = self.enter_type(Src::File, m);
            let new_tmi = self.enter_type_map(Src::File, tmi);
            let cur = self.tget(Tb::Tm, new_tmi + 4);
            if cur == NULL { self.tset(Tb::Tm, new_tmi + 4, new_typi); }
            else if cur != new_typi { self.error("Exported type clash".into()); }
            tmi += TM_WORDS;
        }
    }
    fn load_spaces(&mut self) {
        let lim = self.limit(Src::File, Tb::Sp);
        let mut spi = 0;
        while spi < lim {
            let n = self.rd(Src::File, Tb::Sp, spi + 2);
            let new = self.enter_space(Src::File, spi);
            let s = self.rd(Src::File, Tb::Sp, spi);
            let s = self.map_segment(s);
            self.tset(Tb::Sp, new, s);
            spi += 3 + 2 * n;
        }
    }
    fn load_frame_packs(&mut self) {
        let lim = self.limit(Src::File, Tb::Fp);
        let mut fpi = 0;
        while fpi < lim {
            let n = self.rd(Src::File, Tb::Fp, fpi + 1);
            let new = self.enter_frame_pack(Src::File, fpi);
            let rm = self.rels[self.rel].module;
            for i in 0..n { let v = self.tget(Tb::Fp, new + 2 + i); self.tset(Tb::Fp, new + 2 + i, v.wrapping_add(rm)); }
            fpi += 2 + n;
        }
    }
    fn process_imports(&mut self) {
        let lim = self.limit(Src::File, Tb::Imp);
        let mut impi = 0;
        while impi < lim {
            let new = self.enter_import(Src::File, impi, true);
            let f = self.tget(Tb::Imp, new + 2);
            let f = self.map_file(f);
            self.tset(Tb::Imp, new + 2, f);
            self.get_dummy_gfi(1);
            impi += IMP_WORDS;
        }
    }
    fn get_local_gfi(&mut self) -> u16 {
        let g = self.next_local_gfi;
        self.next_local_gfi += 1;
        self.get_dummy_gfi(1);
        g
    }
    fn process_local_imports(&mut self, start: u16) -> Result<()> {
        self.next_local_gfi = 1;
        let Some(lcx) = self.load_cx else { return Ok(()) };
        for sti in self.cx[lcx].clone() {
            if !self.st[sti].imported { continue; }
            match self.st[sti].body {
                Body::Unknown | Body::External { map: Map::Unknown, .. } => self.declare_import_by_name(sti, start),
                Body::External { map: Map::Interface(e), .. } => self.declare_import(sti, e),
                Body::External { .. } => { let n = self.sti_name(sti); self.error(format!("{n} has been loaded, and is not a valid IMPORT")); }
                Body::Local { .. } => { let n = self.sti_name(sti); self.error(format!("{n} is a local configuration, and not a valid IMPORT")); }
            }
        }
        Ok(())
    }
    fn declare_import_by_name(&mut self, sti: usize, start: u16) {
        let name = match self.st[sti].body {
            Body::External { ptr: Ptr::Instance(Some(p)), .. } => self.st[p].hti,
            _ => self.st[sti].hti,
        };
        let lim = self.size(Tb::Imp);
        let mut first = None;
        let mut impi = start;
        while impi < lim {
            if self.tget(Tb::Imp, impi) == name && first.is_none() { first = Some(impi); }
            impi += IMP_WORDS;
        }
        let Some(first) = first else {
            let n = self.ss.str(name);
            self.warning(format!("{n} is not IMPORTed by any modules"));
            self.st[sti].imported = false;
            return;
        };
        let impi = self.enter_import(Src::Local, first, false);
        self.st[sti].impi = impi;
        if let Body::External { ptr: Ptr::Instance(_), .. } = self.st[sti].body {
            let h = self.st[sti].hti;
            self.create_instance_name(h, 2, impi);
            self.tset(Tb::Imp, impi + 1, self.tget(Tb::Imp, impi + 1) | 0x4000);
        }
        let g = self.get_local_gfi();
        self.tset(Tb::Imp, impi + 3, g);
        if self.st[sti].body == Body::Unknown {
            let f = self.tget(Tb::Imp, impi + 2);
            self.st[sti].body = Body::External { map: Map::Unknown, ptr: Ptr::File(f) };
        }
    }
    fn declare_import(&mut self, sti: usize, expi: u16) {
        let file = self.tget(Tb::Exp, expi + 2);
        let impi = self.words(Tb::Imp, IMP_WORDS);
        let h = self.st[sti].hti;
        self.tset(Tb::Imp, impi, h);
        self.tset(Tb::Imp, impi + 1, 0x8000); // port: interface
        self.tset(Tb::Imp, impi + 2, file);
        let g = self.get_local_gfi();
        self.tset(Tb::Imp, impi + 3, g);
        self.st[sti].impi = impi;
        if self.st[sti].body == Body::Unknown { self.st[sti].body = Body::External { map: Map::Unknown, ptr: Ptr::File(file) }; }
    }
    fn lookup(&mut self, hti: u16) -> Option<usize> {
        if hti == 0 { return None; }
        let c = self.cur_cx?;
        if let Some(&s) = self.cx[c].iter().find(|&&s| self.st[s].hti == hti) { return Some(s); }
        let s = self.new_semantic_entry(hti);
        self.cx[c].push(s);
        Some(s)
    }
    fn hti_for_portable(&mut self, p: Portable) -> u16 {
        let src = self.cur();
        match p {
            Portable::Interface(e) => { let n = self.rd(src, Tb::Exp, e); let s = self.src_name(src, n); self.ss.enter(&s) }
            Portable::Module(m) => { let n = self.rd(src, Tb::Mt, m); let s = self.src_name(src, n); self.ss.enter(&s) }
            Portable::Unknown(_) => 0,
        }
    }
    fn enumerate_exports(&mut self) -> Vec<Portable> {
        let mut v = Vec::new();
        if self.load_expi != NULL {
            v.push(Portable::Interface(self.load_expi));
        } else if self.load_tree.is_none() {
            let src = self.cur();
            let lim = self.limit(src, Tb::Exp);
            let mut e = 0;
            while e < lim { v.push(Portable::Interface(e)); e += EXP_WORDS + 2 * self.exp_size(src, e); }
        } else {
            if self.exports_all {
                if let Some(lcx) = self.load_cx {
                    for sti in self.cx[lcx].clone() {
                        if self.st[sti].filename { continue; }
                        if let Body::External { map: Map::Interface(e), .. } = self.st[sti].body {
                            self.st[sti].exported = true;
                            v.push(Portable::Interface(e));
                        }
                    }
                }
            }
            let lt = self.load_tree.unwrap();
            for t in self.list_items(self.tree[lt].son[1]) {
                let Some(sti) = self.find_sti(t) else { continue };
                if !self.st[sti].exported { continue; }
                v.push(match self.st[sti].body {
                    Body::External { map: Map::Interface(e), .. } => Portable::Interface(e),
                    Body::External { map: Map::Module(m), .. } => Portable::Module(m),
                    _ => Portable::Unknown(self.st[sti].hti),
                });
            }
        }
        v
    }
    fn run_process_exports(&mut self) -> Result<()> {
        match self.process_exports {
            Assigner::Verify => {
                for p in self.enumerate_exports() {
                    if let Portable::Unknown(h) = p { let n = self.hti_name(h); self.warning(format!("{n} is not EXPORTed by any modules")); }
                }
            }
            Assigner::Normal => {
                for p in self.enumerate_exports() {
                    let h = self.hti_for_portable(p);
                    if let Some(s) = self.lookup(h) { self.combine_export(s, p, self.current_op)?; }
                    else if let Portable::Unknown(h) = p { let n = self.hti_name(h); self.warning(format!("{n} is not EXPORTed by any modules")); }
                }
            }
            Assigner::Assigned => {
                let lhs = self.list_items(self.lhs);
                let exports = self.enumerate_exports();
                for (t, p) in lhs.iter().zip(exports.iter()) {
                    let sti = match *t {
                        Tl::Sym(s) => s,
                        Tl::Sub(n) if self.tree[n].name == Nn::Item => match self.tree[n].son[0] { Tl::Sym(s) => s, _ => bail!("internal error: assignment") },
                        _ => bail!("internal error: assignment"),
                    };
                    self.combine_export(sti, *p, self.current_op)?;
                }
                if lhs.len() < exports.len() { self.error("The right hand side exports more interfaces than required by the left hand side".into()); }
                if lhs.len() > exports.len() { self.error("The left hand side requires more interfaces than exported by the right hand side".into()); }
            }
        }
        Ok(())
    }
    fn load_assign(&mut self, t: Tl) -> Result<()> {
        let n = self.node_of(t)?;
        let save = self.process_exports;
        self.process_exports = Assigner::Assigned;
        self.lhs = self.tree[n].son[0];
        let rhs = self.tree[n].son[1];
        match rhs {
            Tl::Sub(m) if self.tree[m].name == Nn::Module => { self.current_parms = self.tree[m].son[1]; self.load_item(self.tree[m].son[0])?; }
            _ => self.load_operand(rhs)?,
        }
        self.process_exports = save;
        Ok(())
    }
    fn load_operand(&mut self, exp: Tl) -> Result<()> {
        match exp {
            Tl::Sym(s) => self.load_operand_sti(s),
            Tl::Sub(n) => match self.tree[n].name {
                Nn::Item => match self.tree[n].son[0] { Tl::Sym(s) => self.load_operand_sti(s), _ => bail!("internal error: operand") },
                Nn::Module => {
                    if let Some(s) = self.find_sti(self.tree[n].son[0]) { let nm = self.sti_name(s); self.error(format!("{nm} must name an interface (no \"[]\")")); }
                    self.current_parms = self.tree[n].son[1];
                    self.load_item(self.tree[n].son[0])
                }
                Nn::Plus | Nn::Then => {
                    self.load_operand(self.tree[n].son[0])?;
                    self.current_op = if self.tree[n].name == Nn::Plus { Op::Plus } else { Op::Then };
                    self.load_operand(self.tree[n].son[1])?;
                    self.current_op = Op::Plus;
                    Ok(())
                }
                _ => bail!("internal error: operand"),
            },
            _ => bail!("internal error: operand"),
        }
    }
    fn load_operand_sti(&mut self, sti: usize) -> Result<()> {
        match self.st[sti].body {
            Body::External { map: Map::Interface(e), .. } => {
                if e == NULL { bail!("internal error: operand without an export"); }
                self.load_expi = e;
                self.run_process_exports()?;
                self.load_expi = NULL;
            }
            Body::External { map: Map::Unknown, .. } => { let n = self.sti_name(sti); self.error(format!("{n} cannot be an operand")); }
            Body::Unknown if self.st[sti].imported => { let n = self.sti_name(sti); self.error(format!("{n} is imported and cannot be an operand")); }
            _ => { let n = self.sti_name(sti); self.error(format!("{n} must name an interface")); self.load_sti(sti, 0)?; }
        }
        Ok(())
    }
    fn combine_export(&mut self, sti: usize, p: Portable, op: Op) -> Result<()> {
        if let Portable::Unknown(h) = p { let n = self.hti_name(h); self.warning(format!("{n} is not EXPORTed by any modules")); return Ok(()); }
        let target = self.file_for_sti(Some(sti));
        if target == NULL { self.declare_portable(sti, p)?; }
        else {
            let source = self.file_for_portable(p);
            if !self.eq_versions(source, target) {
                let (a, b) = (self.file_text(source), self.file_text(target));
                self.error(format!("Exported version {a} does not match required version {b}"));
            }
        }
        match p {
            Portable::Interface(e) => self.combine_interface(sti, e, op),
            Portable::Module(m) => self.combine_module(sti, m, op),
            Portable::Unknown(_) => Ok(()),
        }
    }
    fn file_text(&self, fti: u16) -> String {
        if fti >= FT_SELF { return "(none)".into(); }
        format!("{} of {}", self.ss.str(self.tget(Tb::Ft, fti)), stamp_text(self.ft_version(fti)))
    }
    fn combine_module(&mut self, sti: usize, mti: u16, op: Op) -> Result<()> {
        match self.st[sti].body {
            Body::External { map: Map::Module(m), ptr } => {
                if m == NULL { self.st[sti].body = Body::External { map: Map::Module(mti), ptr }; }
                else if op == Op::Plus { let n = self.ss.str(self.tget(Tb::Mt, m)); self.warning(format!("{n} is a duplicate export")); }
            }
            Body::External { map: Map::Unknown, ptr } => {
                let src = self.cur();
                let m = self.enter_module(src, mti, 0)?;
                self.st[sti].body = Body::External { map: Map::Module(m), ptr };
            }
            _ => bail!("internal error: CombineModule"),
        }
        Ok(())
    }
    fn new_export(&mut self, expi: u16) -> u16 {
        let src = self.cur();
        let e = self.enter_export(src, expi, true);
        let f = self.tget(Tb::Exp, e + 2);
        let f = self.map_file(f);
        self.tset(Tb::Exp, e + 2, f);
        e
    }
    fn combine_interface(&mut self, sti: usize, eti: u16, op: Op) -> Result<()> {
        let new_eti = match self.st[sti].body {
            Body::External { map: Map::Interface(m), ptr } => {
                if m == NULL { let e = self.new_export(eti); self.st[sti].body = Body::External { map: Map::Interface(e), ptr }; e } else { m }
            }
            Body::External { map: Map::Unknown, ptr } => { let e = self.new_export(eti); self.st[sti].body = Body::External { map: Map::Interface(e), ptr }; e }
            _ => bail!("internal error: CombineInterface"),
        };
        let src = self.cur();
        let size = self.exp_size(src, eti);
        for i in 0..size {
            let o0 = self.rd(src, Tb::Exp, eti + 3 + 2 * i);
            let o1 = self.rd(src, Tb::Exp, eti + 4 + 2 * i);
            if o0 == 0 && o1 == 0 { continue; }
            let n0 = self.tget(Tb::Exp, new_eti + 3 + 2 * i);
            let n1 = self.tget(Tb::Exp, new_eti + 4 + 2 * i);
            let new_null = n0 == 0 && n1 == 0;
            if link_tag(o0) == TAG_TYPE {
                let typ = self.enter_type(src, o1);
                let cl = (TAG_TYPE << 14, typ);
                if !new_null && (n0, n1) != cl {
                    let n = self.ss.str(self.tget(Tb::Exp, new_eti));
                    self.error(format!("{n}[{i}] is an incompatible type definition"));
                }
                self.tset(Tb::Exp, new_eti + 3 + 2 * i, cl.0);
                self.tset(Tb::Exp, new_eti + 4 + 2 * i, cl.1);
            } else if new_null {
                let mut w0 = o0;
                if self.load_expi == NULL && self.load_cx.is_none() {
                    let g = link_gfi(o0) + self.rels[self.rel].firstgfi - 1;
                    w0 = (o0 & 0xC000) | (g & 0x3FFF);
                }
                self.tset(Tb::Exp, new_eti + 3 + 2 * i, w0);
                self.tset(Tb::Exp, new_eti + 4 + 2 * i, o1);
            } else if op == Op::Plus {
                let n = self.ss.str(self.tget(Tb::Exp, new_eti));
                self.warning(format!("{n}[{i}] is a duplicate export"));
            }
        }
        Ok(())
    }

    // ----- BcdBind ----------------------------------------------------------

    fn bind_root(&mut self) -> Result<()> {
        // SetupGFMap
        let mut n_dummies = self.get_dummy_gfi(0) - 1;
        let n_imports = (self.size(Tb::Imp) / IMP_WORDS) as usize;
        self.final_first_dummy = self.get_gfi(0);
        if n_dummies != 0 { n_dummies += 1; }
        self.gf_map = vec![(GfLink::Gfi(0), NULL); n_dummies as usize];
        self.rel_map = vec![0; n_imports];
        for r in self.rels.clone() {
            let mut iti = r.import;
            while iti < r.import_limit {
                self.rel_map[(iti / IMP_WORDS) as usize] = self.tget(Tb::Imp, iti + 3).wrapping_add(r.dummygfi).wrapping_sub(r.originalfirstdummy);
                iti += IMP_WORDS;
            }
        }
        // AssignImports
        for ri in 0..self.rels.len() {
            self.rel = ri;
            let r = self.rels[ri].clone();
            if r.typ == RelType::Outer { self.assign_outer(&r); }
            else if r.parameters != Tl::Null { self.assign_by_position(&r)?; }
            else { self.assign_by_name(&r)?; }
        }
        // BindModules
        self.rel = 0;
        let lim = self.size(Tb::Mt);
        let mut mti = 0;
        while mti < lim {
            let gfi = mti / MT_WORDS + 1;
            let found = (self.rel..self.rels.len()).chain(0..self.rels.len())
                .find(|&k| gfi >= self.rels[k].firstgfi && gfi <= self.rels[k].lastgfi && self.rels[k].firstgfi != 0);
            let Some(k) = found else { bail!("internal error: no relocation for module gfi {gfi}") };
            self.rel = k;
            let lfi = self.tget(Tb::Mt, mti + 7);
            if lfi != NULL {
                let n = self.tget(Tb::Lf, lfi);
                for i in 0..n {
                    let at = lfi + 1 + 2 * i;
                    let (w0, w1) = (self.tget(Tb::Lf, at), self.tget(Tb::Lf, at + 1));
                    let (r0, r1) = self.relocate_link(w0, w1, mti);
                    self.tset(Tb::Lf, at, r0);
                    self.tset(Tb::Lf, at + 1, r1);
                }
            }
            mti += MT_WORDS;
        }
        Ok(())
    }
    fn relocated_gfi(&self, iti: u16) -> u16 { if iti == NULL { 0 } else { self.rel_map[(iti / IMP_WORDS) as usize] } }
    fn name_to_hti(&self, name: u16) -> u16 { name }
    fn lookup_in(&self, hti: u16, cxi: usize) -> Option<usize> { self.cx[cxi].iter().copied().find(|&s| self.st[s].hti == hti) }
    fn lookup_instance(&self, iti: u16, r: &Rel) -> Option<usize> {
        let c = r.context?;
        let name = if self.tget(Tb::Imp, iti + 1) & 0x7FFF != 0 { self.instance_name(2, iti) } else { self.tget(Tb::Imp, iti) };
        self.lookup_in(self.name_to_hti(name), c)
    }
    fn lookup_interface(&self, iti: u16, cxi: Option<usize>) -> Option<usize> {
        self.lookup_in(self.tget(Tb::Imp, iti), cxi?)
    }
    fn expi_for_sti(&self, sti: Option<usize>) -> u16 {
        match sti.map(|s| self.st[s].body) { Some(Body::External { map: Map::Interface(e), .. }) => e, _ => NULL }
    }
    fn assign_outer(&mut self, r: &Rel) {
        let mut iti = r.import;
        while iti < r.import_limit {
            if let Some(sti) = self.lookup_instance(iti, r) {
                let impi = self.st[sti].impi;
                if impi != NULL {
                    let g = self.get_gfi(1);
                    self.tset(Tb::Imp, impi + 3, g);
                    self.st[sti].impgfi = g;
                } else { let n = self.sti_name(sti); self.error(format!("{n} is not imported by any module")); }
            }
            iti += IMP_WORDS;
        }
    }
    fn assign_by_name(&mut self, r: &Rel) -> Result<()> {
        let mut iti = r.import;
        while iti < r.import_limit {
            let sti = if r.typ == RelType::Inner { self.lookup_instance(iti, r) } else { self.lookup_interface(iti, r.context) };
            let Some(mut sti) = sti else { iti += IMP_WORDS; continue };
            let mut defgfi = self.st[sti].impgfi;
            let (import, export);
            if self.st[sti].impi != NULL {
                if r.typ == RelType::Inner {
                    let Some(parent) = self.lookup_interface(iti, r.parentcx) else { iti += IMP_WORDS; continue };
                    import = self.st[parent].impi;
                    export = self.expi_for_sti(Some(parent));
                    defgfi = self.st[parent].impgfi;
                    sti = parent;
                } else {
                    import = self.st[sti].impi;
                    export = self.expi_for_sti(Some(sti));
                }
            } else {
                import = NULL;
                export = self.expi_for_sti(Some(sti));
            }
            match self.st[sti].body {
                Body::External { map: Map::Module(m), .. } => self.assign_module(defgfi, m, iti),
                Body::External { map: Map::Interface(_), .. } => self.assign_interface(defgfi, import, export, iti),
                Body::External { map: Map::Unknown, .. } | Body::Unknown => self.assign_import(defgfi, import, iti),
                _ => bail!("internal error: AssignByName"),
            }
            iti += IMP_WORDS;
        }
        Ok(())
    }
    fn assign_by_position(&mut self, r: &Rel) -> Result<()> {
        let mut iti = r.import;
        let params = self.list_items(r.parameters);
        let mut too_many = false;
        for t in params {
            let Tl::Sym(sti) = t else { bail!("internal error: parameter") };
            if iti == r.import_limit { too_many = true; break; }
            let import = self.st[sti].impi;
            let export = self.expi_for_sti(Some(sti));
            let defgfi = self.st[sti].impgfi;
            match self.st[sti].body {
                Body::External { map: Map::Module(m), .. } => self.assign_module(defgfi, m, iti),
                Body::External { map: Map::Interface(_), .. } => self.assign_interface(defgfi, import, export, iti),
                Body::External { map: Map::Unknown, .. } => self.assign_import(defgfi, import, iti),
                _ => { let n = self.sti_name(sti); self.error(format!("{n} is undeclared")); }
            }
            iti += IMP_WORDS;
        }
        let who = self.hti_for_relocation(r);
        if too_many { self.error(format!("{who} has too many parameters")); }
        else if iti != r.import_limit { self.error(format!("{who} has too few parameters")); }
        Ok(())
    }
    fn hti_for_relocation(&self, r: &Rel) -> String {
        if r.typ != RelType::File {
            return r.context.and_then(|c| self.sti_for_context(c)).map(|s| self.sti_name(s)).unwrap_or_default();
        }
        let mti = r.module;
        let cti = r.config;
        let n = if self.size(Tb::Mt) > mti && self.tget(Tb::Mt, mti + 2) == cti && self.size(Tb::Ct) > cti { self.tget(Tb::Ct, cti) } else { self.tget(Tb::Mt, mti) };
        self.ss.str(n)
    }
    fn sti_for_context(&self, c: usize) -> Option<usize> {
        (0..self.st.len()).find(|&s| matches!(self.st[s].body, Body::Local { context, .. } if context == c))
    }
    fn make_link(defgfi: u16, import: u16) -> GfLink {
        if defgfi != 0 { GfLink::Gfi(defgfi) } else if import == NULL { GfLink::Gfi(0) } else { GfLink::Import(import) }
    }
    fn wrong_import_version(&mut self, avail: u16, req: u16) {
        let (a, b) = (self.file_text(avail), self.file_text(req));
        self.error(format!("Required version {b} does not match available version {a}"));
    }
    fn assign_module(&mut self, defgfi: u16, mti: u16, iti: u16) {
        let gfi = self.relocated_gfi(iti);
        let port_module = self.tget(Tb::Imp, iti + 1) & 0x8000 == 0;
        let (f, mf) = (self.tget(Tb::Imp, iti + 2), self.tget(Tb::Mt, mti + 1));
        if !port_module || !self.eq_versions(f, mf) { self.wrong_import_version(mf, f); }
        let g = if defgfi != 0 { defgfi } else { mti / MT_WORDS + 1 };
        self.gf_map[gfi as usize] = (GfLink::Gfi(g), NULL);
    }
    fn assign_interface(&mut self, defgfi: u16, import: u16, expi: u16, iti: u16) {
        let gfi = self.relocated_gfi(iti);
        let imp_port = self.tget(Tb::Imp, iti + 1) >> 15;
        if expi != NULL {
            let exp_port = (self.tget(Tb::Exp, expi + 1) >> 7) & 1;
            let (f, ef) = (self.tget(Tb::Imp, iti + 2), self.tget(Tb::Exp, expi + 2));
            if imp_port != exp_port || !self.eq_versions(f, ef) { self.wrong_import_version(ef, f); }
        }
        if imp_port == 0 {
            let g = if expi != NULL { link_gfi(self.tget(Tb::Exp, expi + 3)) } else { 0 };
            self.gf_map[gfi as usize] = (GfLink::Gfi(g), NULL);
        } else {
            self.gf_map[gfi as usize] = (Self::make_link(defgfi, import), expi);
        }
    }
    fn assign_import(&mut self, defgfi: u16, import: u16, iti: u16) {
        let gfi = self.relocated_gfi(iti);
        if import != NULL {
            let (p1, p2) = (self.tget(Tb::Imp, iti + 1) >> 15, self.tget(Tb::Imp, import + 1) >> 15);
            let (f1, f2) = (self.tget(Tb::Imp, iti + 2), self.tget(Tb::Imp, import + 2));
            if p1 != p2 || !self.eq_versions(f1, f2) { self.wrong_import_version(f2, f1); }
        }
        self.gf_map[gfi as usize] = (Self::make_link(defgfi, import), NULL);
    }
    fn relocate_link(&mut self, w0: u16, w1: u16, mti: u16) -> (u16, u16) {
        let tag = link_tag(w0);
        if tag == TAG_TYPE { return (w0, w1); }
        let r = self.rels[self.rel].clone();
        let mut gfi = link_gfi(w0);
        let ep = w1;
        let original = gfi;
        if gfi == 0 { return (w0, w1); }
        if gfi < r.originalfirstdummy {
            return ((w0 & 0xC000) | ((gfi + r.firstgfi - 1) & 0x3FFF), w1);
        }
        gfi = gfi.wrapping_add(r.dummygfi).wrapping_sub(r.originalfirstdummy);
        loop {
            let Some(&(item, expi)) = self.gf_map.get(gfi as usize) else { break };
            if expi != NULL {
                let a = expi + 3 + 2 * ep;
                if a + 1 < self.size(Tb::Exp) {
                    let (n0, n1) = (self.tget(Tb::Exp, a), self.tget(Tb::Exp, a + 1));
                    if !(n0 == 0 && n1 == 0) { return (n0, n1); }
                }
            }
            match item {
                GfLink::Gfi(g) => {
                    if g == 0 { break; }
                    if g < self.final_first_dummy && ep == 0 { return ((TAG_VAR << 14) | (g & 0x3FFF), 0); }
                    return ((w0 & 0xC000) | (g & 0x3FFF), w1);
                }
                GfLink::Import(i) => gfi = self.relocated_gfi(i),
            }
        }
        // unbindable
        let (name, file) = self.lookup_import(original, &r);
        let module = self.ss.str(self.tget(Tb::Mt, mti));
        let _ = file;
        self.warning(format!("{}[{ep}] (imported by {module}) is unbindable", self.ss.str(name)));
        if tag == TAG_VAR { (0, 0) } else { (TAG_VAR << 14, 0) }
    }
    fn lookup_import(&self, gfi: u16, r: &Rel) -> (u16, u16) {
        let mut iti = r.import;
        while iti < r.import_limit {
            if self.tget(Tb::Imp, iti + 3) == gfi { return (self.tget(Tb::Imp, iti), self.tget(Tb::Imp, iti + 2)); }
            iti += IMP_WORDS;
        }
        (1, NULL)
    }
}

pub fn stamp_text(s: Stamp) -> String { format!("{}#{}#{:X}", s[0] >> 8, s[0] & 0xFF, (s[2] as u32) << 16 | s[1] as u32) }

// ---------------------------------------------------------------------------
// BcdWrite

struct Writer {
    copy_map: Vec<bool>,
    sg_map: Vec<u16>,
    packing: bool,
    codemap: Option<u16>,
    symbolmap: Option<u16>,
    header: [u16; HEADER_WORDS],
    pack_items: Vec<(u16, Vec<u16>)>,
}

/// A file being written page by page.
#[derive(Default)]
struct Out { w: Vec<u16>, pos: usize }
impl Out {
    fn at_page(&mut self, page: usize) { self.pos = page * WORDS_PER_PAGE; }
    fn put(&mut self, words: &[u16]) {
        if self.w.len() < self.pos + words.len() { self.w.resize(self.pos + words.len(), 0); }
        self.w[self.pos..self.pos + words.len()].copy_from_slice(words);
        self.pos += words.len();
    }
}

fn pages_for_words(w: usize) -> u16 { w.div_ceil(WORDS_PER_PAGE) as u16 }

impl Binder {
    fn mt_flags(&self, mti: u16) -> u16 { self.tget(Tb::Mt, mti + 8) }

    fn create_and_write(&mut self, root: Tl) -> Result<Output> {
        let root_node = self.node_of(root)?;
        let mut wr = Writer {
            copy_map: Vec::new(), sg_map: Vec::new(),
            packing: self.tree[root_node].son[1] != Tl::Null && self.opts.copy_code,
            codemap: None, symbolmap: None, header: [0; HEADER_WORDS], pack_items: Vec::new(),
        };
        // Initialize
        if self.opts.copy_code { wr.codemap = Some(match self.opts.code_name.clone() { Some(n) => self.enter_file(&n), None => FT_SELF }); }
        if self.opts.copy_symbols { wr.symbolmap = Some(match self.opts.symbol_name.clone() { Some(n) => self.enter_file(&n), None => FT_SELF }); }
        let n_sgis = (self.size(Tb::Sg) / SG_WORDS) as usize;
        let saved = Saved {
            exp: std::mem::take(&mut self.t[Tb::Exp as usize]),
            imp: std::mem::take(&mut self.t[Tb::Imp as usize]),
            ft: std::mem::take(&mut self.t[Tb::Ft as usize]),
            nt: std::mem::take(&mut self.t[Tb::Nt as usize]),
            ss: std::mem::replace(&mut self.ss, Ss::new()),
            sg: if wr.packing { Some(std::mem::take(&mut self.t[Tb::Sg as usize])) } else { None },
        };
        self.saved = Some(saved);
        // InitHeader
        let src_name = self.opts.source_name.clone();
        let source_file = self.enter_file(&src_name);
        self.set_ft_version(source_file, self.opts.source_version);
        let h = &mut wr.header;
        h[0] = 0; // versionIdent, set below
        h[4..7].copy_from_slice(&self.opts.binder_version);
        h[7] = source_file;
        h[8] = NULL;
        let repackaged = self.size(Tb::Sp) != 0 || self.size(Tb::Fp) != 0;
        h[13] = (if repackaged { 0x40 } else { 0 }) | (if self.type_exported { 0x20 } else { 0 });
        // MapCodeSymbolFiles
        if let Some(c) = wr.codemap { wr.codemap = Some(self.merge_file(Src::Saved, c)); }
        if let Some(s) = wr.symbolmap { wr.symbolmap = Some(self.merge_file(Src::Saved, s)); }
        if self.opts.copy_code || self.opts.copy_symbols { wr.copy_map = vec![false; n_sgis]; }
        if wr.packing { wr.sg_map = vec![NULL; n_sgis]; }
        else {
            if !self.opts.copy_code { self.map_segments(0); }
            if !self.opts.copy_symbols { self.map_segments(1); }
        }
        // CreateBcd
        if wr.packing {
            let p = self.tree[root_node].son[1];
            self.make_pack_item(&mut wr, p)?;
            self.fill_in_sg_map(&mut wr);
        }
        // CopyConfigs
        let mut cti = 0;
        while cti < self.size(Tb::Ct) {
            wr.header[9] += 1;
            let n = self.tget(Tb::Ct, cti);
            let n = self.map_name(Src::Saved, n);
            self.tset(Tb::Ct, cti, n);
            let f = self.tget(Tb::Ct, cti + 1);
            let f = self.merge_file(Src::Saved, f);
            self.tset(Tb::Ct, cti + 1, f);
            if self.tget(Tb::Ct, cti + 3) & 0x8000 != 0 { self.copy_instance_name(Src::Saved, 0, cti, cti); }
            cti += CT_WORDS + 2 * (self.tget(Tb::Ct, cti + 3) & 0x7FFF);
        }
        // CopyModules
        let mut mti = 0;
        while mti < self.size(Tb::Mt) {
            wr.header[10] += 1;
            let n = self.tget(Tb::Mt, mti);
            let n = self.map_name(Src::Saved, n);
            self.tset(Tb::Mt, mti, n);
            let f = self.tget(Tb::Mt, mti + 1);
            let f = self.merge_file(Src::Saved, f);
            self.tset(Tb::Mt, mti + 1, f);
            if self.mt_flags(mti) & 0x2000 != 0 { self.copy_instance_name(Src::Saved, 1, mti, mti); }
            mti += MT_WORDS;
        }
        // CopySpaces
        let mut spi = 0;
        while spi < self.size(Tb::Sp) {
            let n = self.tget(Tb::Sp, spi + 1);
            let n = self.map_name(Src::Saved, n);
            self.tset(Tb::Sp, spi + 1, n);
            let len = self.tget(Tb::Sp, spi + 2);
            for i in 0..len {
                let n = self.tget(Tb::Sp, spi + 3 + 2 * i);
                let n = self.map_name(Src::Saved, n);
                self.tset(Tb::Sp, spi + 3 + 2 * i, n);
            }
            spi += 3 + 2 * len;
        }
        // CopyFramePacks
        let mut fpi = 0;
        while fpi < self.size(Tb::Fp) {
            let n = self.tget(Tb::Fp, fpi);
            let n = self.map_name(Src::Saved, n);
            self.tset(Tb::Fp, fpi, n);
            fpi += 2 + self.tget(Tb::Fp, fpi + 1);
        }
        if let Tl::Sub(c) = self.tree[root_node].son[2] {
            for t in self.list_items(self.tree[c].son[0]) { self.copy_import(&mut wr, t)?; }
            for t in self.list_items(self.tree[c].son[1]) { self.copy_export(&mut wr, t)?; }
            if self.tree[c].attr2 { self.export_all_interface_records(&mut wr, c)?; }
        }

        // WriteBcd
        if self.opts.copy_symbols { self.enter_missing_symbol_files(&wr); }
        // InitBcdHeader
        if wr.header[14] == 0 { wr.header[14] = self.get_gfi(0); }
        let order = [Tb::Ct, Tb::Mt, Tb::Imp, Tb::Exp, Tb::En, Tb::Sg, Tb::Ft, Tb::Nt, Tb::Typ, Tb::Tm, Tb::Sp, Tb::Fp, Tb::Lf, Tb::At, Tb::Ap];
        let ss_words = self.ss.words_over(self.saved.as_ref().map(|s| &s.ss));
        let mut d = HEADER_WORDS;
        wr.header[16] = d as u16;
        wr.header[17] = ss_words.len() as u16;
        d += ss_words.len();
        for t in order {
            let p = header_pair(t);
            wr.header[p] = d as u16;
            wr.header[p + 1] = self.size(t);
            d += self.size(t) as usize;
        }
        let n_pages = pages_for_words(d);
        wr.header[13] |= n_pages << 8;
        // OpenOutputStream
        let version = [((self.opts.net as u16) << 8) | self.opts.host as u16, self.opts.time as u16, (self.opts.time >> 16) as u16];
        wr.header[1..4].copy_from_slice(&version);
        wr.header[0] = VERSION_ID;
        let mut out = Out::default();
        let mut next_bcd_page = n_pages as usize;
        let mut code_file = None;
        let mut symbol_file = None;
        if self.opts.copy_code {
            let (np, f) = self.move_code_segments(&mut wr, &mut out, next_bcd_page, version)?;
            if let Some(f) = f { code_file = Some(f); } else { next_bcd_page = np; }
        }
        if self.opts.copy_symbols {
            let (np, f) = self.move_symbol_segments(&mut wr, &mut out, next_bcd_page, version)?;
            if let Some(f) = f { symbol_file = Some(f); } else { next_bcd_page = np; }
        }
        let _ = next_bcd_page;
        if wr.packing { self.fix_all_sgis(&wr); }
        // header and tables (tables may have changed while copying code)
        let ss_words = self.ss.words_over(self.saved.as_ref().map(|s| &s.ss));
        out.pos = 0;
        out.put(&wr.header);
        out.put(&ss_words);
        for t in order { let v = self.t[t as usize].clone(); out.put(&v); }
        // Pilot files are whole pages
        let len = out.w.len().div_ceil(WORDS_PER_PAGE) * WORDS_PER_PAGE;
        out.w.resize(len, 0);
        Ok(Output {
            bcd: out.w, code_file, symbol_file, log: std::mem::take(&mut self.log), errors: self.errors, warnings: self.warnings,
            n_modules: wr.header[10], n_configs: wr.header[9], n_pages,
        })
    }

    fn map_segments(&mut self, class: u16) {
        let mut sgi = 0;
        while sgi < self.size(Tb::Sg) {
            if self.tget(Tb::Sg, sgi + 2) & 3 == class {
                let f = self.tget(Tb::Sg, sgi);
                let f = self.merge_file(Src::Saved, f);
                self.tset(Tb::Sg, sgi, f);
            }
            sgi += SG_WORDS;
        }
    }
    fn read_sg_map(&self, wr: &Writer, old: u16) -> u16 { if !wr.packing || old == NULL { old } else { wr.sg_map[(old / SG_WORDS) as usize] } }
    fn make_pack_item(&mut self, wr: &mut Writer, t: Tl) -> Result<()> {
        if t == Tl::Null { return Ok(()); }
        if let Tl::Sub(n) = t {
            if self.tree[n].name != Nn::List { bail!("internal error: PACK list"); }
            if matches!(self.tree[n].son[0], Tl::Sub(_)) {
                for s in self.tree[n].son.clone() { self.make_pack_item(wr, s)?; }
                return Ok(());
            }
        }
        let items = self.list_items(t);
        let newsgi = self.words(Tb::Sg, SG_WORDS);
        self.tset(Tb::Sg, newsgi, wr.codemap.unwrap_or(FT_SELF));
        let mut mods = vec![NULL; items.len()];
        for (i, it) in items.iter().enumerate() {
            let Tl::Sym(s) = *it else { continue };
            match self.st[s].body {
                Body::External { map: Map::Module(m), .. } if m != NULL => {
                    mods[i] = m;
                    let name = { let nm = self.tget(Tb::Mt, m); String::from_utf8_lossy(&self.src_name(Src::Saved, nm)).into_owned() };
                    if self.mt_flags(m) & 0x0040 == 0 { self.error(format!("{name} is packaged and cannot be PACKed")); }
                    else if self.read_sg_map(wr, self.tget(Tb::Mt, m + 3)) != NULL { self.error(format!("{name} cannot be PACKed twice")); }
                    else { let o = self.tget(Tb::Mt, m + 3); if o != NULL { wr.sg_map[(o / SG_WORDS) as usize] = newsgi; } }
                }
                _ => { let n = self.sti_name(s); self.error(format!("{n} cannot be PACKed")); }
            }
        }
        wr.pack_items.push((newsgi, mods));
        Ok(())
    }
    fn fill_in_sg_map(&mut self, wr: &mut Writer) {
        for i in 0..wr.sg_map.len() {
            if wr.sg_map[i] != NULL { continue; }
            let old = i as u16 * SG_WORDS;
            let rec = self.rd_range(Src::Saved, Tb::Sg, old, SG_WORDS);
            let new = self.words(Tb::Sg, SG_WORDS);
            let file = if rec[2] & 3 == 1 {
                if self.opts.copy_symbols { wr.symbolmap.unwrap_or(FT_SELF) } else { self.merge_file(Src::Saved, rec[0]) }
            } else { wr.codemap.unwrap_or(FT_SELF) };
            self.tset(Tb::Sg, new, file);
            self.tset(Tb::Sg, new + 1, rec[1]);
            self.tset(Tb::Sg, new + 2, rec[2]);
            wr.sg_map[i] = new;
        }
    }
    fn fix_all_sgis(&mut self, wr: &Writer) {
        let mut mti = 0;
        while mti < self.size(Tb::Mt) {
            let a = self.read_sg_map(wr, self.tget(Tb::Mt, mti + 3));
            self.tset(Tb::Mt, mti + 3, a);
            let b = self.read_sg_map(wr, self.tget(Tb::Mt, mti + 6));
            self.tset(Tb::Mt, mti + 6, b);
            mti += MT_WORDS;
        }
        let mut spi = 0;
        while spi < self.size(Tb::Sp) {
            let a = self.read_sg_map(wr, self.tget(Tb::Sp, spi));
            self.tset(Tb::Sp, spi, a);
            spi += 3 + 2 * self.tget(Tb::Sp, spi + 2);
        }
    }
    fn copy_import(&mut self, wr: &mut Writer, t: Tl) -> Result<()> {
        let sti = match t {
            Tl::Sym(s) => s,
            Tl::Sub(n) => match self.tree[n].son[0] { Tl::Sym(s) => s, _ => bail!("internal error: CopyImport") },
            _ => bail!("internal error: CopyImport"),
        };
        let old = self.st[sti].impi;
        if old == NULL { return Ok(()); }
        let iti = self.enter_import(Src::Saved, old, true);
        let f = self.tget(Tb::Imp, iti + 2);
        let f = self.merge_file(Src::Saved, f);
        self.tset(Tb::Imp, iti + 2, f);
        if wr.header[14] == 0 { wr.header[14] = self.tget(Tb::Imp, iti + 3); }
        wr.header[11] += 1;
        wr.header[15] += 1;
        Ok(())
    }
    fn copy_export(&mut self, wr: &mut Writer, t: Tl) -> Result<()> {
        let sti = match t {
            Tl::Sym(s) => s,
            Tl::Sub(n) => match self.tree[n].son[0] { Tl::Sym(s) => s, _ => bail!("internal error: CopyExport") },
            _ => bail!("internal error: CopyExport"),
        };
        match self.st[sti].body {
            Body::External { map: Map::Interface(old), .. } if old != NULL => {
                let e = self.enter_export(Src::Saved, old, true);
                let size = self.exp_size(Src::Saved, old);
                for k in 0..2 * size { let v = self.rd(Src::Saved, Tb::Exp, old + 3 + k); self.tset(Tb::Exp, e + 3 + k, v); }
                let f = self.tget(Tb::Exp, e + 2);
                let f = self.merge_file(Src::Saved, f);
                self.tset(Tb::Exp, e + 2, f);
            }
            Body::External { map: Map::Module(m), .. } if m != NULL => { self.new_export_for_module(m); }
            _ => return Ok(()),
        }
        wr.header[12] += 1;
        Ok(())
    }
    fn new_export_for_module(&mut self, mti: u16) -> u16 {
        let eti = self.words(Tb::Exp, EXP_WORDS + 2);
        let (n, f) = (self.tget(Tb::Mt, mti), self.tget(Tb::Mt, mti + 1));
        self.tset(Tb::Exp, eti, n);
        self.tset(Tb::Exp, eti + 1, 1 << 8); // size 1, port module
        self.tset(Tb::Exp, eti + 2, f);
        self.tset(Tb::Exp, eti + 3, (TAG_VAR << 14) | (mti / MT_WORDS + 1));
        self.tset(Tb::Exp, eti + 4, 0);
        eti
    }
    fn export_all_interface_records(&mut self, wr: &mut Writer, outer: usize) -> Result<()> {
        let cx = self.context_for_tree(self.tree[outer].son[3])?;
        for sti in self.cx[cx].clone() {
            if self.st[sti].filename { continue; }
            let Body::External { map: Map::Interface(old), .. } = self.st[sti].body else { continue };
            if old == NULL { continue; }
            let oldrec = self.rd_range(Src::Saved, Tb::Exp, old, EXP_WORDS);
            let mut e = 0;
            let mut already = false;
            while e < self.size(Tb::Exp) {
                if (0..EXP_WORDS).all(|k| self.tget(Tb::Exp, e + k) == oldrec[k as usize]) { already = true; break; }
                e += EXP_WORDS + 2 * (self.tget(Tb::Exp, e + 1) >> 8);
            }
            if already { continue; }
            let n = self.enter_export(Src::Saved, old, true);
            let size = self.exp_size(Src::Saved, old);
            for k in 0..2 * size { let v = self.rd(Src::Saved, Tb::Exp, old + 3 + k); self.tset(Tb::Exp, n + 3 + k, v); }
            let f = self.tget(Tb::Exp, n + 2);
            let f = self.merge_file(Src::Saved, f);
            self.tset(Tb::Exp, n + 2, f);
            wr.header[12] += 1;
        }
        Ok(())
    }

    /// Old segments: the saved table when packing, else the current one.
    fn old_segments(&self, wr: &Writer) -> Vec<u16> {
        let n = if wr.packing { wr.sg_map.len() as u16 * SG_WORDS } else { self.size(Tb::Sg) };
        (0..n).step_by(SG_WORDS as usize).collect()
    }
    fn old_sg(&self, wr: &Writer, sgi: u16) -> [u16; 3] {
        let src = if wr.packing { Src::Saved } else { Src::Local };
        [self.rd(src, Tb::Sg, sgi), self.rd(src, Tb::Sg, sgi + 1), self.rd(src, Tb::Sg, sgi + 2)]
    }
    /// The file of an old segment (in the saved file table), read whole.
    fn file_for_sgi(&mut self, wr: &Writer, sgi: u16) -> Option<(String, Vec<u16>)> {
        let seg = self.old_sg(wr, sgi);
        if sgi == NULL || seg[0] >= FT_SELF { return None; }
        let n = self.rd(Src::Saved, Tb::Ft, seg[0]);
        let name = String::from_utf8_lossy(&self.src_name(Src::Saved, n)).into_owned();
        let path = self.find_bcd_file(&name)?;
        let w = to_words(&std::fs::read(path).ok()?);
        Some((name, w))
    }
    /// Read an old segment's pages, checking the file's version stamp.
    fn read_old_seg(&mut self, wr: &Writer, sgi: u16, what: &str) -> Option<Vec<u16>> {
        let seg = self.old_sg(wr, sgi);
        let Some((name, w)) = self.file_for_sgi(wr, sgi) else {
            let n = if seg[0] < FT_SELF { let nm = self.rd(Src::Saved, Tb::Ft, seg[0]); String::from_utf8_lossy(&self.src_name(Src::Saved, nm)).into_owned() } else { "?".into() };
            self.error(format!("{n} could not be opened to copy {what}"));
            return None;
        };
        let want = [self.rd(Src::Saved, Tb::Ft, seg[0] + 1), self.rd(Src::Saved, Tb::Ft, seg[0] + 2), self.rd(Src::Saved, Tb::Ft, seg[0] + 3)];
        if w.len() < 4 || w[1..4] != want {
            self.error(format!("{name} on disk has an incorrect version"));
            return None;
        }
        let pages = (seg[2] >> 8) as usize + ((seg[2] >> 2) & 0x3F) as usize;
        let start = (seg[1] as usize).saturating_sub(1) * WORDS_PER_PAGE;
        let mut v = w.get(start..).unwrap_or(&[]).to_vec();
        v.resize(pages * WORDS_PER_PAGE, 0);
        Some(v)
    }
    fn set_copied(&self, wr: &mut Writer, sgi: u16) { wr.copy_map[(sgi / SG_WORDS) as usize] = true; }
    fn copied(&self, wr: &Writer, sgi: u16) -> bool { wr.copy_map[(sgi / SG_WORDS) as usize] }

    fn move_code_segments(&mut self, wr: &mut Writer, bcd_out: &mut Out, next_bcd_page: usize, version: Stamp) -> Result<(usize, Option<(String, Vec<u16>)>)> {
        let codemap = wr.codemap.unwrap();
        let mut sep = Out::default();
        let separate = codemap != FT_SELF;
        let mut next_page = if separate {
            let v = [version[0], version[1].wrapping_add(1), version[2].wrapping_add(if version[1] == 0xFFFF { 1 } else { 0 })];
            self.set_file_version(codemap, v);
            let mut h = [0u16; HEADER_WORDS];
            h[1..4].copy_from_slice(&v);
            h[4..7].copy_from_slice(&self.opts.binder_version);
            h[7] = NULL;
            h[8] = NULL;
            sep.put(&h);
            pages_for_words(HEADER_WORDS) as usize
        } else { next_bcd_page };
        let out: &mut Out = if separate { &mut sep } else { bcd_out };
        // PackCodeSegments
        for (newsgi, items) in wr.pack_items.clone() {
            out.at_page(next_page);
            let mut offset: u32 = 0;
            self.tset(Tb::Sg, newsgi + 1, next_page as u16 + 1);
            for mti in items {
                if mti == NULL { continue; }
                let flags = self.mt_flags(mti);
                if flags >> 14 == LinkLoc::Code as u16 && flags & 0x0010 == 0 {
                    let n = self.add_links_to_code_segment(wr, out, mti, offset as u16, true);
                    offset += n as u32;
                    continue;
                }
                let old = self.tget(Tb::Mt, mti + 3);
                if old == NULL || self.copied(wr, old) || self.old_sg(wr, old)[0] == NULL { continue; }
                self.set_copied(wr, old);
                let Some(seg) = self.read_old_seg(wr, old, "code") else { continue };
                while offset % ALIGNMENT as u32 != 0 { out.put(&[0]); offset += 1; }
                let mut valid = 0u16;
                let mut m = 0;
                while m < self.size(Tb::Mt) {
                    if self.tget(Tb::Mt, m + 3) == old {
                        let length = self.tget(Tb::Mt, m + 4) + (self.tget(Tb::Mt, m + 5) + 1) / 2;
                        let o = self.tget(Tb::Mt, m + 4);
                        self.tset(Tb::Mt, m + 4, o + offset as u16);
                        let f = self.mt_flags(m);
                        self.tset(Tb::Mt, m + 8, f | 0x0020);
                        if length > valid { valid = length; }
                    }
                    m += MT_WORDS;
                }
                out.put(&seg[..(valid as usize).min(seg.len())]);
                offset += valid as u32;
            }
            if offset > 0xFFFF - WORDS_PER_PAGE as u32 { self.error("a PACK is too large".into()); }
            let pages = pages_for_words(offset as usize);
            let s2 = self.tget(Tb::Sg, newsgi + 2);
            self.tset(Tb::Sg, newsgi + 2, (pages << 8) | (s2 & 0xFF));
            next_page += pages as usize;
        }
        // AddLinks
        let mut mti = 0;
        while mti < self.size(Tb::Mt) {
            let flags = self.mt_flags(mti);
            if flags >> 14 == LinkLoc::Code as u16 && flags & 0x0010 == 0 && flags & 0x0040 != 0 {
                if flags & 0x0020 != 0 {
                    let n = self.ss.str(self.tget(Tb::Mt, mti));
                    self.error(format!("{n} was previously PACKed and can not now have code links added"));
                } else {
                    out.at_page(next_page);
                    let words = self.add_links_to_code_segment(wr, out, mti, 0, false);
                    let pages = pages_for_words(words as usize);
                    let new = self.read_sg_map(wr, self.tget(Tb::Mt, mti + 3));
                    if new != NULL {
                        self.tset(Tb::Sg, new, codemap);
                        self.tset(Tb::Sg, new + 1, next_page as u16 + 1);
                        let s2 = self.tget(Tb::Sg, new + 2);
                        self.tset(Tb::Sg, new + 2, (pages << 8) | (s2 & 0xFF));
                    }
                    next_page += pages as usize;
                }
            }
            mti += MT_WORDS;
        }
        // MoveOne: the remaining code segments
        for old in self.old_segments(wr) {
            let seg = self.old_sg(wr, old);
            if seg[2] & 3 != 0 || seg[0] == NULL || self.copied(wr, old) { continue; }
            self.set_copied(wr, old);
            out.at_page(next_page);
            let pages = (seg[2] >> 8) as usize + ((seg[2] >> 2) & 0x3F) as usize;
            if let Some(data) = self.read_old_seg(wr, old, "code") { out.put(&data); }
            let new = self.read_sg_map(wr, old);
            self.tset(Tb::Sg, new, codemap);
            self.tset(Tb::Sg, new + 1, next_page as u16 + 1);
            next_page += pages;
        }
        if separate {
            let name = self.opts.code_name.clone().unwrap_or_default();
            let len = sep.w.len().div_ceil(WORDS_PER_PAGE) * WORDS_PER_PAGE;
            sep.w.resize(len, 0);
            Ok((next_bcd_page, Some((name, sep.w))))
        } else { Ok((next_page, None)) }
    }

    fn add_links_to_code_segment(&mut self, wr: &mut Writer, out: &mut Out, mti: u16, mut offset: u16, packed: bool) -> u16 {
        let sgi = self.tget(Tb::Mt, mti + 3);
        if sgi == NULL || self.copied(wr, sgi) || self.old_sg(wr, sgi)[0] == NULL { return 0; }
        let Some(seg) = self.read_old_seg(wr, sgi, "code") else { return 0 };
        self.set_copied(wr, sgi);
        let code_words = (self.tget(Tb::Mt, mti + 5) + 1) / 2;
        let lf = self.tget(Tb::Mt, mti + 7);
        let mut link_words = if lf == NULL { 0 } else { self.tget(Tb::Lf, lf) * 2 };
        let mut prefix = 0;
        if offset == 0 && link_words != 0 {
            prefix = 1;
            out.put(&[link_words + ALIGNMENT - (link_words % ALIGNMENT)]);
            offset += 1;
        }
        if (offset + link_words) % ALIGNMENT != 0 { link_words += ALIGNMENT - ((offset + link_words) % ALIGNMENT); }
        offset += link_words;
        let mut m = 0;
        while m < self.size(Tb::Mt) {
            if self.tget(Tb::Mt, m + 3) == sgi {
                let f = self.mt_flags(m);
                self.tset(Tb::Mt, m + 8, (f | 0x0010) & !0x0020 | if packed { 0x0020 } else { 0 });
                let o = self.tget(Tb::Mt, m + 4);
                self.tset(Tb::Mt, m + 4, o + offset);
            }
            m += MT_WORDS;
        }
        out.put(&vec![0; link_words as usize]);
        out.put(&seg[..(code_words as usize).min(seg.len())]);
        prefix + link_words + code_words
    }

    fn enter_missing_symbol_files(&mut self, wr: &Writer) {
        for sgi in self.old_segments(wr) {
            let seg = self.old_sg(wr, sgi);
            if seg[2] & 3 == 1 && seg[0] != NULL && !self.copied(wr, sgi) && self.file_for_sgi(wr, sgi).is_none() {
                self.merge_file(Src::Saved, seg[0]);
            }
        }
    }

    fn move_symbol_segments(&mut self, wr: &mut Writer, bcd_out: &mut Out, next_bcd_page: usize, version: Stamp) -> Result<(usize, Option<(String, Vec<u16>)>)> {
        let symbolmap = wr.symbolmap.unwrap();
        let mut sep = Out::default();
        let separate = symbolmap != FT_SELF;
        let mut next_page = if separate {
            let v = [version[0], version[1].wrapping_add(2), version[2].wrapping_add(if version[1] >= 0xFFFE { 1 } else { 0 })];
            self.set_file_version(symbolmap, v);
            let mut h = [0u16; HEADER_WORDS];
            h[1..4].copy_from_slice(&v);
            h[4..7].copy_from_slice(&self.opts.binder_version);
            h[7] = NULL;
            h[8] = NULL;
            sep.put(&h);
            pages_for_words(HEADER_WORDS) as usize
        } else { next_bcd_page };
        let out: &mut Out = if separate { &mut sep } else { bcd_out };
        for old in self.old_segments(wr) {
            let seg = self.old_sg(wr, old);
            if seg[2] & 3 != 1 || seg[0] == NULL || self.copied(wr, old) { continue; }
            self.set_copied(wr, old);
            let pages = (seg[2] >> 8) as usize + ((seg[2] >> 2) & 0x3F) as usize;
            let new = self.read_sg_map(wr, old);
            out.at_page(next_page);
            let found = match self.file_for_sgi(wr, old) {
                None => {
                    let n = { let nm = self.rd(Src::Saved, Tb::Ft, seg[0]); String::from_utf8_lossy(&self.src_name(Src::Saved, nm)).into_owned() };
                    self.warning(format!("{n} could not be opened to copy symbols"));
                    None
                }
                Some(_) => self.read_old_seg(wr, old, "symbols"),
            };
            match found {
                None => {
                    for k in 0..3 { self.tset(Tb::Sg, new + k, seg[k as usize]); }
                    let f = self.merge_file(Src::Saved, seg[0]);
                    self.tset(Tb::Sg, new, f);
                }
                Some(data) => {
                    out.put(&data);
                    self.tset(Tb::Sg, new, symbolmap);
                    self.tset(Tb::Sg, new + 1, next_page as u16 + 1);
                    next_page += pages;
                }
            }
        }
        if separate {
            let name = self.opts.symbol_name.clone().unwrap_or_default();
            let len = sep.w.len().div_ceil(WORDS_PER_PAGE) * WORDS_PER_PAGE;
            sep.w.resize(len, 0);
            Ok((next_bcd_page, Some((name, sep.w))))
        } else { Ok((next_page, None)) }
    }
}

/// Bind a configuration.  `src` is the .config text.
pub fn bind(src: &[u8], opts: Options) -> Result<Output> {
    let mut b = Binder {
        opts, ss: Ss::new(), tree: Vec::new(), st: Vec::new(), cx: Vec::new(),
        t: Default::default(), next_gfi: 1, next_dummy_gfi: 1, output_fti: NULL, type_exported: false,
        n_modules: 0, log: String::new(), errors: 0, warnings: 0, file_cache: HashMap::new(),
        current_ctx: 0, directory_ctx: 0, bcd: None, bcd_fti: NULL, file_map: Vec::new(),
        cur_cx: None, load_cx: None, load_tree: None, load_expi: NULL, pack_sti: None, current_cti: NULL,
        current_op: Op::Plus, current_parms: Tl::Null, exports_all: false, any_type_exporting: false,
        process_exports: Assigner::Verify, lhs: Tl::Null, current_item_links: LinkLoc::DontCare,
        next_local_gfi: 1, rels: Vec::new(), rel: 0, final_first_dummy: 0, gf_map: Vec::new(), rel_map: Vec::new(),
        saved: None,
    };
    // Pass 1: parse
    let toks = scan(src)?;
    let root = {
        let mut p = Parser { toks, p: 0, b: &mut b, links: LinkLoc::DontCare, exports_all: false };
        p.source()?
    };
    b.build_semantic_entries(root)?;
    let bcd_name = b.opts.bcd_name.clone();
    b.output_fti = b.enter_file(&bcd_name);
    // Pass 2: load
    b.load_root(root)?;
    // Pass 3: bind
    b.bind_root()?;
    if b.errors > 0 {
        return Ok(Output { bcd: Vec::new(), code_file: None, symbol_file: None, log: b.log, errors: b.errors, warnings: b.warnings, n_modules: 0, n_configs: 0, n_pages: 0 });
    }
    // Passes 4 and 5: create and write
    b.create_and_write(root)
}

/// Mesa time (seconds since 1 January 1901) of a file's modification time.
pub fn mesa_time(t: std::time::SystemTime) -> u32 {
    let unix = t.duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    (unix + 2_177_452_800) as u32
}

/// Parse a version stamp written `net#host#time` (time in hex, as `info`
/// prints it), or a plain hex time.
pub fn parse_stamp(s: &str) -> Result<Stamp> {
    let parts: Vec<&str> = s.split('#').collect();
    let (net, host, time) = match parts.as_slice() {
        [t] => (0, 0, *t),
        [n, h, t] => (n.parse::<u8>()?, h.parse::<u8>()?, *t),
        _ => bail!("a version stamp is net#host#time (time in hex) or a hex time: {s}"),
    };
    let t = u32::from_str_radix(time.trim_start_matches("0x"), 16).with_context(|| format!("bad time in {s}"))?;
    Ok([(net as u16) << 8 | host as u16, t as u16, (t >> 16) as u16])
}

pub fn default_options(config: &Path) -> Options {
    let stem = config.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "out".into());
    let dir = config.parent().map(|p| if p.as_os_str().is_empty() { PathBuf::from(".") } else { p.to_path_buf() }).unwrap_or_else(|| PathBuf::from("."));
    let mtime = std::fs::metadata(config).and_then(|m| m.modified()).map(mesa_time).unwrap_or(0);
    let now = mesa_time(std::time::SystemTime::now());
    Options {
        search: vec![dir],
        copy_code: true, copy_symbols: false, copy_all: false,
        code_name: None, symbol_name: None,
        bcd_name: format!("{stem}.bcd"),
        source_name: config.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default(),
        source_version: [0, mtime as u16, (mtime >> 16) as u16],
        binder_version: [0, 0xEA03, 0xA2F9],
        net: 0, host: 0, time: now,
        args: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_table() {
        let mut s = Ss::new();
        assert_eq!(s.enter(b"WSTool.config"), 2);
        assert_eq!(s.enter(b"WSInfoClientImpl"), 16);
        assert_eq!(s.enter(b"WSTool.config"), 2);
        assert_eq!(s.find_equivalent(b"wstool.CONFIG"), Some(2));
        assert_eq!(s.words()[..2], [32, 32]);
    }

    #[test]
    fn parse_config() {
        let mut b = Binder {
            opts: default_options(Path::new("x.config")), ss: Ss::new(), tree: Vec::new(), st: Vec::new(), cx: Vec::new(),
            t: Default::default(), next_gfi: 1, next_dummy_gfi: 1, output_fti: NULL, type_exported: false,
            n_modules: 0, log: String::new(), errors: 0, warnings: 0, file_cache: HashMap::new(),
            current_ctx: 0, directory_ctx: 0, bcd: None, bcd_fti: NULL, file_map: Vec::new(),
            cur_cx: None, load_cx: None, load_tree: None, load_expi: NULL, pack_sti: None, current_cti: NULL,
            current_op: Op::Plus, current_parms: Tl::Null, exports_all: false, any_type_exporting: false,
            process_exports: Assigner::Verify, lhs: Tl::Null, current_item_links: LinkLoc::DontCare,
            next_local_gfi: 1, rels: Vec::new(), rel: 0, final_first_dummy: 0, gf_map: Vec::new(), rel_map: Vec::new(),
            saved: None,
        };
        let src = b"-- comment\rA: CONFIGURATION LINKS: CODE IMPORTS X, Y EXPORTS ALL, Z CONTROL M =\r{ M; N[] LINKS: FRAME; [P] _ Q[X]; I: CONFIG = BEGIN K; END; R _ S THEN T }.";
        let toks = scan(src).unwrap();
        let root = Parser { toks, p: 0, b: &mut b, links: LinkLoc::DontCare, exports_all: false }.source().unwrap();
        b.build_semantic_entries(root).unwrap();
        let Tl::Sub(r) = root else { panic!() };
        let Tl::Sub(c) = b.tree[r].son[2] else { panic!() };
        assert!(b.tree[c].attr2, "EXPORTS ALL");
        assert_eq!(b.list_length(b.tree[c].son[4]), 5);
    }
}
