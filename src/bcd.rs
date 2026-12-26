//! Binary Configuration Descriptions (BCDs), BcdDefs.VersionID 6103.
//!
//! A BCD starts with a 48-word header followed by tables addressed by
//! (offset, limit) pairs in the header; record indexes ("relative
//! pointers") are word offsets inside their table.  Layouts follow
//! BcdDefs.mesa (Pilot 12/15, Mesa 12..15); see docs/formats.md.

use crate::words::*;
use anyhow::{bail, Context, Result};
use std::collections::HashMap;
use std::fmt;

pub const VERSION_ID: u16 = 6103;
pub const HEADER_WORDS: usize = 48;
pub const FT_NULL: u16 = 0xFFFF;
pub const FT_SELF: u16 = 0xFFFE;
pub const NULL_INDEX: u16 = 0xFFFF;
pub const NULL_NAME: u16 = 1;

/// The header's tables, in header order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum T { Ss, Ct, Mt, Imp, Exp, En, Sg, Ft, Sp, Nt, Typ, Tm, Fp, Lf, At, Ap }
pub const TABLES: [T; 16] = [T::Ss, T::Ct, T::Mt, T::Imp, T::Exp, T::En, T::Sg, T::Ft, T::Sp, T::Nt, T::Typ, T::Tm, T::Fp, T::Lf, T::At, T::Ap];

/// TimeStamp.Stamp: net, host bytes and a LONG CARDINAL time (raw words).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Stamp(pub [u16; 3]);
impl fmt::Display for Stamp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let [a, lo, hi] = self.0;
        write!(f, "{}#{}#{:08X}", a >> 8, a & 0xFF, long(lo, hi))
    }
}
impl fmt::Debug for Stamp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { fmt::Display::fmt(self, f) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkTag { Procedure, Signal, Variable, Type }

/// BcdDefs.Link: tag (2 bits), gfi (14 bits), then ep / index / offset / typeID.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Link { pub w0: u16, pub w1: u16 }
impl Link {
    pub fn tag(&self) -> LinkTag {
        [LinkTag::Procedure, LinkTag::Signal, LinkTag::Variable, LinkTag::Type][(self.w0 >> 14) as usize]
    }
    pub fn gfi(&self) -> u16 { self.w0 & 0x3FFF }
    pub fn ep(&self) -> u16 { self.w1 }
    pub fn new(tag: LinkTag, gfi: u16, ep: u16) -> Link { Link { w0: (tag as u16) << 14 | (gfi & 0x3FFF), w1: ep } }
    pub fn is_null(&self) -> bool { self.w0 == 0 && self.w1 == 0 }
    pub fn is_unbound(&self) -> bool { self.w0 == 0x8000 && self.w1 == 0 }
    pub fn tag_name(&self) -> &'static str {
        match self.tag() { LinkTag::Procedure => "proc", LinkTag::Signal => "signal", LinkTag::Variable => "var", LinkTag::Type => "type" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameeKind { Config, Module, Import, Export }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Namee { pub kind: NameeKind, pub index: u16 }
impl Namee {
    fn from(w0: u16, w1: u16) -> Namee {
        let kind = [NameeKind::Config, NameeKind::Module, NameeKind::Import, NameeKind::Export][(w0 & 3) as usize];
        Namee { kind, index: w1 }
    }
}

#[derive(Clone, Debug)]
pub struct Config { pub off: u16, pub name: u16, pub file: u16, pub parent: u16, pub named_instance: bool, pub controls: Vec<Namee> }

#[derive(Clone, Debug)]
pub struct Module {
    pub off: u16, pub name: u16, pub file: u16, pub config: u16,
    pub sgi: u16, pub code_offset: u16, pub code_length: u16,
    pub sseg: u16, pub links: u16, pub flags: u16, pub framesize: u16,
    pub entries: u16, pub atoms: u16,
}
impl Module {
    /// LinkLocation {frame, code, dontcare}.
    pub fn link_loc(&self) -> u16 { bits(self.flags, 0, 1) }
    pub fn flag_names(&self) -> Vec<&'static str> {
        const N: [&str; 10] = ["namedInstance", "initial", "boundsChecks", "nilChecks", "tableCompiled",
            "residentFrame", "crossJumped", "packageable", "packed", "linkspace"];
        (0..10).filter(|&i| bit(self.flags, 2 + i as u32)).map(|i| N[i]).collect()
    }
}

#[derive(Clone, Debug)]
pub struct Import { pub off: u16, pub name: u16, pub port_module: bool, pub named_instance: bool, pub file: u16, pub gfi: u16 }

#[derive(Clone, Debug)]
pub struct Export {
    pub off: u16, pub name: u16, pub port_module: bool, pub named_instance: bool,
    pub type_exported: bool, pub file: u16, pub links: Vec<Link>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SegClass { Code, Symbols, AcMap, Other }
#[derive(Clone, Copy, Debug)]
pub struct Segment { pub off: u16, pub file: u16, pub base: u16, pub pages: u16, pub extra_pages: u16, pub class: SegClass }

#[derive(Clone, Copy, Debug)]
pub struct FileRef { pub off: u16, pub name: u16, pub version: Stamp }

#[derive(Clone, Debug)]
pub struct Space { pub off: u16, pub seg: u16, pub name: u16, pub spaces: Vec<(u16, bool, u16, u16)> }

#[derive(Clone, Debug)]
pub struct FramePack { pub off: u16, pub name: u16, pub modules: Vec<u16> }

/// A parsed BCD.  `w` holds the BCD's own pages; `file` the whole file
/// (code and symbol segments with file = FTSelf live there).
#[derive(Clone)]
pub struct Bcd {
    pub w: Vec<u16>,
    pub file: Vec<u16>,
    tables: [(u16, u16); 16],
}

impl Bcd {
    /// Parse the BCD whose header is at word `at` of `file`.
    pub fn parse_at(file: &[u16], at: usize) -> Result<Bcd> {
        if file.len() < at + HEADER_WORDS {
            bail!("too short for a BCD header");
        }
        let h = &file[at..];
        if h[0] != VERSION_ID {
            bail!("not a BCD: version word is {} (expected {VERSION_ID})", h[0]);
        }
        let mut tables = [(0u16, 0u16); 16];
        let mut end = HEADER_WORDS;
        for (i, t) in tables.iter_mut().enumerate() {
            *t = (h[16 + 2 * i], h[17 + 2 * i]);
            end = end.max(t.0 as usize + t.1 as usize);
        }
        let n = end.max(bits(h[13], 0, 7) as usize * WORDS_PER_PAGE).min(file.len() - at);
        Ok(Bcd { w: file[at..at + n].to_vec(), file: if at == 0 { file.to_vec() } else { Vec::new() }, tables })
    }

    pub fn parse(file: &[u16]) -> Result<Bcd> { Self::parse_at(file, 0) }

    pub fn read(path: &std::path::Path) -> Result<Bcd> {
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        Self::parse(&to_words(&bytes)).with_context(|| format!("{}", path.display()))
    }

    pub fn table(&self, t: T) -> (u16, u16) { self.tables[t as usize] }
    fn tw(&self, t: T, i: u16) -> u16 {
        let (o, _) = self.table(t);
        self.w.get(o as usize + i as usize).copied().unwrap_or(0)
    }

    // ---- header
    pub fn version(&self) -> Stamp { Stamp([self.w[1], self.w[2], self.w[3]]) }
    pub fn creator(&self) -> Stamp { Stamp([self.w[4], self.w[5], self.w[6]]) }
    pub fn source_file(&self) -> u16 { self.w[7] }
    pub fn unpackaged_file(&self) -> u16 { self.w[8] }
    pub fn n_configs(&self) -> u16 { self.w[9] }
    pub fn n_modules(&self) -> u16 { self.w[10] }
    pub fn n_imports(&self) -> u16 { self.w[11] }
    pub fn n_exports(&self) -> u16 { self.w[12] }
    pub fn n_pages(&self) -> u16 { bits(self.w[13], 0, 7) }
    pub fn definitions(&self) -> bool { bit(self.w[13], 8) }
    pub fn repackaged(&self) -> bool { bit(self.w[13], 9) }
    pub fn type_exported(&self) -> bool { bit(self.w[13], 10) }
    pub fn table_compiled(&self) -> bool { bit(self.w[13], 11) }
    pub fn first_dummy(&self) -> u16 { self.w[14] }
    pub fn n_dummies(&self) -> u16 { self.w[15] }

    /// A NameRecord: byte offset into the string table's text, whose
    /// length byte precedes it.
    pub fn name(&self, n: u16) -> String {
        let (o, l) = self.table(T::Ss);
        let base = o as usize * 2 + 4; // StringBody: length, maxlength, then text
        let len_at = base + n as usize - 1;
        if n == 0 || len_at >= (o as usize + l as usize) * 2 || len_at / 2 >= self.w.len() {
            return format!("?name{n}");
        }
        let len = byte_at(&self.w, len_at) as usize;
        let end = (base + n as usize + len).min(self.w.len() * 2);
        String::from_utf8_lossy(&bytes_from(&self.w, base + n as usize, end - base - n as usize)).into_owned()
    }

    pub fn file_name(&self, fti: u16) -> String {
        match fti {
            FT_NULL => "(null)".into(),
            FT_SELF => "(self)".into(),
            _ => self.file(fti).map(|f| self.name(f.name)).unwrap_or_else(|| format!("?ft{fti}")),
        }
    }

    // ---- tables
    pub fn configs(&self) -> Vec<Config> {
        let (_, l) = self.table(T::Ct);
        let mut v = Vec::new();
        let mut i = 0u16;
        while i + 4 <= l {
            let w3 = self.tw(T::Ct, i + 3);
            let n = w3 & 0x7FFF;
            let controls = (0..n).map(|k| Namee::from(self.tw(T::Ct, i + 4 + 2 * k), self.tw(T::Ct, i + 5 + 2 * k))).collect();
            v.push(Config { off: i, name: self.tw(T::Ct, i), file: self.tw(T::Ct, i + 1), parent: self.tw(T::Ct, i + 2), named_instance: bit(w3, 0), controls });
            i += 4 + 2 * n;
        }
        v
    }
    pub fn config(&self, off: u16) -> Option<Config> { self.configs().into_iter().find(|c| c.off == off) }

    pub const MT_WORDS: u16 = 12;
    pub fn modules(&self) -> Vec<Module> {
        let (_, l) = self.table(T::Mt);
        (0..l / Self::MT_WORDS).map(|k| {
            let i = k * Self::MT_WORDS;
            let r = |j| self.tw(T::Mt, i + j);
            Module { off: i, name: r(0), file: r(1), config: r(2), sgi: r(3), code_offset: r(4), code_length: r(5),
                sseg: r(6), links: r(7), flags: r(8), framesize: r(9), entries: r(10), atoms: r(11) }
        }).collect()
    }

    /// Global frame index of each module in a configuration: modules are
    /// assigned consecutive gfis from 1 in module-table order.
    pub fn module_gfi(&self, mt_off: u16) -> u16 { mt_off / Self::MT_WORDS + 1 }

    pub fn imports(&self) -> Vec<Import> {
        let (_, l) = self.table(T::Imp);
        (0..l / 4).map(|k| {
            let i = k * 4;
            let w1 = self.tw(T::Imp, i + 1);
            Import { off: i, name: self.tw(T::Imp, i), port_module: !bit(w1, 0), named_instance: w1 & 0x7FFF != 0, // the last field fills the word
                file: self.tw(T::Imp, i + 2), gfi: self.tw(T::Imp, i + 3) }
        }).collect()
    }

    pub fn exports(&self) -> Vec<Export> {
        let (_, l) = self.table(T::Exp);
        let mut v = Vec::new();
        let mut i = 0;
        while i + 3 <= l {
            let w1 = self.tw(T::Exp, i + 1);
            let size = bits(w1, 0, 7);
            let links = (0..size).map(|k| Link { w0: self.tw(T::Exp, i + 3 + 2 * k), w1: self.tw(T::Exp, i + 4 + 2 * k) }).collect();
            v.push(Export { off: i, name: self.tw(T::Exp, i), port_module: !bit(w1, 8), named_instance: bit(w1, 9),
                type_exported: w1 & 0x3F != 0, file: self.tw(T::Exp, i + 2), links });
            i += 3 + 2 * size;
        }
        v
    }

    /// Entry vector (initial byte PCs) at an EN index.
    pub fn entries(&self, en: u16) -> Vec<u16> {
        if en == NULL_INDEX { return vec![]; }
        let n = self.tw(T::En, en);
        (0..n).map(|k| self.tw(T::En, en + 1 + k)).collect()
    }

    pub fn segments(&self) -> Vec<Segment> {
        let (_, l) = self.table(T::Sg);
        (0..l / 3).map(|k| self.segment(k * 3).unwrap()).collect()
    }
    pub fn segment(&self, sgi: u16) -> Option<Segment> {
        let (_, l) = self.table(T::Sg);
        if sgi == NULL_INDEX || sgi as usize + 3 > l as usize { return None; }
        let w2 = self.tw(T::Sg, sgi + 2);
        let class = [SegClass::Code, SegClass::Symbols, SegClass::AcMap, SegClass::Other][(w2 & 3) as usize];
        Some(Segment { off: sgi, file: self.tw(T::Sg, sgi), base: self.tw(T::Sg, sgi + 1), pages: bits(w2, 0, 7), extra_pages: bits(w2, 8, 13), class })
    }

    pub fn files(&self) -> Vec<FileRef> {
        let (_, l) = self.table(T::Ft);
        (0..l / 4).map(|k| self.file(k * 4).unwrap()).collect()
    }
    pub fn file(&self, fti: u16) -> Option<FileRef> {
        let (_, l) = self.table(T::Ft);
        if fti as usize + 4 as usize > l as usize { return None; }
        Some(FileRef { off: fti, name: self.tw(T::Ft, fti), version: Stamp([self.tw(T::Ft, fti + 1), self.tw(T::Ft, fti + 2), self.tw(T::Ft, fti + 3)]) })
    }

    /// The link fragment at an LF index.
    pub fn links(&self, lf: u16) -> Vec<Link> {
        if lf == NULL_INDEX { return vec![]; }
        let n = self.tw(T::Lf, lf);
        (0..n).map(|k| Link { w0: self.tw(T::Lf, lf + 1 + 2 * k), w1: self.tw(T::Lf, lf + 2 + 2 * k) }).collect()
    }

    pub fn spaces(&self) -> Vec<Space> {
        let (_, l) = self.table(T::Sp);
        let mut v = Vec::new();
        let mut i = 0;
        while i + 3 <= l {
            let n = self.tw(T::Sp, i + 2);
            let spaces = (0..n).map(|k| {
                let w = self.tw(T::Sp, i + 4 + 2 * k);
                (self.tw(T::Sp, i + 3 + 2 * k), bit(w, 0), bits(w, 1, 8), bits(w, 9, 15) + 1)
            }).collect();
            v.push(Space { off: i, seg: self.tw(T::Sp, i), name: self.tw(T::Sp, i + 1), spaces });
            i += 3 + 2 * n;
        }
        v
    }

    pub fn frame_packs(&self) -> Vec<FramePack> {
        let (_, l) = self.table(T::Fp);
        let mut v = Vec::new();
        let mut i = 0;
        while i + 2 <= l {
            let n = self.tw(T::Fp, i + 1);
            v.push(FramePack { off: i, name: self.tw(T::Fp, i), modules: (0..n).map(|k| self.tw(T::Fp, i + 2 + k)).collect() });
            i += 2 + n;
        }
        v
    }

    /// The import whose dummy gfi range holds `gfi` (in a configuration,
    /// imports take consecutive dummy gfis from firstdummy in table order).
    pub fn import_for_gfi(&self, gfi: u16) -> Option<Import> {
        let imps = self.imports();
        let mut best: Option<Import> = None;
        for imp in imps {
            if imp.gfi <= gfi && best.as_ref().map_or(true, |b| imp.gfi >= b.gfi) {
                best = Some(imp);
            }
        }
        best
    }

    /// Words of a segment held in this file (file = FTSelf), or None.
    pub fn segment_words(&self, sg: &Segment) -> Option<&[u16]> {
        if sg.file != FT_SELF || sg.base == 0 || self.file.is_empty() { return None; }
        let start = (sg.base as usize - 1) * WORDS_PER_PAGE;
        let end = (start + sg.pages as usize * WORDS_PER_PAGE).min(self.file.len());
        if start >= end { return None; }
        Some(&self.file[start..end])
    }
}

// ------------------------------------------------------------------ writer

/// Builds a BCD table by table.  Indexes returned by the `add_*`
/// methods are the relative pointers to store in other records.
#[derive(Default, Clone)]
pub struct Builder {
    pub version: Stamp,
    pub creator: Stamp,
    pub source_file: u16,
    pub unpackaged_file: u16,
    pub n_configs: u16,
    pub n_modules: u16,
    pub n_imports: u16,
    pub n_exports: u16,
    pub flags: [bool; 4],
    pub first_dummy: u16,
    pub n_dummies: u16,
    text: Vec<u8>,
    names: HashMap<String, u16>,
    t: [Vec<u16>; 16],
    files: HashMap<(String, Stamp), u16>,
    /// Pages appended after the BCD (segments), in order.
    pub pages: Vec<Vec<u16>>,
}

impl Builder {
    pub fn new() -> Builder {
        let mut b = Builder { source_file: FT_NULL, unpackaged_file: FT_NULL, ..Default::default() };
        b.text.push(0); // NullName = [1]: an empty name at text[1]
        b.names.insert(String::new(), NULL_NAME);
        b
    }
    pub fn name(&mut self, s: &str) -> u16 {
        if let Some(&n) = self.names.get(s) { return n; }
        let bytes = s.as_bytes();
        self.text.push(bytes.len().min(255) as u8);
        let n = self.text.len() as u16;
        self.text.extend_from_slice(&bytes[..bytes.len().min(255)]);
        self.names.insert(s.to_string(), n);
        n
    }
    fn push(&mut self, t: T, words: &[u16]) -> u16 {
        let v = &mut self.t[t as usize];
        let i = v.len() as u16;
        v.extend_from_slice(words);
        i
    }
    pub fn table_len(&self, t: T) -> u16 { self.t[t as usize].len() as u16 }
    pub fn add_file(&mut self, name: &str, version: Stamp) -> u16 {
        if let Some(&i) = self.files.get(&(name.to_string(), version)) { return i; }
        let n = self.name(name);
        let i = self.push(T::Ft, &[n, version.0[0], version.0[1], version.0[2]]);
        self.files.insert((name.to_string(), version), i);
        i
    }
    pub fn add_config(&mut self, name: &str, file: u16, parent: u16, named: bool, controls: &[Namee]) -> u16 {
        let n = self.name(name);
        let mut w = vec![n, file, parent, (named as u16) << 15 | controls.len() as u16];
        for c in controls { w.push(c.kind as u16); w.push(c.index); }
        self.push(T::Ct, &w)
    }
    /// Patch a control of an already added config (configs may name
    /// modules added later).
    pub fn set_config_control(&mut self, ct: u16, k: usize, c: Namee) {
        let v = &mut self.t[T::Ct as usize];
        v[ct as usize + 4 + 2 * k] = c.kind as u16;
        v[ct as usize + 5 + 2 * k] = c.index;
    }
    pub fn add_module(&mut self, m: &Module) -> u16 {
        self.push(T::Mt, &[m.name, m.file, m.config, m.sgi, m.code_offset, m.code_length, m.sseg, m.links, m.flags, m.framesize, m.entries, m.atoms])
    }
    pub fn set_module_config(&mut self, mt: u16, ct: u16) { self.t[T::Mt as usize][mt as usize + 2] = ct; }
    pub fn add_import(&mut self, name: &str, port_module: bool, named: bool, file: u16, gfi: u16) -> u16 {
        let n = self.name(name);
        self.push(T::Imp, &[n, (!port_module as u16) << 15 | named as u16, file, gfi])
    }
    pub fn add_export(&mut self, name: &str, port_module: bool, named: bool, type_exported: bool, file: u16, links: &[Link]) -> u16 {
        let n = self.name(name);
        let mut w = vec![n, (links.len() as u16) << 8 | (!port_module as u16) << 7 | (named as u16) << 6 | type_exported as u16, file];
        for l in links { w.push(l.w0); w.push(l.w1); }
        self.push(T::Exp, &w)
    }
    pub fn add_entries(&mut self, pcs: &[u16]) -> u16 {
        let mut w = vec![pcs.len() as u16];
        w.extend_from_slice(pcs);
        self.push(T::En, &w)
    }
    pub fn add_segment(&mut self, file: u16, base: u16, pages: u16, extra: u16, class: SegClass) -> u16 {
        self.push(T::Sg, &[file, base, pages << 8 | (extra & 63) << 2 | class as u16])
    }
    pub fn add_links(&mut self, links: &[Link]) -> u16 {
        let mut w = vec![links.len() as u16];
        for l in links { w.push(l.w0); w.push(l.w1); }
        self.push(T::Lf, &w)
    }
    pub fn add_raw(&mut self, t: T, words: &[u16]) -> u16 { self.push(t, words) }

    /// Number of BCD pages the tables will take (header + tables).
    pub fn bcd_pages(&self) -> usize {
        let ss = 2 + self.text.len().div_ceil(2);
        let words = HEADER_WORDS + ss + self.t.iter().skip(1).map(|v| v.len()).sum::<usize>();
        words.div_ceil(WORDS_PER_PAGE).max(1)
    }

    /// Append segment pages; returns the 1-origin file page (SG base)
    /// the segment will have.
    pub fn append_pages(&mut self, words: &[u16]) -> u16 {
        let before: usize = self.pages.iter().map(|p| p.len() / WORDS_PER_PAGE).sum();
        let mut p = words.to_vec();
        p.resize(p.len().div_ceil(WORDS_PER_PAGE).max(1) * WORDS_PER_PAGE, 0);
        self.pages.push(p);
        before as u16 // made absolute in finish(): base += bcd pages + 1
    }

    /// Serialize.  Segment bases recorded with `append_pages` are relative
    /// to the first page after the BCD; `fix_bases` turns them absolute.
    pub fn finish(mut self, fix_bases: bool) -> Vec<u16> {
        let bcd_pages = self.bcd_pages();
        if fix_bases {
            let sg = &mut self.t[T::Sg as usize];
            for k in (0..sg.len()).step_by(3) {
                if sg[k] == FT_SELF { sg[k + 1] += bcd_pages as u16 + 1; }
            }
        }
        let mut ss = vec![self.text.len() as u16, self.text.len() as u16];
        let mut text = self.text.clone();
        if text.len() % 2 == 1 { text.push(0); }
        ss.extend(text.chunks(2).map(|c| (c[0] as u16) << 8 | c[1] as u16));
        let mut out = vec![0u16; HEADER_WORDS];
        out[0] = VERSION_ID;
        out[1..4].copy_from_slice(&self.version.0);
        out[4..7].copy_from_slice(&self.creator.0);
        out[7] = self.source_file;
        out[8] = self.unpackaged_file;
        out[9] = self.n_configs;
        out[10] = self.n_modules;
        out[11] = self.n_imports;
        out[12] = self.n_exports;
        out[13] = (bcd_pages as u16) << 8 | (self.flags[0] as u16) << 7 | (self.flags[1] as u16) << 6 | (self.flags[2] as u16) << 5 | (self.flags[3] as u16) << 4;
        out[14] = self.first_dummy;
        out[15] = self.n_dummies;
        for (i, t) in TABLES.iter().enumerate() {
            let data: &[u16] = if *t == T::Ss { &ss } else { &self.t[*t as usize] };
            out[16 + 2 * i] = out.len() as u16;
            out[17 + 2 * i] = data.len() as u16;
            out.extend_from_slice(data);
        }
        out.resize(bcd_pages * WORDS_PER_PAGE, 0);
        for p in &self.pages { out.extend_from_slice(p); }
        out
    }
}
