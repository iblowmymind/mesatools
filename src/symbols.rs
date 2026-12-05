//! Symbol segments (SymbolSegment.STHeader): enough of the hash, semantic
//! entry and body tables to name a module's procedures.  Record layouts
//! from Symbols.mesa as packed by the Mesa 11..15 compilers (bit layouts
//! cross-checked with yokwe's mesa-emulator symbol reader).

use crate::bcd::{Bcd, Module, SegClass};
use crate::words::*;
use anyhow::{bail, Result};
use std::collections::BTreeMap;

pub const KNOWN_VERSIONS: [u16; 2] = [8140, 8100];

#[derive(Clone, Copy, Debug)]
struct Block { offset: usize, size: usize }

#[derive(Debug, Clone)]
pub struct Body {
    pub index: usize,
    pub name: String,
    pub entry_index: Option<u16>,
    pub kind: &'static str,
    pub level: u16,
    pub source_index: u16,
}

pub struct SymbolTable {
    pub version: u16,
    pub hash: Vec<String>,
    pub bodies: Vec<Body>,
}

impl SymbolTable {
    /// Read the symbol segment of module `m` in `b` (a .bcd or .symbols file).
    pub fn for_module(b: &Bcd, m: &Module) -> Result<SymbolTable> {
        let sg = match b.segment(m.sseg) {
            Some(s) => s,
            None => bail!("{} has no symbol segment", b.name(m.name)),
        };
        if sg.class != SegClass::Symbols {
            bail!("segment {} of {} is not a symbols segment", sg.off, b.name(m.name));
        }
        let words = match b.segment_words(&sg) {
            Some(w) => w,
            None => bail!("the symbols of {} are in {}, not in this file", b.name(m.name), b.file_name(sg.file)),
        };
        // segment_words is bounded by the SG page count; symbol blocks may
        // run past it into extra pages, so use the file from the base on.
        let start = (sg.base as usize - 1) * WORDS_PER_PAGE;
        let seg = &b.file[start..];
        let _ = words;
        Self::parse(seg)
    }

    /// Find the symbol segment for the module version `stamp` in any page
    /// of `file` (a .symbols pack, a module .bcd, a boot extract ...).
    pub fn find_by_stamp(file: &[u16], stamp: crate::bcd::Stamp) -> Option<SymbolTable> {
        (0..file.len()).step_by(WORDS_PER_PAGE).find_map(|p| {
            let h = file.get(p..p + 4)?;
            if KNOWN_VERSIONS.contains(&h[0]) && h[1..4] == stamp.0 { Self::parse(&file[p..]).ok() } else { None }
        })
    }

    pub fn parse(seg: &[u16]) -> Result<SymbolTable> {
        let version = get(seg, 0)?;
        if !KNOWN_VERSIONS.contains(&version) {
            bail!("unknown symbol table version {version}");
        }
        let blk = |i: usize| -> Result<Block> { Ok(Block { offset: get(seg, 13 + 2 * i)? as usize, size: get(seg, 14 + 2 * i)? as usize }) };
        let (ht_b, ss_b, se_b, body_b) = (blk(1)?, blk(2)?, blk(6)?, blk(9)?);
        let w = |b: Block, i: usize| -> Result<u16> { get(seg, b.offset + i) };

        // string table: StringBody (length, maxlength, text)
        let ss_len = w(ss_b, 0)? as usize;
        let ss: Vec<u8> = (0..ss_len).map(|i| byte_at(seg, (ss_b.offset + 2) * 2 + i)).collect();
        // hash table: 2 words per entry, ssIndex = end of the entry's text
        let mut hash = Vec::new();
        let mut last = 0usize;
        for k in 0..ht_b.size / 2 {
            let end = (w(ht_b, 2 * k + 1)? as usize).min(ss.len());
            let s = if end >= last { String::from_utf8_lossy(&ss[last..end]).into_owned() } else { String::new() };
            hash.push(s);
            last = end.max(last);
        }
        let id_name = |sei: u16| -> String {
            if sei == 0 || sei as usize + 4 >= se_b.size { return String::new(); }
            match w(se_b, sei as usize) {
                Ok(w0) if bit(w0, 2) => String::new(), // a cons entry, not an id
                Ok(_) => {
                    let h = w(se_b, sei as usize + 4).map(|x| bits(x, 0, 12)).unwrap_or(0) as usize;
                    hash.get(h).cloned().unwrap_or_default()
                }
                Err(_) => String::new(),
            }
        };
        // body table: 8 common words, then Callable (4 or 5 words) or Other (1)
        let mut bodies = Vec::new();
        let mut i = 0usize;
        while i + 9 <= body_b.size {
            let level = bits(w(body_b, i + 3)?, 11, 15);
            let source_index = w(body_b, i + 4)?;
            let w8 = w(body_b, i + 8)?;
            if !bit(w8, 0) {
                // Callable
                let inline = bit(w8, 1);
                let id = bits(w8, 2, 15);
                let entry_index = bits(w(body_b, i + 10)?, 3, 10);
                let nesting = bits(w(body_b, i + 11)?, 0, 1);
                let (kind, size) = match nesting { 0 => ("outer", 12), 1 => ("inner", 12), _ => ("catch", 13) };
                let name = if kind == "catch" { "(catch)".to_string() } else { id_name(id) };
                bodies.push(Body { index: i, name, entry_index: if inline { None } else { Some(entry_index) }, kind: if inline { "inline" } else { kind }, level, source_index });
                i += size;
            } else {
                i += 9;
            }
        }
        Ok(SymbolTable { version, hash, bodies })
    }

    /// Procedure names by entry index (main body = 0).
    pub fn entry_names(&self) -> BTreeMap<u16, String> {
        let mut m = BTreeMap::new();
        for b in &self.bodies {
            if let Some(e) = b.entry_index {
                if b.kind == "catch" { continue; }
                m.entry(e).or_insert_with(|| if b.name.is_empty() { format!("entry{e}") } else { b.name.clone() });
            }
        }
        m
    }
}
