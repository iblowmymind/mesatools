//! GlobalView PC File Access files (NSInterop format).
//!
//! The layout was worked out from GlobalView's own NSInterop modules
//! (NSInteropHeaderImpl, NSInteropAttrImpl, NSInteropTarImpl and
//! NSTranslateImpl in the GVWin boot file) and checked against the interop
//! files in the archive's installation media.  All numbers are big-endian;
//! times are Xerox (Pilot) seconds since 1 January 1901.
//!
//! An interop file starts with a 512-byte header:
//!
//! | offset | field |
//! |---|---|
//! | 0x00 | word seal 0x17EE |
//! | 0x02 | word header version, 1 |
//! | 0x04 | LONG stored date (when the interop file was written) |
//! | 0x08 | LONG size of this entry (header included) |
//! | 0x0C | LONG NSFile type |
//! | 0x10 | LONG createdOn |
//! | 0x14 | LONG modifiedOn |
//! | 0x18 | LONG stored size: the segments' pages times 512, 0 for a folder |
//! | 0x1C | name, up to 100 bytes of XString, zero padded |
//! | 0x80 | word name length |
//! | 0x82 | 4 bytes of XString context for the name (0 when written by GlobalView) |
//! | 0x86 | word NSFile version |
//! | 0x88 | byte copy level: 0 = a folder tree in a tar container follows, 1 = one serialized file follows |
//! | 0x89 | byte isDirectory |
//! | 0x8A | LONG number of children (folders) |
//! | 0x8E | LONG unused (0) |
//! | 0x92 | LONG client data length (at most 360) |
//! | 0x96 | client data |
//! | 0x1FE | word 0xFFFF (0 in files written by older versions) |
//!
//! Copy level 1: the header is followed by the serialized NS file: a segment
//! table (word table length in bytes, LONG attribute block length, then one
//! LONG length and word segment ID per segment), the attribute block, and
//! the segments' bytes in table order.  Segment 0 is the file's data;
//! documents have more segments.
//!
//! Copy level 0 (a folder or application and everything in it): after the
//! header comes a stream of tar entries, each a 512-byte tar header (the
//! name translated to PC-safe characters, checksum field blank, type '0')
//! followed by one copy-level-1 entry.  The entries are the folder itself
//! and then every item below it in pre-order; a folder's entry gives its
//! number of children, which is how the nesting is recovered.
//!
//! The attribute block (1024 or 2048 bytes) has a fixed part (file ID,
//! size, version, parent ID, type, times, number of children, ...), then a
//! directory of variable attributes at 0x8A: a word count and for each
//! attribute a LONG type and a LONG holding flags (top byte) and the end
//! offset of its value in the heap that follows the directory.  The first
//! one is the name; createdBy, filedBy and modifiedBy are Clearinghouse
//! names; applications add attributes of their own.

use crate::xstring;
use anyhow::{bail, Context, Result};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const SEAL: u16 = 0x17EE;
/// The header writer uses this seal instead for NSFile type 0x1100.
const SEAL_1100: u16 = 0x0A65;
pub const TYPE_UNSPECIFIED: u32 = 0;
pub const TYPE_FOLDER: u32 = 1;
pub const TYPE_APPLICATION: u32 = 0x1123;
/// Seconds from the Xerox epoch (1901) to the Unix epoch (1970).
const XEROX_TO_UNIX: u64 = 2_177_452_800;
/// The "null" time GlobalView puts in unset time attributes.
const NULL_TIME: u32 = 0x7E05_9280;
/// Sidecar holding a folder's own NS attributes, inside the folder.
pub const META_DIR: &str = ".nsinterop";
/// Suffix of a file's sidecar `.NAME.nsinterop`, next to the file.
const META_EXT: &str = ".nsinterop";

fn be16(b: &[u8], o: usize) -> u16 { u16::from_be_bytes([b[o], b[o + 1]]) }
fn be32(b: &[u8], o: usize) -> u32 { u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]) }
fn put16(b: &mut [u8], o: usize, v: u16) { b[o..o + 2].copy_from_slice(&v.to_be_bytes()); }
fn put32(b: &mut [u8], o: usize, v: u32) { b[o..o + 4].copy_from_slice(&v.to_be_bytes()); }
fn pages(n: usize) -> u32 { (n.div_ceil(512) * 512) as u32 }

// ---------------------------------------------------------------- entries

/// One NSInterop entry: a 512-byte header and a serialized NS file.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub hdr: Vec<u8>,
    /// Segment ID and bytes, in table order.
    pub segs: Vec<(u16, Vec<u8>)>,
    pub attr: Vec<u8>,
}

impl Entry {
    pub fn name(&self) -> &[u8] {
        let n = (be16(&self.hdr, 0x80) as usize).min(100);
        &self.hdr[0x1C..0x1C + n]
    }
    pub fn ns_type(&self) -> u32 { be32(&self.hdr, 0x0C) }
    pub fn is_dir(&self) -> bool { self.hdr[0x89] != 0 }
    pub fn children(&self) -> u32 { be32(&self.hdr, 0x8A) }
    pub fn created(&self) -> u32 { be32(&self.hdr, 0x10) }
    pub fn modified(&self) -> u32 { be32(&self.hdr, 0x14) }
    pub fn data(&self) -> &[u8] {
        self.segs.iter().find(|s| s.0 == 0).map(|s| &s.1[..]).unwrap_or(&[])
    }
    fn table_len(&self) -> usize { 6 + 6 * self.segs.len() }
    fn seg_bytes(&self) -> usize { self.segs.iter().map(|s| s.1.len()).sum() }
    fn seg_pages(&self) -> u32 { self.segs.iter().map(|s| pages(s.1.len())).sum() }
    fn size(&self) -> usize { 512 + self.table_len() + self.attr.len() + self.seg_bytes() }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.hdr);
        self.write_body(out, true);
    }

    fn write_body(&self, out: &mut Vec<u8>, with_data: bool) {
        out.extend_from_slice(&(self.table_len() as u16).to_be_bytes());
        out.extend_from_slice(&(self.attr.len() as u32).to_be_bytes());
        for (id, b) in &self.segs {
            out.extend_from_slice(&(b.len() as u32).to_be_bytes());
            out.extend_from_slice(&id.to_be_bytes());
        }
        out.extend_from_slice(&self.attr);
        for (id, b) in &self.segs {
            if with_data || *id != 0 { out.extend_from_slice(b); }
        }
    }

    /// Replace the data segment, keeping the sizes in the header and the
    /// attribute block consistent.
    pub fn set_data(&mut self, data: Vec<u8>) {
        let old = self.data().len();
        let (old_bytes, old_pages) = (self.seg_bytes() as u32, self.seg_pages());
        if old == data.len() {
            if let Some(s) = self.segs.iter_mut().find(|s| s.0 == 0) { s.1 = data; }
            return;
        }
        // Older writers stored the size in bytes instead of pages.
        let bytes_style = be32(&self.hdr, 0x18) == old_bytes && old_bytes != old_pages;
        match self.segs.iter_mut().find(|s| s.0 == 0) {
            Some(s) => s.1 = data,
            None => self.segs.insert(0, (0, data)),
        }
        let new = self.data().len() as u32;
        if self.attr.len() >= 0x18 && be32(&self.attr, 0x14) == old as u32 { put32(&mut self.attr, 0x14, new); }
        let stored = if self.is_dir() { 0 } else if bytes_style { self.seg_bytes() as u32 } else { self.seg_pages() };
        put32(&mut self.hdr, 0x18, stored);
        self.fix_size();
    }

    fn fix_size(&mut self) {
        let s = self.size() as u32;
        put32(&mut self.hdr, 0x08, s);
    }

    pub fn set_type(&mut self, t: u32) {
        put32(&mut self.hdr, 0x0C, t);
        if self.attr.len() >= 0x38 { put32(&mut self.attr, 0x34, t); }
    }

    pub fn set_modified(&mut self, t: u32) {
        let old = self.modified();
        put32(&mut self.hdr, 0x14, t);
        if self.attr.len() >= 0x48 {
            if be32(&self.attr, 0x40) == old { put32(&mut self.attr, 0x40, t); }
            put32(&mut self.attr, 0x44, t);
        }
    }

    fn set_children(&mut self, n: u32) {
        let old = self.children();
        put32(&mut self.hdr, 0x8A, n);
        if self.attr.len() >= 0x50 && be32(&self.attr, 0x4C) == old && old != n { put32(&mut self.attr, 0x4C, n); }
    }

    /// Rename the entry: the header's name and the name attribute.
    pub fn set_name(&mut self, name: &[u8]) -> Result<()> {
        if name.is_empty() || name.len() > 100 { bail!("an NS name has 1 to 100 bytes, not {}", name.len()); }
        if name == self.name() { return Ok(()); }
        self.hdr[0x1C..0x80].fill(0);
        self.hdr[0x1C..0x1C + name.len()].copy_from_slice(name);
        put16(&mut self.hdr, 0x80, name.len() as u16);
        self.hdr[0x82..0x86].fill(0);
        let mut a = Attrs::parse(&self.attr)?;
        if let Some(first) = a.list.first_mut() { first.2 = string_value(name); }
        self.attr = a.build();
        self.fix_size();
        Ok(())
    }
}

/// Parse the copy-level-1 entry at `o`; returns it and where it ends.
fn parse_entry(d: &[u8], o: usize) -> Result<(Entry, usize)> {
    if d.len() < o + 512 + 6 { bail!("entry at {o:#x}: file too short"); }
    let hdr = &d[o..o + 512];
    let seal = be16(hdr, 0);
    if seal != SEAL && seal != SEAL_1100 { bail!("entry at {o:#x}: no NSInterop seal ({seal:#06x})"); }
    if be16(hdr, 2) != 1 { bail!("entry at {o:#x}: header version {} (expected 1)", be16(hdr, 2)); }
    if hdr[0x88] != 1 { bail!("entry at {o:#x}: copy level {} where a single file was expected", hdr[0x88]); }
    let end = o + be32(hdr, 8) as usize;
    if end > d.len() { bail!("entry at {o:#x}: size {:#x} runs past the end of the file", end - o); }
    let (segs, attr, p) = parse_body(d, o + 512, true).with_context(|| format!("entry at {o:#x}"))?;
    if p != end { bail!("entry at {o:#x}: segments end at {p:#x}, header says {end:#x}"); }
    Ok((Entry { hdr: hdr.to_vec(), segs, attr }, end))
}

type Body = (Vec<(u16, Vec<u8>)>, Vec<u8>, usize);

/// Segment table, attribute block and segments starting at `p`.  Without
/// `with_data` (a sidecar) segment 0's bytes are absent and it is left empty
/// with its length remembered by the caller.
fn parse_body(d: &[u8], p: usize, with_data: bool) -> Result<Body> {
    if d.len() < p + 6 { bail!("segment table cut off"); }
    let tl = be16(d, p) as usize;
    let al = be32(d, p + 2) as usize;
    if tl < 6 || !(tl - 6).is_multiple_of(6) || d.len() < p + tl + al { bail!("bad segment table (length {tl}, attributes {al})"); }
    let mut segs = Vec::new();
    let mut q = p + tl + al;
    for i in 0..(tl - 6) / 6 {
        let len = be32(d, p + 6 + 6 * i) as usize;
        let id = be16(d, p + 10 + 6 * i);
        if !with_data && id == 0 {
            segs.push((0, vec![0; len]));
            continue;
        }
        if d.len() < q + len { bail!("segment {id} cut off"); }
        segs.push((id, d[q..q + len].to_vec()));
        q += len;
    }
    Ok((segs, d[p + tl..p + tl + al].to_vec(), q))
}

// ------------------------------------------------------- attribute block

/// The attribute block split into its fixed part and its variable
/// attributes (type, flags, value).
struct Attrs {
    fixed: Vec<u8>,
    list: Vec<(u32, u8, Vec<u8>)>,
    size: usize,
}

impl Attrs {
    fn parse(b: &[u8]) -> Result<Attrs> {
        if b.len() < 0x8C { bail!("attribute block too short"); }
        let n = be16(b, 0x8A) as usize;
        let base = 0x8C + 8 * n;
        if base > b.len() { bail!("attribute directory too long ({n} entries)"); }
        let mut list = Vec::new();
        let mut prev = 0;
        for k in 0..n {
            let t = be32(b, 0x8C + 8 * k);
            let v = be32(b, 0x90 + 8 * k);
            let end = (v & 0xFF_FFFF) as usize;
            if end < prev || base + end > b.len() { bail!("attribute {t:#x}: bad value offset {end:#x}"); }
            list.push((t, (v >> 24) as u8, b[base + prev..base + end].to_vec()));
            prev = end;
        }
        Ok(Attrs { fixed: b[..0x8A].to_vec(), list, size: b.len() })
    }

    fn build(&self) -> Vec<u8> {
        let mut b = self.fixed.clone();
        b.extend_from_slice(&(self.list.len() as u16).to_be_bytes());
        let mut end = 0usize;
        for (t, f, v) in &self.list {
            end += v.len();
            b.extend_from_slice(&t.to_be_bytes());
            b.extend_from_slice(&((*f as u32) << 24 | end as u32).to_be_bytes());
        }
        for (_, _, v) in &self.list { b.extend_from_slice(v); }
        let size = self.size.max(b.len().div_ceil(1024) * 1024);
        b.resize(size, 0);
        b
    }
}

/// A string attribute value: 4 bytes of XString context, a LONG length and
/// the bytes padded to a multiple of 4.
fn string_value(s: &[u8]) -> Vec<u8> {
    let mut v = vec![0; 4];
    v.extend_from_slice(&(s.len() as u32).to_be_bytes());
    v.extend_from_slice(s);
    v.resize(8 + s.len().next_multiple_of(4), 0);
    v
}

/// A new attribute block in the form GlobalView writes, for an item that
/// has none.  Attributes it cannot know get the values GlobalView uses
/// when it has none either (its default user name BWS:BWS:CatalogImpl).
fn new_attrs(name: &[u8], f: &NewItem, id: u32, parent: u32) -> Vec<u8> {
    let mut fx = vec![0u8; 0x8A];
    put32(&mut fx, 0x00, 0x000C_6363);
    put32(&mut fx, 0x04, 0xFFFF_0000);
    put32(&mut fx, 0x0C, id);
    put32(&mut fx, 0x14, f.data.len() as u32);
    put32(&mut fx, 0x18, if f.is_dir { 2 } else { 0 });
    put32(&mut fx, 0x1C, if f.is_dir { 0xD } else { 9 });
    put32(&mut fx, 0x20, 1);
    put16(&mut fx, 0x24, 1);
    put16(&mut fx, 0x26, 0xFFFF);
    put32(&mut fx, 0x2C, parent);
    put32(&mut fx, 0x34, f.ns_type);
    put32(&mut fx, 0x38, NULL_TIME);
    put32(&mut fx, 0x3C, f.created);
    put32(&mut fx, 0x40, f.modified);
    put32(&mut fx, 0x44, f.modified);
    put32(&mut fx, 0x48, NULL_TIME);
    put32(&mut fx, 0x4C, f.children);
    put32(&mut fx, 0x54, 0xFFFF_FFFF);
    let mut user = Vec::new();
    for s in [&b"BWS"[..], b"BWS", b"CatalogImpl"] { user.extend(string_value(s)); }
    let mut internal = vec![0u8; 32];
    for (i, w) in [8u16, 0, 0xD, 0, 1, 0, 0xFFFF, 0xFFFF, 0x4001, 0x7FFF, 0x4005].iter().enumerate() {
        put16(&mut internal, 2 * i, *w);
    }
    put32(&mut internal, 26, id);
    let list = vec![
        (0, 0, string_value(name)), // name
        (2, 0, user.clone()),       // createdBy
        (0x18, 0, user.clone()),    // filedBy
        (7, 0, user),               // modifiedBy
        (0xE, 0, vec![0; 24]),      // readBy
        (0x13, 0, vec![]),          // accessList
        (0x14, 0, vec![]),          // defaultAccessList
        (6, 0, vec![]),
        (0, 0, internal),
    ];
    Attrs { fixed: fx, list, size: 1024 }.build()
}

struct NewItem {
    is_dir: bool,
    ns_type: u32,
    created: u32,
    modified: u32,
    children: u32,
    data: Vec<u8>,
}

fn new_entry(name: &[u8], f: NewItem, id: u32, parent: u32, stored: u32) -> Result<Entry> {
    if name.is_empty() || name.len() > 100 { bail!("an NS name has 1 to 100 bytes, not {}", name.len()); }
    let mut h = vec![0u8; 512];
    put16(&mut h, 0, if f.ns_type == 0x1100 { SEAL_1100 } else { SEAL });
    put16(&mut h, 2, 1);
    put32(&mut h, 0x04, stored);
    put32(&mut h, 0x0C, f.ns_type);
    put32(&mut h, 0x10, f.created);
    put32(&mut h, 0x14, f.modified);
    h[0x1C..0x1C + name.len()].copy_from_slice(name);
    put16(&mut h, 0x80, name.len() as u16);
    put16(&mut h, 0x86, 1);
    h[0x88] = 1;
    h[0x89] = f.is_dir as u8;
    put32(&mut h, 0x8A, f.children);
    put16(&mut h, 0x1FE, 0xFFFF);
    let attr = new_attrs(name, &f, id, parent);
    let mut e = Entry { hdr: h, segs: vec![(0, f.data)], attr };
    let stored_size = if f.is_dir { 0 } else { e.seg_pages() };
    put32(&mut e.hdr, 0x18, stored_size);
    e.fix_size();
    Ok(e)
}

// ------------------------------------------------------------ the tree

/// An item and, for a folder or application, the items in it.
#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub entry: Entry,
    pub children: Vec<Node>,
}

/// A whole interop file.  `outer` is the copy-level-0 header that precedes
/// a folder tree; a single file has none.
#[derive(Clone, Debug, PartialEq)]
pub struct Interop {
    pub outer: Option<Vec<u8>>,
    pub root: Node,
}

pub fn parse(d: &[u8]) -> Result<Interop> {
    if d.len() < 512 || be16(d, 0) != SEAL && be16(d, 0) != SEAL_1100 {
        bail!("not an NSInterop (PC File Access) file: no 0x17EE seal");
    }
    match d[0x88] {
        1 => {
            let (e, end) = parse_entry(d, 0)?;
            if end != d.len() { bail!("{} bytes after the entry", d.len() - end); }
            Ok(Interop { outer: None, root: Node { entry: e, children: vec![] } })
        }
        0 => {
            if d.len() < 1024 || d[512 + 148..512 + 156] != *b"        " || d[512 + 156] != b'0' {
                bail!("this folder container is not in the tar layout GlobalView writes (some older installation \
                       files use another layout, possibly compressed or split over disks); it is not supported");
            }
            let mut flat = Vec::new();
            let mut q = 512;
            while q < d.len() {
                let (e, end) = parse_entry(d, q + 512)?;
                flat.push(e);
                q = end;
            }
            let mut it = flat.into_iter();
            let root = take(&mut it)?;
            if it.next().is_some() { bail!("more entries than the folder's children account for"); }
            if !root.entry.is_dir() { bail!("the container's first entry is not a folder"); }
            Ok(Interop { outer: Some(d[..512].to_vec()), root })
        }
        k => bail!("copy level {k} is not supported"),
    }
}

fn take(it: &mut impl Iterator<Item = Entry>) -> Result<Node> {
    let entry = it.next().context("the container ends before all of a folder's children")?;
    let mut children = Vec::new();
    if entry.is_dir() {
        for _ in 0..entry.children() { children.push(take(it)?); }
    }
    Ok(Node { entry, children })
}

impl Interop {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match &self.outer {
            None => self.root.entry.write(&mut out),
            Some(h) => {
                out.extend_from_slice(h);
                fn walk(n: &Node, out: &mut Vec<u8>) {
                    out.extend_from_slice(&tar_header(n.entry.name()));
                    n.entry.write(out);
                    for c in &n.children { walk(c, out); }
                }
                walk(&self.root, &mut out);
                let len = out.len() as u32;
                put32(&mut out, 0x08, len);
                put32(&mut out, 0x8A, self.root.children.len() as u32);
            }
        }
        out
    }
}

/// The copy-level-0 header for a folder tree, made from its own entry.
fn outer_header(root: &Entry) -> Vec<u8> {
    let mut h = root.hdr.clone();
    h[0x88] = 0;
    put32(&mut h, 0x18, 0);
    h
}

/// The tar header that precedes an entry in a container.
fn tar_header(name: &[u8]) -> [u8; 512] {
    let mut t = [0u8; 512];
    let n = tar_name(name);
    t[..n.len()].copy_from_slice(&n);
    t[148..156].copy_from_slice(b"        ");
    t[156] = b'0';
    t
}

/// NSTranslateImpl's PC-safe form of an XString name: ':', '=' and '@' are
/// doubled; bytes 0xC0..0xFF become '=' and 0x80..0xBF '@' followed by a
/// code letter; the characters in TAR_ESC become ':' and a code letter.
/// Cut at 100 bytes.
pub fn tar_name(name: &[u8]) -> Vec<u8> {
    const CODE: &[u8] = b"0123456789ABCDEFGHIJKLMNOPQRSTUV_WXYZabcdefghijklmnopqrstuvwxyz.#%,+";
    const ESC: &[u8] = b"\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\
                         \x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f \
                         !\"$&'()*-/;<>?[\\]^`{|}~\x7f";
    let mut out = Vec::new();
    for &b in name {
        let unit: Vec<u8> = match b {
            b':' | b'=' | b'@' => vec![b, b],
            0xC0..=0xFF => vec![b'=', CODE[(b - 0xC0) as usize]],
            0x80..=0xBF => vec![b'@', CODE[(b - 0x80) as usize]],
            _ => match ESC.iter().position(|&c| c == b) {
                Some(i) => vec![b':', CODE[i]],
                None => vec![b],
            },
        };
        if out.len() + unit.len() > 100 { break; }
        out.extend(unit);
    }
    out
}

// ------------------------------------------------------- host side names

/// The host file name for an NS name: the XString as text (see
/// xstring::decode) with '/' written as \x2F.
pub fn host_name(ns: &[u8]) -> String {
    let mut s = xstring::decode(ns).replace("\\\"", "\"").replace('/', "\\x2F");
    if s.is_empty() || s.chars().all(|c| c == '.') {
        s = s.replacen('.', "\\x2E", 1);
        if s.is_empty() { s = "\\x00".into(); }
    }
    s
}

/// The NS name for a host file name (the inverse of host_name).
pub fn ns_name(host: &str) -> Result<Vec<u8>> {
    let b = xstring::encode(&host.replace('"', "\\\"")).with_context(|| format!("file name {host:?}"))?;
    if b.is_empty() || b.len() > 100 { bail!("file name {host:?} is {} bytes as an NS name (1 to 100 allowed)", b.len()); }
    Ok(b)
}

/// Whether `host` is the host name unpcfa gives an item named `ns`
/// (possibly with a " (N)" suffix added to keep duplicates apart).
fn host_matches(host: &str, ns: &[u8]) -> bool {
    let want = host_name(ns);
    if host == want { return true; }
    host.strip_prefix(&want)
        .and_then(|r| r.strip_prefix(" ("))
        .and_then(|r| r.strip_suffix(')'))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()))
}

fn is_sidecar(name: &str) -> bool {
    name == META_DIR || (name.starts_with('.') && name.ends_with(META_EXT) && name.len() > 1 + META_EXT.len())
}

fn file_sidecar(path: &Path) -> Option<PathBuf> {
    let name = path.file_name()?.to_string_lossy();
    Some(path.with_file_name(format!(".{name}{META_EXT}")))
}

fn to_xerox(t: SystemTime) -> u32 {
    let unix = t.duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    (unix + XEROX_TO_UNIX).min(u32::MAX as u64) as u32
}

fn from_xerox(t: u32) -> Option<SystemTime> {
    (t as u64).checked_sub(XEROX_TO_UNIX).filter(|_| t != NULL_TIME).map(|s| UNIX_EPOCH + Duration::from_secs(s))
}

fn set_mtime(path: &Path, t: u32) -> Result<()> {
    if let Some(t) = from_xerox(t) {
        let f = std::fs::File::open(path).with_context(|| format!("opening {}", path.display()))?;
        f.set_modified(t).with_context(|| format!("setting the time of {}", path.display()))?;
    }
    Ok(())
}

// ----------------------------------------------------------------- unpcfa

/// What unpcfa wrote.
#[derive(Default)]
pub struct Unpacked {
    pub files: usize,
    pub folders: usize,
    pub applications: usize,
}

/// Write an interop file's contents to `out`: a file's data segment as a
/// host file, a folder or application as a host directory.  With `meta`,
/// what the host cannot hold (the header, other segments, the attribute
/// block, the order of a folder's children) goes to sidecars so that pcfa
/// can rebuild the interop file exactly.  An application becomes a plain
/// folder: its sidecar records it as a folder, so pcfa packs it as one
/// (unless `pcfa --application` is asked for).  With `keep_apps` the sidecar
/// keeps the application type instead, and pcfa packs it as an application
/// again.
pub fn unpack(i: &Interop, out: &Path, meta: bool, keep_apps: bool) -> Result<Unpacked> {
    if out.exists() { bail!("{} already exists", out.display()); }
    let mut u = Unpacked::default();
    unpack_node(&i.root, i.outer.as_deref(), out, meta, keep_apps, &mut u)?;
    Ok(u)
}

fn unpack_node(n: &Node, outer: Option<&[u8]>, out: &Path, meta: bool, keep_apps: bool, u: &mut Unpacked) -> Result<()> {
    let mut folder;
    let mut e = &n.entry;
    if e.is_dir() && e.ns_type() == TYPE_APPLICATION && !keep_apps {
        folder = e.clone();
        folder.set_type(TYPE_FOLDER);
        e = &folder;
    }
    if e.is_dir() {
        if n.entry.ns_type() == TYPE_APPLICATION { u.applications += 1 } else { u.folders += 1 }
        std::fs::create_dir(out).with_context(|| format!("creating {}", out.display()))?;
        let mut used = HashSet::new();
        let mut order = String::new();
        for c in &n.children {
            let base = host_name(c.entry.name());
            let mut name = base.clone();
            let mut k = 2;
            while used.contains(&name) || is_sidecar(&name) {
                name = format!("{base} ({k})");
                k += 1;
            }
            used.insert(name.clone());
            order.push_str(&name);
            order.push('\n');
            unpack_node(c, None, &out.join(&name), meta, keep_apps, u)?;
        }
        if meta {
            let mut m = Vec::new();
            if let Some(h) = outer { m.extend_from_slice(h); }
            m.extend_from_slice(&e.hdr);
            e.write_body(&mut m, false);
            m.extend_from_slice(order.as_bytes());
            let p = out.join(META_DIR);
            std::fs::write(&p, m).with_context(|| format!("writing {}", p.display()))?;
        }
    } else {
        u.files += 1;
        std::fs::write(out, e.data()).with_context(|| format!("writing {}", out.display()))?;
        if meta {
            let mut m = e.hdr.clone();
            e.write_body(&mut m, false);
            let p = file_sidecar(out).context("no file name")?;
            std::fs::write(&p, m).with_context(|| format!("writing {}", p.display()))?;
        }
    }
    set_mtime(out, e.modified())
}

// ------------------------------------------------------------------ pcfa

/// A sidecar: the container header (top-level folder only), the entry
/// without its data, and a folder's child order.
struct Meta {
    outer: Option<Vec<u8>>,
    entry: Entry,
    order: Vec<String>,
}

fn read_meta(p: &Path) -> Result<Option<Meta>> {
    if !p.is_file() { return Ok(None); }
    let d = std::fs::read(p).with_context(|| format!("reading {}", p.display()))?;
    let r = (|| -> Result<Meta> {
        let mut o = 0;
        if d.len() < 512 || be16(&d, 0) != SEAL && be16(&d, 0) != SEAL_1100 { bail!("no NSInterop header"); }
        let mut outer = None;
        if d[0x88] == 0 {
            outer = Some(d[..512].to_vec());
            o = 512;
        }
        if d.len() < o + 512 || d[o + 0x88] != 1 { bail!("no entry header"); }
        let (segs, attr, end) = parse_body(&d, o + 512, false)?;
        let entry = Entry { hdr: d[o..o + 512].to_vec(), segs, attr };
        let order = String::from_utf8_lossy(&d[end..]).lines().filter(|l| !l.is_empty()).map(String::from).collect();
        Ok(Meta { outer, entry, order })
    })();
    r.map(Some).with_context(|| format!("sidecar {}", p.display()))
}

/// Options for pack.
#[derive(Default)]
pub struct PackOptions {
    /// NSFile type for the top item (for example TYPE_APPLICATION).
    pub ns_type: Option<u32>,
    /// Ignore sidecars.
    pub no_meta: bool,
}

struct Packer {
    next_id: u32,
    now: u32,
    no_meta: bool,
}

/// Build an interop file from a host file or directory.
pub fn pack(input: &Path, opt: &PackOptions) -> Result<Interop> {
    let md = std::fs::metadata(input).with_context(|| format!("reading {}", input.display()))?;
    let host = match input.file_name() {
        Some(n) => n.to_string_lossy().into_owned(),
        None => std::fs::canonicalize(input)?.file_name().map(|n| n.to_string_lossy().into_owned()).context("input has no name")?,
    };
    let mut p = Packer { next_id: 1, now: to_xerox(SystemTime::now()), no_meta: opt.no_meta };
    let (mut root, outer) = p.node(input, &host, &md, 0, true)?;
    if let Some(t) = opt.ns_type {
        if (t == TYPE_FOLDER || t == TYPE_APPLICATION) && !root.entry.is_dir() {
            bail!("{} is a file; only a directory can become a folder or application", input.display());
        }
        root.entry.set_type(t);
    }
    if !root.entry.is_dir() { return Ok(Interop { outer: None, root }); }
    let mut h = outer.unwrap_or_else(|| outer_header(&root.entry));
    // The container header repeats the folder's own header except for the
    // stored date (written separately), the size and the copy level.
    for r in [0x0C..0x88, 0x89..0x200] {
        h[r.clone()].copy_from_slice(&root.entry.hdr[r]);
    }
    Ok(Interop { outer: Some(h), root })
}

impl Packer {
    /// The node for a host file or directory.  An item with a sidecar keeps
    /// its NS name unless the host file was renamed; the top item, whose
    /// host name unpcfa's caller chose, always keeps it.
    fn node(&mut self, path: &Path, host: &str, md: &std::fs::Metadata, parent: u32, top: bool) -> Result<(Node, Option<Vec<u8>>)> {
        let is_dir = md.is_dir();
        let meta_path = if is_dir { Some(path.join(META_DIR)) } else { file_sidecar(path) };
        let meta = match (&meta_path, self.no_meta) {
            (Some(p), false) => read_meta(p)?.filter(|m| m.entry.is_dir() == is_dir),
            _ => None,
        };
        let mtime = md.modified().map(to_xerox).unwrap_or(self.now);
        let id = self.next_id;
        self.next_id += 1;

        // Children first: a folder's entry needs their number.
        let mut children = Vec::new();
        if is_dir {
            let mut names = Vec::new();
            for d in std::fs::read_dir(path).with_context(|| format!("reading {}", path.display()))? {
                let name = d?.file_name().to_string_lossy().into_owned();
                if !is_sidecar(&name) { names.push(name); }
            }
            names.sort();
            if let Some(m) = &meta {
                let mut ordered: Vec<String> = m.order.iter().filter(|n| names.contains(n)).cloned().collect();
                let seen: HashSet<String> = ordered.iter().cloned().collect();
                ordered.extend(names.into_iter().filter(|n| !seen.contains(n)));
                names = ordered;
            }
            let self_id = match &meta { Some(m) if m.entry.attr.len() >= 0x10 => be32(&m.entry.attr, 0x0C), _ => id };
            for name in names {
                let cp = path.join(&name);
                let cmd = std::fs::metadata(&cp).with_context(|| format!("reading {}", cp.display()))?;
                children.push(self.node(&cp, &name, &cmd, self_id, false)?.0);
            }
        }
        let data = if is_dir { Vec::new() } else { std::fs::read(path).with_context(|| format!("reading {}", path.display()))? };

        let (mut entry, outer) = match meta {
            Some(m) => {
                let mut e = m.entry;
                if !top && !host_matches(host, e.name()) { e.set_name(&ns_name(host)?)?; }
                if !is_dir { e.set_data(data); }
                if e.modified() != mtime { e.set_modified(mtime); }
                (e, m.outer)
            }
            None => {
                let f = NewItem {
                    is_dir,
                    ns_type: if is_dir { TYPE_FOLDER } else { TYPE_UNSPECIFIED },
                    created: md.created().map(to_xerox).unwrap_or(mtime),
                    modified: mtime,
                    children: children.len() as u32,
                    data,
                };
                (new_entry(&ns_name(host)?, f, id, parent, self.now)?, None)
            }
        };
        if is_dir {
            entry.set_children(children.len() as u32);
        }
        entry.fix_size();
        Ok((Node { entry, children }, outer))
    }
}

/// A one-line description of an interop file's top item.
pub fn describe(i: &Interop) -> String {
    let e = &i.root.entry;
    let kind = match (e.is_dir(), e.ns_type()) {
        (true, TYPE_APPLICATION) => "application".to_string(),
        (true, _) => "folder".to_string(),
        (false, t) => format!("file of type {t}"),
    };
    fn count(n: &Node) -> usize { n.children.iter().map(|c| 1 + count(c)).sum() }
    let inside = if e.is_dir() { format!(", {} items inside", count(&i.root)) } else { String::new() };
    format!("{kind} \"{}\"{inside}", xstring::decode(e.name()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn tmp(tag: &str) -> PathBuf {
        static N: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!("pcfa-test-{}-{tag}-{}", std::process::id(), N.fetch_add(1, Ordering::SeqCst)));
        let _ = std::fs::remove_dir_all(&p);
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn tar_names() {
        assert_eq!(tar_name(b"Mail(X.400)"), b"Mail:bX.400:c");
        assert_eq!(tar_name(b"CvJIS/ShiftJIS.2.0"), b"CvJIS:fShiftJIS.2.0");
        assert_eq!(tar_name(b"Shift-JIS a&b"), b"Shift:eJIS:_a:Zb");
        assert_eq!(tar_name(b"GV\xffMQ\xff%@&s0l\xff!<"), b"GV=.MQ=.%@@:Zs0l=.:W:h");
        assert_eq!(tar_name(b"a:b=c"), b"a::b==c");
        assert_eq!(tar_name(&[0x80, 0xC1]), b"@0=1");
        assert_eq!(tar_name(&[b'x'; 120]).len(), 100);
    }

    #[test]
    fn names() {
        for n in [&b"Mail(X.400)"[..], b"CvJIS/ShiftJIS", b"a\"b", b"\xff\x34\x30\xff\x00.VP", b".", b".."] {
            let h = host_name(n);
            assert!(!h.contains('/') && h != "." && h != "..", "{h}");
            assert_eq!(ns_name(&h).unwrap(), n, "{h}");
            assert!(host_matches(&h, n));
            assert!(host_matches(&format!("{h} (3)"), n));
        }
        assert!(!host_matches("other", b"name"));
    }

    fn write_tree(root: &Path) {
        std::fs::create_dir_all(root.join("sub/deeper")).unwrap();
        std::fs::create_dir_all(root.join("empty")).unwrap();
        std::fs::write(root.join("a.txt"), b"hello\n").unwrap();
        std::fs::write(root.join("sub/big.bin"), (0..3000u32).map(|i| (i * 7) as u8).collect::<Vec<_>>()).unwrap();
        std::fs::write(root.join("sub/deeper/zero"), b"").unwrap();
        std::fs::write(root.join("sub/deeper/Mail(X.400)"), b"x").unwrap();
        std::fs::write(root.join("日本語.doc"), b"jis").unwrap();
    }

    fn compare_trees(a: &Path, b: &Path) {
        let mut an: Vec<_> = std::fs::read_dir(a).unwrap().map(|d| d.unwrap().file_name()).filter(|n| !is_sidecar(&n.to_string_lossy())).collect();
        let mut bn: Vec<_> = std::fs::read_dir(b).unwrap().map(|d| d.unwrap().file_name()).filter(|n| !is_sidecar(&n.to_string_lossy())).collect();
        an.sort();
        bn.sort();
        assert_eq!(an, bn, "{} vs {}", a.display(), b.display());
        for n in an {
            let (x, y) = (a.join(&n), b.join(&n));
            assert_eq!(x.is_dir(), y.is_dir());
            if x.is_dir() { compare_trees(&x, &y) } else { assert_eq!(std::fs::read(&x).unwrap(), std::fs::read(&y).unwrap()) }
            let (mx, my) = (to_xerox(x.metadata().unwrap().modified().unwrap()), to_xerox(y.metadata().unwrap().modified().unwrap()));
            assert_eq!(mx, my, "{}", x.display());
        }
    }

    #[test]
    fn round_trip_tree() {
        let src = tmp("src");
        write_tree(&src);
        let i = pack(&src, &PackOptions::default()).unwrap();
        assert!(i.root.entry.is_dir() && i.root.entry.ns_type() == TYPE_FOLDER);
        let bytes = i.to_bytes();
        let back = parse(&bytes).unwrap();
        assert_eq!(back.to_bytes(), bytes);
        let out = tmp("out");
        unpack(&back, &out, true, false).unwrap();
        compare_trees(&src, &out);
        // With the sidecars the second pcfa gives the same file.
        let again = pack(&out, &PackOptions::default()).unwrap();
        assert_eq!(again.to_bytes(), bytes);
        // A changed file and a new one.
        std::fs::write(out.join("sub/big.bin"), b"short").unwrap();
        std::fs::write(out.join("sub/new"), b"new").unwrap();
        let changed = parse(&pack(&out, &PackOptions::default()).unwrap().to_bytes()).unwrap();
        let sub = changed.root.children.iter().find(|c| c.entry.name() == b"sub").unwrap();
        assert_eq!(sub.children.len(), 3);
        let big = sub.children.iter().find(|c| c.entry.name() == b"big.bin").unwrap();
        assert_eq!(big.entry.data(), b"short");
        assert_eq!(be32(&big.entry.hdr, 0x18), 512);
        assert_eq!(be32(&big.entry.attr, 0x14), 5);
        let out2 = tmp("out2");
        unpack(&changed, &out2, false, false).unwrap();
        compare_trees(&out, &out2);
        for p in [src, out, out2] { std::fs::remove_dir_all(p).unwrap(); }
    }

    #[test]
    fn application_and_single_file() {
        let src = tmp("app");
        write_tree(&src);
        let opt = PackOptions { ns_type: Some(TYPE_APPLICATION), ..Default::default() };
        let i = parse(&pack(&src, &opt).unwrap().to_bytes()).unwrap();
        assert_eq!(i.root.entry.ns_type(), TYPE_APPLICATION);
        assert_eq!(be32(i.outer.as_ref().unwrap(), 0x0C), TYPE_APPLICATION);
        assert_eq!(be32(&i.root.entry.attr, 0x34), TYPE_APPLICATION);
        // Without sidecars, unpcfa makes a plain folder of it.
        let out = tmp("appout");
        unpack(&i, &out, false, false).unwrap();
        compare_trees(&src, &out);
        assert_eq!(pack(&out, &PackOptions::default()).unwrap().root.entry.ns_type(), TYPE_FOLDER);
        // With sidecars: an application still comes back as a folder by
        // default, and as an application when unpcfa was asked to keep it.
        let app = parse(&i.to_bytes()).unwrap();
        let out_meta = out.with_extension("meta");
        unpack(&app, &out_meta, true, false).unwrap();
        assert_eq!(pack(&out_meta, &PackOptions::default()).unwrap().root.entry.ns_type(), TYPE_FOLDER);
        let out_keep = out.with_extension("keep");
        unpack(&app, &out_keep, true, true).unwrap();
        assert_eq!(pack(&out_keep, &PackOptions::default()).unwrap().root.entry.ns_type(), TYPE_APPLICATION);
        // A single file.
        let f = src.join("a.txt");
        let s = parse(&pack(&f, &PackOptions::default()).unwrap().to_bytes()).unwrap();
        assert!(s.outer.is_none() && s.root.entry.data() == b"hello\n" && s.root.entry.name() == b"a.txt");
        assert!(pack(&f, &opt).is_err());
        for p in [src, out] { std::fs::remove_dir_all(p).unwrap(); }
    }

    /// The interop files of the archive's installation media, when present
    /// (set PCFA_SAMPLES to their directory): every one that parses is
    /// written back unchanged, and unpcfa then pcfa reproduces it.
    #[test]
    fn samples() {
        let Some(dir) = std::env::var_os("PCFA_SAMPLES") else { return };
        let mut files = Vec::new();
        fn walk(p: &Path, files: &mut Vec<PathBuf>) {
            for d in std::fs::read_dir(p).unwrap() {
                let p = d.unwrap().path();
                if p.is_dir() { walk(&p, files) } else { files.push(p) }
            }
        }
        walk(Path::new(&dir), &mut files);
        let (mut ok, mut skipped) = (0, 0);
        for f in files {
            let d = std::fs::read(&f).unwrap();
            if d.len() < 512 || be16(&d, 0) != SEAL { continue; }
            let i = match parse(&d) {
                Ok(i) => i,
                Err(e) => {
                    assert!(e.to_string().contains("tar layout"), "{}: {e:#}", f.display());
                    skipped += 1;
                    continue;
                }
            };
            assert!(i.to_bytes() == d, "{} does not write back unchanged", f.display());
            let out = tmp("sample");
            unpack(&i, &out, true, true).unwrap();
            let again = pack(&out, &PackOptions::default()).unwrap().to_bytes();
            assert!(again == d, "{}: unpcfa + pcfa differs", f.display());
            if out.is_dir() { std::fs::remove_dir_all(&out).unwrap() } else {
                std::fs::remove_file(file_sidecar(&out).unwrap()).unwrap();
                std::fs::remove_file(&out).unwrap();
            }
            ok += 1;
        }
        eprintln!("pcfa samples: {ok} round-tripped, {skipped} containers in another layout skipped");
        assert!(ok > 0);
    }
}
