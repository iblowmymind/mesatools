//! ViewPoint/Star serialized folder files, as written on 8010 floppies.
//!
//! `extractXeroxFloppy` copies the bits of such a folder off a floppy into one
//! host file.  Those bits are an NSFile serialization: a version number, then
//! each item as an attribute list, its content in byte groups, a child count
//! and its children.  This module reads version 2/3 serializations and writes
//! the tree as ordinary host files and folders.

use crate::pcfa;
use anyhow::{bail, Context, Result};
use std::collections::HashSet;
use std::path::Path;
use std::time::{Duration, UNIX_EPOCH};

const VERSION_MIN: u32 = 2;
const VERSION_MAX: u32 = 3;
const XEROX_TO_UNIX: u64 = 2_177_452_800;
const NULL_TIME: u32 = 0x7E05_9280;

const A_CREATED_ON: u32 = 3;
const A_IS_DIRECTORY: u32 = 5;
const A_NAME: u32 = 9;
const A_TYPE: u32 = 17;
const A_CHILDREN_UNIQUELY_NAMED: u32 = 1;
const A_ORDERING: u32 = 11;
const A_DEFAULT_ACCESS_LIST: u32 = 20;
const A_SUBTREE_SIZE_LIMIT: u32 = 28;

fn be16(b: &[u8]) -> u16 { u16::from_be_bytes([b[0], b[1]]) }
fn be32(b: &[u8]) -> u32 { u32::from_be_bytes([b[0], b[1], b[2], b[3]]) }

/// One serialized item and its children.
#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub name: Vec<u8>,
    pub ns_type: u32,
    pub is_dir: bool,
    pub created: u32,
    /// Segments in serialization order.  Segment 0 is the ordinary file data.
    pub segments: Vec<(u16, Vec<u8>)>,
    pub children: Vec<Node>,
}

impl Node {
    pub fn data(&self) -> &[u8] {
        self.segments.iter().find(|s| s.0 == 0).map(|s| &s.1[..]).unwrap_or(&[])
    }
}

struct Reader<'a> {
    d: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize, what: &str) -> Result<&'a [u8]> {
        if self.d.len() - self.pos < n { bail!("{what} at {:#x}: file too short", self.pos); }
        let r = &self.d[self.pos..self.pos + n];
        self.pos += n;
        Ok(r)
    }
    fn u16(&mut self, what: &str) -> Result<u16> { Ok(be16(self.take(2, what)?)) }
    fn u32(&mut self, what: &str) -> Result<u32> { Ok(be32(self.take(4, what)?)) }
}

fn attrs(r: &mut Reader<'_>) -> Result<Vec<(u32, Vec<u8>)>> {
    let at = r.pos;
    let n = r.u16("attribute count")? as usize;
    let mut out = Vec::with_capacity(n.min(256));
    for i in 0..n {
        let here = r.pos;
        let t = r.u32("attribute type")?;
        let words = r.u16("attribute length")? as usize;
        let body = r.take(words * 2, "attribute value")
            .with_context(|| format!("attribute {i} at {here:#x}"))?;
        out.push((t, body.to_vec()));
    }
    if out.is_empty() { bail!("attribute list at {at:#x} is empty"); }
    Ok(out)
}

fn attr<'a>(attrs: &'a [(u32, Vec<u8>)], t: u32) -> Option<&'a [u8]> {
    attrs.iter().find(|a| a.0 == t).map(|a| &a.1[..])
}

fn word_attr(attrs: &[(u32, Vec<u8>)], t: u32) -> u32 {
    attr(attrs, t).filter(|b| b.len() >= 2).map(be16).unwrap_or(0) as u32
}

fn long_attr(attrs: &[(u32, Vec<u8>)], t: u32) -> u32 {
    attr(attrs, t).filter(|b| b.len() >= 4).map(be32).unwrap_or(0)
}

fn xstring_attr(attrs: &[(u32, Vec<u8>)], t: u32) -> Result<Vec<u8>> {
    let Some(b) = attr(attrs, t) else { bail!("item has no name attribute") };
    if b.len() < 2 { bail!("name attribute is too short"); }
    let n = be16(b) as usize;
    if b.len() < 2 + n { bail!("name attribute is cut off"); }
    Ok(b[2..2 + n].to_vec())
}

struct Content {
    groups: Vec<Vec<u8>>,
    last_byte_is_significant: bool,
}

/// Read content groups.  A group starts with (lastGroup, lengthInWords); the
/// stream of data groups ends with a zero-length last group and a flag saying
/// whether an odd final data byte was padded.
fn content(r: &mut Reader<'_>) -> Result<Content> {
    let mut groups = Vec::new();
    loop {
        let here = r.pos;
        let last = r.u16("content group header")? != 0;
        let words = r.u16("content group length")? as usize;
        if last {
            if words != 0 { bail!("content end group at {here:#x} has {words} words"); }
            let flag = r.u16("content end flag")? != 0;
            return Ok(Content { groups, last_byte_is_significant: flag });
        }
        groups.push(r.take(words * 2, "content group")?.to_vec());
    }
}

/// If the content is a segmented file, decode its index and return the
/// segments without their page padding.  The serialization itself does not
/// say whether the file was segmented, so this is recognized structurally: a
/// page-sized first group whose index is exact, followed by page-sized groups
/// with exactly the padded lengths the index promises.
fn segmented(c: &Content) -> Option<Vec<(u16, Vec<u8>)>> {
    let index = c.groups.first()?;
    if index.len() != 512 { return None; }
    let n = be16(index) as usize;
    if n == 0 || n > 85 || 2 + 6 * n > index.len() { return None; }
    if index[2 + 6 * n..].iter().any(|&b| b != 0) { return None; }
    let mut entries = Vec::with_capacity(n);
    for i in 0..n {
        let p = 2 + 6 * i;
        let id = be16(&index[p..]);
        let len = be32(&index[p + 2..]) as usize;
        if i == 0 && id != 0 { return None; }
        if id != 0 && len % 512 != 0 { return None; }
        entries.push((id, len));
    }
    let padded = entries.iter().try_fold(0usize, |sum, (_, len)| {
        sum.checked_add(len.div_ceil(512) * 512)
    })?;
    if c.groups[1..].iter().any(|g| g.len() % 512 != 0) { return None; }
    if c.groups[1..].iter().map(Vec::len).sum::<usize>() != padded { return None; }
    let mut rest = Vec::with_capacity(padded);
    for g in &c.groups[1..] { rest.extend_from_slice(g); }
    let mut out = Vec::with_capacity(n);
    let mut at = 0;
    for (id, len) in entries {
        out.push((id, rest[at..at + len].to_vec()));
        at += len.div_ceil(512) * 512;
    }
    Some(out)
}

fn unsegmented(c: &Content) -> Vec<u8> {
    let len = c.groups.iter().map(Vec::len).sum();
    let mut out = Vec::with_capacity(len);
    for g in &c.groups { out.extend_from_slice(g); }
    if !c.last_byte_is_significant && !out.is_empty() { out.pop(); }
    out
}

fn node(r: &mut Reader<'_>, depth: usize) -> Result<Node> {
    if depth > 128 { bail!("folder nesting is deeper than 128 levels"); }
    let a = attrs(r)?;
    let c = content(r)?;
    let child_count = r.u16("child count")? as usize;
    let mut children = Vec::with_capacity(child_count.min(1024));
    for _ in 0..child_count { children.push(node(r, depth + 1)?); }

    let directory_attrs = [A_CHILDREN_UNIQUELY_NAMED, A_ORDERING, A_DEFAULT_ACCESS_LIST, A_SUBTREE_SIZE_LIMIT]
        .iter().any(|&t| attr(&a, t).is_some());
    let is_dir = word_attr(&a, A_IS_DIRECTORY) != 0 || directory_attrs || child_count != 0;
    let segments = match segmented(&c) {
        Some(s) => s,
        None => vec![(0, unsegmented(&c))],
    };
    Ok(Node {
        name: xstring_attr(&a, A_NAME)?,
        ns_type: long_attr(&a, A_TYPE),
        is_dir,
        created: long_attr(&a, A_CREATED_ON),
        segments,
        children,
    })
}

/// Parse a serialized file/folder tree.
pub fn parse(d: &[u8]) -> Result<Node> {
    if d.len() < 4 { bail!("not a serialized NS file: file too short"); }
    let version = be32(&d[..4]);
    if !(VERSION_MIN..=VERSION_MAX).contains(&version) {
        bail!("serialized NS file version {version} is not supported (versions 2 and 3 are)");
    }
    let mut r = Reader { d, pos: 4 };
    let root = node(&mut r, 0)?;
    if r.pos != d.len() { bail!("{} bytes after the serialized tree", d.len() - r.pos); }
    Ok(root)
}

/// What unflop wrote.
#[derive(Default)]
pub struct Unpacked {
    pub files: usize,
    pub folders: usize,
    pub applications: usize,
}

fn set_mtime(path: &Path, xerox_time: u32) -> Result<()> {
    if xerox_time == 0 || xerox_time == NULL_TIME { return Ok(()); }
    let Some(unix) = (xerox_time as u64).checked_sub(XEROX_TO_UNIX) else { return Ok(()); };
    let f = std::fs::File::open(path).with_context(|| format!("opening {}", path.display()))?;
    f.set_modified(UNIX_EPOCH + Duration::from_secs(unix)).with_context(|| format!("setting the time of {}", path.display()))
}

fn unpack_node(n: &Node, out: &Path, u: &mut Unpacked) -> Result<()> {
    if n.is_dir {
        if n.ns_type == pcfa::TYPE_APPLICATION { u.applications += 1 } else { u.folders += 1 }
        std::fs::create_dir(out).with_context(|| format!("creating {}", out.display()))?;
        let mut used = HashSet::new();
        for c in &n.children {
            let base = pcfa::host_name(&c.name);
            let mut name = base.clone();
            let mut k = 2;
            while used.contains(&name) {
                name = format!("{base} ({k})");
                k += 1;
            }
            used.insert(name.clone());
            unpack_node(c, &out.join(name), u)?;
        }
    } else {
        u.files += 1;
        std::fs::write(out, n.data()).with_context(|| format!("writing {}", out.display()))?;
    }
    set_mtime(out, n.created)
}

/// Write a parsed tree to `out`, which must not already exist.
pub fn unpack(root: &Node, out: &Path) -> Result<Unpacked> {
    if out.exists() { bail!("{} already exists", out.display()); }
    let mut u = Unpacked::default();
    unpack_node(root, out, &mut u)?;
    Ok(u)
}

/// A one-line description of the serialized tree's root.
pub fn describe(root: &Node) -> String {
    let kind = match (root.is_dir, root.ns_type) {
        (true, pcfa::TYPE_APPLICATION) => "application".to_string(),
        (true, _) => "folder".to_string(),
        (false, t) => format!("file of type {t}"),
    };
    fn count(n: &Node) -> usize { n.children.iter().map(|c| 1 + count(c)).sum() }
    let inside = if root.is_dir { format!(", {} items inside", count(root)) } else { String::new() };
    format!("{kind} \"{}\"{inside}", crate::xstring::decode(&root.name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn attr(t: u32, body: &[u8]) -> Vec<u8> {
        assert!(body.len() % 2 == 0);
        let mut v = Vec::new();
        v.extend_from_slice(&t.to_be_bytes());
        v.extend_from_slice(&(body.len() as u16 / 2).to_be_bytes());
        v.extend_from_slice(body);
        v
    }
    fn word(t: u32, w: u16) -> Vec<u8> { attr(t, &w.to_be_bytes()) }
    fn long(t: u32, w: u32) -> Vec<u8> { attr(t, &w.to_be_bytes()) }
    fn string(t: u32, s: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(&(s.len() as u16).to_be_bytes());
        b.extend_from_slice(s);
        if s.len() % 2 != 0 { b.push(0); }
        attr(t, &b)
    }
    fn attrs(list: Vec<Vec<u8>>) -> Vec<u8> {
        let mut v = (list.len() as u16).to_be_bytes().to_vec();
        for a in list { v.extend_from_slice(&a); }
        v
    }
    fn plain_content(data: &[u8]) -> Vec<u8> {
        let mut v = Vec::new();
        let mut padded = data.to_vec();
        let odd = padded.len() % 2 != 0;
        if odd { padded.push(0); }
        if !padded.is_empty() {
            v.extend_from_slice(&0u16.to_be_bytes());
            v.extend_from_slice(&(padded.len() as u16 / 2).to_be_bytes());
            v.extend_from_slice(&padded);
        }
        v.extend_from_slice(&1u16.to_be_bytes());
        v.extend_from_slice(&0u16.to_be_bytes());
        v.extend_from_slice(&(!odd as u16).to_be_bytes());
        v
    }
    fn item(name: &str, is_dir: bool, data: &[u8], children: Vec<Vec<u8>>) -> Vec<u8> {
        let mut v = attrs(vec![
            long(A_CREATED_ON, XEROX_TO_UNIX as u32 + 1000),
            word(A_IS_DIRECTORY, is_dir as u16),
            string(A_NAME, name.as_bytes()),
        ]);
        v.extend_from_slice(&plain_content(data));
        v.extend_from_slice(&(children.len() as u16).to_be_bytes());
        for c in children { v.extend_from_slice(&c); }
        v
    }
    fn serialized(root: Vec<u8>) -> Vec<u8> {
        let mut v = 2u32.to_be_bytes().to_vec();
        v.extend_from_slice(&root);
        v
    }

    #[test]
    fn parse_tree_and_odd_file() {
        let leaf = item("leaf", false, b"abc", vec![]);
        let empty = item("empty", true, b"", vec![]);
        let root = item("root", true, b"", vec![leaf, empty]);
        let n = parse(&serialized(root)).unwrap();
        assert_eq!(n.name, b"root");
        assert_eq!(n.children.len(), 2);
        assert_eq!(n.children[0].data(), b"abc");
        assert!(n.children[1].is_dir);
    }

    #[test]
    fn parse_segmented_file() {
        let mut index = vec![0u8; 512];
        index[..2].copy_from_slice(&2u16.to_be_bytes());
        index[2..4].copy_from_slice(&0u16.to_be_bytes());
        index[4..8].copy_from_slice(&3u32.to_be_bytes());
        index[8..10].copy_from_slice(&1u16.to_be_bytes());
        index[10..14].copy_from_slice(&512u32.to_be_bytes());
        let mut content = Vec::new();
        for payload in [index, [b"abc".as_slice(), &[0; 509]].concat(), vec![7; 512]] {
            content.extend_from_slice(&0u16.to_be_bytes());
            content.extend_from_slice(&(payload.len() as u16 / 2).to_be_bytes());
            content.extend_from_slice(&payload);
        }
        content.extend_from_slice(&1u16.to_be_bytes());
        content.extend_from_slice(&0u16.to_be_bytes());
        content.extend_from_slice(&1u16.to_be_bytes());
        let mut item = attrs(vec![string(A_NAME, b"doc")]);
        item.extend_from_slice(&content);
        item.extend_from_slice(&0u16.to_be_bytes());
        let n = parse(&serialized(item)).unwrap();
        assert_eq!(n.segments.len(), 2);
        assert_eq!(n.data(), b"abc");
        assert_eq!(n.segments[1].1, vec![7; 512]);
    }

    fn tmp(tag: &str) -> std::path::PathBuf {
        static N: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!("unflop-test-{}-{tag}-{}", std::process::id(), N.fetch_add(1, Ordering::SeqCst)));
        let _ = std::fs::remove_dir_all(&p);
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn unpack_tree() {
        let leaf = item("leaf", false, b"abc", vec![]);
        let root = item("root", true, b"", vec![leaf]);
        let n = parse(&serialized(root)).unwrap();
        let out = tmp("unpack");
        let u = unpack(&n, &out).unwrap();
        assert_eq!(u.files, 1);
        assert_eq!(std::fs::read(out.join("leaf")).unwrap(), b"abc");
        std::fs::remove_dir_all(out).unwrap();
    }
}
