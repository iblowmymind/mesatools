//! The archive test harness for the compiler port (mesac): compile archive
//! sources with the interfaces their BCDs name, and compare.
//!
//! For an archive source X.mesa with its X.bcd, the interfaces X was
//! compiled against are those its BCD's file table names and those its
//! symbol segment's module table names (each with its version stamp).  Each
//! is found anywhere under the archive by file name and version stamp, and
//! linked, under the name the compiler looks it up by, into a directory of
//! its own that is the compile's search path.  X.mesa is compiled with X's
//! source and object version stamps and its module flags as switches, and
//! the result is compared with X.bcd: the BCD header and each of its
//! tables, the code segment and each block of the symbol segment, with the
//! first difference of each region reported.

use crate::bcd::{self, Bcd, T, TABLES};
use crate::mesac::copier::{read_symbol_segment, symtab_from_segment};
use crate::mesac::symtab::{Stamp, SIZE_MD, SIZE_ST_HEADER};
use crate::words::to_words;
use anyhow::{bail, Context, Result};
use std::collections::HashMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

/// The default archive (overridden by MESA_ARCHIVE or --search).
pub const ARCHIVE: &str = "/home/claude/yokwe/mesa-archive/Source";

fn stamp(s: bcd::Stamp) -> Stamp { Stamp::from_words(&s.0) }

fn show(s: Stamp) -> String { format!("{:02x}#{:02x}#{:08x}", s.net, s.host, s.time) }

/// Every BCD under a directory, by lower-case file name, with its version.
pub struct Index { by_name: HashMap<String, Vec<(Stamp, PathBuf)>> }

impl Index {
    /// `root`: a directory, or several with `:` between them.
    pub fn build(root: &Path) -> Index {
        let mut by_name: HashMap<String, Vec<(Stamp, PathBuf)>> = HashMap::new();
        let mut files = Vec::new();
        for r in std::env::split_paths(root) { walk(&r, &mut |p| if has_ext(p, "bcd") { files.push(p.to_path_buf()) }); }
        for p in files {
            let Ok(bytes) = std::fs::read(&p) else { continue };
            let Some(b) = parse_bcd(&bytes) else { continue };
            let name = p.file_name().unwrap().to_string_lossy().to_ascii_lowercase();
            let e = by_name.entry(name).or_default();
            let v = stamp(b.version());
            if !e.iter().any(|(s, _)| *s == v) { e.push((v, p)) }
        }
        Index { by_name }
    }

    /// The BCD named `name` (".bcd" added if it has no extension) whose
    /// version is `version`.
    pub fn find(&self, name: &str, version: Stamp) -> Option<&Path> {
        let mut key = name.to_ascii_lowercase();
        if !key.contains('.') { key.push_str(".bcd") }
        self.by_name.get(&key)?.iter().find(|(s, _)| *s == version).map(|(_, p)| p.as_path())
    }
}

fn walk(dir: &Path, f: &mut dyn FnMut(&Path)) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut es: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    es.sort();
    for p in es { if p.is_dir() { walk(&p, f) } else { f(&p) } }
}

fn has_ext(p: &Path, ext: &str) -> bool { p.extension().is_some_and(|e| e.eq_ignore_ascii_case(ext)) }

/// A BCD of version 6103 (or the GFT version 12206, read as 6103).
fn parse_bcd(bytes: &[u8]) -> Option<Bcd> {
    let mut w = to_words(bytes);
    if !matches!(w.first(), Some(6103) | Some(12206)) { return None }
    w[0] = bcd::VERSION_ID;
    Bcd::parse(&w).ok()
}

/// What compiling X needs, read from X.bcd.
pub struct Needs {
    pub module: String,
    pub source: (String, Stamp),
    pub object: Stamp,
    /// (file name, version) of each interface.
    pub files: Vec<(String, Stamp)>,
    pub switches: Vec<(char, bool)>,
    /// The text between the BCD header and its segment table, if any.
    pub header_text: Vec<u8>,
    /// The object file's name as the compiler was given it (its own module
    /// entry's file name, spelled as typed: MLoaderimpl.bcd, say).
    pub object_name: String,
    /// The time in the creator stamp, the compiler that made the BCD (for
    /// `Options::compiler`).
    pub compiler: u32,
}

pub fn needs(bcd_bytes: &[u8]) -> Result<Needs> {
    let b = parse_bcd(bcd_bytes).context("not a BCD")?;
    if b.n_configs() != 0 || b.n_modules() != 1 { bail!("not a single-module BCD") }
    let m = b.modules().into_iter().next().context("no module")?;
    let module = b.name(m.name);
    let flags = m.flag_names();
    // the TableCompiler's output lists no DIRECTORY
    if flags.contains(&"tableCompiled") { bail!("made by the TableCompiler") }
    let src = b.file(b.source_file()).context("no source file entry")?;
    let source = (b.name(src.name), stamp(src.version));
    let mut files: Vec<(String, Stamp)> = Vec::new();
    let mut add = |mut name: String, v: Stamp| {
        if !name.contains('.') { name.push_str(".bcd") }
        if !files.iter().any(|(n, s)| n.eq_ignore_ascii_case(&name) && *s == v) { files.push((name, v)) }
    };
    for f in b.files() {
        if f.off == b.source_file() { continue }
        add(b.name(f.name), stamp(f.version));
    }
    // without symbols (a TableCompiler module, say) the DIRECTORY is unknown
    let (_, words) = read_symbol_segment(bcd_bytes, module.as_bytes()).context("no symbol segment")?;
    let st = symtab_from_segment(&words);
    let object_name = String::from_utf8_lossy(&st.ht_bytes(st.md_file_id(0))).into_owned();
    let mut mdi = SIZE_MD; // skip OwnMdi
    while mdi < st.md_limit {
        let name = String::from_utf8_lossy(&st.ht_bytes(st.md_file_id(mdi))).into_owned();
        add(name, st.md_stamp(mdi));
        mdi += SIZE_MD;
    }
    let mut switches = Vec::new();
    // Pass4B sets these three flags from the switches in definitions too
    switches.push(('b', flags.contains(&"boundsChecks")));
    switches.push(('n', flags.contains(&"nilChecks")));
    switches.push(('j', flags.contains(&"crossJumped")));
    // Pass4B: initial = ~/s; spare = OldMesaModule under /o, else NewMesaModule (bit 12)
    switches.push(('s', !flags.contains(&"initial")));
    switches.push(('o', m.flags & 0x0008 == 0));
    // a copyright notice between the header and the segment table
    let (sg, _) = b.table(bcd::T::Sg);
    let header_text = bcd_bytes.get(bcd::HEADER_WORDS * 2..(sg as usize * 2).max(bcd::HEADER_WORDS * 2)).unwrap_or(&[]).to_vec();
    Ok(Needs { module, source, object: stamp(b.version()), files, switches, header_text, object_name,
        compiler: (b.creator().0[2] as u32) << 16 | b.creator().0[1] as u32 }) // low word first
}

/// Make `dir` a directory of links to the interfaces, named as the compiler
/// looks them up; returns the interfaces not found.
pub(crate) fn search_dir(index: &Index, files: &[(String, Stamp)], dir: &Path) -> Result<Vec<String>> {
    std::fs::create_dir_all(dir)?;
    let mut missing = Vec::new();
    let mut linked: Vec<String> = Vec::new();
    for (name, v) in files {
        let mut file = name.clone();
        if !file.contains('.') { file.push_str(".bcd") }
        match index.find(&file, *v) {
            Some(p) => {
                if linked.iter().any(|l| l.eq_ignore_ascii_case(&file)) { continue }
                std::os::unix::fs::symlink(p, dir.join(&file))?;
                linked.push(file);
            }
            None => missing.push(format!("{file} of {}", show(*v))),
        }
    }
    Ok(missing)
}

/// The outcome for one source.
pub enum Verdict { Pass, Fail(String), Errors(String), Panic(String), Skipped(String) }

/// Compile `source` (with its BCD `bcd_path`) in the search directory
/// `work` (made and removed here) and compare.
pub fn test_one(index: &Index, source: &Path, bcd_path: &Path, work: &Path) -> Verdict {
    let bcd_bytes = match std::fs::read(bcd_path) { Ok(b) => b, Err(e) => return Verdict::Skipped(e.to_string()) };
    let n = match needs(&bcd_bytes) { Ok(n) => n, Err(e) => return Verdict::Skipped(e.to_string()) };
    let _ = std::fs::remove_dir_all(work);
    let missing = match search_dir(index, &n.files, work) { Ok(m) => m, Err(e) => return Verdict::Skipped(e.to_string()) };
    if !missing.is_empty() { let _ = std::fs::remove_dir_all(work); return Verdict::Skipped(format!("missing {}", missing.join(", "))) }
    let text = match std::fs::read(source) { Ok(t) => t, Err(e) => return Verdict::Skipped(e.to_string()) };
    let opts = crate::mesac::Options {
        switches: n.switches.clone(),
        search: vec![work.to_path_buf()],
        source_name: n.source.0.clone(),
        object_name: if n.object_name.is_empty() { bcd_path.file_name().unwrap().to_string_lossy().into_owned() } else { n.object_name.clone() },
        source_version: n.source.1,
        object_version: n.object,
        header_text: n.header_text.clone(),
        compiler: n.compiler,
        ..Default::default()
    };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::mesac::compile(&text, &opts)));
    let _ = std::fs::remove_dir_all(work);
    let out = match r {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return Verdict::Errors(format!("{e:#}")),
        Err(p) => return Verdict::Panic(panic_text(&*p)),
    };
    // MESAC_LOG=1 prints the whole compiler log
    if std::env::var_os("MESAC_LOG").is_some() { eprint!("{}", out.log) }
    let Some(obj) = out.object else {
        let first = out.log.lines().find(|l| !l.trim().is_empty()).unwrap_or("").to_string();
        return Verdict::Errors(format!("{} error(s): {first}", out.errors))
    };
    // MESAC_KEEP=DIR keeps our BCD there, for a closer look at a difference
    if let Some(dir) = std::env::var_os("MESAC_KEEP") {
        let _ = std::fs::write(Path::new(&dir).join(bcd_path.file_name().unwrap()), &obj);
    }
    let d = compare(&obj, &bcd_bytes, &n.module, &out.unset_rel_offsets);
    if d.is_empty() { Verdict::Pass } else { Verdict::Fail(d.join("\n")) }
}

pub(crate) fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_else(|| "?".into())
}

/// Header words not compared: the creator (the compiler's own version).
const BCD_CREATOR: std::ops::Range<usize> = 4..7;
const ST_CREATOR: std::ops::Range<usize> = 4..7;

const TABLE_NAMES: [&str; 16] = ["ss", "ct", "mt", "imp", "exp", "en", "sg", "ft", "sp", "nt", "typ", "tm", "fp", "lf", "at", "ap"];
const BLOCK_NAMES: [&str; 16] = ["hv", "ht", "ss", "outerPack", "innerPack", "const", "se", "ctx", "md", "body",
    "ext", "tree", "lit", "slit", "epMap", "spare"];

/// The first difference of two word sequences outside `skip`, with their
/// lengths when they differ; None when equal.
fn first_diff(ours: &[u16], theirs: &[u16], skip: &std::ops::Range<usize>) -> Option<String> {
    let k = (0..ours.len().min(theirs.len())).find(|&i| !skip.contains(&i) && ours[i] != theirs[i]);
    let len = if ours.len() != theirs.len() { format!(" (length {} vs {})", ours.len(), theirs.len()) } else { String::new() };
    match k {
        Some(i) => Some(format!("word {i}: ours {:06o} theirs {:06o}{len}", ours[i], theirs[i])),
        None if !len.is_empty() => Some(format!("equal to word {}{len}", ours.len().min(theirs.len()))),
        None => None,
    }
}

/// A StringBody region (length, maxlength, text): the byte after odd-length
/// text is whatever was in memory, so clear it before comparing.
fn mask_pad(mut v: Vec<u16>) -> Vec<u16> {
    if let Some(&len) = v.first() {
        let i = 2 + len as usize / 2;
        if len % 2 == 1 && i < v.len() { v[i] &= 0xFF00 }
    }
    v
}

/// A pass 5 temporary's public bit (word 0, 04000) is uninitialized in the
/// Xerox compiler: MakeCtxSe leaves it unspecified and Temp.mesa never sets
/// it, so it holds whatever an earlier compilation in the same session left
/// in that table page.  Take theirs where ours is a nameless id (temps are
/// the only nameless ids whose public bit is left unset; some get a type
/// later) and the two differ only in that bit.
///
/// Pass3B's SetDefaultImport makes its implicit import ids the same way
/// (MakeCtxSe, then FillCtxSe, which sets only the hash), so a named id in
/// the import context whose public bit is set only in theirs is masked too:
/// Pass2 makes the explicit IMPORTS ids with public FALSE.
fn mask_temp_public(ours: &[u16], theirs: &mut [u16], import_ctx: u16) {
    for i in 0..ours.len().min(theirs.len()) {
        if ours[i] ^ theirs[i] != 0o4000 || ours[i] & 0x2000 != 0 { continue }
        let Some(&hash) = ours.get(i + 4) else { continue };
        let default_import = import_ctx != 0 && ours[i] & 0x7FF == import_ctx && ours[i] & 0o4000 == 0;
        if hash >> 3 == 0 || default_import { theirs[i] = ours[i] }
    }
}

/// Pass2's AllocateBody leaves a body's entryIndex, frameSize and (for an
/// inner one) frameOffset unspecified, and only non-inline bodies get them
/// set later, so an INLINE body's carry whatever an earlier compilation in
/// the same session left there.  Take theirs for those fields of our inline
/// bodies.  Bodies are 9 words (Other), 12 (Outer, Inner) or 13 (Catch).
///
/// An Other body's relOffset is likewise left unspecified (Pass2, Pass3P and
/// the copier make it with `relOffset: `) and only OutCode sets it, so a
/// block that gets no code (inside an INLINE procedure, or dead like
/// `IF FALSE AND ...`) keeps garbage: take theirs for the Other bodies our
/// OutCode gave none (`unset`, from the compile's Outcome).
fn mask_inline_bodies(ours: &[u16], theirs: &mut [u16], unset: &[u32]) {
    for &b in unset {
        let i = b as usize + 8;
        if i < ours.len().min(theirs.len()) && ours[i] & 0x8000 != 0 {
            theirs[i] = (theirs[i] & 0x8000) | (ours[i] & 0x7FFF);
        }
    }
    let mut i = 0;
    while i + 12 <= ours.len().min(theirs.len()) {
        if ours[i + 8] & 0x8000 != 0 { i += 9; continue } // Other
        let nesting = ours[i + 11] >> 14;
        let inline = ours[i + 8] & 0x4000 != 0;
        if inline && ours[i + 5] & 0x8000 == 0 {
            theirs[i + 7] = ours[i + 7]; // frameSize
            theirs[i + 10] = (theirs[i + 10] & !0x1FE0) | (ours[i + 10] & 0x1FE0); // entryIndex
            if nesting == 1 { theirs[i + 11] = (theirs[i + 11] & 0xC000) | (ours[i + 11] & 0x3FFF) } // frameOffset
        }
        i += if nesting == 2 { 13 } else { 12 };
    }
}

/// The differences of our BCD from theirs, by region.
pub fn compare(ours: &[u8], theirs: &[u8], module: &str, unset_rel_offsets: &[u32]) -> Vec<String> {
    let mut d = Vec::new();
    let (Some(a), Some(b)) = (parse_bcd(ours), parse_bcd(theirs)) else { return vec!["ours is not a BCD".into()] };
    let hw = bcd::HEADER_WORDS;
    if let Some(s) = first_diff(&a.w[..hw.min(a.w.len())], &b.w[..hw.min(b.w.len())], &BCD_CREATOR) { d.push(format!("bcd header: {s}")) }
    let tw = |x: &Bcd, t: T| -> Vec<u16> {
        let (o, l) = x.table(t);
        x.w.get((o as usize).min(x.w.len())..(o as usize + l as usize).min(x.w.len())).unwrap_or(&[]).to_vec()
    };
    for (k, t) in TABLES.iter().enumerate() {
        let (x, y) = if TABLE_NAMES[k] == "ss" { (mask_pad(tw(&a, *t)), mask_pad(tw(&b, *t))) } else { (tw(&a, *t), tw(&b, *t)) };
        if let Some(s) = first_diff(&x, &y, &(0..0)) { d.push(format!("bcd table {}: {s}", TABLE_NAMES[k])) }
    }
    // code segment: the module's code
    let code = |x: &Bcd| -> Vec<u16> {
        let Some(m) = x.modules().into_iter().next() else { return vec![] };
        let Some(sg) = x.segment(m.sgi) else { return vec![] };
        let Some(w) = x.segment_words(&sg) else { return vec![] };
        let start = m.code_offset as usize / 2;
        let n = (m.code_length as usize).div_ceil(2);
        w.get(start.min(w.len())..(start + n).min(w.len())).unwrap_or(&[]).to_vec()
    };
    if let Some(s) = first_diff(&code(&a), &code(&b), &(0..0)) { d.push(format!("code: {s}")) }
    // symbol segment: header and blocks
    match (read_symbol_segment(ours, module.as_bytes()), read_symbol_segment(theirs, module.as_bytes())) {
        (Some((_, sa)), Some((_, sb))) => {
            let h = SIZE_ST_HEADER as usize;
            if let Some(s) = first_diff(&sa[..h.min(sa.len())], &sb[..h.min(sb.len())], &ST_CREATOR) { d.push(format!("symbols header: {s}")) }
            for (k, name) in BLOCK_NAMES.iter().enumerate() {
                let blk = |x: &[u16]| -> Vec<u16> {
                    let (o, n) = (x.get(13 + 2 * k).copied().unwrap_or(0) as usize, x.get(14 + 2 * k).copied().unwrap_or(0) as usize);
                    x.get(o.min(x.len())..(o + n).min(x.len())).unwrap_or(&[]).to_vec()
                };
                let (x, mut y) = if *name == "ss" { (mask_pad(blk(&sa)), mask_pad(blk(&sb))) } else { (blk(&sa), blk(&sb)) };
                if *name == "se" { mask_temp_public(&x, &mut y, sa.get(11).copied().unwrap_or(0)) }
                if *name == "body" { mask_inline_bodies(&x, &mut y, unset_rel_offsets) }
                if let Some(s) = first_diff(&x, &y, &(0..0)) { d.push(format!("symbols {name}: {s}")) }
            }
        }
        (None, Some(_)) => d.push("symbols: ours has none".into()),
        (Some(_), None) => d.push("symbols: theirs has none".into()),
        (None, None) => {}
    }
    d
}

/// The sources to test under `target` (a directory, searched recursively,
/// or one .mesa), each with its BCD (beside it, ignoring case).
pub(crate) fn sources(target: &Path) -> Vec<(PathBuf, Option<PathBuf>)> {
    let mut srcs = Vec::new();
    if target.is_dir() { walk(target, &mut |p| if has_ext(p, "mesa") { srcs.push(p.to_path_buf()) }) }
    else { srcs.push(target.to_path_buf()) }
    srcs.into_iter().map(|s| {
        let stem = s.file_stem().unwrap().to_string_lossy().to_ascii_lowercase();
        let bcd = s.parent().and_then(|d| std::fs::read_dir(d).ok()).and_then(|rd| rd.flatten().map(|e| e.path())
            .find(|p| has_ext(p, "bcd") && p.file_stem().is_some_and(|f| f.to_string_lossy().to_ascii_lowercase() == stem)));
        (s, bcd)
    }).collect()
}

/// Run over `target`, printing a line for each source and the counts;
/// `search` (if given) is the archive to index instead of MESA_ARCHIVE or
/// the default.
pub fn run(target: &Path, search: &[PathBuf]) -> Result<String> {
    let root = search.first().cloned()
        .or_else(|| std::env::var_os("MESA_ARCHIVE").map(PathBuf::from)).unwrap_or_else(|| PathBuf::from(ARCHIVE));
    let index = Index::build(&root);
    let work = std::env::temp_dir().join(format!("mesac-harness-{}", std::process::id()));
    let hook = std::panic::take_hook();
    // MESAC_PANICS=1 keeps the default panic message (and RUST_BACKTRACE).
    if std::env::var_os("MESAC_PANICS").is_none() { std::panic::set_hook(Box::new(|_| {})); }
    let mut r = String::new();
    let (mut pass, mut fail, mut errors, mut panics, mut skipped) = (0, 0, 0, 0, 0);
    for (src, bcd) in sources(target) {
        let name = src.display();
        let Some(bcd) = bcd else { skipped += 1; writeln!(r, "{name}: SKIP no BCD")?; continue };
        match test_one(&index, &src, &bcd, &work) {
            Verdict::Pass => { pass += 1; writeln!(r, "{name}: PASS")? }
            Verdict::Fail(d) => { fail += 1; writeln!(r, "{name}: FAIL")?; for l in d.lines() { writeln!(r, "  {l}")? } }
            Verdict::Errors(e) => { errors += 1; writeln!(r, "{name}: ERRORS {e}")? }
            Verdict::Panic(p) => { panics += 1; writeln!(r, "{name}: PANIC {p}")? }
            Verdict::Skipped(why) => { skipped += 1; writeln!(r, "{name}: SKIP {why}")? }
        }
    }
    std::panic::set_hook(hook);
    writeln!(r, "{pass} passed, {fail} failed, {errors} with errors, {panics} panicked, {skipped} skipped")?;
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every module BCD of a release: its interfaces are found by name and version.
    #[test]
    #[ignore]
    fn harness_needs_and_lookup() {
        let dir = std::env::var("MESA_DIR").unwrap_or_else(|_| format!("{ARCHIVE}/AMesa/14.0"));
        let index = Index::build(Path::new(ARCHIVE));
        let (mut found, mut partial, mut not_module) = (0, 0, 0);
        let mut missing_count: HashMap<String, usize> = HashMap::new();
        for (src, bcd) in sources(Path::new(&dir)) {
            let Some(bcd) = bcd else { continue };
            let bytes = std::fs::read(&bcd).unwrap();
            let Ok(n) = needs(&bytes) else { not_module += 1; continue };
            assert!(n.source.0.to_ascii_lowercase().ends_with(".mesa"), "{}: source {}", src.display(), n.source.0);
            let missing: Vec<_> = n.files.iter().filter(|(f, v)| index.find(f, *v).is_none()).collect();
            if missing.is_empty() { found += 1 } else {
                partial += 1;
                for (f, _) in missing { *missing_count.entry(f.to_ascii_lowercase()).or_default() += 1 }
            }
        }
        let mut m: Vec<_> = missing_count.into_iter().collect();
        m.sort_by(|a, b| b.1.cmp(&a.1));
        eprintln!("{found} with all interfaces, {partial} missing some, {not_module} not module BCDs; most missing: {:?}", &m[..m.len().min(15)]);
        assert!(found > 0);
    }

    /// A BCD compared with itself has no differences; its needs name its interfaces.
    #[test]
    fn harness_compare_self() {
        let p = Path::new(ARCHIVE).join("AMesa/14.0/Compiler/Private/Pass3.bcd");
        let Ok(b) = std::fs::read(&p) else { return };
        assert!(compare(&b, &b, "Pass3", &[]).is_empty());
        let n = needs(&b).unwrap();
        assert_eq!(n.module, "Pass3");
        assert!(n.files.iter().any(|(f, _)| f.eq_ignore_ascii_case("Copier.bcd")), "{:?}", n.files.iter().map(|f| &f.0).collect::<Vec<_>>());
    }
}
