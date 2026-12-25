//! Pilot boot files (BootFile.currentVersion 103) and `mesatools unboot`.
//!
//! A boot file is a memory image: a header page, data pages in the order
//! of the header's (and trailers') map entries, and pages that back
//! "self"-backed spaces of the start list.  MakeBoot copies each loaded
//! configuration's BCD into virtual memory and records it in the load
//! state; the code of each module is found through its global frame
//! table entry.  `unboot` rebuilds every configuration as a stand-alone
//! bound BCD with its code segments appended (file = FTSelf), writes a
//! .config for it, and (optionally) unbinds it into module BCDs.

use crate::bcd::*;
use crate::words::*;
use crate::{bootparm, config, disasm, unbind};
use anyhow::{bail, Context, Result};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::Path;

pub const BOOT_VERSION: u16 = 103;
pub const STARTLIST_VERSION: u16 = 6303;
pub const LOADSTATE_VERSION: u16 = 6113;
const HEADER_ENTRIES: usize = 45;
const TRAILER_ENTRIES: usize = 51;
const MAP_ENTRY_WORDS: usize = 5;
const STARTLIST_HEADER_WORDS: u32 = 92;
const GFT_BASE: u32 = 0o400000;

pub struct BootImage {
    pub file: Vec<u16>,
    /// virtual page -> file page
    pub map: HashMap<u32, u32>,
    pub start_list: u32,
    pub mds: u16,
    pub count_data: u32,
    pub backed_pages: usize,
}

fn long(lo: u16, hi: u16) -> u32 { lo as u32 | (hi as u32) << 16 }

impl BootImage {
    pub fn parse(file: Vec<u16>) -> Result<BootImage> {
        if file.len() < WORDS_PER_PAGE { bail!("too short for a boot file"); }
        if file[0] != BOOT_VERSION { bail!("not a Pilot boot file: version word is {} (expected {BOOT_VERSION})", file[0]); }
        let count_data = long(file[25], file[26]);
        let mut map = HashMap::new();
        let mut fp: u32 = 1;
        let mut take = |ents: &[u16], n: usize, fp: &mut u32| {
            for i in 0..n {
                let e = &ents[MAP_ENTRY_WORDS * i..];
                map.insert(long(e[0], e[1]), *fp);
                *fp += 1;
            }
        };
        let n = (count_data as usize).min(HEADER_ENTRIES);
        take(&file[27..], n, &mut fp);
        let mut left = count_data as usize - n;
        while left > 0 {
            let t = fp as usize * WORDS_PER_PAGE;
            if t + WORDS_PER_PAGE > file.len() { bail!("boot file truncated in trailer at page {fp}"); }
            fp += 1;
            let m = left.min(TRAILER_ENTRIES);
            take(&file[t + 1..t + WORDS_PER_PAGE], m, &mut fp);
            left -= m;
        }
        let mut img = BootImage { start_list: long(file[3], file[4]), mds: file[5], count_data, file, map, backed_pages: 0 };
        // self-backed spaces of the start list
        if img.read(img.start_list) == Some(STARTLIST_VERSION) {
            let mut i = img.start_list + STARTLIST_HEADER_WORDS;
            for _ in 0..100_000 {
                let Some(w0) = img.read(i) else { break };
                match w0 >> 14 {
                    2 => break,
                    0 => {
                        let w: Vec<u16> = (0..10).map(|k| img.read(i + k).unwrap_or(0)).collect();
                        let (pages, vmpage, backing) = (long(w[2], w[3]), long(w[4], w[5]), long(w[6], w[7]));
                        if w0 & 1 == 1 {
                            for k in 0..pages {
                                if let std::collections::hash_map::Entry::Vacant(e) = img.map.entry(vmpage + k) {
                                    e.insert(backing + k);
                                    img.backed_pages += 1;
                                }
                            }
                        }
                        i += 10;
                    }
                    _ => i += 6,
                }
            }
        }
        Ok(img)
    }

    pub fn read(&self, va: u32) -> Option<u16> {
        let fp = *self.map.get(&(va >> 8))? as usize;
        self.file.get(fp * WORDS_PER_PAGE + (va & 0xFF) as usize).copied()
    }
    pub fn read_long(&self, va: u32) -> Option<u32> { Some(long(self.read(va)?, self.read(va + 1)?)) }
    /// `n` words from `va`; None if any page is not in the file.
    pub fn read_words(&self, va: u32, n: usize) -> Option<Vec<u16>> {
        (0..n as u32).map(|k| self.read(va + k)).collect()
    }
}

pub struct LoadedBcd { pub index: usize, pub base: u32, pub pages: usize, pub exports: bool }

/// Where a loaded module's global frame and code base are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameModel {
    /// Pilot 14 and later (PrincOpsExtras2, the Mesa 14 MakeBoot): the load
    /// state holds GFT handles, and the GFT at 400000B holds each module's
    /// long global frame and its code base.
    Gft,
    /// Earlier Pilots, such as Star OS 5.2's (PrincOps.GlobalOverhead): the
    /// load state holds MDS-relative global frames, and a frame's code base
    /// is in its overhead, two words before the frame.
    Mds,
}

pub struct LoadState {
    pub va: u32,
    pub bcds: Vec<LoadedBcd>,
    /// (bcd index, gfi in that bcd) -> GFT handle, or the global frame (FrameModel::Mds)
    pub gft: HashMap<(u16, u16), u16>,
    pub model: FrameModel,
    /// The MDS base (FrameModel::Mds frames are relative to it).
    pub mds: u32,
}

impl LoadState {
    /// The global frame of the module whose load-state entry holds `gfh`.
    pub fn global_frame(&self, img: &BootImage, gfh: u16) -> Option<u32> {
        match self.model {
            FrameModel::Gft => img.read_long(GFT_BASE + gfh as u32),
            FrameModel::Mds => Some(self.mds + gfh as u32),
        }
    }
    /// Its code base (bit 0 set: the code traps on first use).
    pub fn code_base(&self, img: &BootImage, gfh: u16) -> Option<u32> {
        match self.model {
            FrameModel::Gft => img.read_long(GFT_BASE + gfh as u32 + 2),
            FrameModel::Mds => img.read_long(self.mds + gfh as u32 - 2),
        }
    }
    /// Whether `link`, the first word of a procedure control link (as in
    /// SD[sBoot]), names a procedure of the module whose entry holds `gfh`.
    pub fn is_procedure_of(&self, gfh: u16, link: u16) -> bool {
        match self.model {
            FrameModel::Gft => gfh.wrapping_add(3) == link,
            // PrincOps.ControlLink procedure: [gf, pc], with the proc tag in gf's low bits.
            FrameModel::Mds => link & 3 == 1 && link & !3 == gfh,
        }
    }
}

pub fn load_state(img: &BootImage) -> Result<LoadState> {
    let sl = img.start_list;
    if img.read(sl) != Some(STARTLIST_VERSION) {
        bail!("start list at {sl:#x} has version {:?} (expected {STARTLIST_VERSION})", img.read(sl));
    }
    let r = |va: u32| img.read(va).with_context(|| format!("virtual word {va:#x} is not in the boot file"));
    let su = sl + r(sl + 3)? as u32; // initLoadState: swap unit
    let parent = sl + r(su + 1)? as u32;
    let vmpage = long(r(parent + 4)?, r(parent + 5)?);
    let base = long(r(su + 2)?, r(su + 3)?);
    let ls = (vmpage + base) * WORDS_PER_PAGE as u32;
    if r(ls)? != LOADSTATE_VERSION { bail!("load state at {ls:#x} has version {} (expected {LOADSTATE_VERSION})", r(ls)?); }
    let n_modules = r(ls + 1)? as u32;
    let n_bcds = r(ls + 3)? as u32;
    let mi = ls + r(ls + 6)? as u32;
    let bi = ls + r(ls + 7)? as u32;
    let mut bcds = Vec::new();
    for i in 0..n_bcds {
        let w0 = r(bi + 4 * i)?;
        bcds.push(LoadedBcd { index: i as usize, base: long(r(bi + 4 * i + 1)?, r(bi + 4 * i + 2)?), pages: bits(w0, 2, 15) as usize + 1, exports: bit(w0, 0) });
    }
    let mut gft = HashMap::new();
    for i in 0..n_modules {
        let w0 = r(mi + 3 * i)?;
        let bcd = r(mi + 3 * i + 1)?;
        let gfh = r(mi + 3 * i + 2)?;
        gft.entry((bcd, bits(w0, 1, 15))).or_insert(gfh);
    }
    let mut st = LoadState { va: ls, bcds, gft, model: FrameModel::Gft, mds: (img.mds as u32) << 16 };
    st.model = frame_model(img, &st);
    Ok(st)
}

/// The two layouts can't be told apart by any version number, so take the
/// one under which more modules have their code where the image has pages
/// (Pilot 14's on a tie).
fn frame_model(img: &BootImage, st: &LoadState) -> FrameModel {
    let count = |model: FrameModel| {
        let probe = LoadState { model, va: st.va, bcds: Vec::new(), gft: HashMap::new(), mds: st.mds };
        st.gft.values().filter(|&&g| g != 0)
            .filter(|&&g| probe.code_base(img, g).is_some_and(|cb| img.map.contains_key(&(cb >> 8)))).count()
    };
    if count(FrameModel::Mds) > count(FrameModel::Gft) { FrameModel::Mds } else { FrameModel::Gft }
}

/// Rebuild loaded configuration `lb` as a stand-alone BCD with its code.
fn extract(img: &BootImage, ls: &LoadState, lb: &LoadedBcd, notes: &mut Vec<String>) -> Result<Vec<u16>> {
    let head = img.read_words(lb.base, HEADER_WORDS).context("BCD header not in the boot file")?;
    let n = (bits(head[13], 0, 7) as usize).max(lb.pages) * WORDS_PER_PAGE;
    let words = img.read_words(lb.base, n).or_else(|| img.read_words(lb.base, lb.pages * WORDS_PER_PAGE)).context("BCD pages not in the boot file")?;
    let b = Bcd::parse(&words)?;
    let n_header_pages = n / WORDS_PER_PAGE;
    let mut out = words.clone();
    out.resize(out.len().div_ceil(WORDS_PER_PAGE) * WORDS_PER_PAGE, 0);

    // code segment start -> virtual address, from the modules' code bases
    let mut seg_va: BTreeMap<u16, u32> = BTreeMap::new();
    let mut missing = 0;
    for m in b.modules() {
        let gfi = b.module_gfi(m.off);
        let Some(&gfh) = ls.gft.get(&(lb.index as u16, gfi)) else { missing += 1; continue };
        let Some(cb) = ls.code_base(img, gfh) else { missing += 1; continue };
        let start = (cb & !1).wrapping_sub(m.code_offset as u32);
        match seg_va.get(&m.sgi) {
            Some(&s) if s != start => notes.push(format!("{}: code base {:#x} disagrees with segment start {s:#x}", b.name(m.name), cb & !1)),
            Some(_) => {}
            None => { seg_va.insert(m.sgi, start); }
        }
    }
    if missing > 0 { notes.push(format!("{missing} modules have no global frame entry (not started?)")); }

    let (sg_off, _) = b.table(T::Sg);
    let mut copied = 0;
    for sg in b.segments() {
        if sg.class != SegClass::Code { continue; }
        let Some(&va) = seg_va.get(&sg.off) else {
            notes.push(format!("code segment {} ({}): no module found to locate it", sg.off, b.file_name(sg.file)));
            continue;
        };
        if va % WORDS_PER_PAGE as u32 != 0 { notes.push(format!("code segment {} starts at {va:#x}, not on a page boundary", sg.off)); }
        let Some(code) = img.read_words(va, sg.pages as usize * WORDS_PER_PAGE) else {
            notes.push(format!("code segment {} ({} pages at {va:#x}) is not in the boot file (swapped from its BCD file)", sg.off, sg.pages));
            continue;
        };
        // MakeBoot also mapped the segment's extra pages; keep them when they were loaded.
        let code = img.read_words(va, (sg.pages + sg.extra_pages) as usize * WORDS_PER_PAGE).unwrap_or(code);
        let i = sg_off as usize + sg.off as usize;
        if sg.file == FT_SELF && sg.base as usize > n_header_pages {
            // Put the code back at its original file page, so the BCD matches the one MakeBoot read.
            let at = (sg.base as usize - 1) * WORDS_PER_PAGE;
            if out.len() < at + code.len() { out.resize(at + code.len(), 0); }
            out[at..at + code.len()].copy_from_slice(&code);
        } else {
            let base = out.len() / WORDS_PER_PAGE + 1;
            out.extend_from_slice(&code);
            out[i] = FT_SELF;
            out[i + 1] = base as u16;
        }
        copied += 1;
    }
    notes.push(format!("{copied} code segments copied"));
    Ok(out)
}

/// Listings of modules whose BCD isn't in the boot file, from what the load
/// state has of them: their global frames and code.  The names are made up
/// (M and the module's handle), and a procedure is there if the module's
/// main body, another module's link, or a call or descriptor in the code
/// leads to it.
fn listings(img: &BootImage, ls: &LoadState, bcd: u16) -> (String, usize) {
    // handle -> code base, of every module
    let code_of: BTreeMap<u16, u32> = ls.gft.values().filter(|&&g| g != 0)
        .filter_map(|&g| Some((g, ls.code_base(img, g)? & !1))).filter(|c| img.read(c.1).is_some()).collect();
    // modules that are copies of one another have the same code; the first is listed
    let mut first: BTreeMap<u32, u16> = BTreeMap::new();
    let mine: std::collections::BTreeSet<u16> = ls.gft.iter().filter(|g| g.0.0 == bcd).map(|g| *g.1).collect();
    for (&g, &cb) in &code_of { if mine.contains(&g) { first.entry(cb).or_insert(g); } }
    let segment = |cb: u32| -> Vec<u16> { (0..0x8000).map_while(|k| img.read(cb + k)).collect() };
    let code: BTreeMap<u32, (Vec<u16>, Vec<u8>)> = first.keys().map(|&cb| { let w = segment(cb); let b = to_bytes(&w); (cb, (w, b)) }).collect();
    let frames: BTreeMap<u32, u16> = code_of.keys().filter_map(|&g| Some((ls.global_frame(img, g)?, g))).collect();
    // a module's links are below its code, or below its global frame
    let (overhead, word) = match ls.model { FrameModel::Gft => (2, 1), FrameModel::Mds => (4, 3) };
    let links_of = |g: u16| -> Vec<(u16, u16)> {
        let (Some(&cb), Some(gf)) = (code_of.get(&g), ls.global_frame(img, g)) else { return vec![] };
        let n = img.read(cb).unwrap_or(0) & 0xFF;
        let top = if img.read(gf - word).unwrap_or(0) & 1 != 0 { cb } else { gf - overhead };
        (1..=n as u32).map_while(|k| Some((img.read(top - 2 * k)?, img.read(top - 2 * k + 1)?))).collect()
    };
    let to_module = |w: u16| code_of.keys().copied().find(|&g| ls.is_procedure_of(g, w) || ls.model == FrameModel::Mds && w == g + 1);
    let mut entries: BTreeMap<u32, Vec<usize>> = code.iter().map(|(&cb, (w, _))| (cb, vec![w.get(2).copied().unwrap_or(0) as usize])).collect();
    for &g in code_of.keys() {
        for (w0, pc) in links_of(g) {
            let Some(cb) = to_module(w0).map(|to| code_of[&to]) else { continue };
            let (Some(e), Some((_, bytes))) = (entries.get_mut(&cb), code.get(&cb)) else { continue };
            if !e.contains(&(pc as usize)) && disasm::sound(bytes, pc as usize) { e.push(pc as usize); }
        }
    }
    for (cb, e) in entries.iter_mut() {
        let more = disasm::undeclared(&code[cb].1, e, true);
        e.extend(more);
        e[1..].sort_unstable();
    }
    let name = |g: u16| format!("M{:04X}", code_of.get(&g).and_then(|cb| first.get(cb)).copied().unwrap_or(g));
    let link = |(w0, w1): (u16, u16)| -> String {
        if let Some(g) = to_module(w0) {
            let known = entries.get(&code_of[&g]).and_then(|e| e.iter().position(|&pc| pc == w1 as usize));
            return match known {
                Some(k) => format!("{}.{k} (proc)", name(g)),
                None if code.contains_key(&code_of[&g]) => format!("{}.{w1} (signal)", name(g)),
                None => format!("{}At{w1:x} (proc)", name(g)),
            };
        }
        let at = long(w0, w1);
        if at < 4 || w1 == 0 { return "(unbound)".into(); }
        match frames.range(..=at).next_back() {
            Some((gf, &g)) if at - gf < 0x1000 => format!("{}g{} (variable)", name(g), at - gf),
            _ => format!("V{at:X} (variable)"),
        }
    };
    let mut out = String::new();
    for (&cb, &g) in &first {
        let (seg, _) = &code[&cb];
        let others: Vec<String> = code_of.iter().filter(|(o, c)| **c == cb && **o != g).map(|(o, _)| format!("M{o:04X}")).collect();
        if !others.is_empty() { let _ = writeln!(out, "-- the code is also that of {}", others.join(", ")); }
        disasm::write_listing(&mut out, &disasm::Source {
            name: name(g), names_from: "no BCD", names: &BTreeMap::new(),
            code: &disasm::ModuleCode { seg, base: 0, length: 0 },
            segment: format!("virtual memory at {cb:#x}"), framesize: None,
            entries: entries[&cb].iter().map(|&e| e as u16).collect(),
            links: links_of(g).into_iter().map(link).collect(),
        }, &disasm::Options { octal: false, module: None });
    }
    (out, first.len())
}

fn bcd_title(b: &Bcd) -> String {
    let top = b.configs().into_iter().find(|c| c.parent == NULL_INDEX);
    match top {
        Some(c) => b.name(c.name),
        None => b.modules().first().map(|m| b.name(m.name)).unwrap_or_else(|| "bcd".into()),
    }
}

pub fn unboot(boot: &Path, dir: &Path, split: bool) -> Result<String> {
    let bytes = std::fs::read(boot).with_context(|| format!("reading {}", boot.display()))?;
    let img = BootImage::parse(to_words(&bytes))?;
    let ls = load_state(&img)?;
    std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    let mut report = String::new();
    let mut summary = String::new();
    let _ = writeln!(summary, "-- {}: configurations loaded by MakeBoot (mesatools unboot)", boot.display());
    let _ = writeln!(summary, "-- {} data pages, {} self-backed pages, MDS {:#x}, start list {:#x}, load state {:#x}",
        img.count_data, img.backed_pages, img.mds, img.start_list, ls.va);
    let mut used = std::collections::HashSet::new();
    let mut left_out: std::collections::BTreeSet<u16> = ls.gft.keys().map(|g| g.0).filter(|b| ls.bcds.iter().all(|lb| lb.index as u16 != *b)).collect();
    let mut loaded: Vec<Option<(Bcd, String)>> = (0..ls.bcds.len()).map(|_| None).collect();
    for lb in &ls.bcds {
        let mut notes = Vec::new();
        let words = match extract(&img, &ls, lb, &mut notes) {
            Ok(w) => w,
            Err(e) => {
                let _ = writeln!(report, "bcd {} at {:#x}: {e:#}", lb.index, lb.base);
                left_out.insert(lb.index as u16);
                continue;
            }
        };
        let b = Bcd::parse(&words)?;
        let title = bcd_title(&b);
        let mut stem = title.clone();
        let mut k = 2;
        while !used.insert(stem.to_ascii_lowercase()) { stem = format!("{title}.{k}"); k += 1; }
        let path = dir.join(format!("{stem}.bcd"));
        std::fs::write(&path, to_bytes(&words))?;
        if lb.index < loaded.len() { loaded[lb.index] = Some((b.clone(), format!("{stem}.bcd"))); }
        let _ = writeln!(report, "{}  ({} modules; {})", path.display(), b.n_modules(), notes.join("; "));
        let _ = writeln!(summary, "-- bcd {}: {stem}.bcd  at {:#x}, {} pages, {} modules, version {}, source {}{}",
            lb.index, lb.base, lb.pages, b.n_modules(), b.version(), b.file_name(b.source_file()), if lb.exports { ", exports" } else { "" });
        if b.n_configs() > 0 {
            let cfg = dir.join(format!("{stem}.config"));
            std::fs::write(&cfg, config::reconstruct(&b, &format!("{stem}.bcd")))?;
            let _ = writeln!(report, "{}", cfg.display());
            if split {
                let sub = dir.join(&stem);
                let r = unbind::unbind(&b, &sub)?;
                let _ = writeln!(report, "  unbound into {}/ ({} files)", sub.display(), r.lines().count());
            }
        }
    }
    // modules without a BCD: listings of their code
    for bcd in left_out {
        let (text, n) = listings(&img, &ls, bcd);
        if n == 0 { continue; }
        let path = dir.join(format!("bcd{bcd}.dis"));
        std::fs::write(&path, text)?;
        let _ = writeln!(report, "{}  ({n} modules, found through the load state)", path.display());
        let _ = writeln!(summary, "-- bcd {bcd}: not in the boot file; bcd{bcd}.dis has the code of its {n} modules");
    }
    // The MakeBoot parameter file, and how to rebuild the boot file with it.
    let boot_stem = boot.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "boot".into());
    match bootparm::reconstruct(&img, &ls, &loaded) {
        Ok(p) => {
            let parm = dir.join(format!("{boot_stem}.bootmesa"));
            std::fs::write(&parm, &p.text)?;
            let _ = writeln!(report, "{}{}", parm.display(), if p.notes.is_empty() { String::new() } else { format!("  ({})", p.notes.join("; ")) });
            let names: Vec<&str> = loaded.iter().flatten().map(|(_, n)| n.as_str()).collect();
            if let Some((main, rest)) = names.split_first() {
                let mut cmd = format!("mesatools makeboot {main}");
                for n in rest { let _ = write!(cmd, " -b {n}"); }
                let like = std::fs::canonicalize(boot).unwrap_or_else(|_| boot.to_path_buf());
                let _ = write!(cmd, " -p {boot_stem}.bootmesa");
                // Before Pilot 14 there is no frame table; the global frames say whether links went in code.
                let mut switches = String::new();
                if ls.model == FrameModel::Mds { cmd.push_str(" --mesa 12"); if p.code_links { switches.push('c'); } }
                if p.utility_pilot { switches.push('u'); }
                if !switches.is_empty() { let _ = write!(cmd, " -s {switches}"); }
                if !p.boot_switches.is_empty() { let _ = write!(cmd, " --boot-switches '{}'", p.boot_switches); }
                let _ = write!(cmd, " --like {} -o {boot_stem}.rebuilt.boot", like.display());
                let _ = writeln!(summary, "-- parameters: {boot_stem}.bootmesa");
                let _ = writeln!(summary, "-- rebuild (in this directory): {cmd}");
            }
            for n in &p.notes { let _ = writeln!(summary, "-- parameter note: {n}"); }
        }
        Err(e) => { let _ = writeln!(report, "no parameter file: {e:#}"); }
    }
    std::fs::write(dir.join("unboot.txt"), &summary)?;
    let _ = writeln!(report, "{}", dir.join("unboot.txt").display());
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A boot image holding just the given virtual pages, each with some words set.
    fn image(mds: u16, pages: &[(u32, &[(u16, u16)])]) -> BootImage {
        let mut file = vec![0u16; WORDS_PER_PAGE * (pages.len() + 1)];
        let mut map = HashMap::new();
        for (k, (vp, words)) in pages.iter().enumerate() {
            let fp = k + 1;
            map.insert(*vp, fp as u32);
            for &(off, v) in words.iter() { file[fp * WORDS_PER_PAGE + off as usize] = v; }
        }
        BootImage { file, map, start_list: 0, mds, count_data: pages.len() as u32, backed_pages: 0 }
    }
    /// A load state whose modules (bcd 0, gfi 1, 2, ...) have these entries.
    fn state(img: &BootImage, entries: &[u16]) -> LoadState {
        let gft = entries.iter().enumerate().map(|(k, &g)| ((0, k as u16 + 1), g)).collect();
        let mut st = LoadState { va: 0, bcds: Vec::new(), gft, model: FrameModel::Gft, mds: (img.mds as u32) << 16 };
        st.model = frame_model(img, &st);
        st
    }

    #[test]
    fn star_frames_hold_their_code_bases() {
        // As in Star OS 5.2's StarDLion.boot: MDS 2, PilotControl's frame at 1A04B
        // (SD[sBoot] = 1A05B), a second module at 1A40B; code bases in the overheads.
        let img = image(2, &[(0x21a, &[(0x02, 0x0101), (0x03, 0x0003), (0x3e, 0x0200), (0x3f, 0x0003)]), (0x301, &[]), (0x302, &[])]);
        let ls = state(&img, &[0x1a04, 0x1a40]);
        assert_eq!(ls.model, FrameModel::Mds);
        assert_eq!(ls.global_frame(&img, 0x1a04), Some(0x21a04));
        assert_eq!(ls.code_base(&img, 0x1a04), Some(0x30101));
        assert_eq!(ls.code_base(&img, 0x1a40), Some(0x30200));
        assert!(ls.is_procedure_of(0x1a04, 0x1a05));
        assert!(!ls.is_procedure_of(0x1a04, 0x1a04), "a frame link is not a procedure");
        assert!(!ls.is_procedure_of(0x1a40, 0x1a05));
    }

    #[test]
    fn pilot_14_frames_are_in_the_frame_table() {
        // GFT at 400000B: handle 4 holds the global frame 30040H and the code base 40000H.
        let img = image(3, &[(GFT_BASE >> 8, &[(0x04, 0x0040), (0x05, 0x0003), (0x06, 0x0000), (0x07, 0x0004)]), (0x400, &[])]);
        let ls = state(&img, &[4]);
        assert_eq!(ls.model, FrameModel::Gft);
        assert_eq!(ls.global_frame(&img, 4), Some(0x30040));
        assert_eq!(ls.code_base(&img, 4), Some(0x40000));
        assert!(ls.is_procedure_of(4, 7));
        assert!(!ls.is_procedure_of(4, 5));
    }

    #[test]
    fn no_evidence_means_pilot_14() {
        let img = image(2, &[]);
        assert_eq!(state(&img, &[0x1a04]).model, FrameModel::Gft);
    }

    #[test]
    fn modules_without_a_bcd_are_listed_from_their_code() {
        // main (pc 10B) calls the procedure at 20B, which makes a descriptor of that at 30B
        let code = [(2, 8), (4, 0x00ed), (5, 0x0010), (6, 0xef00), (8, 0x01db), (9, 0xce00), (10, 0x18a2), (11, 0xef00), (12, 0x01c1), (13, 0xef00)];
        let img = image(3, &[(GFT_BASE >> 8, &[(0x04, 0x0040), (0x05, 0x0003), (0x06, 0x0000), (0x07, 0x0004)]), (0x300, &[]), (0x400, &code)]);
        let (text, n) = listings(&img, &state(&img, &[4]), 0);
        assert_eq!(n, 1);
        for t in ["-- M0004  (no BCD)", "entry 0: MAIN   (fsi 0)   (pc 0x8)", "entry 1: entry1   (fsi 1)   (pc 0x10)", "entry 2: entry2   (fsi 1)   (pc 0x18)"] {
            assert!(text.contains(t), "no {t}:\n{text}");
        }
        assert!(!text.contains("entry 3"), "{text}");
    }
}
