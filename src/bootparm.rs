//! Rebuild a MakeBoot parameter file (.bootmesa) from a boot file.
//!
//! MakeBoot's parameters leave their marks in the image: the start list
//! header (processes, state vectors, PDA, MDS), the system data (GFT size,
//! local frame pages, the boot procedure), the global frame table (which
//! modules were started), the swap units (what is resident), the local frame
//! heap (the frame weights) and the load state (its spare entries). This
//! reads them back into a parameter file that makes `makeboot` lay the same
//! image out again (with `--mesa 12` for the Pilots before 14, which keep
//! global frames in the MDS and have no frame table). What MakeBoot does not record cannot come back: comments,
//! the order and grouping of the lists, RESERVEDVM, and parameters whose
//! value had no effect.

use crate::bcd::*;
use crate::boot::{BootImage, FrameModel, LoadState};
use crate::makeboot::{frame_heap_layout, AV, DEFAULT_FRAME_LIST_ENDS, FRAME_SIZE_MAP, LAST_AV_HEAP_SLOT, SD, S_BOOT, S_GFT_SIZE, S_LOCAL_FRAME_PAGES};
use crate::words::WORDS_PER_PAGE;
use anyhow::{bail, Context, Result};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

const STARTLIST_HEADER_WORDS: u32 = 92;
const GFT_BASE: u32 = 0o400000;
const PAGE: u32 = WORDS_PER_PAGE as u32;

/// Swap unit state (StartList.SwapUnitState).
const RESIDENT: u16 = 0;
const RESIDENT_DESCRIPTOR: u16 = 1;

pub struct BootParm {
    /// The .bootmesa text.
    pub text: String,
    /// The load state's spare entries, as makeboot's --ls-modules/--ls-bcds take them.
    pub ls_modules: u16,
    pub ls_bcds: u16,
    /// Before Pilot 14: whether the modules' global frames say MakeBoot put links in code (its switch c).
    pub code_links: bool,
    /// The boot switches in the start list, as makeboot's --boot-switches takes them ("" for none).
    pub boot_switches: String,
    /// A utility Pilot (makeboot's switch u): its swappable spaces have no backing pages.
    pub utility_pilot: bool,
    pub notes: Vec<String>,
}

/// Boot switches (a bit per character, StartList.Header.switches) in ParseBootSwitches' syntax,
/// with every character outside plain letters and digits as an octal escape.
fn switch_text(words: &[u16]) -> String {
    let mut t = String::new();
    for c in 0..(words.len() * 16) as u32 {
        if words[c as usize / 16] & (0x8000 >> (c % 16)) == 0 { continue; }
        match char::from_u32(c) {
            Some(ch) if ch.is_ascii_alphanumeric() => t.push(ch),
            _ => { let _ = write!(t, "\\{c:03o}"); }
        }
    }
    t
}

#[derive(Default)]
struct Lists { code: Vec<String>, frames: Vec<String>, globals: Vec<String>, modules: Vec<String>, bcds: Vec<String> }

impl Lists {
    fn is_empty(&self) -> bool { self.code.is_empty() && self.frames.is_empty() && self.globals.is_empty() && self.modules.is_empty() && self.bcds.is_empty() }
    fn render(&self, key: &str) -> String {
        let mut parts = Vec::new();
        if !self.code.is_empty() { parts.push(format!("  CODEPACK [{}]", wrap(&self.code, 4))); }
        if !self.frames.is_empty() { parts.push(format!("  FRAMEPACK [{}]", wrap(&self.frames, 4))); }
        if !self.globals.is_empty() { parts.push(format!("  GLOBALFRAME [{}]", wrap(&self.globals, 4))); }
        if !self.modules.is_empty() { parts.push(format!("  CODE [{}]", wrap(&self.modules, 4))); }
        if !self.bcds.is_empty() { parts.push(format!("  BCD [{}]", wrap(&self.bcds, 4))); }
        format!("{key}:\n{};\n", parts.join(",\n"))
    }
}

/// Names separated by ", ", broken into lines of about 72 columns.
fn wrap(names: &[String], indent: usize) -> String {
    let mut out = String::new();
    let mut col = indent;
    for (k, n) in names.iter().enumerate() {
        if k > 0 {
            out.push(',');
            if col + n.len() + 2 > 72 { out.push('\n'); out.push_str(&" ".repeat(indent)); col = indent; } else { out.push(' '); col += 1; }
        }
        out.push_str(n);
        col += n.len() + 1;
    }
    out
}

fn long(lo: u16, hi: u16) -> u32 { lo as u32 | (hi as u32) << 16 }

/// `bcds[i]` is load-state BCD i as unboot extracted it, with the file name it was given.
pub fn reconstruct(img: &BootImage, ls: &LoadState, bcds: &[Option<(Bcd, String)>]) -> Result<BootParm> {
    let r = |va: u32| img.read(va).with_context(|| format!("virtual word {va:#x} is not in the boot file"));
    let rd = |va: u32| img.read(va).unwrap_or(0);
    let mut notes = Vec::new();
    let sl = img.start_list;
    let h: Vec<u16> = (0..STARTLIST_HEADER_WORDS).map(|i| rd(sl + i)).collect();
    let mds = h[5] as u32 * PAGE;
    if mds == 0 { bail!("the start list names no MDS: a germ, which has no parameter file to rebuild"); }

    // Start list: the state of every page that is in a swap unit.
    let mut spaces: HashMap<u32, [u16; 10]> = HashMap::new();
    let mut units = Vec::new();
    let mut i = sl + STARTLIST_HEADER_WORDS;
    for _ in 0..1_000_000 {
        let w0 = r(i)?;
        match w0 >> 14 {
            2 => break,
            0 => { let mut e = [0; 10]; for (k, w) in e.iter_mut().enumerate() { *w = rd(i + k as u32); } spaces.insert(i - sl, e); i += 10; }
            _ => { let mut e = [0; 6]; for (k, w) in e.iter_mut().enumerate() { *w = rd(i + k as u32); } units.push(e); i += 6; }
        }
    }
    // A utility Pilot (MakeBoot's switch u) boot-loads every space that has pages, and the data
    // MakeBoot allocates, the MDS included, is resident: no writable MDS space is merely boot
    // loaded (flags: 1 not resident, 2 boot loaded, 20000B read only).
    let mds_page = mds / PAGE;
    let utility_pilot = spaces.values().filter(|sp| sp[1] >> 14 != 0).all(|sp| {
        let vm = long(sp[4], sp[5]);
        sp[0] & 2 != 0 && !(sp[0] & 0x2001 == 1 && vm >= mds_page && vm < mds_page + 256)
    });
    let mut page_state: HashMap<u32, (u16, bool)> = HashMap::new();
    for e in &units {
        let Some(sp) = spaces.get(&(e[1] as u32)) else { continue };
        let first = long(sp[4], sp[5]) + long(e[2], e[3]);
        for p in first..first + long(e[4], e[5]) { page_state.insert(p, (e[0] & 3, sp[0] & 2 != 0)); }
    }
    let state = |page: u32| page_state.get(&page).copied().unwrap_or((2, false));
    // Swap units inside the MDS, as MDS-relative (first page, pages), lowest first.
    let mut mds_units: Vec<(u32, u32)> = units.iter().filter_map(|e| {
        let sp = spaces.get(&(e[1] as u32))?;
        let first = long(sp[4], sp[5]) + long(e[2], e[3]);
        (first >= mds_page && first < mds_page + 256).then(|| (first - mds_page, long(e[4], e[5])))
    }).collect();
    mds_units.sort();
    let gft = ls.model == FrameModel::Gft;

    // Packs and modules.
    let s_boot = rd(mds + SD as u32 + 2 * S_BOOT as u32);
    let (mut resident, mut res_desc, mut boot_in) = (Lists::default(), Lists::default(), Lists::default());
    let mut no_trap = Vec::new();
    let mut wart = None;
    let mut code_pages = BTreeSet::new();
    let mut code_links = false;
    for lb in &ls.bcds {
        let Some((b, _)) = &bcds[lb.index] else { continue };
        let mut seg_page: HashMap<u16, u32> = HashMap::new();
        let mut seg_module: HashMap<u16, String> = HashMap::new();
        for m in b.modules() {
            let Some(&gfh) = ls.gft.get(&(lb.index as u16, b.module_gfi(m.off))) else { continue };
            let cb = ls.code_base(img, gfh).unwrap_or(0);
            if cb & 1 == 0 { no_trap.push(b.name(m.name)); }
            if ls.is_procedure_of(gfh, s_boot) { wart = Some(b.name(m.name)); }
            // PrincOps.GlobalWord, 3 words below a global frame before Pilot 14: codelinks is its bit 15
            if !gft && ls.global_frame(img, gfh).is_some_and(|gf| rd(gf - 3) & 1 != 0) { code_links = true; }
            let start = ((cb & !1).wrapping_sub(m.code_offset as u32)) / PAGE;
            seg_page.entry(m.sgi).or_insert(start);
            seg_module.entry(m.sgi).or_insert_with(|| b.name(m.name));
            code_pages.insert(start);
        }
        // The BCD itself, when MakeBoot was told to load its pages.
        let name = b.configs().into_iter().find(|c| c.parent == NULL_INDEX).map(|c| b.name(c.name))
            .or_else(|| b.modules().first().map(|m| b.name(m.name)));
        if let Some(n) = name {
            match state(lb.base / PAGE) {
                (RESIDENT, _) => resident.bcds.push(n),
                (RESIDENT_DESCRIPTOR, _) => res_desc.bcds.push(n),
                (_, true) => boot_in.bcds.push(n),
                _ => {}
            }
        }
        // Code segments that are in no code pack: named by a module whose code they hold.
        let packed: BTreeSet<u16> = b.spaces().iter().map(|sp| sp.seg).collect();
        let mut loose: Vec<(&u16, &u32)> = seg_page.iter().filter(|(sg, _)| !packed.contains(sg)).collect();
        loose.sort();
        for (sg, &page) in loose {
            let n = seg_module[sg].clone();
            match state(page) {
                (RESIDENT, _) => resident.modules.push(n),
                (RESIDENT_DESCRIPTOR, _) => res_desc.modules.push(n),
                (_, true) => boot_in.modules.push(n),
                _ => {}
            }
        }
        for sp in b.spaces() {
            let Some(&base) = seg_page.get(&sp.seg) else {
                notes.push(format!("{}: code segment {} has no loaded module; its code packs are left out", b.name(sp.name), sp.seg));
                continue;
            };
            for &(name, _, offset, _) in &sp.spaces {
                let (st, boot_loaded) = state(base + offset as u32);
                let n = b.name(name);
                match st {
                    RESIDENT => resident.code.push(n),
                    RESIDENT_DESCRIPTOR => res_desc.code.push(n),
                    _ if boot_loaded => boot_in.code.push(n),
                    _ => {}
                }
            }
        }
        // Before Pilot 14 the frames in no frame pack share whole pages, which only
        // GLOBALFRAME made resident or boot loaded: one module names them.
        if !gft {
            let packed: BTreeSet<u16> = b.frame_packs().iter().flat_map(|fp| fp.modules.clone()).collect();
            let loose = b.modules().into_iter().filter(|m| !packed.contains(&m.off)).find_map(|m| {
                let gfh = *ls.gft.get(&(lb.index as u16, b.module_gfi(m.off)))?;
                Some((b.name(m.name), ls.global_frame(img, gfh)?))
            });
            if let Some((n, frame)) = loose {
                match state(frame / PAGE) {
                    (RESIDENT, _) => resident.globals.push(n),
                    (RESIDENT_DESCRIPTOR, _) => res_desc.globals.push(n),
                    (_, true) => boot_in.globals.push(n),
                    _ => {}
                }
            }
        }
        for fp in b.frame_packs() {
            let Some(&first) = fp.modules.first() else { continue };
            let Some(&gfh) = ls.gft.get(&(lb.index as u16, b.module_gfi(first))) else { continue };
            let frame = ls.global_frame(img, gfh).unwrap_or(0);
            let (st, boot_loaded) = state(frame / PAGE);
            let n = b.name(fp.name);
            match st {
                RESIDENT => resident.frames.push(n),
                _ if boot_loaded => boot_in.frames.push(n),
                _ => {}
            }
        }
    }

    // The load state's spare entries: undo WriteLoadState's rounding up to whole pages.
    let ls_h: Vec<u16> = (0..8).map(|k| rd(ls.va + k)).collect();
    let (n_mod, max_mod, n_bcd, max_bcd) = (ls_h[1] as u32, ls_h[2] as u32, ls_h[3] as u32, ls_h[4] as u32);
    let mut ls_sizes = None;
    'search: for lsm in 0..=(max_mod.saturating_sub(n_mod)) {
        let mm = n_mod + lsm.max(10);
        for lsb in 0..=(max_bcd.saturating_sub(n_bcd)) {
            let bb = n_bcd + lsb.max(1);
            let words = 8 + 3 * mm + 4 * bb;
            let extra = words.div_ceil(PAGE) * PAGE - words;
            if mm + (extra / 2) / 3 == max_mod && bb + (extra / 2) / 4 == max_bcd { ls_sizes = Some((lsm, lsb)); break 'search; }
        }
    }
    let (ls_modules, ls_bcds) = match ls_sizes {
        Some((m, b)) => (m as u16, b as u16),
        None => {
            notes.push(format!("load state sizes ({max_mod} modules, {max_bcd} BCDs) match no LOADSTATEMODULES/LOADSTATEBCDS"));
            (max_mod.saturating_sub(n_mod) as u16, max_bcd.saturating_sub(n_bcd) as u16)
        }
    };

    // The local frame heap, from the AV lists (from the heap's own frames before Pilot 14,
    // whose AV lists also hold what was left over in frame packs).
    let frames = if gft { frame_weights(&|a: u32| rd(mds + a), &mut notes) } else { mds_frame_weights(&|a: u32| rd(mds + a), &mds_units) };

    // Write it out.
    let mut t = String::new();
    t.push_str("-- Rebuilt by mesatools unboot from the boot file: the values below lay the\n");
    t.push_str("-- image out as MakeBoot did. Comments, list order and grouping, and RESERVEDVM\n");
    t.push_str("-- are not recorded in a boot file.\n");
    if !gft {
        t.push_str("-- This boot file keeps each module's code base in its global frame, as\n");
        t.push_str("-- Pilots before 14 did: build it with makeboot's mesa option at 12 (11 and\n");
        t.push_str("-- 13 are the same). GFTBASE, GFT and LOCALFRAMEPAGES are left out: they\n");
        t.push_str("-- are Pilot 14's.\n");
    }
    t.push('\n');
    match &wart {
        Some(w) => { let _ = writeln!(t, "WART: {w};\n"); }
        None => notes.push("no module's frame matches the boot procedure: WART left out".into()),
    }
    let _ = writeln!(t, "MDSBASE: {};", h[5]);
    if let Some(&c) = code_pages.iter().next() { let _ = writeln!(t, "CODEBASE: {c};  -- the lowest page holding code; the original may be lower"); }
    if gft {
        let _ = writeln!(t, "GFTBASE: {};", GFT_BASE / PAGE);
        let _ = writeln!(t, "GFT: {};", long(rd(mds + SD as u32 + 2 * S_GFT_SIZE as u32), rd(mds + SD as u32 + 2 * S_GFT_SIZE as u32 + 1)));
        let _ = writeln!(t, "LOCALFRAMEPAGES: {};", long(rd(mds + SD as u32 + 2 * S_LOCAL_FRAME_PAGES as u32), rd(mds + SD as u32 + 2 * S_LOCAL_FRAME_PAGES as u32 + 1)));
    }
    let _ = writeln!(t, "PDAPAGES: {};", h[7]);
    let _ = writeln!(t, "PROCESSES: {};", h[4]);
    let _ = writeln!(t, "STATEVECTORSIZE: {};", h[13]);
    for k in 0..8 { let _ = writeln!(t, "STATEVECTORCOUNT: {k}, {};", h[18 + k]); }
    let _ = writeln!(t, "LOADSTATEMODULES: {ls_modules};  -- unused initial entries");
    let _ = writeln!(t, "LOADSTATEBCDS: {ls_bcds};  -- unused initial entries");
    match &frames {
        Some((pages, weights, ends)) => {
            let _ = writeln!(t, "\nFRAMEPAGES: {pages};");
            for i in 0..=LAST_AV_HEAP_SLOT {
                let end = match ends[i] {
                    e if e == DEFAULT_FRAME_LIST_ENDS[i] => String::new(),
                    1 => ", END".into(),
                    e if e % 4 == 2 => format!(", INDIRECT[{}]", e / 4),
                    e => { notes.push(format!("AV slot {i} ends in {e}, which FRAMEWEIGHT cannot express")); String::new() }
                };
                let _ = writeln!(t, "FRAMEWEIGHT: {i}, {}{end};", weights[i]);
            }
        }
        None => notes.push("the local frame heap does not match any frame weights: FRAMEPAGES and FRAMEWEIGHT left out".into()),
    }
    for (key, l) in [("RESIDENT", &resident), ("RESIDENTDESCRIPTOR", &res_desc), ("IN", &boot_in)] {
        if !l.is_empty() { t.push('\n'); t.push_str(&l.render(key)); }
    }
    if !no_trap.is_empty() { let _ = write!(t, "\nNOTRAP:\n  {};\n", wrap(&no_trap, 2)); }
    Ok(BootParm { text: t, ls_modules, ls_bcds, code_links, boot_switches: switch_text(&h[26..42]), utility_pilot, notes })
}

/// Where each AV list ends: 1 (END) or 4n+2 (INDIRECT[n]).
fn av_ends(rd: &dyn Fn(u32) -> u16) -> [u16; 31] {
    let mut ends = [0u16; 31];
    for (i, end) in ends.iter_mut().enumerate().take(LAST_AV_HEAP_SLOT + 1) {
        let mut v = rd(AV as u32 + i as u32);
        let mut n = 0;
        while v != 0 && v % 4 == 0 && n < 65536 { v = rd(v as u32); n += 1; }
        *end = v;
    }
    ends
}

/// Before Pilot 14 the AV lists also hold the frames that MakeBoot made of
/// what frame packs left over, and lose those it took for control lists, so
/// the heap is found by its own frames: a resident swap unit in the MDS whose
/// frames are laid out as some FRAMEWEIGHTs lay out its pages. Each frame's
/// size index stays in the word above it, taken or not. `units` are the MDS's
/// swap units (MDS-relative first page, pages), lowest first.
fn mds_frame_weights(rd: &dyn Fn(u32) -> u16, units: &[(u32, u32)]) -> Option<(u32, [u16; 31], [u16; 31])> {
    let ends = av_ends(rd);
    for &(page, pages) in units {
        // pages 1 to 5 hold the AV, system data and the escape trap table
        if page <= 5 && page + pages > 1 { continue; }
        let (base, size) = (page * PAGE, pages * PAGE);
        if base + size > 0x10000 { continue; }
        // The counts of the layout's first sweep, which goes up the size indexes.
        let mut first = [0u16; 31];
        let (mut p, mut last) = (base + 4, 0u16);
        while p + 4 < base + size {
            if p % PAGE == 252 { p += 4; }
            let s = rd(p);
            if s as usize > LAST_AV_HEAP_SLOT || s < last { break; }
            first[s as usize] += 1;
            last = s;
            p += FRAME_SIZE_MAP[s as usize] as u32;
        }
        if first.iter().all(|&n| n == 0) { continue; }
        for c in 1..=64u16 {
            if first.iter().any(|&n| n % c != 0) { continue; }
            let mut w = [0u16; 31];
            for k in 0..31 { w[k] = first[k] / c; }
            let need: u32 = (0..31).map(|k| w[k] as u32 * FRAME_SIZE_MAP[k] as u32).sum();
            if need.div_ceil(PAGE) > pages { continue; }
            let layout = frame_heap_layout(base as u16, size as u16, &w);
            if !layout.is_empty() && layout.iter().all(|&(p, s)| rd(p as u32) == s) { return Some((pages, w, ends)); }
        }
    }
    None
}

/// Recover FRAMEPAGES, FRAMEWEIGHT and the AV list ends from the MDS:
/// walk the AV lists, then find the weights whose layout gives exactly
/// those frames. `rd` reads MDS-relative words.
fn frame_weights(rd: &dyn Fn(u32) -> u16, notes: &mut Vec<String>) -> Option<(u32, [u16; 31], [u16; 31])> {
    let mut frames: Vec<(u16, u16)> = Vec::new(); // (header p, slot)
    let mut ends = [0u16; 31];
    for i in 0..=LAST_AV_HEAP_SLOT {
        let mut v = rd(AV as u32 + i as u32);
        let mut n = 0;
        // Frames are 4-aligned; list ends are 1 (END) or 4n+2 (INDIRECT[n]).
        while v != 0 && v % 4 == 0 && n < 65536 {
            if rd(v as u32 - 4) != i as u16 { notes.push(format!("AV slot {i}: frame {v:#o} has a size index of {}", rd(v as u32 - 4))); return None; }
            frames.push((v - 4, i as u16));
            v = rd(v as u32);
            n += 1;
        }
        ends[i] = v;
    }
    if frames.is_empty() { return None; }
    frames.sort();
    let base = (frames[0].0 - 4) & !0xFF;
    if frames[0].0 != base + 4 { notes.push(format!("the first frame of the frame heap is at {:#o}, not 4 words into a page", frames[0].0)); return None; }
    // Counts in the first sweep (slots in increasing order).
    let mut first = [0u16; 31];
    let mut last_slot = 0;
    for &(_, s) in &frames {
        if s < last_slot { break; }
        first[s as usize] += 1;
        last_slot = s;
    }
    let (lp, ls) = *frames.last().unwrap();
    let end = lp as u32 + FRAME_SIZE_MAP[ls as usize] as u32 - base as u32;
    let min_pages = end.div_ceil(PAGE);
    for c in 1..=64u16 {
        if first.iter().any(|&n| n % c != 0) { continue; }
        let mut w = [0u16; 31];
        for k in 0..31 { w[k] = first[k] / c; }
        // MakeBoot makes the heap max(FRAMEPAGES, the pages the weights need).
        let need: u32 = (0..31).map(|k| w[k] as u32 * FRAME_SIZE_MAP[k] as u32).sum();
        for pages in min_pages..=min_pages + 2 {
            if need.div_ceil(PAGE) > pages { continue; }
            if pages * PAGE > 0xFFFF { break; }
            let mut layout = frame_heap_layout(base, (pages * PAGE) as u16, &w);
            layout.sort();
            if layout == frames { return Some((pages, w, ends)); }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn switches_round_trip() {
        for text in ["8\\364\\373", "\\373", "Ody", ""] {
            let words = crate::makeboot::parse_boot_switches(text).unwrap();
            let back = switch_text(&words);
            assert_eq!(crate::makeboot::parse_boot_switches(&back).unwrap(), words, "{text} came back as {back}");
        }
        assert_eq!(switch_text(&crate::makeboot::parse_boot_switches("\\373").unwrap()), "\\373");
    }
}
