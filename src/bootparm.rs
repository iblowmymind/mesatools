//! Rebuild a MakeBoot parameter file (.bootmesa) from a boot file.
//!
//! MakeBoot's parameters leave their marks in the image: the start list
//! header (processes, state vectors, PDA, MDS), the system data (GFT size,
//! local frame pages, the boot procedure), the global frame table (which
//! modules were started), the swap units (what is resident), the local frame
//! heap (the frame weights) and the load state (its spare entries). This
//! reads them back into a parameter file that makes `makeboot` lay the same
//! image out again. What MakeBoot does not record cannot come back: comments,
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
    pub notes: Vec<String>,
}

#[derive(Default)]
struct Lists { code: Vec<String>, frames: Vec<String> }

impl Lists {
    fn is_empty(&self) -> bool { self.code.is_empty() && self.frames.is_empty() }
    fn render(&self, key: &str) -> String {
        let mut parts = Vec::new();
        if !self.code.is_empty() { parts.push(format!("  CODEPACK [{}]", wrap(&self.code, 4))); }
        if !self.frames.is_empty() { parts.push(format!("  FRAMEPACK [{}]", wrap(&self.frames, 4))); }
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
    let mut page_state: HashMap<u32, (u16, bool)> = HashMap::new();
    for e in &units {
        let Some(sp) = spaces.get(&(e[1] as u32)) else { continue };
        let first = long(sp[4], sp[5]) + long(e[2], e[3]);
        for p in first..first + long(e[4], e[5]) { page_state.insert(p, (e[0] & 3, sp[0] & 2 != 0)); }
    }
    let state = |page: u32| page_state.get(&page).copied().unwrap_or((2, false));

    // Packs and modules.
    let s_boot = rd(mds + SD as u32 + 2 * S_BOOT as u32);
    let (mut resident, mut res_desc, mut boot_in) = (Lists::default(), Lists::default(), Lists::default());
    let mut no_trap = Vec::new();
    let mut wart = None;
    let mut code_pages = BTreeSet::new();
    for lb in &ls.bcds {
        let Some((b, _)) = &bcds[lb.index] else { continue };
        let mut seg_page: HashMap<u16, u32> = HashMap::new();
        for m in b.modules() {
            let Some(&gfh) = ls.gft.get(&(lb.index as u16, b.module_gfi(m.off))) else { continue };
            let cb = ls.code_base(img, gfh).unwrap_or(0);
            if cb & 1 == 0 { no_trap.push(b.name(m.name)); }
            if ls.is_procedure_of(gfh, s_boot) { wart = Some(b.name(m.name)); }
            let start = ((cb & !1).wrapping_sub(m.code_offset as u32)) / PAGE;
            seg_page.entry(m.sgi).or_insert(start);
            code_pages.insert(start);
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

    // The local frame heap, from the AV lists.
    let frames = frame_weights(&|a: u32| rd(mds + a), &mut notes);

    // Write it out.
    let mut t = String::new();
    t.push_str("-- Rebuilt by mesatools unboot from the boot file: the values below lay the\n");
    t.push_str("-- image out as MakeBoot did. Comments, list order and grouping, and RESERVEDVM\n");
    t.push_str("-- are not recorded in a boot file.\n");
    let gft = ls.model == FrameModel::Gft;
    if !gft {
        t.push_str("-- This boot file keeps each module's code base in its global frame, as\n");
        t.push_str("-- Pilots before 14 did, so makeboot (which builds Pilot 14's global frame\n");
        t.push_str("-- table) can't lay it out again: the values are a record. GFTBASE, GFT and\n");
        t.push_str("-- LOCALFRAMEPAGES are left out: they are Pilot 14 system data.\n");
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
    Ok(BootParm { text: t, ls_modules, ls_bcds, notes })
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
