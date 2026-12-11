//! A debuggee's world as Sword sees it: memory through a page cache over a
//! target, the external state vector (ESV) Pilot leaves for the debugger,
//! processes, frames, the global frame table and the load state.
//!
//! Layouts (APilot 15: CPSwapDefs, PSB, PrincOps, PrincOpsExtras2,
//! LoadStateFormat, VMMapLog; Sword 14: WVM*, ITPsbPack, ITFramesHot):
//! * PDA at 200000B; SwapInfo.externalStateVector (LONG POINTER) at PDA+3.
//! * ESV: version 0, loadState 3, mapLog 5, patchTable 7, breakBlocks 9,
//!   mds 13, swapData 28 (lFrame, process, flags+reason, variant ...).
//! * PSB i at PDA + 8*i (first 8): link (priority 0-2, next 3-12, failed
//!   13, permanent 14, preempted 15), flags (state 0-1, detached 2,
//!   cleanup 3-12, waiting 14, abort 15), context, timeout.
//! * Local frame lf (in the MDS): lf-4 fsi word, lf-3 return link,
//!   lf-2 global link (GFT handle), lf-1 pc; locals from lf.
//! * GFT at 400000B, 4 words per handle step: global frame, code base.

use super::target::Target;
use super::teledebug::{flags, PAGE_WORDS};
use crate::bcd::{Bcd, Module, HEADER_WORDS};
use crate::words::{bit, bits};
use anyhow::{anyhow, bail, Context, Result};
use std::collections::HashMap;
use std::rc::Rc;

pub const PDA: u32 = 0o200000;
pub const GFT: u32 = 0o400000;
pub const START_PSB: u16 = 8;
pub const PSB_WORDS: u32 = 8;
pub const ESV_WORDS: usize = 50;
pub const ESV_VERSIONS: [u16; 2] = [1054, 1055];
pub const MAPLOG_VERSION: u16 = 62383;
pub const LOADSTATE_VERSION: u16 = 6113;
pub const BRK: u8 = 0o75;
const SWAP: usize = 28;

pub const REASONS: [&str; 23] = [
    "callDebuggee", "kill", "proceed", "quit", "resizeBreakBlockTable", "resizePatchTable", "showScreen", "start",
    "resume", "debuggerSpareA", "debuggerSpareB", "breakpoint", "bug", "callDebugger", "cleanMapLog", "interrupt",
    "noOp", "return", "returnAborted", "storageFault", "uncaughtSignal", "debuggeeSpareA", "debuggeeSpareB",
];
pub mod reason {
    pub const KILL: u16 = 1;
    pub const PROCEED: u16 = 2;
    pub const QUIT: u16 = 3;
    pub const BREAKPOINT: u16 = 11;
    pub const BUG: u16 = 12;
    pub const CALL_DEBUGGER: u16 = 13;
    pub const INTERRUPT: u16 = 15;
    pub const STORAGE_FAULT: u16 = 19;
    pub const UNCAUGHT_SIGNAL: u16 = 20;
}
pub const PROC_STATES: [&str; 4] = ["frameReady", "frameTaken", "dead", "alive"];

struct CPage { flags: u16, data: Option<Vec<u16>>, dirty: bool }

#[derive(Clone, Debug)]
pub struct Esv { pub va: u32, pub w: Vec<u16> }

impl Esv {
    fn long(&self, i: usize) -> u32 { self.w[i] as u32 | (self.w[i + 1] as u32) << 16 }
    pub fn version(&self) -> u16 { self.w[0] }
    pub fn load_state(&self) -> u32 { self.long(3) }
    pub fn map_log(&self) -> u32 { self.long(5) }
    pub fn patch_table(&self) -> u32 { self.long(7) }
    pub fn break_blocks(&self) -> u32 { self.long(9) }
    pub fn mds(&self) -> u16 { self.w[13] }
    pub fn vm_count(&self) -> u32 { self.long(25) }
    pub fn lframe(&self) -> u16 { self.w[SWAP] }
    pub fn process(&self) -> u16 { self.w[SWAP + 1] }
    pub fn reason(&self) -> u16 { self.w[SWAP + 2] & 0x1F }
    pub fn set_reason(&mut self, r: u16) { self.w[SWAP + 2] = (self.w[SWAP + 2] & !0x1F) | r; }
    pub fn reason_name(&self) -> &'static str { REASONS.get(self.reason() as usize).copied().unwrap_or("?") }
    /// Word k of the swap data's variant part.
    pub fn arg(&self, k: usize) -> u16 { self.w[SWAP + 3 + k] }
    pub fn arg_long(&self, k: usize) -> u32 { self.long(SWAP + 3 + k) }
}

#[derive(Clone, Debug)]
pub struct Process {
    pub psb: u16,
    pub priority: u16,
    pub state: &'static str,
    pub detached: bool,
    pub waiting_cv: bool,
    pub waiting_ml: bool,
    pub abort: bool,
    pub permanent: bool,
    pub preempted: bool,
    pub context: u16,
    pub timeout: u16,
    pub frame: u16,
    pub status: String,
}

#[derive(Clone, Debug)]
pub struct ModInfo {
    pub gfh: u16,
    pub gf: u32,
    pub codebase: u32,
    pub bcd: usize,
    pub cgfi: u16,
    pub name: String,
    pub config: String,
    pub started: bool,
    /// Offset of the module in the BCD's module table.
    pub mt: u16,
}

#[derive(Clone, Debug)]
pub struct LoadedBcd { pub index: usize, pub base: u32, pub pages: usize, pub exports: bool, pub name: String }

#[derive(Clone, Debug)]
pub struct Frame {
    pub lf: u16,
    pub va: u32,
    pub fsi: u16,
    pub return_link: u16,
    pub gfh: u16,
    pub pc: u16,
    /// The pc to look the procedure up by (pc-1 for frames that called out).
    pub lookup_pc: u16,
    pub module: Option<ModInfo>,
    pub proc_name: Option<String>,
    pub entry: Option<(usize, u16)>,
}

#[derive(Clone, Debug)]
pub struct Break { pub codebase: u32, pub pc: u16, pub old: u8, pub module: String, pub proc_name: String }

pub struct World {
    pub t: Box<dyn Target>,
    cache: HashMap<u32, CPage>,
    maplog: Option<Vec<[u16; 7]>>,
    pub esv: Option<Esv>,
    bcds: Option<Rc<Vec<LoadedBcd>>>,
    modules: Option<Rc<Vec<ModInfo>>>,
    bcd_cache: HashMap<u32, Rc<Bcd>>,
    pub breaks: Vec<Break>,
    pub notes: Vec<String>,
}

fn long(lo: u16, hi: u16) -> u32 { lo as u32 | (hi as u32) << 16 }

impl World {
    pub fn new(t: Box<dyn Target>) -> Result<World> {
        let mut w = World {
            t, cache: HashMap::new(), maplog: None, esv: None, bcds: None, modules: None,
            bcd_cache: HashMap::new(), breaks: Vec::new(), notes: Vec::new(),
        };
        w.read_esv()?;
        Ok(w)
    }

    /// Forget cached memory (after the debuggee ran).
    pub fn reset(&mut self) -> Result<()> {
        self.cache.clear();
        self.maplog = None;
        self.bcds = None;
        self.modules = None;
        self.bcd_cache.clear();
        self.read_esv()
    }

    fn read_esv(&mut self) -> Result<()> {
        self.esv = None;
        let va = match self.read_long(PDA + 3) { Ok(v) => v, Err(_) => return Ok(()) };
        if va == 0 { return Ok(()); }
        let w = self.read_words(va, ESV_WORDS).with_context(|| format!("external state vector at {}", oct(va)))?;
        if !ESV_VERSIONS.contains(&w[0]) {
            self.notes.push(format!("external state vector at {} has version {} (expected {:?})", oct(va), w[0], ESV_VERSIONS));
        }
        self.esv = Some(Esv { va, w });
        // a log read before the ESV was known is empty: read it again when needed
        self.maplog = None;
        Ok(())
    }

    pub fn mds(&self) -> u32 { self.esv.as_ref().map_or(0, |e| (e.mds() as u32) << 16) }

    // ------------------------------------------------------- memory

    fn page(&mut self, p: u32) -> Result<&mut CPage> {
        if !self.cache.contains_key(&p) {
            let cp = match self.t.fetch(p)? {
                Some((fl, data)) => CPage { flags: fl, data: Some(data), dirty: false },
                None => match self.backing_page(p)? {
                    Some(data) => CPage { flags: flags::VACANT, data: Some(data), dirty: false },
                    None => CPage { flags: flags::VACANT, data: None, dirty: false },
                },
            };
            self.cache.insert(p, cp);
        }
        Ok(self.cache.get_mut(&p).unwrap())
    }

    /// A vacant page from the backing store, through Pilot's map log.
    fn backing_page(&mut self, p: u32) -> Result<Option<Vec<u16>>> {
        if !self.t.live() { return Ok(None); }
        if self.maplog.is_none() {
            // Reading the log goes through page() too, and the log's own pages
            // may be vacant: read_map_log keeps self.maplog to what it has so far.
            self.maplog = Some(Vec::new());
            if let Err(e) = self.read_map_log() { self.notes.push(format!("map log: {e:#}")); }
        }
        let entry = self.maplog.as_ref().unwrap().iter().rev().find(|e| {
            let (page, count, kind) = (long(e[0], e[1]), bits(e[2], 0, 11) as u32, bits(e[2], 14, 15));
            count > 0 && kind == 1 && p >= page && p < page + count
        }).copied();
        match entry {
            Some(e) => self.t.disk_fetch(p, &e),
            None => Ok(None),
        }
    }

    /// Pilot's map log (VMMapLog.Descriptor: version, self: the entry that
    /// maps the log itself, writer, reader, limit; then a ring of 7-word
    /// entries).  Vacant log pages come from the disk through `self`, so the
    /// log is built up in self.maplog as it is read: first `self`, then each
    /// entry.
    fn read_map_log(&mut self) -> Result<()> {
        let Some(root) = self.esv.as_ref().map(|e| e.map_log()).filter(|&r| r != 0) else { return Ok(()) };
        let d = self.read_words(root, 11)?;
        if d[0] != MAPLOG_VERSION { bail!("version {} (expected {MAPLOG_VERSION})", d[0]); }
        let base = long(d[1], d[2]) * PAGE_WORDS as u32;
        let (writer, limit) = (d[8] as u32, d[10] as u32);
        self.maplog = Some(vec![[d[1], d[2], d[3], d[4], d[5], d[6], d[7]]]);
        let mut r = 0u32;
        let mut n = 0;
        while r != writer && n < 20000 {
            let e = self.read_words(base + r, 7)?;
            self.maplog.as_mut().unwrap().push([e[0], e[1], e[2], e[3], e[4], e[5], e[6]]);
            n += 1;
            r += 7;
            if r >= limit { r = 0; }
        }
        Ok(())
    }

    pub fn try_read(&mut self, va: u32) -> Result<Option<u16>> {
        Ok(self.page(va >> 8)?.data.as_ref().map(|d| d[(va & 0xFF) as usize]))
    }
    pub fn read(&mut self, va: u32) -> Result<u16> {
        self.try_read(va)?.ok_or_else(|| anyhow!("{} is not mapped (vacant page {})", oct(va), oct(va >> 8)))
    }
    pub fn read_long(&mut self, va: u32) -> Result<u32> { Ok(long(self.read(va)?, self.read(va + 1)?)) }
    pub fn read_words(&mut self, va: u32, n: usize) -> Result<Vec<u16>> {
        (0..n as u32).map(|k| self.read(va + k)).collect()
    }
    pub fn mapped(&mut self, va: u32) -> Result<bool> { Ok(self.page(va >> 8)?.data.is_some()) }
    pub fn read_bytes(&mut self, va: u32, n: usize) -> Result<Vec<u8>> {
        let w = self.read_words(va, n.div_ceil(2))?;
        Ok(w.iter().flat_map(|x| x.to_be_bytes()).take(n).collect())
    }
    /// Bytes from `va` until `n` or an unmapped page.
    pub fn read_bytes_upto(&mut self, va: u32, n: usize) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        let mut a = va;
        while out.len() < n {
            match self.try_read(a)? {
                Some(w) => { out.extend_from_slice(&w.to_be_bytes()); a += 1; }
                None => break,
            }
        }
        out.truncate(n);
        Ok(out)
    }

    pub fn write(&mut self, va: u32, v: u16) -> Result<()> {
        let p = self.page(va >> 8)?;
        match p.data.as_mut() {
            Some(d) if p.flags != flags::VACANT => {
                d[(va & 0xFF) as usize] = v;
                p.dirty = true;
                if let Some(e) = self.esv.as_mut() {
                    if va >= e.va && va < e.va + ESV_WORDS as u32 { e.w[(va - e.va) as usize] = v; }
                }
                Ok(())
            }
            Some(_) => bail!("{} is swapped out (vacant page {}); it cannot be written over teledebug", oct(va), oct(va >> 8)),
            None => bail!("{} is not mapped", oct(va)),
        }
    }
    pub fn write_long(&mut self, va: u32, v: u32) -> Result<()> { self.write(va, v as u16)?; self.write(va + 1, (v >> 16) as u16) }

    /// Write changed pages back (code pages stay write-protected and clean:
    /// Pilot re-applies the patch table when it reads them again).
    pub fn flush(&mut self) -> Result<usize> {
        let mut pages: Vec<u32> = self.cache.iter().filter(|(_, p)| p.dirty).map(|(&k, _)| k).collect();
        pages.sort();
        for p in &pages {
            let cp = self.cache.get_mut(p).unwrap();
            let fl = match cp.flags {
                flags::WRITE_PROTECTED | flags::WRITE_PROTECTED_REFERENCED => cp.flags,
                flags::REFERENCED | flags::DIRTY_REFERENCED => flags::DIRTY_REFERENCED,
                _ => flags::DIRTY,
            };
            let data = cp.data.clone().unwrap();
            if !self.t.store(*p, fl, &data)? { bail!("page {} became vacant", oct(*p)); }
            let cp = self.cache.get_mut(p).unwrap();
            cp.dirty = false;
            if cp.flags == flags::CLEAN || cp.flags == flags::REFERENCED { cp.flags = fl; }
        }
        Ok(pages.len())
    }

    pub fn dirty_pages(&self) -> usize { self.cache.values().filter(|p| p.dirty).count() }

    // ------------------------------------------------------- processes

    pub fn psb_count(&mut self) -> Result<u16> { self.read(PDA + 1) }

    fn queue(&mut self, q: u16) -> Result<Vec<u16>> {
        let tail = bits(q, 3, 12);
        let mut v = Vec::new();
        if tail == 0 { return Ok(v); }
        let mut p = tail;
        for _ in 0..1024 {
            p = bits(self.read(PDA + PSB_WORDS * p as u32)?, 3, 12);
            v.push(p);
            if p == tail || p == 0 { break; }
        }
        Ok(v)
    }

    pub fn processes(&mut self, all: bool) -> Result<Vec<Process>> {
        let n = self.psb_count()?;
        if n == 0 { return Ok(vec![]); }
        let ready = { let q = self.read(PDA)?; self.queue(q)? };
        let mut faults: HashMap<u16, String> = HashMap::new();
        for fi in 0..8u32 {
            let q = self.read(PDA + 48 + 2 * fi)?;
            let kind = ["frame fault", "page fault", "write fault", "fault 3"].get(fi as usize % 4).unwrap();
            for p in self.queue(q)? { faults.insert(p, kind.to_string()); }
        }
        let cur = self.esv.as_ref().map(|e| (e.process(), e.lframe()));
        let mut v = Vec::new();
        for psb in START_PSB..START_PSB.saturating_add(n) {
            let w = self.read_words(PDA + PSB_WORDS * psb as u32, 4)?;
            let state = PROC_STATES[bits(w[1], 0, 1) as usize];
            if !all && state == "dead" { continue; }
            let (permanent, preempted) = (bit(w[0], 14), bit(w[0], 15));
            let frame = match cur {
                Some((p, lf)) if p == psb => lf,
                _ if permanent || preempted => self.read(PDA + w[2] as u32 + 15).unwrap_or(0),
                _ => w[2],
            };
            let status = if cur.is_some_and(|(p, _)| p == psb) { "debugger".to_string() }
                else if bit(w[1], 14) { "waiting CV".into() }
                else if bit(w[0], 13) { "waiting ML".into() }
                else if ready.contains(&psb) { "ready".into() }
                else if let Some(f) = faults.get(&psb) { f.clone() }
                else if state == "alive" { "running?".into() } else { state.to_string() };
            v.push(Process {
                psb, priority: bits(w[0], 0, 2), state, detached: bit(w[1], 2), waiting_cv: bit(w[1], 14), waiting_ml: bit(w[0], 13),
                abort: bit(w[1], 15), permanent, preempted, context: w[2], timeout: w[3], frame, status,
            });
        }
        Ok(v)
    }

    // ------------------------------------------------------- load state, modules

    pub fn load_state_va(&self) -> Option<u32> {
        self.esv.as_ref().map(|e| e.load_state()).filter(|&v| v != 0).or_else(|| self.t.load_state_hint())
    }

    fn load(&mut self) -> Result<()> {
        if self.modules.is_some() { return Ok(()); }
        let ls = self.load_state_va().ok_or_else(|| anyhow!("no load state (no external state vector and no start list)"))?;
        let h = self.read_words(ls, 8)?;
        if h[0] != LOADSTATE_VERSION { bail!("load state at {} has version {} (expected {LOADSTATE_VERSION})", oct(ls), h[0]); }
        let (n_modules, n_bcds) = (h[1] as u32, h[3] as u32);
        let (mi, bi) = (ls + h[6] as u32, ls + h[7] as u32);
        let mut bcds = Vec::new();
        for i in 0..n_bcds {
            let w = self.read_words(bi + 4 * i, 4)?;
            let base = long(w[1], w[2]);
            let name = self.bcd_at(base).map(|b| bcd_title(&b)).unwrap_or_else(|e| format!("?({e})"));
            bcds.push(LoadedBcd { index: i as usize, base, pages: bits(w[0], 2, 15) as usize + 1, exports: bit(w[0], 0), name });
        }
        let mut mods = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for i in 0..n_modules {
            let w = self.read_words(mi + 3 * i, 3)?;
            let (cgfi, bcd, gfh) = (bits(w[0], 1, 15), w[1] as usize, w[2]);
            if !seen.insert(gfh) { continue; }
            let Some(lb) = bcds.get(bcd).cloned() else { continue };
            let Ok(b) = self.bcd_at(lb.base) else { continue };
            let Some(m) = module_for_gfi(&b, cgfi) else { continue };
            if b.module_gfi(m.off) != cgfi { continue; }
            let item = self.read_words(GFT + gfh as u32, 4).unwrap_or(vec![0; 4]);
            let gf = long(item[0], item[1]);
            let codebase = long(item[2], item[3]) & !1;
            let started = gf != 0 && self.read(gf.wrapping_sub(2)).map(|x| bit(x, 11)).unwrap_or(false);
            let config = b.config(m.config).map(|c| b.name(c.name)).unwrap_or_default();
            mods.push(ModInfo { gfh, gf, codebase, bcd, cgfi, name: b.name(m.name), config, started, mt: m.off });
        }
        self.bcds = Some(Rc::new(bcds));
        self.modules = Some(Rc::new(mods));
        Ok(())
    }

    pub fn loaded_bcds(&mut self) -> Result<Rc<Vec<LoadedBcd>>> { self.load()?; Ok(self.bcds.clone().unwrap()) }
    pub fn modules(&mut self) -> Result<Rc<Vec<ModInfo>>> { self.load()?; Ok(self.modules.clone().unwrap()) }

    /// The loaded BCD whose header is at `base` in virtual memory.
    pub fn bcd_at(&mut self, base: u32) -> Result<Rc<Bcd>> {
        if let Some(b) = self.bcd_cache.get(&base) { return Ok(b.clone()); }
        let head = self.read_words(base, HEADER_WORDS)?;
        let n = (bits(head[13], 0, 7) as usize).max(1) * PAGE_WORDS;
        let words = self.read_words(base, n)?;
        let b = Rc::new(Bcd::parse(&words).with_context(|| format!("BCD at {}", oct(base)))?);
        self.bcd_cache.insert(base, b.clone());
        Ok(b)
    }

    pub fn module_bcd(&mut self, m: &ModInfo) -> Result<(Rc<Bcd>, Module)> {
        let base = self.loaded_bcds()?[m.bcd].base;
        let b = self.bcd_at(base)?;
        let mm = b.modules().into_iter().find(|x| x.off == m.mt).ok_or_else(|| anyhow!("module {} vanished", m.name))?;
        Ok((b, mm))
    }

    pub fn module_by_gfh(&mut self, gfh: u16) -> Result<Option<ModInfo>> {
        let mods = self.modules()?;
        if let Some(m) = mods.iter().find(|m| m.gfh == gfh) { return Ok(Some(m.clone())); }
        // a later gfi of a module with several: same global frame
        let item = self.read_words(GFT + gfh as u32, 2).ok();
        Ok(item.and_then(|i| { let gf = long(i[0], i[1]); mods.iter().find(|m| m.gf == gf && gf != 0).cloned() }))
    }

    /// Modules whose name (or config.name) matches `pat` (case-insensitive; exact match first).
    pub fn find_modules(&mut self, pat: &str) -> Result<Vec<ModInfo>> {
        let mods = self.modules()?;
        let p = pat.to_ascii_lowercase();
        let exact: Vec<ModInfo> = mods.iter().filter(|m| m.name.eq_ignore_ascii_case(pat) || format!("{}.{}", m.config, m.name).eq_ignore_ascii_case(pat)).cloned().collect();
        if !exact.is_empty() { return Ok(exact); }
        Ok(mods.iter().filter(|m| m.name.to_ascii_lowercase().contains(&p)).cloned().collect())
    }

    pub fn module(&mut self, pat: &str) -> Result<ModInfo> {
        let v = self.find_modules(pat)?;
        match v.len() {
            0 => bail!("no loaded module matches {pat:?}"),
            1 => Ok(v[0].clone()),
            _ => {
                if v.iter().all(|m| m.name.eq_ignore_ascii_case(&v[0].name)) && v.len() > 1 {
                    bail!("{pat:?} has {} instances: {}", v.len(), v.iter().map(|m| format!("gfh {}", oct(m.gfh as u32))).collect::<Vec<_>>().join(", "));
                }
                bail!("{pat:?} matches {} modules: {}", v.len(), v.iter().take(8).map(|m| m.name.clone()).collect::<Vec<_>>().join(", "))
            }
        }
    }

    /// The module's entry vector: byte pcs from the code base.
    pub fn entries(&mut self, m: &ModInfo) -> Result<Vec<u16>> {
        let (b, mm) = self.module_bcd(m)?;
        Ok(b.entries(mm.entries))
    }

    /// The module's code length in bytes (None: packaged code, not recorded).
    pub fn code_length(&mut self, m: &ModInfo) -> Result<Option<usize>> {
        let (_, mm) = self.module_bcd(m)?;
        Ok((mm.code_length != 0).then_some(mm.code_length as usize))
    }

    /// Code bytes [from, to) of a module, indexed by pc (bytes before
    /// `from` are 0); shorter if a page is not mapped.
    pub fn code(&mut self, m: &ModInfo, from: usize, to: usize) -> Result<Vec<u8>> {
        if m.codebase == 0 { bail!("{} has no code base (not loaded?)", m.name); }
        let mut v = vec![0u8; from & !1];
        v.extend(self.read_bytes_upto(m.codebase + (from / 2) as u32, to.saturating_sub(from & !1))?);
        Ok(v)
    }

    // ------------------------------------------------------- frames

    pub fn frame(&mut self, lf: u16) -> Result<Frame> {
        let va = self.mds() | lf as u32;
        let o = self.read_words(va - 4, 4)?;
        let (fsi, return_link, gfh, pc) = (o[0] & 0xFF, o[1], o[2], o[3]);
        let top = self.esv.as_ref().is_some_and(|e| e.lframe() == lf && matches!(e.reason(), reason::BREAKPOINT | reason::STORAGE_FAULT));
        let lookup_pc = if top { pc } else { pc.saturating_sub(1) };
        let module = self.module_by_gfh(gfh).unwrap_or(None);
        let mut f = Frame { lf, va, fsi, return_link, gfh, pc, lookup_pc, module, proc_name: None, entry: None };
        if let Some(m) = f.module.clone() {
            if let Ok(es) = self.entries(&m) {
                f.entry = entry_for_pc(&es, lookup_pc);
            }
        }
        Ok(f)
    }

    /// Frames from `lf` along the return links.
    pub fn stack(&mut self, lf: u16, max: usize) -> Result<Vec<Frame>> {
        let mut v: Vec<Frame> = Vec::new();
        let mut l = lf;
        while l != 0 && v.len() < max {
            let f = match self.frame(l) { Ok(f) => f, Err(e) => { self.notes.push(format!("frame {}: {e}", oct(l as u32))); break } };
            let next = f.return_link;
            v.push(f);
            if next & 3 != 0 || v.iter().any(|x| x.lf == next) { break; }
            l = next;
        }
        Ok(v)
    }

    // ------------------------------------------------------- swap data and resuming

    pub fn set_reason(&mut self, r: u16) -> Result<()> {
        let mut e = self.esv.clone().ok_or_else(|| anyhow!("no external state vector: the world is not in the debugger"))?;
        e.set_reason(r);
        self.write(e.va + SWAP as u32 + 2, e.w[SWAP + 2])
    }

    /// Resume the debuggee with swap reason `r` (proceed, kill, quit).
    pub fn resume(&mut self, r: u16) -> Result<()> {
        if !self.t.live() { bail!("{} cannot run: it is a memory image", self.t.describe()); }
        let e = self.esv.clone().ok_or_else(|| anyhow!("no external state vector: the world is not in the debugger"))?;
        if e.reason() == reason::BREAKPOINT && r == reason::PROCEED {
            // give the broken instruction its byte back (0: fetch it from memory again)
            let lf = e.lframe();
            let f = self.frame(lf)?;
            let cb = f.module.as_ref().map(|m| m.codebase).unwrap_or(0);
            let inst = match self.breaks.iter().find(|b| b.codebase == cb && b.pc == f.pc) {
                Some(b) => b.old as u16,
                None => {
                    let w = self.read(cb + f.pc as u32 / 2)?;
                    let byte = if f.pc & 1 == 0 { w >> 8 } else { w & 0xFF } as u8;
                    if byte == BRK { bail!("the instruction at the breakpoint is BRK and its original byte is unknown (set with another debugger?); use `boot` or `kill`"); }
                    0
                }
            };
            let receptacle = self.mds() | e.arg(0) as u32;
            self.write(receptacle, inst)?;
        }
        self.set_reason(r)?;
        self.flush()?;
        self.t.go()?;
        self.cache.clear();
        self.esv = None;
        Ok(())
    }

    // ------------------------------------------------------- breakpoints

    fn patch_table(&mut self) -> Result<Option<(u32, u16, u16)>> {
        let Some(pt) = self.esv.as_ref().map(|e| e.patch_table()).filter(|&p| p != 0) else { return Ok(None) };
        let w = self.read_words(pt, 2)?;
        Ok(Some((pt, w[0], w[1])))
    }

    fn patch(&mut self, addr: u32, value: Option<u16>) -> Result<()> {
        let Some((pt, len, max)) = self.patch_table()? else { return Ok(()) };
        let mut found = None;
        for i in (0..len as u32).rev() {
            if self.read_long(pt + 2 + 3 * i)? == addr { found = Some(i); break; }
        }
        match (found, value) {
            (Some(i), Some(v)) => self.write(pt + 2 + 3 * i + 2, v)?,
            (None, Some(v)) => {
                if len >= max { bail!("the debuggee's patch table is full ({max} entries)"); }
                let e = pt + 2 + 3 * len as u32;
                self.write_long(e, addr)?;
                self.write(e + 2, v)?;
                self.write(pt, len + 1)?;
            }
            (Some(i), None) => {
                for k in i..len as u32 - 1 {
                    for j in 0..3 { let x = self.read(pt + 2 + 3 * (k + 1) + j)?; self.write(pt + 2 + 3 * k + j, x)?; }
                }
                self.write(pt, len - 1)?;
            }
            (None, None) => {}
        }
        Ok(())
    }

    fn code_byte(&mut self, codebase: u32, pc: u16) -> Result<(u32, u16, u8)> {
        let va = codebase + pc as u32 / 2;
        let w = self.read(va)?;
        Ok((va, w, if pc & 1 == 0 { (w >> 8) as u8 } else { w as u8 }))
    }

    pub fn set_break(&mut self, m: &ModInfo, pc: u16, proc_name: &str) -> Result<Break> {
        if let Some(b) = self.breaks.iter().find(|b| b.codebase == m.codebase && b.pc == pc) { return Ok(b.clone()); }
        let (va, w, old) = self.code_byte(m.codebase, pc)?;
        if old == BRK { bail!("there is already a BRK at {}+{} (set by another debugger?)", m.name, oct(pc as u32)); }
        let new = if pc & 1 == 0 { (w & 0x00FF) | (BRK as u16) << 8 } else { (w & 0xFF00) | BRK as u16 };
        if self.esv.is_none() && self.t.live() { bail!("no external state vector: cannot patch"); }
        self.patch(va, Some(new))?;
        self.write_code(va, new)?;
        let b = Break { codebase: m.codebase, pc, old, module: m.name.clone(), proc_name: proc_name.to_string() };
        self.breaks.push(b.clone());
        Ok(b)
    }

    /// Write a code word (code pages are write-protected but not to the debugger).
    fn write_code(&mut self, va: u32, v: u16) -> Result<()> {
        if !self.mapped(va)? { return Ok(()); }
        let p = self.page(va >> 8)?;
        if p.flags == flags::VACANT { return Ok(()); } // swapped out: Pilot applies the patch table on swap-in
        p.data.as_mut().unwrap()[(va & 0xFF) as usize] = v;
        p.dirty = true;
        Ok(())
    }

    /// Forget saved breakpoints whose code byte no longer holds BRK: the machine
    /// booted again or the module was reloaded, so the saved original byte is stale.
    /// A byte that can't be read keeps its entry. Returns the dropped breakpoints.
    pub fn drop_stale_breaks(&mut self) -> Vec<Break> {
        let saved = std::mem::take(&mut self.breaks);
        let mut dropped = Vec::new();
        for b in saved {
            match self.code_byte(b.codebase, b.pc) {
                Ok((_, _, byte)) if byte != BRK => dropped.push(b),
                _ => self.breaks.push(b),
            }
        }
        dropped
    }

    pub fn clear_break(&mut self, codebase: u32, pc: u16) -> Result<Break> {
        let i = self.breaks.iter().position(|b| b.codebase == codebase && b.pc == pc).ok_or_else(|| anyhow!("no breakpoint at {}+{}", oct(codebase), oct(pc as u32)))?;
        let b = self.breaks[i].clone();
        let (va, w, cur) = self.code_byte(codebase, pc)?;
        let restored = if cur == BRK { if pc & 1 == 0 { (w & 0x00FF) | (b.old as u16) << 8 } else { (w & 0xFF00) | b.old as u16 } } else { w };
        let other = if pc & 1 == 0 { restored as u8 } else { (restored >> 8) as u8 };
        self.patch(va, if other == BRK { Some(restored) } else { None })?;
        self.write_code(va, restored)?;
        self.breaks.remove(i);
        Ok(b)
    }
}

pub fn module_for_gfi(b: &Bcd, gfi: u16) -> Option<Module> {
    b.modules().into_iter().filter(|m| b.module_gfi(m.off) <= gfi).max_by_key(|m| b.module_gfi(m.off))
}

/// (entry index, entry pc) of the procedure containing `pc`.
pub fn entry_for_pc(entries: &[u16], pc: u16) -> Option<(usize, u16)> {
    entries.iter().enumerate().filter(|(_, &e)| e <= pc && e != 0).max_by_key(|(_, &e)| e).map(|(k, &e)| (k, e))
}

pub fn bcd_title(b: &Bcd) -> String {
    let top = b.configs().into_iter().find(|c| c.parent == crate::bcd::NULL_INDEX);
    match top {
        Some(c) => b.name(c.name),
        None => b.modules().first().map(|m| b.name(m.name)).unwrap_or_else(|| "bcd".into()),
    }
}

/// Mesa octal: 123B.
pub fn oct(v: u32) -> String { if v < 8 { format!("{v}") } else { format!("{v:o}B") } }

/// A number as Mesa writes it: 123B octal, 0x1F hex, 123D or plain decimal.
pub fn parse_num(s: &str) -> Result<u32> {
    let t = s.trim().replace('_', "");
    let r = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) { u32::from_str_radix(h, 16) }
        else if let Some(o) = t.strip_prefix("0o") { u32::from_str_radix(o, 8) }
        else if let Some(o) = t.strip_suffix(['B', 'b']) { u32::from_str_radix(o, 8) }
        else if let Some(d) = t.strip_suffix(['D', 'd']) { d.parse() }
        else { t.parse() };
    r.map_err(|_| anyhow!("{s:?} is not a number (use 123B for octal, 0x7B for hex)"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Mutex};

    type Pages = Arc<Mutex<HashMap<u32, (u16, Vec<u16>)>>>;
    struct Mock { pages: Pages, disk: Vec<(u32, Vec<u16>)> }
    impl Target for Mock {
        fn describe(&self) -> String { "mock".into() }
        fn live(&self) -> bool { true }
        fn fetch(&mut self, p: u32) -> Result<Option<(u16, Vec<u16>)>> { Ok(self.pages.lock().unwrap().get(&p).cloned()) }
        fn store(&mut self, p: u32, fl: u16, d: &[u16]) -> Result<bool> {
            Ok(self.pages.lock().unwrap().get_mut(&p).map(|x| *x = (fl, d.to_vec())).is_some())
        }
        fn disk_fetch(&mut self, p: u32, e: &[u16]) -> Result<Option<Vec<u16>>> {
            let (page, count) = (long(e[0], e[1]), (e[2] >> 4) as u32);
            Ok(self.disk.iter().find(|(dp, _)| *dp == long(e[4], e[5]) + p - page && p < page + count).map(|x| x.1.clone()))
        }
    }

    #[test]
    fn map_log_and_write_back() {
        let pages: Pages = Arc::new(Mutex::new(HashMap::new()));
        let put = |p: u32, fl: u16, f: &dyn Fn(&mut Vec<u16>)| { let mut d = vec![0u16; 256]; f(&mut d); pages.lock().unwrap().insert(p, (fl, d)); };
        put(0x100, flags::CLEAN, &|d| { d[3] = 0x0200; d[4] = 1; });                      // PDA: ESV at 10200
        put(0x102, flags::CLEAN, &|d| { d[0] = 1055; d[5] = 0x0300; d[6] = 1; d[13] = 3; }); // map log at 10300
        put(0x103, flags::CLEAN, &|d| { d[0] = MAPLOG_VERSION; d[1] = 0x104; d[3] = 1 << 4 | 1; d[8] = 7; d[10] = 70; });
        put(0x104, flags::CLEAN, &|d| { d[0] = 0x500; d[2] = 2 << 4 | 1; d[4] = 1000; });      // pages 500, 501 on disk 1000, 1001
        put(0x200, flags::WRITE_PROTECTED, &|d| d[0] = 7);
        let mock = Mock { pages: pages.clone(), disk: vec![(1001, vec![0o777; 256])] };
        let mut w = World::new(Box::new(mock)).unwrap();
        assert_eq!(w.esv.as_ref().unwrap().map_log(), 0x10300);
        assert_eq!(w.read(0x50110).unwrap(), 0o777);
        assert!(w.read(0x50010).is_err()); // in the log, but the disk has no page 1000
        assert!(w.read(0x60000).is_err());
        assert!(w.write(0x50110, 1).is_err());
        w.write(0x10000 + 0x10, 5).unwrap();
        w.write(0x20000, 8).unwrap();
        w.set_reason(reason::PROCEED).unwrap();
        assert_eq!(w.flush().unwrap(), 3);
        let p = pages.lock().unwrap();
        assert_eq!(p[&0x100], (flags::DIRTY, { let mut d = vec![0u16; 256]; d[3] = 0x200; d[4] = 1; d[0x10] = 5; d }));
        assert_eq!(p[&0x200].0, flags::WRITE_PROTECTED);
        assert_eq!(p[&0x200].1[0], 8);
        assert_eq!(p[&0x102].1[30] & 0x1F, reason::PROCEED);
    }

    /// A map log whose own pages are vacant, as at boot switch 2 (MP 0915
    /// before PilotClient.Run): reading a vacant page asks the log, and the
    /// log's pages come from the disk through the log's `self` entry, not
    /// through the log again (that recursed until the stack overflowed).
    #[test]
    fn vacant_map_log() {
        let pages: Pages = Arc::new(Mutex::new(HashMap::new()));
        let put = |p: u32, f: &dyn Fn(&mut Vec<u16>)| { let mut d = vec![0u16; 256]; f(&mut d); pages.lock().unwrap().insert(p, (flags::CLEAN, d)); };
        put(0x100, &|d| { d[3] = 0x0200; d[4] = 1; });                       // PDA: ESV at 10200
        put(0x102, &|d| { d[0] = 1055; d[5] = 0x0300; d[6] = 1; d[13] = 3; }); // map log at 10300
        // the log's root is vacant too: nothing can be read from the disk
        let mut w = World::new(Box::new(Mock { pages: pages.clone(), disk: vec![] })).unwrap();
        assert!(w.read(0x50110).is_err());
        assert_eq!(w.read(0x10200).unwrap(), 1055);
        // root at 10300; its entries live in page 104 (vacant), on disk page 2000
        put(0x103, &|d| { d[0] = MAPLOG_VERSION; d[1] = 0x104; d[3] = 1 << 4 | 1; d[5] = 2000; d[8] = 7; d[10] = 70; });
        let mut log = vec![0u16; 256];
        (log[0], log[2], log[4]) = (0x500, 2 << 4 | 1, 1000);                 // pages 500, 501 on disk 1000, 1001
        let mock = Mock { pages: pages.clone(), disk: vec![(2000, log), (1001, vec![0o777; 256])] };
        let mut w = World::new(Box::new(mock)).unwrap();
        assert_eq!(w.read(0x50110).unwrap(), 0o777);
        assert!(w.read(0x60000).is_err());
    }

    #[test]
    fn numbers() {
        assert_eq!(parse_num("777B").unwrap(), 511);
        assert_eq!(parse_num("0x1F").unwrap(), 31);
        assert_eq!(parse_num("12").unwrap(), 12);
        assert_eq!(oct(8), "10B");
        assert_eq!(entry_for_pc(&[8, 40, 20], 30), Some((2, 20)));
    }
}
