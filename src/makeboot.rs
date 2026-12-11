//! `mesatools makeboot`: a port of the Mesa 14 MakeBoot (AMesa/14.0/MakeBoot)
//! together with the parts of Pilot's loader it runs (LoaderCoreImplA/B in
//! APilot, with MakeBoot's own LoadedMem, LoadState and SpecialLoader).
//!
//! MakeBoot builds a Pilot virtual memory in core, loads each input BCD into
//! it as Pilot's loader would, lays out the start list ("script") that tells
//! Pilot how the memory is divided into spaces and swap units, and writes the
//! memory out as a boot file.  The order of operations, the VM allocator and
//! every layout decision follow the Mesa sources; procedure names in comments
//! are theirs.
//!
//! Main differences from the original:
//! - Pages that MakeBoot read from a file past its end are zero here.
//! - The start list's space entries end in two words that MakeBoot never
//!   set (StartList.Entry.reserved); they are 0 unless `like` supplies them.
//!   So are the words after the start list's end on its last pages, which
//!   older boots (Star OS 5.2's) left holding whatever was there before.
//! - The loadmap is a short summary, not MakeBoot's full listing.

use crate::bcd::*;
use crate::words::*;
use anyhow::{anyhow, bail, Context, Result};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

const PAGE: u32 = 256;
const MAX_BASE: u32 = 8191;
pub const AV: u16 = 0o400;
pub const SD: u16 = 0o1000;
const ESC_TRAP_TABLE: u16 = 0o2000;
pub const S_BOOT: u16 = 1;
const S_SYSTEM_DATE: u16 = 0o121;
const S_EMPTY_GFT_HANDLE: u16 = 0o130;
pub const S_GFT_SIZE: u16 = 0o131;
pub const S_LOCAL_FRAME_PAGES: u16 = 0o132;
const S_GERM_COUNT: u16 = 0o127;
const S_GERM_CHECKSUM: u16 = 0o124;
pub const LAST_AV_HEAP_SLOT: usize = 30;
const LARGE_RETURN_SLOT: u16 = 31;
pub const FRAME_SIZE_MAP: [u16; 31] = [8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 68, 80, 96, 112, 128, 148, 168, 192,
    224, 252, 508, 764, 1020, 1276, 1532, 1788, 2044, 2556, 3068, 3580, 4092];
const DEFAULT_FRAME_WEIGHTS: [u16; 31] = [9, 13, 9, 8, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
pub const DEFAULT_FRAME_LIST_ENDS: [u16; 31] = [0o6, 0o12, 0o16, 0o22, 0o26, 0o32, 0o36, 0o42, 0o46, 0o52, 0o56, 1, 0o66, 0o72,
    0o76, 0o102, 0o106, 0o112, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];
const GERM_USE_ONLY_LAST: u16 = 63;
const RESERVED_FIRST: u16 = 64;
const RESERVED_LAST: u16 = 68;
const GFT_ITEM: u16 = 4;
/// gft_base before Mesa 14, where there is no GFT: a page no segment starts at.
const NO_GFT: u32 = 0x7FFF_0000;
const GLOBAL_OVERHEAD: u32 = 2;
/// PrincOps before Mesa 14: extra word, GlobalWord, code base (LONG).
const OLD_GLOBAL_OVERHEAD: u32 = 4;
/// GlobalWord bits before Mesa 14 (PrincOps.GlobalWord).
const OLD_GW_STARTED: u16 = 0x40;
const OLD_GW_SHARED: u16 = 4;
const IMPORT_LINK: u32 = 2;
const ALIGN: u32 = 4;
const MAX_SMALL_FRAME_PACK: u32 = 256 - ALIGN - 1 - ALIGN - 1 - 6;
const STARTLIST_VERSION: u16 = 6303;
const STARTLIST_HEADER: usize = 92;
const SPACE_ENTRY: usize = 10;
const SU_ENTRY: usize = 6;
const STOP_ENTRY: usize = 1;
const LOADSTATE_VERSION: u16 = 6113;
const BOOT_VERSION: u16 = 103;
const MAX_ENTRIES_PER_HEADER: u32 = 45;
const MAX_ENTRIES_PER_TRAILER: u32 = 51;
const FLAGS_CLEAN: u16 = 0;
const FLAGS_READONLY: u16 = 4;
const NULL_PROC_LINK: [u16; 2] = [3, 0];
const OLD_UNBOUND_LINK: [u16; 2] = [1, 0];
const NULL_SIGNAL_LINK: [u16; 2] = [0, 0];
const NULL_VARIABLE_LINK: [u16; 2] = [0, 0];
const SECONDS_IN_YEAR: u32 = 365 * 24 * 60 * 60;
/// Seconds from 1 January 1901 (Pilot's epoch) to 1 January 1970.
pub const PILOT_EPOCH_OFFSET: u64 = 2_177_452_800;

fn pages_for_words(w: u32) -> u32 { w.div_ceil(PAGE) }

fn memory_size_to_file_size(count: u32) -> u32 {
    count + 1 + (count.max(MAX_ENTRIES_PER_HEADER) - MAX_ENTRIES_PER_HEADER + MAX_ENTRIES_PER_TRAILER - 1) / MAX_ENTRIES_PER_TRAILER
}

// ------------------------------------------------------------------ options

pub struct Options {
    pub main: PathBuf,
    pub output: Option<PathBuf>,
    pub parms: Vec<PathBuf>,
    pub bcds: Vec<PathBuf>,
    pub search: Vec<PathBuf>,
    pub ls_modules: Option<u16>,
    pub ls_bcds: Option<u16>,
    pub n_processes: Option<u16>,
    pub boot_switches: Option<String>,
    /// MakeBoot's own switches: c (code links), d (debug), g (germ), h (hex loadmap), u (utility Pilot).
    pub switches: String,
    /// Build time as a Pilot time (seconds since 1901); default now.
    pub time: Option<u32>,
    /// An existing boot file to take the build time and the unset words from.
    pub like: Option<PathBuf>,
    /// The Mesa release whose MakeBoot to imitate; below 14 builds the old,
    /// GFT-less layout of the Pilots Star OS 5.2 ran on.
    pub mesa: u32,
}

pub struct Outcome { pub output: PathBuf, pub report: String }

// ------------------------------------------------------------------ VM

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SuState { Resident = 0, ResDesc = 1, Swappable = 2 }

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dir { Up, Down }

/// MBVM.Base: a page number or one of its special placements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Base { Default, Code, First64K, Mds, HyperSpace, At(u32) }

#[derive(Clone, Debug)]
enum Piece { Code { offset: u32, length: u32 }, Link { offset: u32, key: (usize, u16) } }

#[derive(Clone, Debug)]
enum Kind {
    Data,
    /// `file` is an entry of `code_files` when the code is not in the BCD's own file (before Mesa 14)
    Code { bcd: usize, sph: Option<u16>, file_base: u16, file: Option<usize>, pieces: Vec<Piece> },
    File { bcd: usize },
}

#[derive(Clone, Debug)]
struct Seg {
    base: u32,
    pages: u32,
    boot_loaded: bool,
    index: u16,
    read_only: bool,
    state: SuState,
    kind: Kind,
    freed: bool,
}

impl Seg {
    fn is_data(&self) -> bool { matches!(self.kind, Kind::Data) }
}

// ------------------------------------------------------------------ inputs

#[derive(Clone, Copy, Default)]
struct MtInfo { frame: u32, gfth: u16, code: Option<usize>, has_code_links: bool }

struct Input {
    name: String,
    path: PathBuf,
    file: Vec<u16>,
    bcd: Bcd,
    bcd_seg: Option<usize>,
    mt: Vec<MtInfo>,
    create: Option<std::time::SystemTime>,
}

// MTRecord flags (word 8): linkLoc 0..1, namedInstance 2, initial 3,
// boundsChecks 4, nilChecks 5, tableCompiled 6, residentFrame 7, crossJumped 8,
// packageable 9, packed 10, linkspace 11, spare 12..15.
fn mt_named_instance(m: &Module) -> bool { bit(m.flags, 2) }
fn mt_table_compiled(m: &Module) -> bool { bit(m.flags, 6) }
fn mt_packageable(m: &Module) -> bool { bit(m.flags, 9) }
fn mt_linkspace(m: &Module) -> bool { bit(m.flags, 11) }
/// BcdDefsExtras.OldMesaModule: all four spare bits FALSE.
fn mt_old_mesa(m: &Module) -> bool { m.flags & 0xF == 0 }

fn name_bytes(b: &Bcd, n: u16) -> Vec<u8> {
    let (o, _) = b.table(T::Ss);
    let base = o as usize * 2 + 4;
    let at = base + n as usize - 1;
    if n == 0 || at / 2 >= b.w.len() { return Vec::new(); }
    let len = byte_at(&b.w, at) as usize;
    let end = (at + 1 + len).min(b.w.len() * 2);
    bytes_from(&b.w, at + 1, end - at - 1)
}

/// The name table (NTRecord: name, then a Namee).
fn name_table(b: &Bcd) -> Vec<(u16, u16, u16)> {
    let (o, l) = b.table(T::Nt);
    (0..l / 3).map(|k| {
        let i = o as usize + 3 * k as usize;
        (b.w.get(i).copied().unwrap_or(0), b.w.get(i + 1).copied().unwrap_or(0) & 3, b.w.get(i + 2).copied().unwrap_or(0))
    }).collect()
}

fn module_at(b: &Bcd, mti: u16) -> Module {
    let (o, _) = b.table(T::Mt);
    let r = |j: u16| b.w.get(o as usize + mti as usize + j as usize).copied().unwrap_or(0);
    Module { off: mti, name: r(0), file: r(1), config: r(2), sgi: r(3), code_offset: r(4), code_length: r(5),
        sseg: r(6), links: r(7), flags: r(8), framesize: r(9), entries: r(10), atoms: r(11) }
}

fn gfi_from_mti(mti: u16) -> u16 { mti / Bcd::MT_WORDS + 1 }
fn mti_from_gfi(gfi: u16) -> u16 { gfi.wrapping_sub(1).wrapping_mul(Bcd::MT_WORDS) }

fn sp_for_sg(b: &Bcd, sgi: u16) -> Option<Space> { b.spaces().into_iter().find(|s| s.seg == sgi) }

/// LoaderCoreImplB.CompareNames.
fn compare_names(a: &[u8], b: &[u8]) -> std::cmp::Ordering { a.cmp(b) }

/// LoaderCoreImplB.CompareVersions: the first two words as a LONG CARDINAL, then the third.
fn compare_versions(a: &Stamp, b: &Stamp) -> std::cmp::Ordering {
    let la = long(a.0[0], a.0[1]);
    let lb = long(b.0[0], b.0[1]);
    la.cmp(&lb).then(a.0[2].cmp(&b.0[2]))
}

// ------------------------------------------------------------------ loader state

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ModuleInfo { resolved: bool, cgfi: u16, index: u16, gfi: u16 }

impl ModuleInfo {
    fn is_null(&self) -> bool { self.cgfi == 0 && self.index == 0xFFFF && !self.resolved && self.gfi == 0 }
}

#[derive(Clone, Copy)]
struct BcdInfo { exports: bool, type_exported: bool, pages: u16, input: usize, id: u16 }

#[derive(Clone)]
struct ExportRecord { name: Vec<u8>, multiple: bool, port: u16, version: Stamp, links: Vec<[u16; 2]> }

#[derive(Clone, Default)]
struct BcdExtra { resolved: bool, frames: Vec<u16> }

#[derive(Clone, Copy, PartialEq, Eq)]
enum LinkLoc { Code, Frame }

#[derive(Clone, Copy)]
struct ModuleData { info: ModuleInfo, link_loc: LinkLoc }

#[derive(Clone, Copy)]
struct MdsNode { buffer: u16, offset: u32, maxsize: u32 }

// ------------------------------------------------------------------ .bootmesa

#[derive(Clone, Debug)]
enum Item {
    Name(String),
    Dot(String, String),
    Config(String, Vec<Item>),
    Space(Vec<String>),
    Frame(Vec<String>),
    GlobalFrame(Vec<Item>),
    Code(Vec<Item>),
    Bcd(Vec<String>),
    Vm(u32, u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ListType { Resident, ResDesc, In }

// ------------------------------------------------------------------ the boot

struct MakeBoot {
    // MB.Object
    debug: bool,
    germ: bool,
    utility_pilot: bool,
    code_links: bool,
    /// A MakeBoot from before Mesa 14 (Star OS 5.2's Pilot): no GFT, global
    /// frames in the MDS named by their MDS address, a 4-word frame overhead.
    old: bool,
    build_time: u32,
    n_processes: u16,
    frame_pages: u32,
    pda_pages: u32,
    sv_size: u16,
    ls_modules: u16,
    ls_bcds: u16,
    mds_base: u32,
    code_base: u32,
    last_vm_page: u32,
    gft_base: u32,
    n_boot_pages: u32,
    last_boot_loaded_file_page: u32,
    n_gfts: u16,
    n_file_pages: u32,
    sv_counts: [u16; 8],
    switches: [u16; 16],
    lastgfti: u16,
    gft: Vec<[u16; 4]>,
    local_frame_pages: u32,
    frame_weights: [u16; 31],
    frame_list_ends: [u16; 31],
    inputs: Vec<Input>,
    ls_seg: Option<usize>,
    // MBVM
    busy: Vec<bool>,
    mem: HashMap<u32, Vec<u16>>,
    segs: Vec<Seg>,
    // MBLoadedMemImpl
    nodes: Vec<MdsNode>,
    links: HashMap<(usize, u16), Vec<[u16; 2]>>,
    // loader core and load state
    modules: Vec<ModuleInfo>,
    bcds: Vec<BcdInfo>,
    next_id: u16,
    export_records: Option<Vec<ExportRecord>>,
    bcd_extra: Vec<BcdExtra>,
    version_errors: u32,
    // MBParse
    lists: [Vec<Item>; 3],
    no_trap: Vec<Item>,
    vm_list: Vec<Item>,
    wart: Option<(Option<String>, String)>,
    current: Option<(usize, u16, String)>,
    // MBScript
    script: Vec<u16>,
    script_index: usize,
    table_pages: u32,
    resident_table: Vec<bool>,
    res_desc_table: Vec<bool>,
    in_table: Vec<bool>,
    read_only_table: Vec<bool>,
    table_seg: Option<usize>,
    header: Vec<u16>,
    // output
    reserved_words: ([u16; 2], [u16; 2]),
    /// From `like`: the start list's words up to the end of its pages, and where its stop entry ends
    like_table: (Vec<u16>, usize),
    /// Where to look for the files that hold code outside a BCD, and those read so far
    search: Vec<PathBuf>,
    code_files: Vec<(String, Vec<u16>)>,
    tty: String,
}

fn list_index(t: ListType) -> usize { t as usize }

impl MakeBoot {
    fn new() -> MakeBoot {
        let n = MAX_BASE as usize + 1;
        MakeBoot {
            debug: false, germ: false, utility_pilot: false, code_links: false, old: false, build_time: 0,
            n_processes: u16::MAX, frame_pages: u16::MAX as u32, pda_pages: u16::MAX as u32, sv_size: u16::MAX,
            ls_modules: u16::MAX, ls_bcds: u16::MAX, mds_base: u16::MAX as u32, code_base: u16::MAX as u32,
            last_vm_page: 0, gft_base: 0, n_boot_pages: 0, last_boot_loaded_file_page: 0, n_gfts: 0, n_file_pages: 0,
            sv_counts: [u16::MAX; 8], switches: [0; 16], lastgfti: 0, gft: Vec::new(), local_frame_pages: 50,
            frame_weights: [255; 31], frame_list_ends: [255; 31], inputs: Vec::new(), ls_seg: None,
            busy: vec![false; n], mem: HashMap::new(), segs: Vec::new(), nodes: Vec::new(), links: HashMap::new(),
            modules: Vec::new(), bcds: Vec::new(), next_id: 0, export_records: None, bcd_extra: Vec::new(),
            version_errors: 0, lists: [Vec::new(), Vec::new(), Vec::new()], no_trap: Vec::new(), vm_list: Vec::new(),
            wart: None, current: None, script: Vec::new(), script_index: STARTLIST_HEADER, table_pages: 0,
            resident_table: vec![false; n], res_desc_table: vec![false; n], in_table: vec![false; n],
            read_only_table: vec![false; n], table_seg: None, header: vec![0; STARTLIST_HEADER],
            reserved_words: ([0, 0], [0, 0]), like_table: (Vec::new(), 0),
            search: Vec::new(), code_files: Vec::new(), tty: String::new(),
        }
    }

    fn say(&mut self, s: &str) { self.tty.push_str(s); }

    // ---------------------------------------------------------------- memory (MBCache)

    fn long_read(&self, a: u32) -> u16 {
        self.mem.get(&(a >> 8)).map_or(0, |p| p[(a & 0xFF) as usize])
    }
    fn long_write(&mut self, a: u32, v: u16) {
        self.mem.entry(a >> 8).or_insert_with(|| vec![0; PAGE as usize])[(a & 0xFF) as usize] = v;
    }
    fn mds_addr(&self, p: u16) -> u32 { self.mds_base * PAGE + p as u32 }
    fn read(&self, p: u16) -> u16 { self.long_read(self.mds_addr(p)) }
    fn write(&mut self, p: u16, v: u16) { let a = self.mds_addr(p); self.long_write(a, v) }
    fn write_long_at(&mut self, a: u32, v: u32) { self.long_write(a, v as u16); self.long_write(a + 1, (v >> 16) as u16) }
    fn sd_write_long(&mut self, slot: u16, v: u32) {
        let p = SD + 2 * slot;
        self.write(p, v as u16);
        self.write(p + 1, (v >> 16) as u16);
    }

    // ---------------------------------------------------------------- MBVMemory

    fn alloc_vm(&mut self, base: Base, pages: u32, dir: Dir, mut low: u32, high: u32) -> Result<u32> {
        if !self.germ { low = low.max(256); }
        let busy = |s: &MakeBoot, vm: i64| vm < 0 || vm > MAX_BASE as i64 || s.busy[vm as usize] || vm == 0 || vm == s.mds_base as i64;
        match base {
            Base::Default => {
                let incr: i64 = if dir == Dir::Up { 1 } else { -1 };
                let mut vm: i64 = if dir == Dir::Up { low as i64 } else { high as i64 };
                let mut n: u32 = 0;
                loop {
                    let done = if dir == Dir::Up { vm > high as i64 } else { vm < low as i64 };
                    if done { break; }
                    if busy(self, vm) {
                        n = 0;
                    } else {
                        n += 1;
                        if n == pages {
                            let b = if dir == Dir::Up { vm - n as i64 + 1 } else { vm } as u32;
                            if (b + pages - 1) / 256 != b / 256 {
                                // try again on the next 64K boundary (the boundary page itself is skipped)
                                vm = if dir == Dir::Up { 256 * ((b as i64 + 255) / 256) } else { 256 * ((b as i64 + 255) / 256) - 1 };
                            } else {
                                self.reserve_vm(b, pages);
                                return Ok(b);
                            }
                            n = 0;
                        }
                    }
                    vm += incr;
                }
                bail!("MakeBoot Error: Memory Full (no room for {pages} pages)")
            }
            Base::At(b) => {
                for vm in b..b + pages {
                    if busy(self, vm as i64) { bail!("MakeBoot Error: Memory Busy (pages {b:#o}..{:#o})", b + pages - 1); }
                }
                self.reserve_vm(b, pages);
                Ok(b)
            }
            _ => bail!("MakeBoot Error: Internal Error"),
        }
    }

    fn reserve_vm(&mut self, base: u32, pages: u32) {
        self.last_vm_page = self.last_vm_page.max(base + pages - 1);
        for p in base..base + pages { self.busy[p as usize] = true; }
    }

    fn release_vm(&mut self, base: u32, pages: u32) {
        if self.last_vm_page == base + pages - 1 {
            for p in (0..self.last_vm_page).rev() {
                if self.busy[p as usize] { self.last_vm_page = p; break; }
            }
        }
        for p in base..base + pages { self.busy[p as usize] = false; }
    }

    fn range_for(&self, base: Base) -> (Base, u32, u32) {
        match base {
            Base::Mds => (Base::Default, self.mds_base, self.mds_base + 255),
            Base::First64K => (Base::Default, 0, 255),
            Base::HyperSpace => (Base::Default, self.mds_base + 256, MAX_BASE),
            b => (b, 0, MAX_BASE),
        }
    }

    fn new_seg(&mut self, base: u32, pages: u32, kind: Kind) -> usize {
        self.segs.push(Seg { base, pages, boot_loaded: false, index: 0, read_only: true, state: SuState::Swappable, kind, freed: false });
        self.segs.len() - 1
    }

    fn alloc_data(&mut self, base: Base, pages: u32, dir: Dir) -> Result<usize> {
        let (b, low, high) = self.range_for(base);
        let at = self.alloc_vm(b, pages, dir, low, high)?;
        let s = self.new_seg(at, pages, Kind::Data);
        if self.utility_pilot {
            self.segs[s].boot_loaded = true;
            self.segs[s].read_only = false;
            self.segs[s].state = SuState::Resident;
        }
        Ok(s)
    }

    fn alloc_mds_data(&mut self, base: Base, pages: u32, dir: Dir) -> Result<usize> {
        let base = match base {
            Base::Mds | Base::Default => base,
            Base::At(b) => Base::At(self.mds_base + b),
            _ => bail!("MakeBoot Error: Internal Error"),
        };
        self.alloc_data(base, pages, dir)
    }

    fn alloc_code(&mut self, bcd: usize, base: Base, pages: u32, file_base: u16, file: Option<usize>, sph: Option<u16>) -> Result<usize> {
        let (b, low, high) = match base { Base::Code => (Base::Default, self.code_base, MAX_BASE), b => (b, 0, MAX_BASE) };
        let at = self.alloc_vm(b, pages, Dir::Up, low, high)?;
        Ok(self.new_seg(at, pages, Kind::Code { bcd, sph, file_base, file, pieces: vec![Piece::Code { offset: 0, length: pages * PAGE }] }))
    }

    /// Before Mesa 14 a BCD's code could stay in the files it was bound from (the binder without
    /// /c); MakeBoot found those by name and checked their version stamps against the file table.
    fn code_file(&mut self, ib: usize, fti: u16) -> Result<Option<usize>> {
        if fti == FT_SELF { return Ok(None); }
        let bcd = &self.inputs[ib].bcd;
        let name = bcd.file_name(fti);
        let Some(fr) = bcd.file(fti) else { bail!("Loading error: missingCode (file table entry {fti} of {})", self.inputs[ib].name) };
        if let Some(k) = self.code_files.iter().position(|(n, _)| n.eq_ignore_ascii_case(&name)) { return Ok(Some(k)); }
        let mut dirs = self.search.clone();
        if let Some(d) = self.inputs[ib].path.parent() { dirs.push(d.to_path_buf()); }
        let path = find_file(Path::new(&name), "bcd", &dirs)
            .map_err(|_| anyhow!("Loading error: missingCode ({} holds code of {}, and it was not found)", name, self.inputs[ib].name))?;
        let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        let words = to_words(&bytes);
        match Bcd::parse(&words) {
            Ok(b) if b.version() != fr.version => bail!("Loading error: versionMismatch ({} is not the version {} was bound with)", path.display(), self.inputs[ib].name),
            Ok(_) => {}
            Err(_) => { let _ = writeln!(self.tty, "{} is not a BCD, so its version was not checked", path.display()); }
        }
        let _ = writeln!(self.tty, "Code of {} from {}", self.inputs[ib].name, path.display());
        self.code_files.push((name, words));
        Ok(Some(self.code_files.len() - 1))
    }

    fn alloc_file(&mut self, bcd: usize, base: Base, pages: u32) -> Result<usize> {
        let (b, low, high) = self.range_for(base);
        let at = self.alloc_vm(b, pages, Dir::Up, low, high)?;
        Ok(self.new_seg(at, pages, Kind::File { bcd }))
    }

    fn free_seg(&mut self, s: usize) {
        let (b, p) = (self.segs[s].base, self.segs[s].pages);
        self.release_vm(b, p);
        self.segs[s].freed = true;
    }

    /// MBVM.EnumerateSegs order: newest first.
    fn seg_list(&self) -> Vec<usize> { (0..self.segs.len()).rev().filter(|&i| !self.segs[i].freed).collect() }

    /// MBVM.SortSegs (a heap sort by base; bases are distinct).
    fn sort_segs(&self) -> Vec<usize> {
        let mut v = self.seg_list();
        v.sort_by_key(|&i| self.segs[i].base);
        v
    }

    fn pointer_from_seg(&self, s: usize) -> Result<u16> {
        let b = self.segs[s].base;
        if !(self.mds_base..=self.mds_base + 255).contains(&b) { bail!("MakeBoot Error: Internal Error (segment not in MDS)"); }
        Ok(((b - self.mds_base) * PAGE) as u16)
    }
    fn long_pointer_from_seg(&self, s: usize) -> u32 { self.segs[s].base * PAGE }

    // ---------------------------------------------------------------- MBLoadedMemImpl

    fn allocate_words(&mut self, size: u32) -> Result<u32> {
        let s = self.alloc_data(Base::HyperSpace, pages_for_words(size), Dir::Up)?;
        self.segs[s].read_only = false;
        Ok(self.long_pointer_from_seg(s))
    }

    fn allocate_mds_pages(&mut self, size: u32) -> Result<u16> {
        let s = self.alloc_mds_data(Base::Mds, pages_for_words(size), Dir::Up)?;
        let p = self.pointer_from_seg(s)?;
        self.segs[s].read_only = false;
        Ok(p)
    }

    fn allocate_mds_words(&mut self, size: u32) -> Result<u16> {
        for n in self.nodes.iter_mut().rev() {
            if size > n.maxsize - n.offset { continue; }
            let t = n.buffer.wrapping_add(n.offset as u16);
            n.offset += size;
            return Ok(t);
        }
        let pages = pages_for_words(size);
        let s = self.alloc_mds_data(Base::Mds, pages, Dir::Up)?;
        let t = self.pointer_from_seg(s)?;
        self.segs[s].read_only = false;
        self.nodes.push(MdsNode { buffer: t, offset: size, maxsize: pages * PAGE });
        Ok(t)
    }

    fn long(&self, p: u16) -> u32 { self.mds_addr(p) }

    /// LoaderCoreImplA.AllocWithin64K (MakeBoot's AllocVM never crosses a 64K boundary).
    fn alloc_within_64k(&mut self, size: u32) -> Result<u32> {
        loop {
            let t = self.allocate_words(size)?;
            if t >> 16 == (t + size - 1) >> 16 { return Ok(t); }
        }
    }

    // A module's handle is its GFT handle, or before Mesa 14 (no GFT) its
    // global frame's MDS address; the old frame keeps its code base in its
    // own overhead (gf-2, gf-1) where the GFT entry would.
    fn gfi_of(h: u16) -> usize { (h / GFT_ITEM) as usize }
    fn gf_of(&self, h: u16) -> u32 {
        if self.old { return self.mds_addr(h); }
        let e = self.gft[Self::gfi_of(h)];
        long(e[0], e[1])
    }
    fn codebase_of(&self, h: u16) -> u32 {
        if self.old { let gf = self.mds_addr(h); return long(self.long_read(gf - 2), self.long_read(gf - 1)); }
        let e = self.gft[Self::gfi_of(h)];
        long(e[2], e[3])
    }
    fn write_codebase(&mut self, h: u16, cb: u32) {
        if self.old { let gf = self.mds_addr(h); self.write_long_at(gf - 2, cb); return; }
        let e = &mut self.gft[Self::gfi_of(h)];
        e[2] = cb as u16;
        e[3] = (cb >> 16) as u16;
    }
    fn global_word(&self, gf: u32) -> u16 { self.long_read(gf - if self.old { 3 } else { 1 }) }
    fn gfth_from_gf(&self, gf: u32) -> u16 {
        if self.old { return (gf - self.mds_base * PAGE) as u16; }
        (self.global_word(gf) >> 2) * GFT_ITEM
    }
    /// Links as they are stored: before Mesa 14 an unbound procedure is
    /// PrincOps.UnboundLink, [gf: 1, pc: 0]; Mesa 14's is [3, 0], which is
    /// also what the binding code uses for unbound throughout.
    fn link_out(&self, l: [u16; 2]) -> [u16; 2] { if self.old && l == NULL_PROC_LINK { OLD_UNBOUND_LINK } else { l } }
    fn link_in(&self, l: [u16; 2]) -> [u16; 2] { if self.old && l == OLD_UNBOUND_LINK { NULL_PROC_LINK } else { l } }
    /// The words before a global frame: 2 (Mesa 14), 4 before.
    fn global_overhead(&self) -> u32 { if self.old { OLD_GLOBAL_OVERHEAD } else { GLOBAL_OVERHEAD } }

    fn seg_containing(&self, a: u32) -> Option<usize> {
        let page = a / PAGE;
        self.seg_list().into_iter().find(|&s| page >= self.segs[s].base && page < self.segs[s].base + self.segs[s].pages)
    }

    fn read_code_links(&self, at: u32, n: usize) -> Vec<[u16; 2]> {
        let mut out = vec![[0u16; 2]; n];
        if let Some(s) = self.seg_containing(at) {
            if let Kind::Code { pieces, .. } = &self.segs[s].kind {
                let off = at - self.segs[s].base * PAGE;
                for p in pieces {
                    if let Piece::Link { offset, key } = p {
                        if *offset == off {
                            let l = &self.links[key];
                            for (i, v) in l.iter().enumerate().take(n) { out[i] = *v; }
                        }
                    }
                }
            }
        }
        out
    }

    fn write_code_links(&mut self, at: u32, key: (usize, u16), links: &[[u16; 2]]) -> Result<()> {
        let Some(s) = self.seg_containing(at) else { return Ok(()) };
        if let Some(old) = self.links.get(&key) {
            if old.len() != links.len() { bail!("Code link inconsistency in WriteCodeLinks."); }
        }
        self.links.insert(key, links.to_vec());
        let base = self.segs[s].base;
        let Kind::Code { pieces, .. } = &mut self.segs[s].kind else { bail!("Segment no a code segment") };
        let offset = at - base * PAGE;
        add_links_to_seg(pieces, offset, key, links.len() as u32 * IMPORT_LINK)?;
        Ok(())
    }

    // ---------------------------------------------------------------- MBMain

    fn assign_defaults(&mut self) {
        let sv = [1, 1, 3, 1, 1, 3, 1, 1];
        for i in 0..8 { if self.sv_counts[i] == u16::MAX { self.sv_counts[i] = sv[i]; } }
        for i in 0..=LAST_AV_HEAP_SLOT {
            if self.frame_weights[i] == 255 { self.frame_weights[i] = DEFAULT_FRAME_WEIGHTS[i]; }
            if self.frame_list_ends[i] == 255 { self.frame_list_ends[i] = DEFAULT_FRAME_LIST_ENDS[i]; }
        }
        if self.ls_modules == u16::MAX { self.ls_modules = 10; }
        if self.ls_bcds == u16::MAX { self.ls_bcds = 1; }
        if self.mds_base == u16::MAX as u32 { self.mds_base = 512; }
        if self.code_base == u16::MAX as u32 { self.code_base = 768; }
        if self.pda_pages == u16::MAX as u32 { self.pda_pages = 1; }
        if self.n_processes == u16::MAX { self.n_processes = 50; }
        if self.frame_pages == u16::MAX as u32 { self.frame_pages = 10; }
    }

    fn reserved(&self) -> Vec<(u32, u32)> {
        self.vm_list.iter().filter_map(|i| if let Item::Vm(b, p) = i { Some((*b, *p)) } else { None }).collect()
    }
    fn set_reserved(&mut self, busy: bool) {
        for (b, p) in self.reserved() {
            for i in b..b + p { if (i as usize) < self.busy.len() { self.busy[i as usize] = busy; } }
        }
    }

    fn init_memory(&mut self) -> Result<()> {
        self.assign_defaults();
        self.set_reserved(true);
        if !self.germ { self.init_pda()?; }
        self.initialize_mds()?;
        self.allocate_local_frames()?;
        if self.old { return Ok(()); }
        self.initialize_gft()
    }

    fn set_reserved_seg_bits(&mut self, s: usize) {
        self.segs[s].read_only = false;
        self.segs[s].state = SuState::Resident;
        self.segs[s].boot_loaded = true;
    }

    fn init_pda(&mut self) -> Result<()> {
        if self.sv_size == u16::MAX { bail!("MakeBoot Error: STATEVECTORSIZE is not set"); }
        let words: u32 = self.sv_counts.iter().map(|&c| (c as u32).wrapping_mul(self.sv_size as u32)).sum::<u32>() & 0xFFFF;
        // PSB.ProcessStateBlock is 8 words, PSB.ProcessDataArea 64.
        let need = (self.n_processes as u32 * (8 + 1) + words + 64) & 0xFFFF;
        self.pda_pages = pages_for_words(need).max(self.pda_pages);
        let s = self.alloc_data(Base::At(256), self.pda_pages, Dir::Up)?;
        self.set_reserved_seg_bits(s);
        let pda = self.long_pointer_from_seg(s);
        for i in 0..self.pda_pages * PAGE { self.long_write(pda + i, 0); }
        Ok(())
    }

    fn initialize_mds(&mut self) -> Result<()> {
        let s = self.alloc_mds_data(Base::At(AV as u32 / PAGE), 1, Dir::Down)?;
        self.set_reserved_seg_bits(s);
        for i in 0..PAGE as u16 { self.write(AV + i, 0); }
        for i in 0..=LAST_AV_HEAP_SLOT { self.write(AV + i as u16, self.frame_list_ends[i]); }
        self.write(AV + LARGE_RETURN_SLOT, 1);
        let s = self.alloc_mds_data(Base::At(ESC_TRAP_TABLE as u32 / PAGE), 2, Dir::Down)?;
        self.set_reserved_seg_bits(s);
        for i in 0..2 * PAGE as u16 { self.write(ESC_TRAP_TABLE + i, 0); }
        let s = self.alloc_mds_data(Base::At(SD as u32 / PAGE), 2, Dir::Down)?;
        self.set_reserved_seg_bits(s);
        for i in 0..2 * PAGE as u16 { self.write(SD + i, 0); }
        let t = self.build_time;
        self.sd_write_long(S_SYSTEM_DATE, t);
        Ok(())
    }

    fn allocate_local_frames(&mut self) -> Result<()> {
        let mut size: u16 = 0;
        for i in 0..=LAST_AV_HEAP_SLOT { size = size.wrapping_add(self.frame_weights[i].wrapping_mul(FRAME_SIZE_MAP[i])); }
        let pages = pages_for_words(size as u32).max(self.frame_pages);
        let s = self.alloc_data(Base::Mds, pages, Dir::Up)?;
        self.segs[s].boot_loaded = true;
        self.segs[s].read_only = false;
        self.segs[s].state = SuState::Resident;
        let p = self.pointer_from_seg(s)?;
        self.divide_allocation_area(p, (pages * PAGE) as u16);
        Ok(())
    }

    fn divide_allocation_area(&mut self, base: u16, size: u16) {
        for (p, i) in frame_heap_layout(base, size, &self.frame_weights) {
            self.write(p, i);
            let head = self.read(AV + i);
            self.write(p + 4, head);
            self.write(AV + i, p + 4);
        }
    }

    fn initialize_gft(&mut self) -> Result<()> {
        let (pages, first, last, base);
        if self.germ {
            pages = 1;
            first = 1;
            last = GERM_USE_ONLY_LAST;
            base = self.gft_base;
        } else {
            let entries = self.n_gfts as u32 + (RESERVED_LAST - RESERVED_FIRST + 1) as u32;
            let s = self.alloc_data(Base::At(self.gft_base), 1, Dir::Up)?;
            self.segs[s].boot_loaded = true;
            self.segs[s].read_only = false;
            self.segs[s].state = SuState::Resident;
            pages = pages_for_words(entries * GFT_ITEM as u32);
            base = self.gft_base + 1;
            first = RESERVED_LAST + 1;
            last = first + self.n_gfts - 1;
        }
        self.lastgfti = first;
        let s = self.alloc_data(Base::At(base), pages, Dir::Up)?;
        self.segs[s].read_only = false;
        self.segs[s].boot_loaded = true;
        if self.germ { self.segs[s].state = SuState::Resident; }
        self.gft = vec![[0; 4]; (pages as usize + 1) * PAGE as usize / GFT_ITEM as usize + RESERVED_FIRST as usize];
        for i in first..=last {
            let next = if i == last { 0 } else { (i + 1) * GFT_ITEM };
            self.gft[i as usize] = [next, 0, 0, 0];
        }
        if self.germ { self.gft[0] = [0; 4]; } else { for i in RESERVED_FIRST..=RESERVED_LAST { self.gft[i as usize] = [0; 4]; } }
        Ok(())
    }

    /// MBLoadStateImpl.EnterGlobalFrame.
    fn enter_global_frame(&mut self, frame: u32) -> Result<u16> {
        if self.old {
            let m = self.mds_base * PAGE;
            if frame < m || frame >= m + 256 * PAGE { bail!("MakeBoot Error: a global frame outside the MDS (a module compiled for Mesa 14 needs --mesa 14)"); }
            return Ok((frame - m) as u16);
        }
        let index = self.lastgfti;
        if index == 0 || index as usize >= self.gft.len() { bail!("MakeBoot Error: no global frame table slots left (raise GFT)"); }
        let gfi = index * GFT_ITEM;
        self.lastgfti = self.gft[index as usize][0] / GFT_ITEM;
        let old_cb = [self.gft[index as usize][2], self.gft[index as usize][3]];
        self.gft[index as usize] = [frame as u16, (frame >> 16) as u16, old_cb[0], old_cb[1]];
        Ok(gfi)
    }

    // ---------------------------------------------------------------- load (MBLoaderCore)

    fn load(&mut self) -> Result<()> {
        if self.germ && self.inputs.len() > 1 { bail!("MakeBoot Error: Multiple bcds not supported for germ"); }
        for i in 0..self.inputs.len() {
            let name = self.inputs[i].name.clone();
            self.say(&format!("Loading {name}..."));
            self.load_config(i)?;
            self.create_mt(i);
            self.say("done\n");
        }
        self.write_load_state()?;
        self.process_unbound_imports();
        self.say("Finished loading.\n");
        if self.version_errors > 0 { let e = self.version_errors; self.say(&format!("{e} version mismatch errors.\n")); }
        Ok(())
    }

    /// MBLoaderImpl.LoadConfig with MBLoaderCore.DoMap.
    fn load_config(&mut self, i: usize) -> Result<()> {
        let b = &self.inputs[i].bcd;
        if b.definitions() { bail!("Loading error: invalidConfig ({} is a definitions file)", self.inputs[i].name); }
        let pages = b.n_pages() as u32;
        if !self.germ {
            let base = if self.germ { Base::Mds } else { Base::HyperSpace };
            let s = self.alloc_file(i, base, pages)?;
            self.inputs[i].bcd_seg = Some(s);
        }
        let ll = if self.code_links { LinkLoc::Code } else { LinkLoc::Frame };
        self.create_modules_and_bind(i, ll)
    }

    /// MBLoaderCore.CreateMT: the module table MakeBoot keeps per input BCD.
    fn create_mt(&mut self, i: usize) {
        let b = &self.inputs[i].bcd;
        let mods = b.modules();
        let sgs = b.segments();
        let mut mt = Vec::new();
        for m in &mods {
            let cgfi = gfi_from_mti(m.off);
            let gfth = self.modules.iter().find(|x| x.index == i as u16 && x.cgfi == cgfi).map_or(0, |x| x.gfi);
            let frame = self.gf_of(gfth);
            let sg = sgs.iter().find(|s| s.off == m.sgi);
            let base = sg.map_or(0, |s| s.base);
            let in_self = sg.is_none_or(|s| s.file == FT_SELF);
            let name = sg.map(|s| b.file_name(s.file)).unwrap_or_default();
            let code = self.seg_list().into_iter().find(|&s| match &self.segs[s].kind {
                Kind::Code { bcd, file_base, file, .. } => *bcd == i && *file_base == base
                    && file.map_or(in_self, |k| !in_self && self.code_files[k].0.eq_ignore_ascii_case(&name)),
                _ => false,
            });
            mt.push(MtInfo { frame, gfth, code, has_code_links: self.links.contains_key(&(i, m.off)) });
        }
        self.inputs[i].mt = mt;
    }

    fn link_loc_of(&self, ll: LinkLoc, m: &Module) -> LinkLoc {
        if ll == LinkLoc::Code && m.link_loc() != 0 && mt_linkspace(m) { LinkLoc::Code } else { LinkLoc::Frame }
    }

    /// LoaderCoreImplA.CreateModulesAndBind.
    fn create_modules_and_bind(&mut self, ib: usize, ll: LinkLoc) -> Result<()> {
        let bcd = self.inputs[ib].bcd.clone();
        let new_bii = self.bcds.len() as u16;
        self.bcds.push(BcdInfo {
            // Mesa 14 counts a BCD of one module as exporting; the older MakeBoots went by its export table
            exports: bcd.n_exports() > 0 || (bcd.n_configs() == 0 && !self.old), type_exported: bcd.type_exported(),
            pages: bcd.n_pages(), input: ib, id: self.next_id,
        });
        self.bcd_extra.push(BcdExtra::default());
        self.next_id = self.next_id.wrapping_add(1);
        let mut module = self.allocate_modules(&bcd, new_bii, ll)?;
        self.map_code_and_set_codebases(&bcd, ib, &module)?;
        self.assign_control_modules(&bcd, &module)?;
        for m in &module { self.enter_module(m.info); }
        let exports = self.build_export_records(&bcd, new_bii, &self.bcd_extra[new_bii as usize].frames.clone());
        let first_exports = self.export_records.is_none();
        self.export_records = merge_export_records(self.export_records.take(), exports.clone());
        let all = self.export_records.clone().unwrap_or_default();
        self.set_links(&bcd, ib, &mut module, &all)?;
        if self.old {
            // the load state records which modules SetLinks bound completely
            for m in &module {
                if let Some(e) = self.modules.iter_mut().find(|x| x.index == m.info.index && x.cgfi == m.info.cgfi) { e.resolved = m.info.resolved; }
            }
        }
        if bcd.n_exports() > 0 || bcd.n_configs() == 0 {
            for existing in (0..new_bii).rev() {
                if !self.bcd_extra[existing as usize].resolved {
                    let unresolved: Vec<ModuleInfo> = self.modules.iter().filter(|m| !m.is_null() && m.index == existing && !m.resolved).copied().collect();
                    if !unresolved.is_empty() {
                        let importer = self.bcds[existing as usize].input;
                        let ex = exports.clone().unwrap_or_default();
                        let same = first_exports;
                        let r = match self.bind_unbound_if_possible(importer, &ex, &unresolved, same)? {
                            Some(r) => r,
                            None => {
                                let all = self.export_records.clone().unwrap_or_default();
                                self.bind_unbound_if_possible(importer, &all, &unresolved, true)?.unwrap_or(false)
                            }
                        };
                        self.bcd_extra[existing as usize].resolved = r;
                    }
                }
            }
        }
        Ok(())
    }

    /// LoaderCoreImplA.AccumulateFramePackSize.
    fn accumulate_frame_pack_size(&self, bcd: &Bcd, m: &Module, ll: LinkLoc, already: u16) -> u16 {
        let ov = self.global_overhead() as u16;
        let mut t = already.wrapping_add(ov);
        if self.link_loc_of(ll, m) == LinkLoc::Frame {
            t = t.wrapping_add((bcd.links(m.links).len() as u16).wrapping_mul(IMPORT_LINK as u16));
        }
        t = (t.wrapping_add(3) / ALIGN as u16) * ALIGN as u16;
        if t % PAGE as u16 == 0 { t = t.wrapping_add(ALIGN as u16); }
        // Mesa 14's compiler counts the overhead in the frame size; the older ones did not.
        if self.old { t.wrapping_add(m.framesize) } else { t.wrapping_add(m.framesize).wrapping_sub(ov) }
    }

    /// LoaderCoreImplA.AllocateModules.
    fn allocate_modules(&mut self, bcd: &Bcd, bii: u16, ll: LinkLoc) -> Result<Vec<ModuleData>> {
        let mods = bcd.modules();
        let mut module: Vec<ModuleData> = mods.iter().map(|m| ModuleData {
            info: ModuleInfo { resolved: bcd.n_imports() == 0, cgfi: gfi_from_mti(m.off), index: bii, gfi: 0 },
            link_loc: self.link_loc_of(ll, m),
        }).collect();
        for fp in bcd.frame_packs() {
            let mut size: u16 = 0;
            let mut wher = false; // mds
            for &mti in &fp.modules {
                let m = module_at(bcd, mti);
                size = self.accumulate_frame_pack_size(bcd, &m, ll, size);
                if mt_old_mesa(&m) { wher = true; }
            }
            if self.old {
                let names: Vec<String> = fp.modules.iter().map(|&mti| bcd.name(module_at(bcd, mti).name)).collect();
                let resident = self.listed_resident(Some(&bcd.name(fp.name)), &names);
                let storage = self.old_frame_storage(size as u32, size as u32 <= MAX_SMALL_FRAME_PACK, resident)?;
                let mut next = storage;
                for &mti in &fp.modules { next = self.init_frame(bcd, mti, next, &mut module)?; }
                continue;
            }
            let small = size as u32 <= MAX_SMALL_FRAME_PACK;
            let storage = if small {
                let mut s = size.wrapping_add(ALIGN as u16 - 1);
                s = s.wrapping_add(((s as u32 + PAGE - 1) / PAGE * ALIGN) as u16);
                if wher { let p = self.allocate_mds_words(s as u32)?; self.long(p) } else { self.alloc_within_64k(s as u32)? }
            } else if wher {
                let p = self.allocate_mds_pages(size as u32)?;
                self.long(p)
            } else {
                self.alloc_within_64k(size as u32)?
            };
            let mut next = storage;
            for &mti in &fp.modules { next = self.init_frame(bcd, mti, next, &mut module)?; }
        }
        let mut sizes = [0u16; 2];
        let old = self.old;
        for m in &mods {
            if module[(m.off / Bcd::MT_WORDS) as usize].info.gfi == 0 {
                let w = if old { 0 } else { mt_old_mesa(m) as usize ^ 1 }; // 0 = mds, 1 = vm
                sizes[w] = self.accumulate_frame_pack_size(bcd, m, ll, sizes[w]);
            }
        }
        let mut next = [0u32; 2];
        // before Mesa 14 the unpacked frames get whole pages too (GLOBALFRAME makes them resident)
        if old && sizes[0] != 0 {
            let names: Vec<String> = mods.iter().filter(|m| module[(m.off / Bcd::MT_WORDS) as usize].info.gfi == 0).map(|m| bcd.name(m.name)).collect();
            let resident = self.listed_resident(None, &names);
            next[0] = self.old_frame_storage(sizes[0] as u32, true, resident)?;
        }
        for w in 0..2 {
            if old { break; }
            let mut size = sizes[w];
            if size == 0 { continue; }
            size = size.wrapping_add(ALIGN as u16 - 1);
            size = size.wrapping_add(((size as u32 + PAGE - 1) / PAGE * ALIGN) as u16);
            next[w] = if w == 0 { let p = self.allocate_mds_words(size as u32)?; self.long(p) } else { self.alloc_within_64k(size as u32)? };
        }
        for m in &mods {
            if module[(m.off / Bcd::MT_WORDS) as usize].info.gfi == 0 {
                let w = if old { 0 } else { mt_old_mesa(m) as usize ^ 1 };
                next[w] = self.init_frame(bcd, m.off, next[w], &mut module)?;
            }
        }
        let mut frames = vec![0u16; bcd.first_dummy().max(1) as usize];
        for m in &module { if (m.info.cgfi as usize) < frames.len() { frames[m.info.cgfi as usize] = m.info.gfi; } }
        self.bcd_extra[bii as usize].frames = frames;
        Ok(module)
    }

    /// LoaderCoreImplA.InitFrame.
    fn init_frame(&mut self, bcd: &Bcd, mti: u16, storage: u32, module: &mut [ModuleData]) -> Result<u32> {
        let m = module_at(bcd, mti);
        let md = &mut module[(mti / Bcd::MT_WORDS) as usize];
        let mut off = self.global_overhead();
        if md.link_loc == LinkLoc::Frame { off += bcd.links(m.links).len() as u32 * IMPORT_LINK; }
        let mut gf = (storage + off + 3) / ALIGN * ALIGN;
        if gf % PAGE == 0 { gf += ALIGN; }
        let gfth = self.enter_global_frame(gf)?;
        md.info.gfi = gfth;
        let code_links = md.link_loc == LinkLoc::Code;
        if self.old {
            // extra word, then GlobalWord (no gfi); shared when an earlier module has the same code.
            let shared = bcd.modules().iter().take_while(|x| x.off != mti).any(|x| x.sgi == m.sgi);
            self.long_write(gf - 4, 0);
            self.long_write(gf - 3, if shared { OLD_GW_SHARED } else { 0 } | code_links as u16);
            return Ok(gf + m.framesize as u32);
        }
        // ExtraGlobalWord: started bit 11, copied bit 13.
        self.long_write(gf - 2, (mt_table_compiled(&m) as u16) << 4 | 1 << 2);
        // GlobalWord: gfi bits 0..13, codelinks bit 15.
        self.long_write(gf - 1, (gfth / GFT_ITEM) << 2 | code_links as u16);
        Ok(gf + m.framesize as u32 - GLOBAL_OVERHEAD)
    }

    /// Before Mesa 14 a frame pack (and the group of unpacked frames) gets
    /// whole MDS pages, and the words left over on its last page go to the
    /// local frame heap.
    fn old_frame_storage(&mut self, size: u32, slack: bool, resident: bool) -> Result<u32> {
        // small packs and the unpacked frames get ALIGN words of slack
        let size = if slack { size + ALIGN } else { size };
        let p = self.allocate_mds_pages(size)?;
        // local frames must stay in memory, so only resident pages give theirs to the heap
        if resident {
            let used = (size + ALIGN - 1) / ALIGN * ALIGN;
            let left = pages_for_words(size) * PAGE - used;
            self.divide_allocation_area(p.wrapping_add(used as u16), left as u16);
        }
        Ok(self.long(p))
    }

    /// Whether the RESIDENT list names this frame pack (`pack`), or any of `modules` in a GLOBALFRAME.
    fn listed_resident(&self, pack: Option<&str>, modules: &[String]) -> bool {
        fn names(items: &[Item], out: &mut Vec<String>) {
            for it in items {
                match it {
                    Item::Name(n) => out.push(n.clone()),
                    Item::Dot(m, _) => out.push(m.clone()),
                    Item::Config(_, l) | Item::Code(l) => names(l, out),
                    _ => {}
                }
            }
        }
        self.lists[list_index(ListType::Resident)].iter().any(|it| match it {
            Item::Frame(l) => pack.is_some_and(|p| l.iter().any(|n| n == "ALL" || n == p)),
            Item::GlobalFrame(l) => {
                let mut v = Vec::new();
                names(l, &mut v);
                v.iter().any(|n| n == "ALL" || modules.contains(n))
            }
            _ => false,
        })
    }

    /// Control lists and fingers: MDS words, or before Mesa 14 a frame
    /// from the local frame heap (the smallest that holds them).
    fn alloc_control_words(&mut self, words: u32) -> Result<u16> {
        if !self.old { return self.allocate_mds_words(words); }
        let Some(mut fsi) = (0..=LAST_AV_HEAP_SLOT).find(|&i| FRAME_SIZE_MAP[i] as u32 >= words + 4) else {
            return self.allocate_mds_words(words);
        };
        // MBLoaderCore.Alloc: AVItem tag frame (0), empty (1: try the next size), indirect (2: its fsi).
        for _ in 0..64 {
            if fsi > LAST_AV_HEAP_SLOT { break; }
            let p = self.read(AV + fsi as u16);
            match p & 3 {
                0 if p != 0 => {
                    let next = self.read(p);
                    self.write(AV + fsi as u16, next);
                    return Ok(p);
                }
                2 => fsi = (p >> 2) as usize,
                _ => fsi += 1,
            }
        }
        bail!("MakeBoot Error: the local frame heap has no frame for a control list of {words} words")
    }

    /// LoaderCoreImplA.MapCodeAndSetCodebases with MakeBootCodeSets and MBLoadedMemImpl.MapCode.
    fn map_code_and_set_codebases(&mut self, bcd: &Bcd, ib: usize, module: &[ModuleData]) -> Result<()> {
        let mut code: Vec<Segment> = Vec::new();
        let mut elsewhere: Vec<Segment> = Vec::new();
        for sg in bcd.segments() {
            if sg.class == SegClass::Code {
                if sg.file != FT_SELF && !self.old { bail!("Loading error: missingCode (code segment {} of {} is not in the BCD file)", sg.off, self.inputs[ib].name); }
                if sg.file == FT_SELF { code.push(sg) } else { elsewhere.push(sg) }
            }
        }
        if code.is_empty() && elsewhere.is_empty() { bail!("Loading error: missingCode (no code segments in {})", self.inputs[ib].name); }
        if self.old {
            // the Pilots before 14 mapped each segment when they met its first module
            code.extend(elsewhere);
            let mut order: Vec<Segment> = Vec::new();
            for m in bcd.modules() {
                if let Some(k) = code.iter().position(|s| s.off == m.sgi) { order.push(code.remove(k)); }
            }
            order.extend(code);
            code = order;
        } else {
            // the BCD's own code first, by file page; code in other files after it, in segment order
            heap_sort_by(&mut code, |a, b| a.base < b.base);
            code.extend(elsewhere);
        }
        let mut address: Vec<u32> = Vec::new();
        for sg in &code {
            // MapCode: the first code segment whose base matches gets a VM code segment.
            let first = bcd.segments().into_iter().find(|s| s.class == SegClass::Code && s.file == sg.file && s.base == sg.base).unwrap();
            let sph = sp_for_sg(bcd, first.off).map(|s| s.off);
            let file = self.code_file(ib, first.file)?;
            let s = self.alloc_code(ib, Base::Code, first.pages as u32 + first.extra_pages as u32, first.base, file, sph)?;
            address.push(self.long_pointer_from_seg(s));
        }
        for m in bcd.modules() {
            let k = code.iter().position(|s| s.off == m.sgi).ok_or_else(|| anyhow!("Bug: segmentNotFound"))?;
            let cb = (address[k] + m.code_offset as u32) | 1;
            let h = module[(m.off / Bcd::MT_WORDS) as usize].info.gfi;
            self.write_codebase(h, cb);
        }
        Ok(())
    }

    /// LoaderCoreImplA.AssignControlModules.
    fn assign_control_modules(&mut self, bcd: &Bcd, module: &[ModuleData]) -> Result<()> {
        let cts = bcd.configs();
        if cts.is_empty() {
            let gf = self.gf_of(module[0].info.gfi);
            self.long_write(gf, 0);
            return Ok(());
        }
        let ord = |cti: u16| cts.iter().position(|c| c.off == cti);
        // (controlCti, list, finger)
        let mut config: Vec<(u16, u16, u16)> = Vec::new();
        let mut n_fingers = 0;
        for c in &cts {
            if c.controls.is_empty() {
                let mut cc = c.parent;
                while cc != NULL_INDEX && ord(cc).is_some_and(|k| cts[k].controls.is_empty()) { cc = cts[ord(cc).unwrap()].parent; }
                config.push((cc, 0, 0));
            } else {
                n_fingers += 1;
                let list = self.alloc_control_words(2 + c.controls.len() as u32 * 2)?;
                self.write(list, c.controls.len() as u16);
                self.write(list + 1, 0);
                config.push((c.off, list, 0));
            }
        }
        if n_fingers > 0 {
            let fingers = self.alloc_control_words(n_fingers)?;
            let mut f = 0u16;
            for (k, c) in cts.iter().enumerate() {
                if config[k].0 == c.off {
                    config[k].2 = fingers + f;
                    self.write(fingers + f, config[k].1);
                    f += 1;
                    if f as u32 >= n_fingers { break; }
                }
            }
        }
        for (k, c) in cts.iter().enumerate() {
            if c.controls.is_empty() { continue; }
            let list = config[k].1;
            for (j, n) in c.controls.iter().enumerate() {
                let (ind, v) = match n.kind {
                    NameeKind::Config => (1, ord(n.index).map_or(0, |o| config[o].2)),
                    NameeKind::Module => (0, module.get((n.index / Bcd::MT_WORDS) as usize).map_or(0, |m| m.info.gfi)),
                    _ => bail!("Bug: bad control list entry in {}", bcd.name(c.name)),
                };
                self.write(list + 2 + 2 * j as u16, ind);
                self.write(list + 3 + 2 * j as u16, v);
            }
            if c.parent != NULL_INDEX {
                if let Some(o) = ord(c.parent) {
                    let cc = config[o].0;
                    if cc != NULL_INDEX { if let Some(oc) = ord(cc) { let f = config[oc].2; self.write(list + 1, f); } }
                }
            }
        }
        for m in bcd.modules() {
            let cc = ord(m.config).map_or(NULL_INDEX, |o| config[o].0);
            let finger = if cc == NULL_INDEX { 0 } else { ord(cc).map_or(0, |o| config[o].2) };
            let gf = self.gf_of(module[(m.off / Bcd::MT_WORDS) as usize].info.gfi);
            self.long_write(gf, finger);
        }
        let top = cts.iter().position(|c| c.parent == NULL_INDEX).ok_or_else(|| anyhow!("Bug: topControlNotFound"))?;
        // Mesa 14 resolves the top control list's first configuration to its module; the older MakeBoots left it
        if !self.old { self.module_of_finger(config[top].2, 0)?; }
        Ok(())
    }

    fn module_of_finger(&mut self, finger: u16, depth: u32) -> Result<u16> {
        if finger == 0 { return Ok(0); }
        if depth > 1000 { bail!("Bug: vacuousList"); }
        let list = self.read(finger);
        let length = self.read(list);
        for k in 0..length {
            if self.read(list + 2 + 2 * k) == 0 { return Ok(self.read(list + 3 + 2 * k)); }
        }
        for k in 0..length {
            if self.read(list + 2 + 2 * k) != 0 {
                let f = self.read(list + 3 + 2 * k);
                let g = self.module_of_finger(f, depth + 1)?;
                self.write(list + 2 + 2 * k, 0);
                self.write(list + 3 + 2 * k, g);
                return Ok(g);
            }
        }
        bail!("Bug: vacuousList")
    }

    /// MBLoadState.EnterModule: kept sorted by GFT handle.
    fn enter_module(&mut self, m: ModuleInfo) {
        let mut e = self.modules.len();
        while e != 0 && m.gfi < self.modules[e - 1].gfi { e -= 1; }
        self.modules.insert(e, m);
    }

    fn set_resolved(&mut self, gfth: u16, v: bool) {
        for m in self.modules.iter_mut() { if m.gfi == gfth { m.resolved = v; } }
    }

    /// LoaderCoreImplB.BuildExportRecords.
    fn build_export_records(&self, bcd: &Bcd, bii: u16, frames: &[u16]) -> Option<Vec<ExportRecord>> {
        if bcd.n_exports() == 0 && bcd.n_configs() != 0 { return None; }
        if bcd.n_exports() == 0 && bcd.n_configs() == 0 {
            let m = module_at(bcd, 0);
            let cgfi = gfi_from_mti(0);
            let gfth = self.modules.iter().find(|x| !x.is_null() && x.index == bii && x.cgfi == cgfi).map_or(0, |x| x.gfi);
            let gf = self.gf_of(gfth);
            return Some(vec![ExportRecord { name: name_bytes(bcd, m.name), multiple: false, port: 0, version: bcd.version(),
                links: vec![[gf as u16, (gf >> 16) as u16]] }]);
        }
        let mut exports: Vec<ExportRecord> = bcd.exports().iter().map(|e| ExportRecord {
            name: name_bytes(bcd, e.name), multiple: false, port: (!e.port_module) as u16,
            version: bcd.file(e.file).map_or(Stamp([0; 3]), |f| f.version),
            links: self.make_export_links(bcd, e, frames),
        }).collect();
        let less = |a: &ExportRecord, b: &ExportRecord| match compare_names(&a.name, &b.name) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Greater => false,
            std::cmp::Ordering::Equal => a.port != b.port && (a.port < b.port || (a.port <= b.port && compare_versions(&a.version, &b.version).is_lt())),
        };
        heap_sort_by(&mut exports, less);
        Some(exports)
    }

    fn proc_link(&self, bcd: &Bcd, gfi_handle: u16, m: &Module, pc: u16) -> [u16; 2] {
        if self.old || mt_old_mesa(m) {
            let gf = self.gf_of(gfi_handle) as u16;
            [gf.wrapping_add(1), pc]
        } else {
            let _ = bcd;
            [gfi_handle.wrapping_add(3), pc]
        }
    }

    /// LoaderCoreImplB.MakeExportLinks.
    fn make_export_links(&self, bcd: &Bcd, e: &Export, frames: &[u16]) -> Vec<[u16; 2]> {
        e.links.iter().map(|l| {
            if l.is_null() { return NULL_PROC_LINK; }
            let fr = |g: u16| frames.get(g as usize).copied().unwrap_or(0);
            match l.tag() {
                LinkTag::Procedure => {
                    let m = module_at(bcd, mti_from_gfi(l.gfi()));
                    let pc = bcd.entries(m.entries).get(l.ep() as usize).copied().unwrap_or(0);
                    self.proc_link(bcd, fr(l.gfi()), &m, pc)
                }
                LinkTag::Signal => {
                    let m = module_at(bcd, mti_from_gfi(l.gfi()));
                    let h = fr(l.gfi());
                    if self.old || mt_old_mesa(&m) { [self.gf_of(h) as u16, l.ep()] } else { [h.wrapping_add(3), l.ep()] }
                }
                LinkTag::Variable => {
                    let a = self.gf_of(fr(l.gfi())).wrapping_add(l.ep() as u32);
                    [a as u16, (a >> 16) as u16]
                }
                LinkTag::Type => [0, 0],
            }
        }).collect()
    }

    /// LoaderCoreImplB.MakeBinding: import index (by gfi) -> export record index.
    /// Returns the bindings, whether any were bound, and the imports whose
    /// name matched an export of another version.
    fn make_binding(&self, bcd: &Bcd, exports: &[ExportRecord]) -> (Vec<(u16, u32)>, bool, Vec<String>) {
        const LAST: u32 = 0xFFFF;
        const SAME_NAME: u32 = 0xFFFE;
        let imps = bcd.imports();
        if imps.is_empty() { return (Vec::new(), false, Vec::new()); }
        let ver = |i: &Import| bcd.file(i.file).map_or(Stamp([0; 3]), |f| f.version);
        let port = |i: &Import| (!i.port_module) as u16;
        let mut b: Vec<(Import, u32)> = imps.into_iter().map(|i| (i, LAST)).collect();
        let import_less = |x: &(Import, u32), y: &(Import, u32)| {
            match name_bytes(bcd, x.0.name).cmp(&name_bytes(bcd, y.0.name)) {
                std::cmp::Ordering::Less => true,
                std::cmp::Ordering::Greater => false,
                std::cmp::Ordering::Equal => {
                    // (MakeBinding answers TRUE for either order of differing ports.)
                    if port(&x.0) != port(&y.0) { true } else { compare_versions(&ver(&x.0), &ver(&y.0)).is_lt() }
                }
            }
        };
        heap_sort_by(&mut b, import_less);
        let mut any = false;
        let (mut ib, mut ie) = (0usize, 0usize);
        while ib < b.len() && ie < exports.len() {
            let name = name_bytes(bcd, b[ib].0.name);
            match compare_names(&name, &exports[ie].name) {
                std::cmp::Ordering::Less => ib += 1,
                std::cmp::Ordering::Greater => ie += 1,
                std::cmp::Ordering::Equal => {
                    if port(&b[ib].0) != exports[ie].port { ib += 1; continue; }
                    match compare_versions(&ver(&b[ib].0), &exports[ie].version) {
                        std::cmp::Ordering::Less => { b[ib].1 = SAME_NAME; ib += 1; }
                        std::cmp::Ordering::Greater => { b[ib].1 = SAME_NAME; ie += 1; }
                        std::cmp::Ordering::Equal => { b[ib].1 = ie as u32; any = true; ib += 1; }
                    }
                }
            }
        }
        if ib != b.len() { ib += 1; }
        let wrong: Vec<String> = b[..ib].iter().filter(|x| x.1 == SAME_NAME).map(|x| bcd.name(x.0.name)).collect();
        heap_sort_by(&mut b, |x, y| x.0.gfi < y.0.gfi);
        // squeeze out imports that share a gfi (the tail keeps stale entries, as in the original)
        for i in 1..b.len() {
            if b[i - 1].0.gfi == b[i].0.gfi {
                let mut l = i - 1;
                let mut u = i + 1;
                while u < b.len() {
                    if b[l].0.gfi != b[u].0.gfi { l += 1; b[l] = b[u].clone(); }
                    u += 1;
                }
                break;
            }
        }
        (b.into_iter().map(|(i, e)| (i.gfi, e)).collect(), any, wrong)
    }

    fn report_wrong_versions(&mut self, names: &[String]) {
        for n in names {
            self.say(&format!("\nVersion mismatch in {n}\n"));
            self.version_errors += 1;
        }
    }

    /// LoaderCoreImplB.SetLinks.
    fn set_links(&mut self, bcd: &Bcd, ib: usize, module: &mut [ModuleData], exports: &[ExportRecord]) -> Result<()> {
        let (bindings, _, wrong) = self.make_binding(bcd, exports);
        self.report_wrong_versions(&wrong);
        let mods = bcd.modules();
        let entries_of = |m: &Module| bcd.entries(m.entries);
        for (k, m) in mods.iter().enumerate() {
            let frag = bcd.links(m.links);
            let n = frag.len();
            let mut links: Vec<[u16; 2]> = Vec::with_capacity(n);
            let mut all = true;
            for l in &frag {
                let gfi = l.gfi();
                let resolved = if gfi >= bcd.first_dummy() {
                    let er = bindings.get((gfi - bcd.first_dummy()) as usize).map_or(0xFFFF, |b| b.1);
                    if er != 0xFFFF && er != 0xFFFE {
                        let r = exports[er as usize].links.get(l.ep() as usize).copied().unwrap_or(NULL_PROC_LINK);
                        if r == NULL_PROC_LINK { all = false; }
                        r
                    } else { all = false; NULL_PROC_LINK }
                } else if l.is_unbound() || gfi == 0 {
                    NULL_PROC_LINK
                } else {
                    let lm = module_at(bcd, mti_from_gfi(gfi));
                    let h = module.get((mti_from_gfi(gfi) / Bcd::MT_WORDS) as usize).map_or(0, |x| x.info.gfi);
                    match l.tag() {
                        LinkTag::Procedure => {
                            let ev = entries_of(&lm);
                            if l.ep() as usize >= ev.len() { bail!("Bug: entryPointIndexTooBig ({} in {})", bcd.name(lm.name), bcd.name(m.name)); }
                            self.proc_link(bcd, h, &lm, ev[l.ep() as usize])
                        }
                        LinkTag::Signal => if self.old || mt_old_mesa(&lm) { [self.gf_of(h) as u16, l.ep()] } else { [h.wrapping_add(3), l.ep()] },
                        LinkTag::Variable => { let a = self.gf_of(h).wrapping_add(l.ep() as u32); [a as u16, (a >> 16) as u16] }
                        LinkTag::Type => bail!("Bug: typeLink in {}", bcd.name(m.name)),
                    }
                };
                links.push(resolved);
            }
            if all { module[k].info.resolved = true; }
            if n == 0 { continue; }
            let links: Vec<[u16; 2]> = links.iter().map(|&l| self.link_out(l)).collect();
            let h = module[k].info.gfi;
            let size = n as u32 * IMPORT_LINK;
            if module[k].link_loc == LinkLoc::Frame {
                let at = self.gf_of(h) - self.global_overhead() - size;
                for (i, l) in links.iter().enumerate() { self.long_write(at + 2 * i as u32, l[0]); self.long_write(at + 2 * i as u32 + 1, l[1]); }
            } else {
                let at = (self.codebase_of(h) & !1) - size;
                self.write_code_links(at, (ib, m.off), &links)?;
            }
        }
        Ok(())
    }

    /// LoaderCoreImplB.BindUnboundIfPossible (action bind).  None means a
    /// version mismatch was found and the caller should retry with all exports.
    fn bind_unbound_if_possible(&mut self, ib: usize, exports: &[ExportRecord], infos: &[ModuleInfo], all_exports: bool) -> Result<Option<bool>> {
        let bcd = self.inputs[ib].bcd.clone();
        let (bindings, any, wrong) = self.make_binding(&bcd, exports);
        if !wrong.is_empty() {
            if !all_exports { return Ok(None); }
            self.report_wrong_versions(&wrong);
        }
        if !any { return Ok(Some(false)); }
        let mut all_resolved = true;
        for info in infos {
            if info.resolved { continue; }
            let m = module_at(&bcd, mti_from_gfi(info.cgfi));
            let frag = bcd.links(m.links);
            let n = frag.len();
            let size = n as u32 * IMPORT_LINK;
            let gf = self.gf_of(info.gfi);
            let code = self.global_word(gf) & 1 != 0;
            let at;
            let links = if code {
                at = (self.codebase_of(info.gfi) & !1) - size;
                self.read_code_links(at, n)
            } else {
                at = gf - self.global_overhead() - size;
                (0..n).map(|i| [self.long_read(at + 2 * i as u32), self.long_read(at + 2 * i as u32 + 1)]).collect()
            };
            let mut links: Vec<[u16; 2]> = links.iter().map(|&l| self.link_in(l)).collect();
            let mut dirty = false;
            let mut module_resolved = true;
            for (k, l) in frag.iter().enumerate() {
                if bound(links[k]) || l.is_unbound() { continue; }
                let er = bindings.get(l.gfi().wrapping_sub(bcd.first_dummy()) as usize).map_or(0xFFFF, |b| b.1);
                if er != 0xFFFF && er != 0xFFFE {
                    let r = exports[er as usize].links.get(l.ep() as usize).copied().unwrap_or(NULL_PROC_LINK);
                    if r == NULL_PROC_LINK { module_resolved = false; } else { links[k] = r; dirty = true; }
                } else {
                    module_resolved = false;
                }
            }
            if module_resolved {
                self.set_resolved(info.gfi, true);
            } else {
                all_resolved = false;
            }
            if dirty {
                let links: Vec<[u16; 2]> = links.iter().map(|&l| self.link_out(l)).collect();
                if !code {
                    for (i, l) in links.iter().enumerate() { self.long_write(at + 2 * i as u32, l[0]); self.long_write(at + 2 * i as u32 + 1, l[1]); }
                } else {
                    self.write_code_links(at, (ib, m.off), &links)?;
                }
            }
        }
        Ok(Some(all_resolved))
    }

    /// MBLoaderCore.ProcessUnboundImports (the TTY warning only).
    fn process_unbound_imports(&mut self) {
        let mut warned = false;
        let mut lines = String::new();
        for info in self.modules.clone() {
            if info.is_null() || info.resolved { continue; }
            let gf = self.gf_of(info.gfi);
            if self.global_word(gf) & 1 == 0 { continue; }
            let input = self.bcds[info.index as usize].input;
            let b = &self.inputs[input].bcd;
            let m = module_at(b, mti_from_gfi(info.cgfi));
            let frag = b.links(m.links);
            let n = frag.len();
            let at = (self.codebase_of(info.gfi) & !1) - n as u32 * IMPORT_LINK;
            let links: Vec<[u16; 2]> = self.read_code_links(at, n).iter().map(|&l| self.link_in(l)).collect();
            let mut items = Vec::new();
            for (k, l) in frag.iter().enumerate() {
                if links[k] != [0, 0] && links[k] != NULL_PROC_LINK { continue; }
                if l.tag() == LinkTag::Type { continue; }
                let imp = b.imports().into_iter().find(|i| i.gfi == l.gfi());
                items.push(format!("{}[{}]", imp.map_or("Unknown".into(), |i| b.name(i.name)), l.ep()));
            }
            if items.is_empty() { continue; }
            if !warned { lines.push_str("!Warning: the following modules have code links and unbound imports:\n"); warned = true; }
            let _ = writeln!(lines, "  {}: {}", b.name(m.name), items.join(", "));
        }
        self.say(&lines);
    }

    /// MBLoadState.WriteLoadState.
    fn write_load_state(&mut self) -> Result<()> {
        if self.germ { return Ok(()); }
        let n_modules = self.modules.len() as u32;
        let n_bcds = self.bcds.len() as u32;
        let mut max_modules = n_modules + (self.ls_modules as u32).max(10);
        let mut max_bcds = n_bcds + (self.ls_bcds as u32).max(1);
        let ls_words = (8 + max_modules * 3 + max_bcds * 4) & 0xFFFF;
        let ls_pages = pages_for_words(ls_words);
        let extra = ls_pages * PAGE - ls_words;
        max_modules += (extra / 2) / 3;
        max_bcds += (extra / 2) / 4;
        let s = self.alloc_data(Base::HyperSpace, ls_pages, Dir::Up)?;
        self.segs[s].read_only = false;
        self.segs[s].boot_loaded = true;
        self.ls_seg = Some(s);
        let ls = self.long_pointer_from_seg(s);
        let mi = 8u32;
        let bi = 8 + max_modules * 3;
        let head = [LOADSTATE_VERSION, n_modules as u16, max_modules as u16, n_bcds as u16, max_bcds as u16, self.next_id, mi as u16, bi as u16];
        for (i, w) in head.iter().enumerate() { self.long_write(ls + i as u32, *w); }
        for (k, m) in self.modules.clone().iter().enumerate() {
            let a = ls + mi + 3 * k as u32;
            self.long_write(a, (m.resolved as u16) << 15 | (m.cgfi & 0x7FFF));
            self.long_write(a + 1, m.index);
            self.long_write(a + 2, m.gfi);
        }
        for (k, b) in self.bcds.clone().iter().enumerate() {
            let a = ls + bi + 4 * k as u32;
            let base = self.inputs[b.input].bcd_seg.map_or(0, |s| self.long_pointer_from_seg(s));
            self.long_write(a, (b.exports as u16) << 15 | (b.type_exported as u16) << 14 | (b.pages.wrapping_sub(1) & 0x3FFF));
            self.write_long_at(a + 1, base);
            self.long_write(a + 3, b.id);
        }
        Ok(())
    }

    // ---------------------------------------------------------------- MBUtilities

    fn find_gfi(&self, mti: u16) -> usize { (mti / Bcd::MT_WORDS) as usize }

    fn all_modules(&self) -> Vec<(usize, Module)> {
        match &self.current {
            None => self.inputs.iter().enumerate().flat_map(|(i, inp)| inp.bcd.modules().into_iter().map(move |m| (i, m))).collect(),
            Some((bi, cti, _)) => {
                let b = &self.inputs[*bi].bcd;
                let cts = b.configs();
                b.modules().into_iter().filter(|m| {
                    let mut c = m.config;
                    let mut guard = 0;
                    while c != NULL_INDEX && guard < 1000 {
                        if c == *cti { return true; }
                        c = cts.iter().find(|x| x.off == c).map_or(NULL_INDEX, |x| x.parent);
                        guard += 1;
                    }
                    false
                }).map(|m| (*bi, m)).collect()
            }
        }
    }

    fn scope_text(&self, s: &str) -> String {
        match &self.current { Some((_, _, c)) => format!("{c}[{s}]"), None => s.to_string() }
    }

    fn name_to_mt(&self, name: &str) -> Result<(usize, Module)> {
        let mut found: Option<(usize, Module)> = None;
        for (i, inp) in self.inputs.iter().enumerate() {
            for m in inp.bcd.modules() {
                if let Some((bi, cti, _)) = &self.current { if *bi != i || m.config != *cti { continue; } }
                if mt_named_instance(&m) { continue; }
                if name_bytes(&inp.bcd, m.name) == name.as_bytes() {
                    if found.is_some() { bail!("!Ambiguous name {}", self.scope_text(name)); }
                    found = Some((i, m));
                }
            }
        }
        found.ok_or_else(|| anyhow!("!Can't find module {} in .bootmesa file", self.scope_text(name)))
    }

    fn instance_to_mt(&self, module: &str, instance: &str) -> Result<(usize, Module)> {
        for (i, inp) in self.inputs.iter().enumerate() {
            let b = &inp.bcd;
            for (name, kind, index) in name_table(b) {
                if kind != 1 || name_bytes(b, name) != instance.as_bytes() { continue; }
                let m = module_at(b, index);
                if let Some((bi, cti, _)) = &self.current { if *bi != i || m.config != *cti { continue; } }
                if name_bytes(b, m.name) == module.as_bytes() { return Ok((i, m)); }
            }
        }
        bail!("!Can't find module instance {} in .bootmesa file", self.scope_text(&format!("{instance}.{module}")))
    }

    fn name_to_fp(&self, name: &str) -> Result<(usize, FramePack)> {
        for (i, inp) in self.inputs.iter().enumerate() {
            if let Some(fp) = inp.bcd.frame_packs().into_iter().find(|f| name_bytes(&inp.bcd, f.name) == name.as_bytes()) { return Ok((i, fp)); }
        }
        bail!("!Can't find frame pack {} in .bootmesa file", self.scope_text(name))
    }

    fn name_to_sp(&self, name: &str) -> Result<(usize, Space, usize)> {
        for (i, inp) in self.inputs.iter().enumerate() {
            for sp in inp.bcd.spaces() {
                if let Some(k) = sp.spaces.iter().position(|s| name_bytes(&inp.bcd, s.0) == name.as_bytes()) { return Ok((i, sp, k)); }
            }
        }
        bail!("!Can't find code pack {} in .bootmesa file", self.scope_text(name))
    }

    fn name_to_ct(&self, name: &str) -> Result<usize> {
        for (i, inp) in self.inputs.iter().enumerate() {
            let b = &inp.bcd;
            if b.n_configs() == 0 {
                if name_bytes(b, module_at(b, 0).name) == name.as_bytes() { return Ok(i); }
            } else if b.configs().iter().any(|c| name_bytes(b, c.name) == name.as_bytes()) {
                return Ok(i);
            }
        }
        bail!("!Can't find configuration {} in .bootmesa file", self.scope_text(name))
    }

    fn set_config(&mut self, name: &str) {
        for (i, inp) in self.inputs.iter().enumerate() {
            if let Some(c) = inp.bcd.configs().into_iter().find(|c| name_bytes(&inp.bcd, c.name) == name.as_bytes()) {
                self.current = Some((i, c.off, name.to_string()));
                return;
            }
        }
    }

    // ---------------------------------------------------------------- MBParse enumerations

    /// MBParse.DoModules: plain names, instances, configurations and CODE lists.
    fn do_modules(&mut self, items: &[Item], f: &mut dyn FnMut(&mut MakeBoot, usize, &Module) -> Result<()>) -> Result<()> {
        for it in items {
            match it {
                Item::Name(n) if n == "ALL" => {
                    for (b, m) in self.all_modules() { f(self, b, &m)?; }
                }
                Item::Name(n) => { let (b, m) = self.name_to_mt(n)?; f(self, b, &m)?; }
                Item::Dot(module, inst) => { let (b, m) = self.instance_to_mt(module, inst)?; f(self, b, &m)?; }
                Item::Config(name, list) => {
                    self.set_config(name);
                    let r = self.do_modules(list, f);
                    self.current = None;
                    r?;
                }
                Item::Code(list) => self.do_modules(list, f)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn enumerate_code(&mut self, t: ListType, f: &mut dyn FnMut(&mut MakeBoot, usize, &Module) -> Result<()>) -> Result<()> {
        let items = self.lists[list_index(t)].clone();
        self.do_modules(&items, &mut |s, b, m| if mt_packageable(m) { f(s, b, m) } else { Ok(()) })
    }

    fn enumerate_global_frames(&mut self, t: ListType, f: &mut dyn FnMut(&mut MakeBoot, usize, &Module) -> Result<()>) -> Result<()> {
        for it in self.lists[list_index(t)].clone() {
            if let Item::GlobalFrame(list) = it {
                self.do_modules(&list, &mut |s, b, m| if mt_packageable(m) { f(s, b, m) } else { Ok(()) })?;
            }
        }
        Ok(())
    }

    fn enumerate_frame_packs(&mut self, t: ListType, f: &mut dyn FnMut(&mut MakeBoot, usize, &FramePack) -> Result<()>) -> Result<()> {
        for it in self.lists[list_index(t)].clone() {
            if let Item::Frame(names) = it {
                for n in names {
                    if n == "ALL" {
                        for i in 0..self.inputs.len() { for fp in self.inputs[i].bcd.frame_packs() { f(self, i, &fp)?; } }
                        return Ok(());
                    }
                    let (b, fp) = self.name_to_fp(&n)?;
                    f(self, b, &fp)?;
                }
            }
        }
        Ok(())
    }

    fn enumerate_spaces(&mut self, t: ListType, f: &mut dyn FnMut(&mut MakeBoot, usize, &Space, usize) -> Result<()>) -> Result<()> {
        for it in self.lists[list_index(t)].clone() {
            if let Item::Space(names) = it {
                for n in names {
                    if n == "ALL" {
                        for i in 0..self.inputs.len() {
                            for sp in self.inputs[i].bcd.spaces() { for k in 0..sp.spaces.len() { f(self, i, &sp, k)?; } }
                        }
                        return Ok(());
                    }
                    let (b, sp, k) = self.name_to_sp(&n)?;
                    f(self, b, &sp, k)?;
                }
            }
        }
        Ok(())
    }

    fn enumerate_bcds(&mut self, t: ListType, f: &mut dyn FnMut(&mut MakeBoot, usize) -> Result<()>) -> Result<()> {
        for it in self.lists[list_index(t)].clone() {
            if let Item::Bcd(names) = it {
                for n in names {
                    if n == "ALL" {
                        for i in 0..self.inputs.len() { f(self, i)?; }
                        return Ok(());
                    }
                    let b = self.name_to_ct(&n)?;
                    f(self, b)?;
                }
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------- start trap, GFT

    fn turn_off_start_trap(&mut self) -> Result<()> {
        let proc = self.start_control_link()?;
        let nt = self.no_trap.clone();
        self.do_modules(&nt, &mut |s, b, m| {
            let gf = s.inputs[b].mt[s.find_gfi(m.off)].frame;
            let h = s.gfth_from_gf(gf);
            let cb = s.codebase_of(h) & !1;
            s.write_codebase(h, cb);
            Ok(())
        })?;
        self.write(SD + 2 * S_BOOT, proc[0]);
        self.write(SD + 2 * S_BOOT + 1, proc[1]);
        Ok(())
    }

    fn start_control_link(&mut self) -> Result<[u16; 2]> {
        let (config, module) = self.wart.clone().ok_or_else(|| anyhow!("MakeBoot Error: no WART module in the parameter files"))?;
        if let Some(c) = config { self.set_config(&c); }
        let r = self.name_to_mt(&module);
        self.current = None;
        let (b, m) = r?;
        let start = self.inputs[b].mt[self.find_gfi(m.off)].frame;
        let pc = self.inputs[b].bcd.entries(m.entries).first().copied().unwrap_or(0);
        if self.old {
            // the GlobalWord's started bit; the link names the frame itself.
            let gw = self.long_read(start - 3);
            self.long_write(start - 3, gw | OLD_GW_STARTED);
            return Ok([(start - self.mds_base * PAGE) as u16 | 1, pc]);
        }
        let fw = self.long_read(start - 2);
        let proc = [self.gfth_from_gf(start).wrapping_add(3), pc];
        self.long_write(start - 2, fw | 1 << 4);
        Ok(proc)
    }

    fn write_gft(&mut self) {
        let base = self.gft_base * PAGE;
        if self.germ {
            for i in 0..64usize { for j in 0..4 { let v = self.gft[i][j]; self.long_write(base + 4 * i as u32 + j as u32, v); } }
        } else {
            let at = base + PAGE;
            for k in 0..self.n_gfts as usize {
                let e = self.gft.get(RESERVED_FIRST as usize + k).copied().unwrap_or([0; 4]);
                for j in 0..4 { self.long_write(at + 4 * k as u32 + j as u32, e[j]); }
            }
        }
    }

    fn write_gft_info(&mut self) {
        let last = self.lastgfti as u32 * GFT_ITEM as u32;
        self.sd_write_long(S_EMPTY_GFT_HANDLE, last);
        let l = self.local_frame_pages;
        self.sd_write_long(S_LOCAL_FRAME_PAGES, l);
        let n = self.n_gfts as u32;
        self.sd_write_long(S_GFT_SIZE, n);
    }

    // ---------------------------------------------------------------- MBScript

    fn add_to_bit_tables(&mut self, s: usize) {
        let g = &self.segs[s];
        for i in g.base..g.base + g.pages {
            let i = i as usize;
            self.read_only_table[i] = g.read_only;
            self.in_table[i] = g.boot_loaded;
            self.res_desc_table[i] = g.state == SuState::ResDesc;
            self.resident_table[i] = g.state == SuState::Resident;
        }
    }

    fn mark(table: &mut [bool], first: u32, count: u32) {
        for i in first..first + count { if let Some(t) = table.get_mut(i as usize) { *t = true; } }
    }

    fn seg_for_base(&self, sorted: &[usize], page: u32) -> Result<usize> {
        sorted.iter().copied().find(|&s| page >= self.segs[s].base && page < self.segs[s].base + self.segs[s].pages)
            .ok_or_else(|| anyhow!("MakeBoot Error: no segment holds page {page:#o}"))
    }

    fn seg_for_space(&self, sorted: &[usize], b: usize, sp: u16) -> Result<usize> {
        sorted.iter().copied().find(|&s| matches!(self.segs[s].kind, Kind::Code { bcd, sph: Some(x), .. } if bcd == b && x == sp))
            .ok_or_else(|| anyhow!("MakeBoot Error: code pack has no code segment"))
    }

    fn frame_seg(&self, sorted: &[usize], b: usize, m: &Module) -> Result<usize> {
        let frame = self.inputs[b].mt[self.find_gfi(m.off)].frame;
        // VirtualGlobalFrame[frame].extra.alloced is never set by MakeBoot.
        self.seg_for_base(sorted, frame / PAGE)
    }

    /// The GFT page that holds a module's entry (none before Mesa 14: the frame's own page).
    fn gfi_page(&self, b: usize, m: &Module) -> u32 {
        if self.old { return self.inputs[b].mt[self.find_gfi(m.off)].frame / PAGE; }
        let h = self.inputs[b].mt[self.find_gfi(m.off)].gfth;
        self.gft_base + h as u32 / PAGE
    }

    fn classify_pages(&mut self, sorted: &[usize]) -> Result<()> {
        use ListType::*;
        let code_seg = |s: &MakeBoot, b: usize, m: &Module| s.inputs[b].mt[s.find_gfi(m.off)].code;
        // IN
        self.enumerate_code(In, &mut |s, b, m| {
            if let Some(c) = code_seg(s, b, m) { s.segs[c].boot_loaded = true; let (x, y) = (s.segs[c].base, s.segs[c].pages); Self::mark(&mut s.in_table, x, y); }
            Ok(())
        })?;
        self.enumerate_spaces(In, &mut |s, b, sp, k| {
            let c = s.seg_for_space(sorted, b, sp.off)?;
            let base = s.segs[c].base + sp.spaces[k].2 as u32;
            Self::mark(&mut s.in_table, base, sp.spaces[k].3 as u32);
            Ok(())
        })?;
        self.enumerate_frame_packs(In, &mut |s, b, fp| {
            let m = module_at(&s.inputs[b].bcd, fp.modules[0]);
            let g = s.frame_seg(sorted, b, &m)?;
            let (x, y) = (s.segs[g].base, s.segs[g].pages);
            Self::mark(&mut s.in_table, x, y);
            Ok(())
        })?;
        self.enumerate_global_frames(In, &mut |s, b, m| {
            let g = s.frame_seg(sorted, b, m)?;
            let (x, y) = (s.segs[g].base, s.segs[g].pages);
            Self::mark(&mut s.in_table, x, y);
            Ok(())
        })?;
        self.enumerate_bcds(In, &mut |s, b| {
            if let Some(g) = s.inputs[b].bcd_seg { s.segs[g].boot_loaded = true; let (x, y) = (s.segs[g].base, s.segs[g].pages); Self::mark(&mut s.in_table, x, y); }
            Ok(())
        })?;
        // RESIDENTDESCRIPTOR
        self.enumerate_code(ResDesc, &mut |s, b, m| {
            if let Some(c) = code_seg(s, b, m) { s.segs[c].state = SuState::ResDesc; let (x, y) = (s.segs[c].base, s.segs[c].pages); Self::mark(&mut s.res_desc_table, x, y); }
            Ok(())
        })?;
        self.enumerate_spaces(ResDesc, &mut |s, b, sp, k| {
            let c = s.seg_for_space(sorted, b, sp.off)?;
            let base = s.segs[c].base + sp.spaces[k].2 as u32;
            Self::mark(&mut s.res_desc_table, base, sp.spaces[k].3 as u32);
            Ok(())
        })?;
        self.enumerate_frame_packs(ResDesc, &mut |s, b, fp| {
            let m = module_at(&s.inputs[b].bcd, fp.modules[0]);
            let g = s.frame_seg(sorted, b, &m)?;
            let (x, y) = (s.segs[g].base, s.segs[g].pages);
            Self::mark(&mut s.res_desc_table, x, y);
            Ok(())
        })?;
        self.enumerate_global_frames(ResDesc, &mut |s, b, m| {
            let g = s.frame_seg(sorted, b, m)?;
            let (x, y) = (s.segs[g].base, s.segs[g].pages);
            Self::mark(&mut s.res_desc_table, x, y);
            Ok(())
        })?;
        self.enumerate_bcds(ResDesc, &mut |s, b| {
            if let Some(g) = s.inputs[b].bcd_seg { s.segs[g].state = SuState::ResDesc; let (x, y) = (s.segs[g].base, s.segs[g].pages); Self::mark(&mut s.res_desc_table, x, y); }
            Ok(())
        })?;
        // RESIDENT
        self.enumerate_code(Resident, &mut |s, b, m| {
            if let Some(c) = code_seg(s, b, m) {
                s.segs[c].state = SuState::Resident;
                s.segs[c].boot_loaded = true;
                let (x, y) = (s.segs[c].base, s.segs[c].pages);
                Self::mark(&mut s.resident_table, x, y);
                Self::mark(&mut s.in_table, x, y);
            }
            Ok(())
        })?;
        self.enumerate_spaces(Resident, &mut |s, b, sp, k| {
            let c = s.seg_for_space(sorted, b, sp.off)?;
            let base = s.segs[c].base + sp.spaces[k].2 as u32;
            Self::mark(&mut s.resident_table, base, sp.spaces[k].3 as u32);
            Self::mark(&mut s.in_table, base, sp.spaces[k].3 as u32);
            Ok(())
        })?;
        let resident_frame = |s: &mut MakeBoot, b: usize, m: &Module| -> Result<()> {
            let g = s.frame_seg(sorted, b, m)?;
            let p = s.gfi_page(b, m);
            let (x, y) = (s.segs[g].base, s.segs[g].pages);
            Self::mark(&mut s.resident_table, x, y);
            Self::mark(&mut s.in_table, x, y);
            Self::mark(&mut s.resident_table, p, 1);
            Self::mark(&mut s.in_table, p, 1);
            Ok(())
        };
        self.enumerate_frame_packs(Resident, &mut |s, b, fp| {
            let mods: Vec<Module> = fp.modules.iter().map(|&mti| module_at(&s.inputs[b].bcd, mti)).collect();
            resident_frame(s, b, &mods[0])?;
            for m in &mods[1..] {
                let p = s.gfi_page(b, m);
                Self::mark(&mut s.resident_table, p, 1);
                Self::mark(&mut s.in_table, p, 1);
            }
            Ok(())
        })?;
        self.enumerate_global_frames(Resident, &mut |s, b, m| resident_frame(s, b, m))?;
        self.enumerate_bcds(Resident, &mut |s, b| {
            if let Some(g) = s.inputs[b].bcd_seg {
                s.segs[g].state = SuState::Resident;
                s.segs[g].boot_loaded = true;
                let (x, y) = (s.segs[g].base, s.segs[g].pages);
                Self::mark(&mut s.resident_table, x, y);
                Self::mark(&mut s.in_table, x, y);
            }
            Ok(())
        })?;
        Ok(())
    }

    fn page_state(&self, i: u32) -> [bool; 6] {
        let mds = self.mds_base;
        let u = i as usize;
        [self.busy[u], self.resident_table[u], self.in_table[u], self.read_only_table[u], (mds..=mds + 255).contains(&i), i <= 255]
    }

    fn append_words(&mut self, w: &[u16]) -> Result<()> {
        if self.script_index + w.len() > (self.table_pages * PAGE) as usize || w.is_empty() { bail!("MakeBoot Error: start list overflow"); }
        self.script[self.script_index..self.script_index + w.len()].copy_from_slice(w);
        self.script_index += w.len();
        Ok(())
    }

    fn su_entry(read_only: bool, state: SuState, pages: u32) -> [u16; 6] {
        [1 << 14 | (read_only as u16) << 2 | state as u16, 0, 0, 0, pages as u16, (pages >> 16) as u16]
    }

    fn make_script(&mut self) -> Result<()> {
        let gft_base = self.gft_base + if self.germ { 0 } else { 1 };
        let segs = self.sort_segs();
        for &s in &segs { self.add_to_bit_tables(s); }
        let mut gft_seg = None;
        let mut gft_end = 0;
        for &s in &segs {
            if self.segs[s].base != gft_base { continue; }
            gft_seg = Some(s);
            gft_end = gft_base + self.segs[s].pages;
            break;
        }
        self.classify_pages(&segs)?;
        if self.germ { return Ok(()); }
        self.set_reserved(false);
        let last = self.last_vm_page;
        let mut state = self.page_state(0);
        state[5] = true;
        let mut n_spaces: u32 = 0;
        let mut i = 1u32;
        while i <= last {
            if i == gft_base {
                n_spaces += 1 + (gft_end - gft_base);
                i = gft_end;
                state = self.page_state(i);
            }
            let ns = self.page_state(i);
            if ns != state { state = ns; n_spaces += 1; }
            i += 1;
        }
        n_spaces += 1;
        let mut nwords: u32 = 0;
        for &s in &segs {
            nwords += match &self.segs[s].kind {
                Kind::Code { bcd, sph: Some(sp), .. } => {
                    let n = self.inputs[*bcd].bcd.spaces().into_iter().find(|x| x.off == *sp).map_or(1, |x| x.spaces.len());
                    n as u32 * SU_ENTRY as u32
                }
                Kind::Data if Some(s) == gft_seg => (gft_end - gft_base) * SU_ENTRY as u32,
                _ => SU_ENTRY as u32,
            };
        }
        nwords += STARTLIST_HEADER as u32 + 64 + n_spaces * SPACE_ENTRY as u32 + STOP_ENTRY as u32;
        nwords &= 0xFFFF;
        self.table_pages += pages_for_words(nwords);
        self.script = vec![0; (self.table_pages * PAGE) as usize];
        self.set_reserved(true);
        let ts = self.alloc_data(Base::HyperSpace, self.table_pages, Dir::Up)?;
        self.segs[ts].boot_loaded = true;
        self.segs[ts].read_only = false;
        self.segs[ts].state = SuState::Swappable;
        self.add_to_bit_tables(ts);
        self.table_seg = Some(ts);
        self.set_reserved(false);
        let table = self.long_pointer_from_seg(ts);
        self.header[1] = table as u16;
        self.header[2] = (table >> 16) as u16;
        let segs = self.sort_segs();
        for &s in &segs { self.enter_segment(s, gft_seg, gft_base, gft_end)?; }
        let start_space_index = self.script_index;
        let mut state = self.page_state(0);
        state[5] = true;
        let mut start = 0u32;
        let mut su_index = STARTLIST_HEADER;
        let mut spaces = 0u32;
        let last = self.last_vm_page;
        let mut i = 1u32;
        while i <= last {
            let in_mds = (self.mds_base..=self.mds_base + 255).contains(&i);
            let in_first = i <= 255;
            if i == gft_base {
                self.add_space(state, start, i - 1, &mut su_index, start_space_index, &mut spaces)?;
                start = i;
                for j in gft_base + 1..=gft_end {
                    let u = (j - 1) as usize;
                    let st = [true, self.resident_table[u], true, self.read_only_table[u], in_mds, in_first];
                    self.add_space(st, start, j - 1, &mut su_index, start_space_index, &mut spaces)?;
                    start = j;
                }
                i = gft_end;
                state = self.page_state(i);
            }
            let ns = self.page_state(i);
            if ns != state {
                self.add_space(state, start, i - 1, &mut su_index, start_space_index, &mut spaces)?;
                start = i;
                state = ns;
            }
            i += 1;
        }
        self.add_space(state, start, last, &mut su_index, start_space_index, &mut spaces)?;
        self.append_words(&[2 << 14])?;
        let last_booted = self.calculate_backing_pages(start_space_index, spaces);
        let ls = self.ls_seg.map_or(0, |s| self.segs[s].index);
        let h = &mut self.header;
        h[0] = STARTLIST_VERSION;
        h[3] = ls;
        h[4] = self.n_processes;
        h[5] = self.mds_base as u16;
        h[6] = (self.mds_base >> 16) as u16;
        h[7] = self.pda_pages as u16;
        h[8] = (self.pda_pages >> 16) as u16;
        h[9] = self.last_vm_page as u16;
        h[10] = (self.last_vm_page >> 16) as u16;
        h[11] = last_booted as u16;
        h[12] = (last_booted >> 16) as u16;
        h[13] = self.sv_size;
        h[14] = self.build_time as u16;
        h[15] = (self.build_time >> 16) as u16;
        let exp = self.build_time.wrapping_add(SECONDS_IN_YEAR);
        h[16] = exp as u16;
        h[17] = (exp >> 16) as u16;
        h[18..26].copy_from_slice(&self.sv_counts);
        h[26..42].copy_from_slice(&self.switches);
        let hdr = self.header.clone();
        self.script[..STARTLIST_HEADER].copy_from_slice(&hdr);
        let (tail, end) = &self.like_table;
        for k in self.script_index.max(*end)..self.script.len().min(tail.len()) { self.script[k] = tail[k]; }
        for k in 0..(self.table_pages * PAGE) as usize { let v = self.script[k]; self.long_write(table + k as u32, v); }
        Ok(())
    }

    fn enter_segment(&mut self, s: usize, gft_seg: Option<usize>, gft_base: u32, gft_end: u32) -> Result<()> {
        let idx = self.script_index as u16;
        let seg = self.segs[s].clone();
        match &seg.kind {
            Kind::Data if Some(s) == gft_seg => {
                self.segs[s].index = idx;
                for i in gft_base..gft_end {
                    let st = if self.resident_table[i as usize] { SuState::Resident } else if self.res_desc_table[i as usize] { SuState::ResDesc } else { SuState::Swappable };
                    self.append_words(&Self::su_entry(false, st, 1))?;
                }
            }
            Kind::Code { bcd, sph: Some(sp), .. } => {
                let space = self.inputs[*bcd].bcd.spaces().into_iter().find(|x| x.off == *sp).unwrap();
                self.segs[s].boot_loaded = false;
                for (k, &(_, _, off, pages)) in space.spaces.iter().enumerate() {
                    let base = (seg.base + off as u32) as usize;
                    let st = if self.resident_table[base] { SuState::Resident } else if self.res_desc_table[base] { SuState::ResDesc } else { SuState::Swappable };
                    if self.resident_table[base] || self.in_table[base] { self.segs[s].boot_loaded = true; }
                    let mut e = Self::su_entry(seg.read_only, st, pages as u32);
                    e[2] = off;
                    if k == 0 { self.segs[s].index = idx; }
                    self.append_words(&e)?;
                }
            }
            _ => {
                let b = seg.base as usize;
                let st = if seg.state == SuState::Resident { SuState::Resident }
                    else if self.resident_table[b] { SuState::Resident }
                    else if self.res_desc_table[b] { SuState::ResDesc } else { SuState::Swappable };
                if !seg.boot_loaded { self.segs[s].boot_loaded = self.resident_table[b] || self.in_table[b]; }
                self.segs[s].index = idx;
                self.append_words(&Self::su_entry(seg.read_only, st, seg.pages))?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_space(&mut self, state: [bool; 6], start: u32, end: u32, su_index: &mut usize, start_space: usize, n_spaces: &mut u32) -> Result<()> {
        let pages = end - start + 1;
        let space = self.script_index;
        *n_spaces += 1;
        let (mut empty_garbage, mut garbage) = self.reserved_words;
        // the like boot's own words, where its entry here describes the same space
        let like = &self.like_table.0;
        if like.len() >= space + SPACE_ENTRY && like[space] >> 14 == 0 && like[space + 2] as u32 == pages & 0xFFFF && like[space + 4] as u32 == start & 0xFFFF {
            let w = [like[space + 8], like[space + 9]];
            empty_garbage = w;
            garbage = w;
        }
        if !state[0] {
            let mut e = [0u16; SPACE_ENTRY];
            e[2] = pages as u16; e[3] = (pages >> 16) as u16; e[4] = start as u16; e[5] = (start >> 16) as u16;
            e[8..10].copy_from_slice(&empty_garbage);
            return self.append_words(&e);
        }
        let resident = self.resident_table[start as usize];
        let mut e = [0u16; SPACE_ENTRY];
        e[0] = (state[3] as u16) << 13 | ((state[1] || state[2]) as u16) << 1 | (!state[1]) as u16;
        e[2] = pages as u16; e[3] = (pages >> 16) as u16; e[4] = start as u16; e[5] = (start >> 16) as u16;
        e[8..10].copy_from_slice(&garbage);
        self.append_words(&e)?;
        let (mut any_rd, mut any_ro, mut all_rd, mut all_ro) = (false, false, true, true);
        for i in start..=end {
            let u = i as usize;
            any_rd |= self.res_desc_table[u];
            all_rd &= self.res_desc_table[u];
            any_ro |= self.read_only_table[u];
            all_ro &= self.read_only_table[u];
        }
        let mut offset: u32 = 0;
        let mut single = true;
        loop {
            if *su_index + SU_ENTRY > self.script.len() { bail!("MakeBoot Error: start list overflow"); }
            self.script[*su_index + 1] = space as u16;
            self.script[*su_index + 2] = offset as u16;
            self.script[*su_index + 3] = (offset >> 16) as u16;
            offset += long(self.script[*su_index + 4], self.script[*su_index + 5]);
            if *su_index >= start_space { self.say("start list: swap unit overflow\n"); }
            if offset >= pages { break; }
            *su_index += SU_ENTRY;
            single = false;
        }
        self.script[space + 1] = if !single {
            let b = |v: bool, n: u32| (v as u16) << (15 - n);
            2 << 14 | b(any_ro, 2) | b(resident, 3) | b(any_rd, 4) | b(!resident, 5) | b(all_ro, 6) | b(resident, 7) | b(all_rd, 8) | (!resident) as u16
        } else {
            1 << 14 | (*su_index as u16 & 0x3FFF)
        };
        *su_index += SU_ENTRY;
        Ok(())
    }

    fn calculate_backing_pages(&mut self, start_space: usize, n_spaces: u32) -> u32 {
        let mut last_booted = 0u32;
        let mut n_boot: u32 = 0;
        let mut at = start_space;
        for _ in 0..n_spaces {
            let e = &self.script[at..at + SPACE_ENTRY];
            let class = e[1] >> 14;
            let boot_loaded = e[0] & 2 != 0;
            if class != 0 && boot_loaded {
                let pages = long(e[2], e[3]);
                let nfp = memory_size_to_file_size(n_boot);
                last_booted = long(e[4], e[5]) + pages - 1;
                if e[0] & 1 != 0 && nfp + pages == memory_size_to_file_size(n_boot + pages) {
                    // Mesa 14 does not write the GFT's first page, which it counts as boot loaded
                    let b = if self.germ || self.old { nfp } else { nfp - 1 };
                    self.script[at + 6] = b as u16;
                    self.script[at + 7] = (b >> 16) as u16;
                }
                n_boot += pages;
            }
            at += SPACE_ENTRY;
        }
        if !self.germ && !self.old { n_boot = n_boot.wrapping_sub(1); }
        let mut n_file = memory_size_to_file_size(n_boot);
        self.last_boot_loaded_file_page = n_file;
        self.n_boot_pages = n_boot;
        if !self.utility_pilot {
            // before Mesa 14 a boot-loaded BCD that missed the backing run keeps none
            let bcds: Vec<u32> = self.segs.iter().filter(|g| !g.freed && matches!(g.kind, Kind::File { .. })).map(|g| g.base).collect();
            let mut at = start_space;
            for _ in 0..n_spaces {
                let (vm, pages) = (long(self.script[at + 4], self.script[at + 5]), long(self.script[at + 2], self.script[at + 3]));
                let skip = self.old && self.script[at] & 2 != 0 && bcds.iter().any(|&b| b >= vm && b < vm + pages);
                if !skip && self.script[at] & 1 != 0 && long(self.script[at + 6], self.script[at + 7]) == 0 {
                    self.script[at + 6] = n_file as u16;
                    self.script[at + 7] = (n_file >> 16) as u16;
                    n_file += long(self.script[at + 2], self.script[at + 3]);
                }
                at += SPACE_ENTRY;
            }
        }
        self.n_file_pages = n_file;
        last_booted
    }

    // ---------------------------------------------------------------- MBOutput

    /// The words of a code segment's pages as written: the BCD file's pages
    /// with the code links substituted (WriteCodeWords).
    fn code_words(&self, s: usize) -> Vec<u16> {
        let seg = &self.segs[s];
        let Kind::Code { bcd, file_base, file, pieces, .. } = &seg.kind else { return Vec::new() };
        let file = match file { Some(k) => &self.code_files[*k].1, None => &self.inputs[*bcd].file };
        let start = (*file_base as usize).saturating_sub(1) * PAGE as usize;
        let n = (seg.pages * PAGE) as usize;
        let mut w: Vec<u16> = (0..n).map(|k| file.get(start + k).copied().unwrap_or(0)).collect();
        for p in pieces {
            if let Piece::Link { offset, key } = p {
                if let Some(l) = self.links.get(key) {
                    for (i, v) in l.iter().enumerate() {
                        let a = *offset as usize + 2 * i;
                        if a + 1 < w.len() { w[a] = v[0]; w[a + 1] = v[1]; }
                    }
                }
            }
        }
        w
    }

    fn file_seg_words(&self, s: usize) -> Vec<u16> {
        let seg = &self.segs[s];
        let Kind::File { bcd } = seg.kind else { return Vec::new() };
        let file = &self.inputs[bcd].file;
        (0..(seg.pages * PAGE) as usize).map(|k| file.get(k).copied().unwrap_or(0)).collect()
    }

    fn page_words(&self, page: u32) -> Vec<u16> {
        self.mem.get(&page).cloned().unwrap_or_else(|| vec![0; PAGE as usize])
    }

    fn write_boot_file(&self) -> Vec<u16> {
        let mut w = BootWriter::new(self);
        let segs = self.sort_segs();
        let real_gft_base = self.gft_base + if self.germ { 0 } else { 1 };
        let sl = &self.script;
        for &s in &segs {
            let seg = &self.segs[s];
            if !seg.boot_loaded { continue; }
            let flags = if seg.read_only { FLAGS_READONLY } else { FLAGS_CLEAN };
            match &seg.kind {
                Kind::Data => {
                    if seg.base != self.gft_base || self.germ {
                        for page in seg.base..seg.base + seg.pages { w.enter_page(page, flags); w.put_page(&self.page_words(page)); }
                    }
                }
                Kind::Code { bcd, sph, .. } => {
                    let words = self.code_words(s);
                    let units = match sph { None => 1, Some(sp) => self.inputs[*bcd].bcd.spaces().into_iter().find(|x| x.off == *sp).map_or(1, |x| x.spaces.len()) };
                    let mut index = seg.index as usize;
                    let mut page = seg.base;
                    let mut offset = 0usize;
                    for _ in 0..units {
                        let su_pages = long(sl[index + 4], sl[index + 5]);
                        let parent = sl[index + 1] as usize;
                        for _ in 0..su_pages {
                            if sl[parent] & 2 != 0 {
                                w.enter_page(page, flags);
                                w.put_page(&words[offset..(offset + PAGE as usize).min(words.len())]);
                            }
                            page += 1;
                            offset += PAGE as usize;
                        }
                        index += SU_ENTRY;
                    }
                }
                Kind::File { .. } => {
                    let words = self.file_seg_words(s);
                    for (k, page) in (seg.base..seg.base + seg.pages).enumerate() {
                        w.enter_page(page, flags);
                        w.put_page(&words[k * PAGE as usize..(k + 1) * PAGE as usize]);
                    }
                }
            }
        }
        w.finish_trailer();
        if !self.utility_pilot {
            for &s in &segs {
                let seg = &self.segs[s];
                let index = seg.index as usize;
                let info_state = sl[index] & 3;
                let parent = sl[index + 1] as usize;
                let backing = long(sl[parent + 6], sl[parent + 7]);
                match &seg.kind {
                    Kind::Data => {
                        if info_state != SuState::Resident as u16 && backing >= self.last_boot_loaded_file_page && seg.base != real_gft_base {
                            for page in seg.base..seg.base + seg.pages { w.put_page(&self.page_words(page)); }
                        }
                    }
                    Kind::Code { bcd, sph, .. } => {
                        let words = self.code_words(s);
                        let units = match sph { None => 1, Some(sp) => self.inputs[*bcd].bcd.spaces().into_iter().find(|x| x.off == *sp).map_or(1, |x| x.spaces.len()) };
                        let mut index = index;
                        let mut offset = 0usize;
                        for _ in 0..units {
                            let su_pages = long(sl[index + 4], sl[index + 5]) as usize;
                            let parent = sl[index + 1] as usize;
                            if sl[index] & 3 != SuState::Resident as u16 && long(sl[parent + 6], sl[parent + 7]) >= self.last_boot_loaded_file_page {
                                for k in 0..su_pages {
                                    let a = offset + k * PAGE as usize;
                                    w.put_page(&words[a.min(words.len())..(a + PAGE as usize).min(words.len())]);
                                }
                            }
                            offset += su_pages * PAGE as usize;
                            index += SU_ENTRY;
                        }
                    }
                    Kind::File { .. } => {
                        if info_state != SuState::Resident as u16 && backing >= self.last_boot_loaded_file_page {
                            let words = self.file_seg_words(s);
                            for k in 0..seg.pages as usize { w.put_page(&words[k * PAGE as usize..(k + 1) * PAGE as usize]); }
                        }
                    }
                }
            }
        }
        let mut out = w.out;
        let need = (self.n_file_pages * PAGE) as usize;
        if out.len() < need { out.resize(need, 0); }
        out[..PAGE as usize].copy_from_slice(&w.header);
        out
    }

    /// MBOutput.WriteGermFile.
    fn write_germ_file(&mut self) -> Vec<u16> {
        let segs = self.sort_segs();
        let mut pages: u32 = 0;
        for &s in &segs {
            match self.segs[s].kind { Kind::Data if Some(s) != self.ls_seg => pages += self.segs[s].pages, Kind::Code { .. } => pages += self.segs[s].pages, _ => {} }
        }
        self.write(SD + 2 * S_GERM_COUNT, pages as u16);
        let mut out: Vec<u16> = Vec::new();
        let put_data = |mb: &MakeBoot, s: usize, out: &mut Vec<u16>| { for p in mb.segs[s].base..mb.segs[s].base + mb.segs[s].pages { out.extend(mb.page_words(p)); } };
        if let Some(&last) = segs.last() { if self.segs[last].is_data() && Some(last) != self.ls_seg { put_data(self, last, &mut out); } }
        for &s in &segs[..segs.len().saturating_sub(1)] {
            match self.segs[s].kind {
                Kind::Data if Some(s) != self.ls_seg => put_data(self, s, &mut out),
                Kind::Code { .. } => out.extend(self.code_words(s)),
                _ => {}
            }
        }
        // SetGermChecksum: make the ones-complement checksum of the file zero.
        let off = (SD + 2 * S_GERM_CHECKSUM) as usize;
        if off < out.len() {
            let cs = checksum(&out);
            let old = out[off];
            let len = out.len() as i64;
            out[off] = ones_add(left_cycle(ones_sub(0, cs), off as i64 - len), old);
        }
        self.n_file_pages = (out.len() / PAGE as usize) as u32;
        out
    }
}

fn bound(l: [u16; 2]) -> bool {
    l != [3, 0] && l != [0, 0] && l != NULL_PROC_LINK && l != NULL_SIGNAL_LINK && l != NULL_VARIABLE_LINK
}

/// MBLoadedMemImpl.AddLinksToSeg.
fn add_links_to_seg(pieces: &mut Vec<Piece>, offset: u32, key: (usize, u16), link_words: u32) -> Result<()> {
    for k in 0..pieces.len() {
        match pieces[k].clone() {
            Piece::Code { offset: po, length } => {
                if po < offset {
                    let end = po + length;
                    if end > offset {
                        let first = offset - po;
                        let new_off = offset + link_words;
                        let new_len = length.checked_sub(first + link_words).ok_or_else(|| anyhow!("Bug in MBLoader"))?;
                        pieces[k] = Piece::Code { offset: po, length: first };
                        pieces.insert(k + 1, Piece::Link { offset, key });
                        pieces.insert(k + 2, Piece::Code { offset: new_off, length: new_len });
                        return Ok(());
                    }
                } else if po == offset {
                    let new_len = length.checked_sub(link_words).ok_or_else(|| anyhow!("Bug in MBLoader"))?;
                    pieces[k] = Piece::Code { offset: po + link_words, length: new_len };
                    pieces.insert(k, Piece::Link { offset, key });
                    return Ok(());
                } else {
                    bail!("Bug in MBLoader");
                }
            }
            Piece::Link { offset: po, .. } => if po == offset { return Ok(()); },
        }
    }
    bail!("Bug in MBLoader")
}

/// The Mesa heap sorts (SiftUp / Exchange): not stable, so the order of
/// equal elements is the original's.
fn heap_sort_by<T: Clone>(v: &mut [T], less: impl Fn(&T, &T) -> bool) {
    let n = v.len();
    let sift = |v: &mut [T], low: usize, high: usize| {
        let mut k = low;
        loop {
            let k2 = k * 2;
            if k2 > high { break; }
            let son = if k2 + 1 > high || less(&v[k2], &v[k2 - 1]) { k2 } else { k2 + 1 };
            if less(&v[son - 1], &v[k - 1]) { break; }
            v.swap(son - 1, k - 1);
            k = son;
        }
    };
    for i in (1..=n / 2).rev() { sift(v, i, n); }
    for i in (1..n).rev() {
        v.swap(0, i);
        sift(v, 1, i);
    }
}

/// LoaderCoreImplB.MergeExportRecords.
fn merge_export_records(old: Option<Vec<ExportRecord>>, new: Option<Vec<ExportRecord>>) -> Option<Vec<ExportRecord>> {
    let Some(new) = new else { return old };
    let Some(mut old) = old else { return Some(new) };
    let (mut io, mut inw) = (0usize, 0usize);
    while io != old.len() && inw != new.len() {
        match compare_names(&old[io].name, &new[inw].name) {
            std::cmp::Ordering::Less => io += 1,
            std::cmp::Ordering::Greater => { old.insert(io, new[inw].clone()); inw += 1; io += 1; }
            std::cmp::Ordering::Equal => {
                if old[io].port != new[inw].port { old.insert(io, new[inw].clone()); inw += 1; io += 1; continue; }
                match compare_versions(&old[io].version, &new[inw].version) {
                    std::cmp::Ordering::Less => io += 1,
                    std::cmp::Ordering::Greater => { old.insert(io, new[inw].clone()); inw += 1; io += 1; }
                    std::cmp::Ordering::Equal => {
                        old[io].multiple = true;
                        for i in 0..old[io].links.len() {
                            let l = new[inw].links.get(i).copied().unwrap_or(NULL_PROC_LINK);
                            if l != NULL_PROC_LINK && l != NULL_SIGNAL_LINK && l != NULL_VARIABLE_LINK { old[io].links[i] = l; }
                        }
                        inw += 1;
                        io += 1;
                    }
                }
            }
        }
    }
    if inw != new.len() {
        let tail: Vec<ExportRecord> = new[inw..].to_vec();
        old.splice(io..io, tail);
    }
    Some(old)
}

struct BootWriter {
    header: Vec<u16>,
    trailer: Option<(usize, Vec<u16>)>,
    out: Vec<u16>,
    n_entries: u32,
    current: u32,
}

impl BootWriter {
    fn new(mb: &MakeBoot) -> BootWriter {
        let mut h = vec![0u16; PAGE as usize];
        h[0] = BOOT_VERSION;
        h[1] = mb.build_time as u16;
        h[2] = (mb.build_time >> 16) as u16;
        let table = mb.table_seg.map_or(0, |s| mb.long_pointer_from_seg(s));
        h[3] = table as u16;
        h[4] = (table >> 16) as u16;
        h[5] = (mb.mds_base / 256) as u16;
        h[6..22].copy_from_slice(&mb.switches);
        h[24] = 0;
        h[25] = mb.n_boot_pages as u16;
        h[26] = (mb.n_boot_pages >> 16) as u16;
        BootWriter { header: h, trailer: None, out: vec![0; PAGE as usize], n_entries: MAX_ENTRIES_PER_HEADER, current: 0 }
    }
    fn enter_page(&mut self, page: u32, flags: u16) {
        if self.current == self.n_entries { self.add_trailer(); }
        let e = [page as u16, (page >> 16) as u16, 0, 0, flags];
        let at = 5 * self.current as usize;
        match &mut self.trailer {
            Some((_, t)) if self.n_entries == MAX_ENTRIES_PER_TRAILER => t[1 + at..1 + at + 5].copy_from_slice(&e),
            _ => self.header[27 + at..27 + at + 5].copy_from_slice(&e),
        }
        self.current += 1;
    }
    fn add_trailer(&mut self) {
        self.finish_trailer();
        let at = self.out.len();
        self.out.resize(at + PAGE as usize, 0);
        let mut t = vec![0u16; PAGE as usize];
        t[0] = BOOT_VERSION;
        self.trailer = Some((at, t));
        self.n_entries = MAX_ENTRIES_PER_TRAILER;
        self.current = 0;
    }
    fn finish_trailer(&mut self) {
        if let Some((at, t)) = &self.trailer { self.out[*at..*at + PAGE as usize].copy_from_slice(t); }
    }
    fn put_page(&mut self, w: &[u16]) {
        let mut p = w.to_vec();
        p.resize(PAGE as usize, 0);
        self.out.extend(p);
    }
}

fn ones_add(a: u16, b: u16) -> u16 {
    let (mut c, carry) = a.overflowing_add(b);
    if carry { c = c.wrapping_add(1); }
    if c == 0xFFFF { 0 } else { c }
}
fn ones_sub(a: u16, b: u16) -> u16 { ones_add(a, !b) }
fn left_cycle(a: u16, b: i64) -> u16 {
    let mut n = b % 16;
    if b < 0 { n += 16; }
    let mut c = a;
    while n != 0 && n != 16 {
        c = if c < 0x8000 { c.wrapping_mul(2) } else { c.wrapping_mul(2).wrapping_add(1) };
        n -= 1;
    }
    c
}
/// Checksum.ComputeChecksum (Pilot's ones-complement add-and-cycle).
fn checksum(w: &[u16]) -> u16 {
    let mut cs: u16 = 0;
    for &x in w {
        cs = ones_add(cs, x);
        cs = cs.rotate_left(1);
    }
    cs
}

// ------------------------------------------------------------------ .bootmesa parser (MBParse)

#[derive(Clone, PartialEq, Debug)]
enum Sym { Id(String), Sep(char), Eof }

struct Parser<'a> { src: &'a [u8], pos: usize, back: Option<Sym>, file: String }

const KEYWORDS: [&str; 30] = ["RESIDENT", "RESIDENTDESCRIPTOR", "IN", "FRAME", "FRAMEPACK", "SPACE", "CODEPACK",
    "GLOBALFRAME", "CODE", "BCD", "WART", "NOTRAP", "FRAMEWEIGHT", "LOADSTATEMODULES", "LOADSTATEBCDS", "MDSBASE",
    "CODEBASE", "PDABASE", "PDAPAGES", "FRAMEPAGES", "PROCESSES", "STATEVECTORSIZE", "STATEVECTORCOUNT", "ALL",
    "RESERVEDVM", "END", "INDIRECT", "GFTBASE", "GFT", "LOCALFRAMEPAGES"];

impl<'a> Parser<'a> {
    fn err(&self, msg: String) -> anyhow::Error { anyhow!("!Syntax Error [{}] in {}: {msg}", self.pos, self.file) }
    fn get(&mut self) -> u8 { let c = self.src.get(self.pos).copied().unwrap_or(0); if self.pos < self.src.len() { self.pos += 1; } c }
    fn peek(&self) -> u8 { self.src.get(self.pos).copied().unwrap_or(0) }

    fn scan(&mut self) -> Result<Sym> {
        if let Some(s) = self.back.take() { return Ok(s); }
        loop {
            let c = self.peek();
            if c == 0 && self.pos >= self.src.len() { return Ok(Sym::Eof); }
            if c == 0x1A { // ^Z: the rest of the line is formatting
                while !matches!(self.get(), b'\r' | b'\n' | 0) {}
                continue;
            }
            if c <= b' ' { self.pos += 1; continue; }
            if c.is_ascii_alphanumeric() {
                let start = self.pos;
                while self.peek().is_ascii_alphanumeric() { self.pos += 1; }
                return Ok(Sym::Id(String::from_utf8_lossy(&self.src[start..self.pos]).into_owned()));
            }
            match c {
                b'.' | b'[' | b']' | b':' | b';' | b',' => { self.pos += 1; return Ok(Sym::Sep(c as char)); }
                b'-' => {
                    self.pos += 1;
                    if self.get() != b'-' { return Err(self.err("'-' is an invalid character".into())); }
                    loop {
                        match self.get() {
                            0 if self.pos >= self.src.len() => return Ok(Sym::Eof),
                            b'-' => if self.get() == b'-' { break; },
                            b'\r' | b'\n' => break,
                            _ => {}
                        }
                    }
                }
                _ => return Err(self.err(format!("'{}' is an invalid character", c as char))),
            }
        }
    }
    fn backup(&mut self, s: Sym) { self.back = Some(s); }
    fn sym(&mut self) -> Result<String> {
        match self.scan()? { Sym::Id(s) => Ok(s), s => Err(self.err(format!("Separator '{}' not permitted", show(&s)))) }
    }
    fn sep(&mut self) -> Result<char> {
        match self.scan()? { Sym::Sep(c) => Ok(c), s => Err(self.err(format!("Missing separator preceding '{}'", show(&s)))) }
    }
    fn need(&mut self, c: char) -> Result<()> {
        let s = self.sep()?;
        if s != c { return Err(self.err(format!("Expected separator '{c}' not found"))); }
        Ok(())
    }
    fn number(&mut self) -> Result<u32> {
        let s = self.sym()?;
        string_to_number(&s).ok_or_else(|| self.err(format!("'{s}' should be numeric")))
    }
    fn module(&mut self, first: Option<String>) -> Result<Item> {
        let m = match first { Some(f) => f, None => self.sym()? };
        let s = self.sep()?;
        if s == '.' { return Ok(Item::Dot(m, self.sym()?)); }
        self.backup(Sym::Sep(s));
        Ok(Item::Name(m))
    }
    fn module_list(&mut self) -> Result<Vec<Item>> {
        let mut v = Vec::new();
        loop {
            v.push(self.module(None)?);
            let s = self.sep()?;
            if s != ',' { self.backup(Sym::Sep(s)); return Ok(v); }
        }
    }
    fn config_part(&mut self) -> Result<Item> {
        let id = self.sym()?;
        let s = self.sep()?;
        if s == '[' {
            let l = self.module_list()?;
            self.need(']')?;
            return Ok(Item::Config(id, l));
        }
        self.backup(Sym::Sep(s));
        self.module(Some(id))
    }
    fn list_of<T>(&mut self, mut one: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut v = Vec::new();
        loop {
            v.push(one(self)?);
            let s = self.sep()?;
            if s != ',' { self.backup(Sym::Sep(s)); return Ok(v); }
        }
    }
    fn bracketed_names(&mut self) -> Result<Vec<String>> {
        self.need('[')?;
        let v = self.list_of(|p| p.sym())?;
        self.need(']')?;
        Ok(v)
    }
    fn bracketed_parts(&mut self) -> Result<Vec<Item>> {
        self.need('[')?;
        let v = self.list_of(|p| p.config_part())?;
        self.need(']')?;
        Ok(v)
    }
    fn list_item(&mut self) -> Result<Item> {
        let s = self.sym()?;
        Ok(match s.as_str() {
            "SPACE" | "CODEPACK" => Item::Space(self.bracketed_names()?),
            "FRAME" | "FRAMEPACK" => Item::Frame(self.bracketed_names()?),
            "BCD" => Item::Bcd(self.bracketed_names()?),
            "GLOBALFRAME" => Item::GlobalFrame(self.bracketed_parts()?),
            "CODE" => Item::Code(self.bracketed_parts()?),
            _ => { self.backup(Sym::Id(s)); self.config_part()? }
        })
    }
}

fn show(s: &Sym) -> String { match s { Sym::Id(x) => x.clone(), Sym::Sep(c) => c.to_string(), Sym::Eof => String::new() } }

/// String.StringToDecimal: digits, an optional radix letter (B octal, D
/// decimal) and an optional scale (a power of the radix).
fn string_to_number(s: &str) -> Option<u32> {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() && b[i].is_ascii_digit() { i += 1; }
    if i == 0 { return None; }
    let digits = &s[..i];
    let mut radix = 10;
    if i < b.len() {
        match b[i] { b'B' | b'b' => radix = 8, b'D' | b'd' => radix = 10, _ => return None }
        i += 1;
    }
    let mut v = u32::from_str_radix(digits, radix).ok()?;
    if i < b.len() {
        let scale: u32 = s[i..].parse().ok()?;
        for _ in 0..scale { v = v.checked_mul(radix)?; }
    }
    if v > 0xFFFF { return None; }
    Some(v)
}

impl MakeBoot {
    /// MBParse.ProcessInput.
    fn process_input(&mut self, path: &Path) -> Result<()> {
        let src = std::fs::read(path).with_context(|| format!("MakeBoot Error: Parameter file not found! ({})", path.display()))?;
        let mut p = Parser { src: &src, pos: 0, back: None, file: path.display().to_string() };
        loop {
            let key = match p.scan()? { Sym::Eof => break, Sym::Id(s) => s, s => return Err(p.err(format!("Unrecognizable keyword '{}'", show(&s)))) };
            if p.sep()? != ':' { return Err(p.err(format!("No colon following keyword '{key}'"))); }
            if !KEYWORDS.contains(&key.as_str()) { return Err(p.err(format!("Unrecognizable keyword '{key}'"))); }
            let semi = |p: &mut Parser, k: &str| -> Result<()> {
                match p.scan()? { Sym::Sep(';') => Ok(()), _ => Err(p.err(format!("Bad numeric value for '{k}'"))) }
            };
            match key.as_str() {
                "GFT" => { let n = p.number()?; semi(&mut p, "GFT")?; self.n_gfts = n as u16; }
                "GFTBASE" => { let n = p.number()?; semi(&mut p, "GFT")?; self.gft_base = n; }
                "LOADSTATEMODULES" => { let n = p.number()?; semi(&mut p, &key)?; if self.ls_modules == u16::MAX { self.ls_modules = n as u16; } }
                "LOADSTATEBCDS" => { let n = p.number()?; semi(&mut p, &key)?; if self.ls_bcds == u16::MAX { self.ls_bcds = n as u16; } }
                "MDSBASE" => { let n = p.number()?; semi(&mut p, &key)?; self.mds_base = n; }
                "CODEBASE" => { let n = p.number()?; semi(&mut p, &key)?; self.code_base = n; }
                "FRAMEPAGES" => { let n = p.number()?; semi(&mut p, &key)?; self.frame_pages = n; }
                "LOCALFRAMEPAGES" => { let n = p.number()?; semi(&mut p, &key)?; self.local_frame_pages = n; }
                "PDABASE" => { p.number()?; semi(&mut p, &key)?; }
                "PDAPAGES" => { let n = p.number()?; semi(&mut p, &key)?; self.pda_pages = n; }
                "PROCESSES" => { let n = p.number()?; semi(&mut p, &key)?; if self.n_processes == u16::MAX { self.n_processes = n as u16; } }
                "STATEVECTORCOUNT" => {
                    let i = p.number()? as usize;
                    p.need(',')?;
                    let c = p.number()?;
                    p.need(';')?;
                    if i >= 8 { return Err(p.err(format!("state vector priority {i} out of range"))); }
                    self.sv_counts[i] = c as u16;
                }
                "STATEVECTORSIZE" => {
                    let n = p.number()?;
                    if p.sep()? != ';' { return Err(p.err("Bad numeric value for 'STATEVECTORSIZE'".into())); }
                    self.sv_size = n as u16;
                }
                "FRAMEWEIGHT" => {
                    let i = p.number()? as usize;
                    p.need(',')?;
                    let w = p.number()?;
                    let s = p.sep()?;
                    match s {
                        ';' => {}
                        ',' => {
                            let k = p.sym()?;
                            let end = match k.as_str() {
                                "END" => 1,
                                "INDIRECT" => { p.need('[')?; let n = p.number()?; p.need(']')?; n * 4 + 2 }
                                _ => return Err(p.err(format!("Unexpected keyword '{k}' found"))),
                            };
                            p.need(';')?;
                            if i > LAST_AV_HEAP_SLOT { return Err(p.err(format!("frame size index {i} out of range"))); }
                            self.frame_list_ends[i] = end as u16;
                        }
                        c => return Err(p.err(format!("Expected separator '{c}' not found"))),
                    }
                    if i > LAST_AV_HEAP_SLOT { return Err(p.err(format!("frame size index {i} out of range"))); }
                    self.frame_weights[i] = w as u16;
                }
                "RESERVEDVM" => {
                    let v = p.list_of(|p| {
                        p.need('[')?;
                        let b = p.number()?;
                        p.need(',')?;
                        let n = p.number()?;
                        p.need(']')?;
                        Ok(Item::Vm(b, n))
                    })?;
                    p.need(';')?;
                    self.vm_list.extend(v);
                }
                "WART" => {
                    let id = p.sym()?;
                    match p.sep()? {
                        ';' => self.wart = Some((None, id)),
                        '[' => { let m = p.sym()?; p.need(']')?; p.need(';')?; self.wart = Some((Some(id), m)); }
                        _ => return Err(p.err("Bad specification for 'WART'".into())),
                    }
                }
                "RESIDENT" | "RESIDENTDESCRIPTOR" | "IN" => {
                    let v = p.list_of(|p| p.list_item())?;
                    p.need(';')?;
                    let t = match key.as_str() { "RESIDENT" => ListType::Resident, "IN" => ListType::In, _ => ListType::ResDesc };
                    self.lists[list_index(t)].extend(v);
                }
                "NOTRAP" => {
                    let v = p.module_list()?;
                    p.need(';')?;
                    self.no_trap.extend(v);
                }
                _ => {}
            }
        }
        Ok(())
    }
}

/// MBMain.DivideAllocationArea: where the frames of the local frame heap go.
/// Each item is (p, slot): the frame's size-index word is at p and the frame
/// itself at p + 4. Frames are pushed on their AV list in this order.
pub fn frame_heap_layout(base: u16, mut size: u16, weights: &[u16; 31]) -> Vec<(u16, u16)> {
    let mut out = Vec::new();
    let mut p = base.wrapping_add(4);
    if size < FRAME_SIZE_MAP[0] + 4 { return out; }
    let mut fw = *weights;
    size -= 4;
    let mut sum: u16 = 0;
    for i in 0..fw.len() { sum = sum.wrapping_add(FRAME_SIZE_MAP[i].wrapping_mul(fw[i])); }
    if sum == 0 { return out; }
    let mut c = (size / sum).max(1);
    while size > FRAME_SIZE_MAP[0] {
        for i in 0..FRAME_SIZE_MAP.len() {
            let s = FRAME_SIZE_MAP[i];
            for _ in 0..fw[i].wrapping_mul(c) {
                let z = p % 256;
                if size < s { break; }
                if z == 252 { p = p.wrapping_add(4); size -= 4; }
                if size < s { break; }
                out.push((p, i as u16));
                p = p.wrapping_add(s);
                size -= s;
            }
        }
        for f in fw.iter_mut().take(LAST_AV_HEAP_SLOT) { *f = (*f / 3).max(1); }
        c = 1;
    }
    out
}

/// ParseBootSwitches: characters, with \ escapes (\nnn octal, \n \r \t \b \f \l, \\ \' \").
pub fn parse_boot_switches(s: &str) -> Result<[u16; 16]> {
    let mut sw = [0u16; 16];
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut set = |c: u32| { if c < 256 { sw[(c / 16) as usize] |= 0x8000 >> (c % 16); } };
    while i < b.len() {
        let c = b[i];
        i += 1;
        if c != '\\' { set(c as u32); continue; }
        let e = *b.get(i).ok_or_else(|| anyhow!("Invalid boot switches"))?;
        i += 1;
        match e {
            '0'..='3' => {
                let d: String = b.get(i..i + 2).ok_or_else(|| anyhow!("Invalid boot switches"))?.iter().collect();
                i += 2;
                if !d.chars().all(|c| ('0'..='7').contains(&c)) { bail!("Invalid boot switches"); }
                set(u32::from_str_radix(&format!("{e}{d}"), 8)?);
            }
            'n' | 'N' | 'r' | 'R' => set(13),
            't' | 'T' => set(9),
            'b' | 'B' => set(8),
            'f' | 'F' => set(12),
            'l' | 'L' => set(10),
            '\'' | '"' | '\\' => set(e as u32),
            _ => bail!("Invalid boot switches"),
        }
    }
    Ok(sw)
}

// ------------------------------------------------------------------ driver (MBDriver)

fn find_file(name: &Path, ext: &str, search: &[PathBuf]) -> Result<PathBuf> {
    let mut cands = vec![name.to_path_buf()];
    if name.extension().is_none() { cands.insert(0, name.with_extension(ext)); }
    for c in &cands {
        if c.exists() { return Ok(c.clone()); }
        for d in search {
            let p = d.join(c);
            if p.exists() { return Ok(p); }
        }
    }
    // case-insensitive match in the candidate directories
    for c in &cands {
        let file = c.file_name().map(|f| f.to_string_lossy().to_ascii_lowercase()).unwrap_or_default();
        let dirs: Vec<PathBuf> = std::iter::once(c.parent().map(|p| p.to_path_buf()).unwrap_or_default())
            .chain(search.iter().map(|d| d.join(c.parent().unwrap_or(Path::new("")))))
            .collect();
        for d in dirs {
            let d = if d.as_os_str().is_empty() { PathBuf::from(".") } else { d };
            if let Ok(rd) = std::fs::read_dir(&d) {
                for e in rd.flatten() {
                    if e.file_name().to_string_lossy().to_ascii_lowercase() == file { return Ok(e.path()); }
                }
            }
        }
    }
    bail!("!Can't find file {}", cands.last().unwrap().display())
}

fn read_input(path: &Path) -> Result<Input> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let file = to_words(&bytes);
    let bcd = Bcd::parse(&file).with_context(|| format!("{}", path.display()))?;
    if bcd.w[0] != VERSION_ID && bcd.w[0] != 12206 { bail!("Loading error: invalidConfig ({})", path.display()); }
    let create = std::fs::metadata(path).and_then(|m| m.modified()).ok();
    let name = path.file_name().map(|f| f.to_string_lossy().into_owned()).unwrap_or_default();
    Ok(Input { name, path: path.to_path_buf(), file, bcd, bcd_seg: None, mt: Vec::new(), create })
}

/// Take the build time and the never-set start-list words from an existing boot file.
fn like_boot(path: &Path) -> Result<(u32, [u16; 2], [u16; 2], (Vec<u16>, usize))> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let img = crate::boot::BootImage::parse(to_words(&bytes))?;
    let w = &img.file;
    let time = long(w[1], w[2]);
    let (mut empty, mut full) = ([0u16; 2], [0u16; 2]);
    let (mut got_e, mut got_f) = (false, false);
    let mut i = img.start_list + STARTLIST_HEADER as u32;
    let mut end = 0;
    for _ in 0..100_000 {
        let Some(w0) = img.read(i) else { break };
        match w0 >> 14 {
            2 => { end = (i - img.start_list) as usize + STOP_ENTRY; break }
            0 => {
                let class = img.read(i + 1).unwrap_or(0) >> 14;
                let r = [img.read(i + 8).unwrap_or(0), img.read(i + 9).unwrap_or(0)];
                if class == 0 && !got_e { empty = r; got_e = true; }
                if class != 0 && !got_f { full = r; got_f = true; }
                i += SPACE_ENTRY as u32;
            }
            _ => i += SU_ENTRY as u32,
        }
    }
    let mut table = Vec::new();
    let mut a = img.start_list;
    while let Some(v) = img.read(a) { table.push(v); a += 1; if table.len() > 0x10000 { break } }
    Ok((time, empty, full, (table, end)))
}

pub fn makeboot(o: &Options) -> Result<Outcome> {
    let mut mb = MakeBoot::new();
    mb.old = o.mesa < 14;
    mb.search = o.search.clone();
    for c in o.switches.chars().scan(true, |sense, c| {
        let r = match c { '-' | '~' => { *sense = !*sense; None } c => { let s = *sense; *sense = true; Some((c, s)) } };
        Some(r)
    }).flatten() {
        match c.0.to_ascii_lowercase() {
            'c' => mb.code_links = c.1,
            'd' => mb.debug = c.1,
            'g' => mb.germ = c.1,
            'h' => {}
            'u' => mb.utility_pilot = c.1,
            x => bail!("unknown MakeBoot switch '{x}' (c, d, g, h, u)"),
        }
    }
    mb.build_time = match o.time {
        Some(t) => t,
        None => (std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs() + PILOT_EPOCH_OFFSET) as u32,
    };
    if let Some(l) = &o.like {
        let (t, e, f, table) = like_boot(l)?;
        if o.time.is_none() { mb.build_time = t; }
        mb.reserved_words = (e, f);
        mb.like_table = table;
    }
    let main = find_file(&o.main, "bcd", &o.search)?;
    let output = o.output.clone().unwrap_or_else(|| {
        let stem = main.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        main.with_file_name(format!("{stem}.{}", if mb.germ { "germ" } else { "boot" }))
    });
    let _ = writeln!(mb.tty, "Building {}", output.display());
    for p in &o.parms {
        let f = find_file(p, "bootmesa", &o.search)?;
        let _ = writeln!(mb.tty, "Processing parameter file {}", f.display());
        mb.process_input(&f)?;
    }
    let mut paths = vec![main];
    for b in &o.bcds { paths.push(find_file(b, "bcd", &o.search)?); }
    for p in &paths { mb.inputs.push(read_input(p)?); }
    if let Some(n) = o.n_processes { mb.n_processes = n; }
    if let Some(n) = o.ls_modules { mb.ls_modules = n; }
    if let Some(n) = o.ls_bcds { mb.ls_bcds = n; }
    if let Some(s) = &o.boot_switches { mb.switches = parse_boot_switches(s)?; }
    if mb.old {
        if mb.germ { bail!("MakeBoot Error: germs before Mesa 14 are not supported (drop --mesa or -s g)"); }
        // no GFT: GFT and GFTBASE in the parameter files are ignored
        mb.gft_base = NO_GFT;
        mb.n_gfts = 0;
    } else {
        if !mb.germ && mb.n_gfts == 0 { bail!("MakeBoot Error: the parameter files set no GFT size (GFT: n;)"); }
        if mb.gft_base == 0 { bail!("MakeBoot Error: the parameter files set no GFTBASE"); }
    }
    mb.init_memory()?;
    mb.load()?;
    mb.turn_off_start_trap()?;
    if !mb.old { mb.write_gft(); }
    let words = if mb.germ {
        mb.classify_pages(&mb.sort_segs())?;
        mb.write_germ_file()
    } else {
        if !mb.old { mb.write_gft_info(); }
        mb.make_script()?;
        mb.write_boot_file()
    };
    std::fs::write(&output, to_bytes(&words)).with_context(|| format!("writing {}", output.display()))?;
    let n_modules = mb.modules.len();
    let _ = writeln!(mb.tty, "Boot file pages: {} ({} bootloaded)", mb.n_file_pages, mb.n_boot_pages);
    let _ = writeln!(mb.tty, "Modules: {n_modules}");
    let _ = writeln!(mb.tty, "{}", output.display());
    let report = std::mem::take(&mut mb.tty);
    if mb.debug { eprintln!("{}", mb.debug_report()); }
    Ok(Outcome { output, report })
}

impl MakeBoot {
    fn debug_report(&self) -> String {
        let mut s = String::new();
        let _ = writeln!(s, "segments (base pages kind bootLoaded readOnly state index):");
        for &i in &self.sort_segs() {
            let g = &self.segs[i];
            let k = match &g.kind { Kind::Data => "data".to_string(), Kind::Code { bcd, file_base, .. } => format!("code {} [{file_base}]", self.inputs[*bcd].name), Kind::File { bcd } => format!("file {}", self.inputs[*bcd].name) };
            let _ = writeln!(s, "  {:>6o} {:>4} {k} {} {} {:?} {}", g.base, g.pages, g.boot_loaded, g.read_only, g.state, g.index);
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers() {
        assert_eq!(string_to_number("1000B"), Some(512));
        assert_eq!(string_to_number("99"), Some(99));
        assert_eq!(string_to_number("1B3"), Some(512));
        assert_eq!(string_to_number("x"), None);
    }

    #[test]
    fn switches() {
        let s = parse_boot_switches("Ody{|}\\346\\347").unwrap();
        assert_eq!(s[b'O' as usize / 16] & (0x8000 >> (b'O' % 16)), 0x8000 >> (b'O' % 16));
        assert_ne!(s[0o346 / 16] & (0x8000 >> (0o346 % 16)), 0);
    }

    #[test]
    fn file_size() {
        assert_eq!(memory_size_to_file_size(10), 11);
        assert_eq!(memory_size_to_file_size(45), 46);
        assert_eq!(memory_size_to_file_size(46), 48);
    }

    #[test]
    fn heap_sort_sorts() {
        let mut v = vec![5, 3, 9, 1, 7, 2];
        heap_sort_by(&mut v, |a, b| a < b);
        assert_eq!(v, vec![1, 2, 3, 5, 7, 9]);
    }
}
