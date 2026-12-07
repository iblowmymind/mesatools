//! FilePack (included module accounting, finding and reading BCDs) and
//! SymbolCache.SetBases (a symbol segment as a table).
//!
//! FilePack opened a file by the name in the module directory; here the name
//! is looked up, ignoring case, in the directories of `opts.search`.
//!
//! Signals: FileProblem is logged as fileName and resumed with TRUE (Pass3's
//! handler), except inside FindMdEntry, where OpenSymbols resumes it with
//! FALSE; FileVersion is logged as fileWrong (TRUE); FileVersionMix is a
//! fileVersion warning.

use super::super::alloc::{self, MD};
use super::super::log::ec;
use super::super::symtab::*;
use super::super::{Compiler, Link};

/// SymbolSegment.VersionID.
pub const SYMBOL_VERSION_ID: u16 = 8140;
/// BcdDefs.VersionID and BcdDefsExtras.GFTVersionID.
const BCD_VERSION_ID: u16 = 6103;
const GFT_VERSION_ID: u16 = 12206;
const ANY_VERSION: Stamp = Stamp { net: 0, host: 0, time: 0 };
const WORDS_PER_PAGE: usize = 256;

/// A symbol segment as a SymbolTable.Object (SymbolCache.SetBases): each
/// block of the segment becomes the table of the same selector, so indexes
/// and word layouts are the segment's own.
pub fn symtab_from_segment(seg: &[u16]) -> SymTab {
    let mut s = SymTab::default();
    let hw = |i: u32| seg.get(i as usize).copied().unwrap_or(0);
    s.header = (0..SIZE_ST_HEADER).map(hw).collect();
    let block = |k: u32| -> &[u16] {
        let (o, n) = (hw(k) as usize, hw(k + 1) as usize);
        let o = o.min(seg.len());
        &seg[o..(o + n).min(seg.len())]
    };
    let hv = block(sth::HV);
    for (i, &w) in hv.iter().take(HV_LENGTH).enumerate() { s.hash_vec[i] = w }
    for (sel, k) in [(alloc::HT, sth::HT), (alloc::SS, sth::SS), (alloc::SE, sth::SE), (alloc::CTX, sth::CTX),
            (alloc::MD, sth::MD), (alloc::BODY, sth::BODY), (alloc::TREE, sth::TREE), (alloc::LT, sth::LIT),
            (alloc::ST, sth::SLIT), (alloc::EXT, sth::EXT), (alloc::CONST, sth::CONST)] {
        // Xerox reads a table through its base in the mapped segment, so a
        // record past a table's end (BcdOpsExtras' inline Other bodies, which
        // the defs compile left out of its body table) reads the words that
        // follow it: keep the rest of the segment behind each table.
        let b = block(k);
        let o = (hw(k) as usize).min(seg.len());
        s.a.t[sel] = seg[o..].to_vec();
        s.a.top[sel] = b.len() as u32;
    }
    s.ht_len = hw(sth::HT + 1) as u32 / SIZE_HT;
    s.md_limit = hw(sth::MD + 1) as u32;
    s.ext_limit = hw(sth::EXT + 1) as u32;
    s.st_limit = hw(sth::SLIT + 1) as u32;
    s.main_ctx = hw(sth::OUTER_CTX) as u32;
    let fg = hw(sth::FG_REL_PG_BASE) as usize;
    let pages = seg.len().div_ceil(WORDS_PER_PAGE);
    if fg != 0 && pages > fg {
        // FGHeader: offset, length, sourceFile: StringBody
        let q = fg * WORDS_PER_PAGE;
        let w = |i: usize| seg.get(q + i).copied().unwrap_or(0);
        let (offset, length) = (w(0) as usize, w(1) as usize);
        let n = w(2) as usize;
        s.source_file = (0..n).map(|k| { let x = w(4 + k / 2); (if k % 2 == 0 { x >> 8 } else { x & 0xFF }) as u8 as char }).collect();
        let start = (q + offset).min(seg.len());
        s.fg_table = seg[start..(start + length).min(seg.len())].to_vec();
    }
    s.pickled = true;
    s
}

/// What OpenSymbols found in a BCD.
enum Opened {
    BadFile,
    Symbols { version: Stamp, words: Vec<u16> },
}

impl Compiler {
    // included module accounting

    pub fn copier_enter_file(&mut self, id: HTIndex, name: &[u8]) -> MDIndex {
        let file = self.fp_normalize_file_name(name);
        self.copier_find_md_entry(id, ANY_VERSION, file)
    }

    fn fp_normalize_file_name(&mut self, name: &[u8]) -> HTIndex {
        let mut first = 0;
        for i in (0..name.len()).rev() {
            if name[i] == b']' || name[i] == b'>' { first = i + 1; break }
        }
        let mut dot = false;
        let mut s = Vec::with_capacity(name.len() + 5);
        for &c in &name[first..] { if c == b'.' { dot = true } s.push(c) }
        if !dot { s.extend_from_slice(b".bcd") }
        self.own.enter_string(&s)
    }

    pub fn copier_hti_to_mdi(&self, hti: HTIndex) -> MDIndex {
        if hti != HT_NULL {
            let limit = self.own.a.top(MD);
            let mut mdi = 0;
            while mdi != limit { if hti == self.own.md_module_id(mdi) { return mdi } mdi += SIZE_MD }
        }
        MD_NULL
    }

    pub fn copier_find_md_entry(&mut self, id: HTIndex, version: Stamp, file: HTIndex) -> MDIndex {
        let limit = self.own.a.top(MD);
        let mut duplicate = false;
        let mut mdi = 0;
        while mdi != limit {
            if self.own.md_module_id(mdi) == id {
                if self.own.md_stamp(mdi) == version { return mdi }
                if self.own.md_stamp(mdi) == ANY_VERSION {
                    self.fp_open_symbols(mdi, false);
                    if self.own.md_stamp(mdi) == version { return mdi }
                }
                if self.own.md_stamp(mdi) != ANY_VERSION && version != ANY_VERSION { duplicate = true }
            }
            mdi += SIZE_MD;
        }
        if duplicate { self.log_warning_tree(ec::FILE_VERSION, Link::hash(id)) } // FileVersionMix
        let mdi = self.own.a.words(MD, SIZE_MD);
        self.own.zero(MD, mdi, SIZE_MD);
        self.own.set_md_stamp(mdi, version);
        self.own.set_md_module_id(mdi, id);
        self.own.set_md_file_id(mdi, file);
        self.own.set_md_ctx(mdi, CTX_NULL);
        self.own.set_md_shared(mdi, false);
        self.own.set_md_exported(mdi, false);
        self.own.set_md_default_import(mdi, CTX_NULL);
        self.own.set_md_file(mdi, NULL_FILE_INDEX);
        self.own.md_limit += SIZE_MD;
        mdi
    }

    fn fp_enter_segment(&mut self, mdi: MDIndex, seg: Option<usize>) {
        let ft = self.copier.file_table.get_or_insert_with(Vec::new);
        self.copier.last_file += 1;
        let i = self.copier.last_file as usize;
        while i >= ft.len() { let n = ft.len() + 2; ft.resize(n, None) } // ExpandFileTable
        ft[i] = seg;
        self.own.set_md_file(mdi, i as u32);
    }

    pub fn copier_get_symbol_table(&mut self, mdi: MDIndex) -> Option<usize> {
        self.fp_open_symbols(mdi, true);
        let index = self.own.md_file(mdi);
        let seg = if index == NULL_FILE_INDEX { None } else { self.fp_file_record(index) };
        let seg = seg?;
        if self.ext[seg].as_ref().map_or(0, |t| t.header[0]) != SYMBOL_VERSION_ID {
            let hti = self.own.md_file_id(mdi);
            if self.fp_file_problem(hti, true) {
                self.ext[seg] = None;
                if let Some(ft) = self.copier.file_table.as_mut() { ft[index as usize] = None }
            }
            return None;
        }
        Some(seg)
    }

    pub fn copier_free_symbol_table(&mut self, _h: usize) {}

    fn fp_file_record(&self, index: u32) -> Option<usize> {
        self.copier.file_table.as_ref().and_then(|ft| ft.get(index as usize).copied().flatten())
    }

    /// SIGNAL FileProblem: Pass3's handler logs fileName and resumes TRUE;
    /// FindMdEntry's resumes FALSE.
    fn fp_file_problem(&mut self, hti: HTIndex, logged: bool) -> bool {
        if logged { self.log_error_hti(ec::FILE_NAME, hti); true } else { false }
    }

    // file table management

    pub fn copier_file_init(&mut self) {
        let name = self.data.object_file.clone().into_bytes();
        let version = self.data.object_version;
        let module_id = self.own.enter_string(&name);
        let file_id = self.fp_normalize_file_name(&name);
        if self.copier_find_md_entry(module_id, version, file_id) != OWN_MDI { panic!("FilePack.FileInit") }
        self.copier.file_table = None;
        self.copier.last_file = -1;
    }

    pub fn copier_file_quit(&mut self) { self.copier_file_reset() }

    pub fn copier_create_file_table(&mut self, size: u32) {
        let n = size + 1; // allow for ownMdi
        self.copier.file_table = Some(vec![None; n as usize]);
        self.copier.last_file = -1;
    }

    pub fn copier_file_reset(&mut self) {
        if let Some(ft) = self.copier.file_table.take() {
            for i in 0..=self.copier.last_file {
                if let Some(seg) = ft.get(i as usize).copied().flatten() { self.ext[seg] = None }
            }
        }
    }

    pub fn copier_table_for_module(&mut self, mdi: MDIndex) -> Option<usize> {
        let f = self.own.md_file(mdi);
        if f == NULL_FILE_INDEX { None } else { self.fp_file_record(f) }
    }

    // file setup

    /// FillFile: the contents of the file named by the entry's fileId, if found.
    fn fp_fill_file(&mut self, mdi: MDIndex) -> Option<Vec<u8>> {
        let file_hti = self.own.md_file_id(mdi);
        if file_hti == HT_NULL { return None }
        let name = String::from_utf8_lossy(&self.own.ht_bytes(file_hti)).to_ascii_lowercase();
        if self.copier.dir_index.is_none() {
            let mut index = std::collections::HashMap::new();
            for dir in &self.opts.search {
                if let Ok(rd) = std::fs::read_dir(dir) {
                    for e in rd.flatten() {
                        let key = e.file_name().to_string_lossy().to_ascii_lowercase();
                        index.entry(key).or_insert_with(|| e.path());
                    }
                }
            }
            self.copier.dir_index = Some(index);
        }
        let path = self.copier.dir_index.as_ref().unwrap().get(&name)?.clone();
        std::fs::read(path).ok()
    }

    /// OpenSymbols. `pass3_handler`: FileProblem reaches Pass3's handler
    /// (else FindMdEntry's, which resumes FALSE without a message).
    fn fp_open_symbols(&mut self, mdi: MDIndex, pass3_handler: bool) {
        if self.own.md_file(mdi) != NULL_FILE_INDEX { return }
        if let Ok(w) = std::env::var("MESAC_TRACE_OPEN") {
            let hti = self.own.md_module_id(mdi);
            if String::from_utf8_lossy(&self.own.ht_bytes(hti)) == w {
                eprintln!("opening {w}:\n{}", std::backtrace::Backtrace::force_capture());
            }
        }
        match self.fp_fill_file(mdi) {
            Some(bytes) => match self.fp_read_bcd(mdi, &bytes) {
                Opened::BadFile => {
                    self.fp_enter_segment(mdi, None);
                    let hti = self.own.md_module_id(mdi);
                    self.fp_file_problem(hti, pass3_handler);
                }
                Opened::Symbols { version, words } => {
                    let want = self.own.md_stamp(mdi);
                    if want != ANY_VERSION && want != version {
                        // SIGNAL FileVersion[hti, have: version, want]
                        let hti = self.own.md_module_id(mdi);
                        self.log_error_hti(ec::FILE_WRONG, hti);
                        return;
                    }
                    self.own.set_md_stamp(mdi, version);
                    self.ext.push(Some(symtab_from_segment(&words)));
                    let seg = self.ext.len() - 1;
                    self.fp_enter_segment(mdi, Some(seg));
                }
            },
            None => {
                self.fp_enter_segment(mdi, None);
                let hti = self.own.md_module_id(mdi);
                self.fp_file_problem(hti, pass3_handler);
            }
        }
    }

    /// The part of OpenSymbols that reads the BCD: its module named by the
    /// entry's moduleId, that module's version and its symbol segment.
    fn fp_read_bcd(&self, mdi: MDIndex, bytes: &[u8]) -> Opened {
        let module = self.own.ht_bytes(self.own.md_module_id(mdi));
        match read_symbol_segment(bytes, &module) {
            Some((version, words)) => Opened::Symbols { version, words },
            None => Opened::BadFile,
        }
    }
}

/// The module named `module` in the BCD `bytes` (or its only module), that
/// module's version stamp and its symbol segment (`pages` pages, as
/// OpenSymbols mapped it); None for what OpenSymbols called a bad file.
pub fn read_symbol_segment(bytes: &[u8], module: &[u8]) -> Option<(Stamp, Vec<u16>)> {
    let mut file = crate::words::to_words(bytes);
    let vid = file.first().copied().unwrap_or(0);
    if vid != BCD_VERSION_ID && vid != GFT_VERSION_ID { return None }
    file[0] = BCD_VERSION_ID;
    let bcd = crate::bcd::Bcd::parse(&file).ok()?;
    if bcd.n_configs() != 0 { return None }
    let modules = bcd.modules();
    let m = match modules.iter().find(|m| bcd.name(m.name).as_bytes() == module) {
        Some(m) => m,
        None if bcd.n_modules() == 1 && !modules.is_empty() => &modules[0],
        None => return None,
    };
    let version = if m.file == crate::bcd::FT_SELF { bcd.version() } else { bcd.file(m.file)?.version };
    let version = Stamp::from_words(&version.0);
    let sg = bcd.segment(m.sseg)?;
    if sg.pages == 0 || sg.file != crate::bcd::FT_SELF { return None }
    let start = (sg.base as usize).saturating_sub(1) * WORDS_PER_PAGE;
    let end = start + sg.pages as usize * WORDS_PER_PAGE;
    let mut words = file.get(start.min(file.len())..end.min(file.len())).unwrap_or(&[]).to_vec();
    words.resize(sg.pages as usize * WORDS_PER_PAGE, 0);
    Some((version, words))
}
