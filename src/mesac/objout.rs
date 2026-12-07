//! ObjectOut: writing the object file (BCD, code, symbol segment), and the
//! CompilerUtil object-output procedures it implements (ObjectOut.mesa).
//!
//! The stream is `self.obj`; its byte 0 is the first byte of file page 1
//! (page 0, the leader page, is not part of the stream), so NextFilePage's
//! result numbers pages from 1, and the BCD starts at byte 0.
//!
//! Layouts: the STHeader is `symtab::sth`; OuterPackRecord (3 words) is
//! [hti (13 bits), placed, resident, needsFixup], length, [firstSon (8),
//! entryIndex (8)]; InnerPackRecord (2 words) is length, [lastSon,
//! needsFixup, entryIndex (bits 2-15)]; SymbolSegment.FGTEntry is one word.

use super::alloc;
use super::comdata::SgRecord;
use super::pass4::bcddefs::{self, FT_NULL};
use super::symtab::*;
use super::Compiler;

const PAGE_SIZE: u32 = 256;
const BYTES_PER_WORD: u32 = 2;
const BYTES_PER_PAGE: u32 = PAGE_SIZE * BYTES_PER_WORD;

/// SymbolSegment.VersionID.
pub const SYMBOL_VERSION_ID: u32 = 8140;
/// SIZE[SymbolSegment.STHeader].
pub const ST_HEADER_SIZE: u32 = 47;
/// SIZE[SymbolSegment.FGHeader].
pub const FG_HEADER_SIZE: u32 = 4;
/// SIZE[PackageSymbols.OuterPackRecord], SIZE[InnerPackRecord].
pub const OUTER_PACK_SIZE: u32 = 3;
pub const INNER_PACK_SIZE: u32 = 2;
/// PackageSymbols.IPNull.
pub const IP_NULL: u32 = 128;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// bcdIndex: the stream index where the BCD starts.
    pub bcd_index: u32,
    /// bcdOffset: the word offset in the BCD of the next word to append.
    pub bcd_offset: u32,
    /// litBias (TableOut).
    pub lit_bias: u32,
    /// treeLoc (WriteExtension).
    pub tree_loc: u32,
}

/// PackageSymbols.OuterPackRecord.
#[derive(Clone, Copy, Debug, Default)]
struct OuterPack {
    hti: u32,
    placed: bool,
    resident: bool,
    needs_fixup: bool,
    length: u32,
    first_son: u32,
    entry_index: u32,
}

impl OuterPack {
    fn words(&self) -> [u16; 3] {
        [
            (((self.hti & 0x1FFF) << 3) | ((self.placed as u32) << 2) | ((self.resident as u32) << 1) | self.needs_fixup as u32) as u16,
            self.length as u16,
            (((self.first_son & 0xFF) << 8) | (self.entry_index & 0xFF)) as u16,
        ]
    }
}

/// PackageSymbols.InnerPackRecord.
#[derive(Clone, Copy, Debug, Default)]
struct InnerPack {
    length: u32,
    last_son: bool,
    needs_fixup: bool,
    entry_index: u32,
}

impl InnerPack {
    fn words(&self) -> [u16; 2] {
        [self.length as u16, (((self.last_son as u32) << 15) | ((self.needs_fixup as u32) << 14) | (self.entry_index & 0x3FFF)) as u16]
    }
}

/// The words of a BcdDefs.SGRecord.
pub fn sg_record_words(s: &SgRecord) -> [u16; 3] {
    bcddefs::sg_words(s.file as u32, s.base as u32, s.pages as u32, s.extra_pages as u32, s.class as u32)
}

/// The words of a StringBody's text (SIZE[StringBody[n]] - SIZE[StringBody[0]]).
pub fn string_text_words(s: &[u8]) -> Vec<u16> {
    s.chunks(2).map(|c| ((c[0] as u16) << 8) | c.get(1).copied().unwrap_or(0) as u16).collect()
}

fn page_count(words: u32) -> u32 { (words + (PAGE_SIZE - 1)) / PAGE_SIZE }

impl Compiler {
    /// GetShortIndex: Inline.LowHalf of the stream position.
    fn objout_short_index(&self) -> u32 { self.obj.get_index() & 0xFFFF }

    /// CompilerUtil.NextFilePage: pad to a page boundary; the result is the
    /// page number (from 1) of the next page.
    pub fn next_file_page(&mut self) -> u32 {
        let mut bytes = self.objout_short_index() % BYTES_PER_PAGE;
        if bytes % 2 == 1 {
            self.obj.put_byte(0);
            bytes = (bytes + 1) % BYTES_PER_PAGE;
        }
        let r = bytes / BYTES_PER_WORD;
        if r != 0 {
            for _ in 0..(PAGE_SIZE - r) {
                self.obj.put_word(0);
            }
        }
        self.objout_short_index() / BYTES_PER_PAGE + 1
    }

    fn objout_write_words(&mut self, words: &[u16]) { self.obj.put_words(words) }

    fn objout_rewrite_words(&mut self, index: u32, words: &[u16]) {
        let save_index = self.obj.get_index();
        self.obj.set_index(index);
        self.obj.put_words(words);
        self.obj.set_index(save_index);
    }

    fn objout_write_table(&mut self, table: usize) {
        let words = self.own.a.bounds(table).to_vec();
        self.obj.put_words(&words);
    }

    // ---------------------------------------------------------------- bcd i/o

    fn objout_bcd_index(&self, offset: u32) -> u32 { self.objout.bcd_index + offset * BYTES_PER_WORD }

    pub fn start_bcd(&mut self) {
        self.next_file_page();
        self.objout.bcd_index = self.obj.get_index();
        self.objout.bcd_offset = 0;
    }

    pub fn read_bcd_offset(&mut self) -> u32 { self.objout.bcd_offset }

    /// The stream index of the BCD's next word.
    pub fn read_bcd_index(&mut self) -> u32 { self.objout_bcd_index(self.objout.bcd_offset) }

    pub fn append_bcd_word(&mut self, word: u32) {
        self.obj.put_word(word as u16);
        self.objout.bcd_offset += 1;
    }

    pub fn append_bcd_words(&mut self, words: &[u16]) {
        self.objout_write_words(words);
        self.objout.bcd_offset += words.len() as u32;
    }

    /// AppendBCDString: a StringBody [length, maxlength: length] and its text.
    pub fn append_bcd_string(&mut self, s: &[u8]) {
        self.append_bcd_words(&[s.len() as u16, s.len() as u16]);
        self.append_bcd_words(&string_text_words(s));
    }

    pub fn fill_bcd_page(&mut self) {
        if self.objout.bcd_offset % PAGE_SIZE != 0 {
            self.next_file_page();
            self.objout.bcd_offset += PAGE_SIZE - self.objout.bcd_offset % PAGE_SIZE;
        }
    }

    pub fn update_bcd_words(&mut self, offset: u32, words: &[u16]) {
        let index = self.objout_bcd_index(offset);
        self.objout_rewrite_words(index, words);
    }

    pub fn end_bcd(&mut self) { self.next_file_page(); }

    // ---------------------------------------------------------------- symbol table i/o

    /// SetFgt: returns [fgBase, fgPages].
    fn objout_set_fgt(&mut self, d: u32) -> (u32, u32) {
        let np = page_count(d);
        self.data.sym_seg.pages = np as u8;
        let (fg_base, fg_pages);
        if self.data.interface {
            fg_base = 0;
            fg_pages = 0;
            self.data.sym_seg.extra_pages = 0;
            self.data.code_seg.file = FT_NULL as u16;
            self.data.code_seg.base = 0;
            self.data.code_seg.pages = 0;
            self.data.object_bytes = 0;
            self.data.global_frame_size = 0;
            self.set_mt_root_word(bcddefs::mt::FRAMESIZE, 0);
        } else {
            fg_base = np;
            fg_pages = page_count(string_text_words(self.data.source_file.as_bytes()).len() as u32 + self.data.fg_table.len() as u32 + FG_HEADER_SIZE);
            self.data.sym_seg.extra_pages = fg_pages as u8;
        }
        self.data.code_seg.class = bcddefs::SEG_CODE as u8;
        self.data.code_seg.extra_pages = 0;
        (fg_base, fg_pages)
    }

    fn set_mt_root_word(&mut self, i: usize, v: u16) {
        if self.data.mt_root.len() <= i {
            self.data.mt_root.resize(bcddefs::MT_SIZE as usize, 0);
        }
        self.data.mt_root[i] = v;
    }

    // ---------------------------------------------------------------- tree i/o

    /// WriteExtension: the trees of the extension table; returns their size.
    fn objout_write_extension(&mut self) -> u32 {
        let null_node: Vec<u16> = self.own.a.bounds(alloc::TREE)[0..SIZE_TREE_NODE as usize].to_vec();
        self.objout_write_words(&null_node);
        self.objout.tree_loc = SIZE_TREE_NODE;
        let ext_limit = self.own.a.top(alloc::EXT);
        let mut exti = 0;
        while exti != ext_limit {
            let t = self.own.ext_tree(exti);
            let typ = self.own.ext_type(exti);
            let v = if self.data.interface || typ == ext_type::VALUE || typ == ext_type::DEFAULT {
                self.objout_output_tree(t)
            } else {
                TREE_NULL
            };
            self.own.set_ext_tree(exti, v);
            exti += SIZE_EXT;
        }
        self.objout.tree_loc
    }

    fn objout_output_literal(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Lit(index) => {
                // LiteralOps.CopyLiteral from the own table into itself.
                let lti = match self.own.lt_kind(index) {
                    lit::SHORT => {
                        let v = self.own.lit_value(index);
                        self.own.lit_find(v)
                    }
                    lit::LONG => {
                        let w = self.own.lit_words(index);
                        self.own.lit_find_multi_word(&w)
                    }
                    k => panic!("ObjectOut.OutputLiteral: kind {k}"),
                };
                Link::lit(lti - self.objout.lit_bias)
            }
            // string => index := STNull (temporary)
            L::Str(_) => Link::string(ST_NULL),
            _ => panic!("ObjectOut.OutputLiteral: {t:?}"),
        }
    }

    fn objout_output_tree(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Lit(_) | L::Str(_) => self.objout_output_literal(t),
            L::Subtree(_) => {
                let s = self.update_leaves(t, &mut |c, u| c.objout_output_tree(u));
                if s == TREE_NULL {
                    return TREE_NULL;
                }
                match s.kind() {
                    L::Subtree(node) => {
                        let nw = self.own.node_size(node);
                        let words: Vec<u16> = self.own.a.bounds(alloc::TREE)[node as usize..(node + nw) as usize].to_vec();
                        self.objout_write_words(&words);
                        let e = self.update_leaves(s, &mut |_, _| TREE_NULL);
                        self.own.free_tree(e);
                        let v = Link::subtree(self.objout.tree_loc);
                        self.objout.tree_loc += nw;
                        v
                    }
                    _ => s,
                }
            }
            _ => t,
        }
    }

    // ---------------------------------------------------------------- package table i/o

    /// BodyLength: the bytes of an External body, else 0.
    fn objout_body_length(&self, bti: BTIndex) -> u32 {
        if self.own.bb_info_mark(bti) == body::EXTERNAL { self.own.bb_bytes(bti) } else { 0 }
    }

    fn objout_callable(&self, bti: BTIndex) -> bool { self.own.bb_kind(bti) == body::CALLABLE }

    /// The bodies EnumerateBodiesNotCatch[root, proc] gives proc, in order
    /// (proc never stops it here).
    fn objout_bodies_not_catch(&self, root: BTIndex) -> Vec<BTIndex> {
        let mut out = Vec::new();
        let mut bti = root;
        while bti != BT_NULL {
            let catch = self.objout_callable(bti) && self.own.bb_nesting(bti) == body::CATCH;
            if !catch {
                out.push(bti);
            }
            if !catch && self.own.bb_first_son(bti) != BT_NULL {
                bti = self.own.bb_first_son(bti);
            } else {
                loop {
                    if bti == root {
                        return out;
                    }
                    let prev = bti;
                    bti = self.own.bb_link_index(bti);
                    if self.own.bb_link_which(prev) != body::PARENT {
                        break;
                    }
                }
            }
        }
        out
    }

    /// The bodies EnumerateBodiesBelowCatch[root, proc] gives proc, in order.
    fn objout_bodies_below_catch(&self, root: BTIndex) -> Vec<BTIndex> {
        let mut out = Vec::new();
        let mut bti = root;
        while bti != BT_NULL {
            let catch = self.objout_callable(bti) && self.own.bb_nesting(bti) == body::CATCH;
            if catch {
                self.own.enumerate_bodies(bti, &mut |_, b| {
                    out.push(b);
                    false
                });
            }
            if !catch && self.own.bb_first_son(bti) != BT_NULL {
                bti = self.own.bb_first_son(bti);
            } else {
                loop {
                    if bti == root {
                        return out;
                    }
                    let prev = bti;
                    bti = self.own.bb_link_index(bti);
                    if self.own.bb_link_which(prev) != body::PARENT {
                        break;
                    }
                }
            }
        }
        out
    }

    /// WritePackTables: the inner records as the outer ones are made, then
    /// the outer records sorted by name.
    fn objout_write_pack_tables(&mut self) {
        let n_outer = (self.data.n_bodies - self.data.n_inner_bodies + 1) as usize;
        let mut outer: Vec<OuterPack> = Vec::with_capacity(n_outer);
        let mut next_ip = 0u32;
        let mut roots: Vec<(BTIndex, bool)> = vec![(ROOT_BTI, false)];
        let mut bti = self.own.son_bti(ROOT_BTI);
        while bti != BT_NULL {
            roots.push((bti, false));
            bti = self.own.sibling_bti(bti);
        }
        roots.push((ROOT_BTI, true));
        for (bti, catch) in roots {
            // OuterBody
            if self.objout_callable(bti) && !self.own.bb_inline(bti) && self.own.bb_nesting(bti) != body::CATCH {
                let hti = if catch { HT_NULL } else { self.own.hash_for_se(self.own.bb_id(bti)) };
                let entry_index = if catch { self.data.n_bodies } else { self.own.bb_entry_index(bti) };
                let length = if catch { self.data.catch_bytes } else { self.objout_body_length(bti) };
                let first_son = self.objout_inner_bodies(bti, catch, &mut next_ip);
                outer.push(OuterPack {
                    hti,
                    placed: false,
                    resident: self.own.bb_resident(bti),
                    needs_fixup: self.own.bb_needs_fixup(bti),
                    length,
                    first_son,
                    entry_index,
                });
            }
        }
        if outer.len() != n_outer || next_ip != self.data.n_inner_bodies {
            panic!("ObjectOut.WritePackTables: {} outer records for {n_outer}, {next_ip} inner for {}", outer.len(), self.data.n_inner_bodies);
        }
        let n = outer.len() as u32;
        sort_pack_info(&mut outer, 1, n - 1);
        for o in &outer {
            self.objout_write_words(&o.words());
        }
    }

    /// InnerBodies: returns the IPIndex of root's first inner record.
    fn objout_inner_bodies(&mut self, root: BTIndex, catch: bool, next_ip: &mut u32) -> u32 {
        let enumerate = |c: &Compiler, r: BTIndex| if catch { c.objout_bodies_below_catch(r) } else { c.objout_bodies_not_catch(r) };
        let mut bodies = Vec::new();
        if root != ROOT_BTI {
            bodies = enumerate(self, root);
        } else {
            let mut son = self.own.son_bti(root);
            while son != BT_NULL {
                if self.objout_callable(son) {
                    if catch {
                        bodies.extend(enumerate(self, son));
                    }
                    // otherwise processed as an outer body
                } else {
                    bodies.extend(enumerate(self, son));
                }
                son = self.own.sibling_bti(son);
            }
        }
        let mut origin = IP_NULL;
        let mut buffer = InnerPack::default();
        for bti in bodies {
            // ProcessBody
            if self.objout_callable(bti) && !self.own.bb_inline(bti) && self.own.bb_nesting(bti) != body::CATCH && self.own.bb_level(bti) > LL {
                if origin != IP_NULL {
                    self.objout_write_words(&buffer.words());
                }
                buffer = InnerPack {
                    entry_index: self.own.bb_entry_index(bti),
                    length: self.objout_body_length(bti),
                    needs_fixup: self.own.bb_needs_fixup(bti),
                    last_son: false,
                };
                if origin == IP_NULL {
                    origin = *next_ip;
                }
                *next_ip += 1;
            }
        }
        if origin != IP_NULL {
            buffer.last_son = true;
            self.objout_write_words(&buffer.words());
        }
        origin
    }

    /// DoConstantTables: the constant table and the three fixup lists
    /// (sorted by pc as pass 5 made them); returns their size in words.
    fn objout_do_constant_tables(&mut self, write: bool) -> u32 {
        let t = self.own.a.top(alloc::CONST);
        if write {
            self.obj.put_word((t / 2) as u16);
            self.objout_write_table(alloc::CONST);
        }
        let mut total = 1 + t;
        let lists = [self.data.code_offset_list.clone(), self.data.code_byte_offset_list.clone()];
        for list in &lists {
            total += 1 + list.len() as u32;
            if write {
                self.obj.put_word(list.len() as u16);
                for &pc in list {
                    self.obj.put_word(pc as u16);
                }
            }
        }
        let ji = self.data.jump_indirect_list.clone();
        total += 1 + 2 * ji.len() as u32;
        if write {
            self.obj.put_word(ji.len() as u16);
            for &(pc, table_size) in &ji {
                self.obj.put_word(pc as u16);
                self.obj.put_word(table_size as u16);
            }
        }
        total
    }

    // ---------------------------------------------------------------- main drivers

    /// StartObjectFile (setting the file's create time is the caller's).
    pub fn start_object_file(&mut self) {
        self.objout = State::default();
    }

    pub fn table_out(&mut self) {
        let mut h = [0u16; ST_HEADER_SIZE as usize];
        let set_block = |h: &mut [u16], at: u32, offset: u32, size: u32| {
            h[at as usize] = offset as u16;
            h[at as usize + 1] = size as u16;
        };
        self.data.sym_seg.class = bcddefs::SEG_SYMBOLS as u8;
        self.data.sym_seg.base = self.next_file_page() as u16;
        h[sth::VERSION_IDENT as usize] = SYMBOL_VERSION_ID as u16;
        h[1..4].copy_from_slice(&self.data.object_version.to_words());
        h[4..7].copy_from_slice(&self.data.compiler_version.to_words());
        h[7..10].copy_from_slice(&self.data.source_version.to_words());
        h[sth::FLAGS as usize] = (((self.data.interface as u32) << 15) | (self.data.module_ctx & 0x7FFF)) as u16;
        h[sth::IMPORT_CTX as usize] = self.data.import_ctx as u16;
        h[sth::OUTER_CTX as usize] = self.data.main_ctx as u16;
        let mut d = ST_HEADER_SIZE;
        let hv = HV_LENGTH as u32;
        set_block(&mut h, sth::HV, d, hv);
        d += hv;
        let size = self.own.a.top(alloc::HT);
        set_block(&mut h, sth::HT, d, size);
        d += size;
        let size = self.own.a.top(alloc::SS);
        set_block(&mut h, sth::SS, d, size);
        d += size;
        if self.data.interface {
            set_block(&mut h, sth::INNER_PACK, d, 0);
            set_block(&mut h, sth::OUTER_PACK, d, 0);
            set_block(&mut h, sth::CONST, d, 0);
        } else {
            let size = self.data.n_inner_bodies * INNER_PACK_SIZE;
            set_block(&mut h, sth::INNER_PACK, d, size);
            d += size;
            let size = (self.data.n_bodies - self.data.n_inner_bodies + 1) * OUTER_PACK_SIZE;
            set_block(&mut h, sth::OUTER_PACK, d, size);
            d += size;
            let size = self.objout_do_constant_tables(false);
            set_block(&mut h, sth::CONST, d, size);
            d += size;
        }
        for (at, table) in [(sth::SE, alloc::SE), (sth::CTX, alloc::CTX), (sth::MD, alloc::MD)] {
            let size = self.own.a.top(table);
            set_block(&mut h, at, d, size);
            d += size;
        }
        set_block(&mut h, sth::BODY, d, self.data.def_body_limit);
        d += self.own.a.top(alloc::BODY);
        set_block(&mut h, sth::EP_MAP, d, 0);
        set_block(&mut h, sth::SPARE, d, 0);
        let has_ext = self.own.a.top(alloc::EXT) != 0;
        let mut fixup_loc = 0;
        if has_ext {
            fixup_loc = self.obj.get_index();
        } else {
            for at in [sth::TREE, sth::LIT, sth::SLIT, sth::EXT] {
                set_block(&mut h, at, d, 0);
            }
            let (fg_base, fg_pages) = self.objout_set_fgt(d);
            h[sth::FG_REL_PG_BASE as usize] = fg_base as u16;
            h[sth::FG_PG_COUNT as usize] = fg_pages as u16;
        }
        self.objout_write_words(&h);
        let hash_vec = self.own.hash_vec;
        self.objout_write_words(&hash_vec);
        self.objout_write_table(alloc::HT);
        self.objout_write_table(alloc::SS);
        if !self.data.interface {
            self.objout_write_pack_tables();
            self.objout_do_constant_tables(true);
        }
        self.objout_write_table(alloc::SE);
        self.objout_write_table(alloc::CTX);
        self.objout_write_table(alloc::MD);
        self.objout_write_table(alloc::BODY);
        if has_ext {
            self.objout.lit_bias = self.own.forget_entries();
            let size = self.objout_write_extension();
            set_block(&mut h, sth::TREE, d, size);
            d += size;
            let lit_bias = self.objout.lit_bias as usize;
            let lits: Vec<u16> = self.own.a.bounds(alloc::LT)[lit_bias..].to_vec();
            let nw = lits.len() as u32;
            self.objout_write_words(&lits);
            set_block(&mut h, sth::LIT, d, nw);
            d += nw;
            set_block(&mut h, sth::SLIT, d, 0);
            self.objout_write_table(alloc::EXT);
            let size = self.own.a.top(alloc::EXT);
            set_block(&mut h, sth::EXT, d, size);
            d += size;
            let (fg_base, fg_pages) = self.objout_set_fgt(d);
            h[sth::FG_REL_PG_BASE as usize] = fg_base as u16;
            h[sth::FG_PG_COUNT as usize] = fg_pages as u16;
            self.objout_rewrite_words(fixup_loc, &h);
        }
        if !self.data.interface {
            self.next_file_page();
            let text = string_text_words(self.data.source_file.as_bytes());
            let nw = text.len() as u32;
            let n = self.data.source_file.len() as u16;
            let fg = [(FG_HEADER_SIZE + nw) as u16, self.data.fg_table.len() as u16, n, n];
            self.objout_write_words(&fg);
            self.objout_write_words(&text);
            // SymbolSegment.FGTEntry is one word.
            let entries: Vec<u16> = self.data.fg_table.iter().map(|e| e.word0).collect();
            self.objout_write_words(&entries);
        }
    }

    pub fn end_object_file(&mut self, update: bool) {
        if update {
            let save_index = self.obj.get_index();
            self.obj.set_index(self.data.fixup_loc);
            let code_seg = sg_record_words(&self.data.code_seg);
            let sym_seg = sg_record_words(&self.data.sym_seg);
            self.obj.put_words(&code_seg);
            self.obj.put_words(&sym_seg);
            let mt_root: Vec<u16> = self.data.mt_root[..self.data.mt_root_size as usize].to_vec();
            self.obj.put_words(&mt_root);
            if !self.data.interface {
                self.obj.put_word(self.data.n_bodies as u16);
                let ev: Vec<u16> = self.data.entry_vector[..self.data.n_bodies as usize].to_vec();
                self.obj.put_words(&ev);
                self.data.entry_vector = Vec::new();
            }
            self.obj.set_index(save_index);
        }
        self.data.mt_root = Vec::new();
    }
}

/// Symbols.lL: the context level of outer procedures.
const LL: u32 = 2;

/// SortPackInfo: a Shell sort of a[l..u) by hti.
fn sort_pack_info(a: &mut [OuterPack], l: u32, u: u32) {
    let mut h = u - l;
    loop {
        h /= 2;
        for k in (l + h)..u {
            let mut i = k;
            let mut j = k - h;
            let key = a[k as usize].hti;
            let t = a[k as usize];
            while key < a[j as usize].hti {
                a[i as usize] = a[j as usize];
                i = j;
                if j < l + h {
                    break;
                }
                j -= h;
            }
            a[i as usize] = t;
        }
        if h <= 1 {
            break;
        }
    }
}
