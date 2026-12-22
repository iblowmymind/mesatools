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
            let entries: Vec<u16> = self.data.fg_table.iter().map(|e| e.0).collect();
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

#[cfg(test)]
mod tests {
    //! Write IZ.bcd (Sword, a DEFINITIONS module the Mesa 14.0 compiler made)
    //! again from its own tables: the symbol segment's blocks are loaded into
    //! the compiler's tables, Pass4B writes the BCD, TableOut the symbol
    //! segment and EndObjectFile the fixups; the file must be byte-identical.
    use super::super::{alloc, symtab::*, Compiler, Options};
    use super::{INNER_PACK_SIZE, OUTER_PACK_SIZE, ST_HEADER_SIZE};
    use crate::bcd::Bcd;

    const IZ: &str = "/home/claude/yokwe/mesa-archive/Source/AMesa/14.0/Sword/Private/IZ.bcd";

    fn load(c: &mut Compiler, table: usize, words: &[u16]) {
        let base = c.own.a.words(table, words.len() as u32);
        for (i, &w) in words.iter().enumerate() {
            c.own.set_word(table, base + i as u32, w);
        }
    }

    fn first_diff(a: &[u8], b: &[u8]) -> Option<usize> {
        (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i))
    }

    /// The words of a file, and those of its first module's symbol segment.
    fn read(path: &str) -> Option<(Vec<u8>, Vec<u16>, Bcd, usize)> {
        let bytes = std::fs::read(path).ok()?;
        let words: Vec<u16> = bytes.chunks(2).map(|p| ((p[0] as u16) << 8) | *p.get(1).unwrap_or(&0) as u16).collect();
        let bcd = Bcd::parse(&words).unwrap();
        if bcd.table_compiled() {
            return None; // the TableCompiler's, not the compiler's
        }
        let m = &bcd.modules()[0];
        let sg = bcd.segment(m.sseg).unwrap();
        let start = (sg.base as usize - 1) * 256;
        Some((bytes, words, bcd, start))
    }

    /// A compiler whose tables and ComData are those the symbol segment
    /// `seg` was written from.
    fn compiler_for(seg: &[u16]) -> Compiler {
        let h = &seg[..ST_HEADER_SIZE as usize];
        let block = |at: u32| {
            let (o, n) = (h[at as usize] as usize, h[at as usize + 1] as usize);
            &seg[o..o + n]
        };
        let mut c = Compiler::new(Vec::new(), Options::default());
        c.own.a.chunkify(alloc::TREE);
        c.own.tree_initialize();
        // The trees WriteExtension wrote, each node allocated again as the
        // compiler allocates it (a chunk of at least three words), with the
        // links to its sons relocated; writing them again puts each node
        // where it was written.
        let mut map = std::collections::HashMap::new();
        let reloc = |map: &std::collections::HashMap<u32, u32>, w: u16| match Link::from_word(w).kind() {
            L::Subtree(i) if i != 0 && Link::from_word(w) != END_MARK => Link::subtree(map[&i]).word(),
            _ => w,
        };
        if h[sth::EXT as usize + 1] != 0 {
            let tree = block(sth::TREE);
            assert_eq!(&c.own.a.bounds(alloc::TREE)[..SIZE_TREE_NODE as usize], &tree[..SIZE_TREE_NODE as usize], "the null tree node");
            let mut p = SIZE_TREE_NODE as usize;
            while p < tree.len() {
                let w0 = tree[p];
                let mut nw = SIZE_TREE_NODE as usize + (w0 & 7) as usize;
                if ((w0 >> 7) & 0xFF) as u32 == nn::LIST && w0 & 7 == 0 {
                    nw = SIZE_TREE_NODE as usize + 1 + tree[p + 2..].iter().position(|&w| w == END_MARK.word()).unwrap();
                }
                let q = c.own.a.get_chunk(nw as u32, alloc::TREE);
                for k in 0..nw {
                    let v = if k < SIZE_TREE_NODE as usize { tree[p + k] } else { reloc(&map, tree[p + k]) };
                    c.own.set_word(alloc::TREE, q + k as u32, v);
                }
                map.insert(p as u32, q);
                p += nw;
            }
        }
        c.own.hash_vec.copy_from_slice(block(sth::HV));
        load(&mut c, alloc::HT, block(sth::HT));
        load(&mut c, alloc::SS, block(sth::SS));
        load(&mut c, alloc::SE, block(sth::SE));
        load(&mut c, alloc::CTX, block(sth::CTX));
        load(&mut c, alloc::MD, block(sth::MD));
        let body_top = (h[sth::EP_MAP as usize] - h[sth::BODY as usize]) as usize;
        load(&mut c, alloc::BODY, &seg[h[sth::BODY as usize] as usize..][..body_top]);
        load(&mut c, alloc::LT, block(sth::LIT));
        // The written literals' links are LTIndexes from the compile's litBias
        // (its whole literal table); pad the table to that size so that the
        // copies TableOut makes land where they did.
        let mut last = [None; LIT_HV_LENGTH];
        let (mut lti, mut bias) = (0, None);
        while lti < c.own.a.top(alloc::LT) {
            let (hv, size) = if c.own.lt_kind(lti) == lit::SHORT {
                (c.own.lt_value(lti) as usize % LIT_HV_LENGTH, SIZE_LT_SHORT)
            } else {
                let n = c.own.lt_length(lti);
                let v = (0..n).fold(0u16, |v, k| v.wrapping_add(c.own.lt_long_value(lti, k)));
                (v as usize % LIT_HV_LENGTH, SIZE_LT_LONG + n)
            };
            if c.own.lt_link(lti) != LT_NULL {
                let b = c.own.lt_link(lti) - last[hv].expect("a literal's link");
                assert!(bias.map_or(true, |x| x == b), "litBias");
                bias = Some(b);
            }
            last[hv] = Some(lti);
            lti += size;
        }
        if let Some(b) = bias {
            let pad = b - c.own.a.top(alloc::LT);
            c.own.a.words(alloc::LT, pad);
        }
        load(&mut c, alloc::EXT, block(sth::EXT));
        for exti in (0..c.own.a.top(alloc::EXT)).step_by(SIZE_EXT as usize) {
            let w = c.own.word(alloc::EXT, exti + 1);
            c.own.set_word(alloc::EXT, exti + 1, reloc(&map, w));
        }
        c.data.def_body_limit = h[sth::BODY as usize + 1] as u32;
        c.data.interface = sth_definitions_file(h);
        c.data.module_ctx = sth_directory_ctx(h);
        c.data.import_ctx = h[sth::IMPORT_CTX as usize] as u32;
        c.data.main_ctx = h[sth::OUTER_CTX as usize] as u32;
        c.own.main_ctx = c.data.main_ctx;
        c.data.object_version = Stamp::from_words(&h[1..4]);
        c.data.compiler_version = Stamp::from_words(&h[4..7]);
        c.data.source_version = Stamp::from_words(&h[7..10]);
        c.data.switches = super::super::sequencer::default_switches();
        c
    }

    /// TableOut for a PROGRAM: the package tables, the constant tables and
    /// the fine grain table, after the BCD and code pages (copied from the
    /// file). What pass 5 left in ComData is read back from the segment.
    /// A DEFINITIONS module's segment is written the same way, without these.
    fn check_table_out(path: &str) -> Result<(), String> {
        let Some((bytes, words, _, start)) = read(path) else { return Ok(()) };
        let seg = &words[start..];
        let mut c = compiler_for(seg);
        let h = &seg[..ST_HEADER_SIZE as usize];
        let fg_at = (start + h[sth::FG_REL_PG_BASE as usize] as usize * 256) * 2;
        let mut fg_name_len = 0;
        if !c.data.interface {
            fg_name_len = program_data(&mut c, seg);
        }
        c.obj.bytes = bytes[..start * 2].to_vec();
        c.obj.pos = start * 2;
        c.table_out();
        if c.data.sym_seg.base as usize != start / 256 + 1 {
            return Err(format!("{path}: symbols at page {}", c.data.sym_seg.base));
        }
        // As in the BCD's name strings, the pad byte after an odd-length
        // source file name is heap garbage in some files; it is not compared.
        let pad = fg_at + 8 + fg_name_len;
        if fg_name_len % 2 == 1 && pad < c.obj.bytes.len() {
            c.obj.bytes[pad] = bytes[pad];
        }
        if let Some(i) = first_diff(&c.obj.bytes, &bytes) {
            let w = |b: &[u8], j: usize| -> Vec<u16> { b[j.min(b.len())..(j + 16).min(b.len())].chunks(2).map(|p| u16::from_be_bytes([p[0], *p.get(1).unwrap_or(&0)])).collect() };
            let j = i & !1;
            return Err(format!(
                "{path}: first difference at symbol segment word {}: wrote {:?}, file has {:?}",
                (i - start * 2) / 2,
                w(&c.obj.bytes, j),
                w(&bytes, j)
            ));
        }
        Ok(())
    }

    /// What pass 5 left in ComData for a PROGRAM, read back from its symbol
    /// segment; returns the length of the source file name.
    fn program_data(c: &mut Compiler, seg: &[u16]) -> usize {
        let h = &seg[..ST_HEADER_SIZE as usize];
        let n = h[sth::INNER_PACK as usize + 1] as u32;
        c.data.n_inner_bodies = n / INNER_PACK_SIZE;
        let (o, n) = (h[sth::OUTER_PACK as usize] as usize, h[sth::OUTER_PACK as usize + 1] as usize);
        c.data.n_bodies = (n as u32 / OUTER_PACK_SIZE) - 1 + c.data.n_inner_bodies;
        for r in seg[o..o + n].chunks(3) {
            if (r[2] & 0xFF) as u32 == c.data.n_bodies {
                c.data.catch_bytes = r[1] as u32;
            }
        }
        let mut k = h[sth::CONST as usize] as usize;
        let nc = seg[k] as usize * 2;
        load(c, alloc::CONST, &seg[k + 1..k + 1 + nc]);
        k += 1 + nc;
        let n = seg[k] as usize;
        c.data.code_offset_list = seg[k + 1..k + 1 + n].iter().map(|&w| w as u32).collect();
        k += 1 + n;
        let n = seg[k] as usize;
        c.data.code_byte_offset_list = seg[k + 1..k + 1 + n].iter().map(|&w| w as u32).collect();
        k += 1 + n;
        let n = seg[k] as usize;
        c.data.jump_indirect_list = (0..n).map(|i| (seg[k + 1 + 2 * i] as u32, seg[k + 2 + 2 * i] as u32)).collect();
        let fg = &seg[h[sth::FG_REL_PG_BASE as usize] as usize * 256..];
        let name: Vec<u8> = fg[4..].iter().flat_map(|w| w.to_be_bytes()).take(fg[2] as usize).collect();
        c.data.source_file = String::from_utf8(name).unwrap();
        c.data.fg_table = fg[fg[0] as usize..][..fg[1] as usize]
            .iter()
            .map(|&w| super::super::comdata::FgtEntry(w))
            .collect();
        fg[2] as usize
    }

    #[test]
    fn table_out_programs() {
        const A: &str = "/home/claude/yokwe/mesa-archive/Source/AMesa/14.0/";
        for f in ["SymTool/Private/FopNames.bcd", "Tajo/Private/VersionImpl.bcd", "Compiler/Private/Calls.bcd", "Compiler/Private/CgenUtil.bcd"] {
            check_table_out(&format!("{A}{f}")).unwrap();
        }
    }

    /// TableOut over every PROGRAM BCD named in $MESAC_TABLEOUT_FILES
    /// (one path a line): `cargo test table_out_many -- --ignored`.
    #[test]
    #[ignore]
    fn table_out_many() {
        let Ok(list) = std::env::var("MESAC_TABLEOUT_FILES") else { return };
        let files = std::fs::read_to_string(list).unwrap();
        let (mut ok, mut bad) = (0, Vec::new());
        for f in files.lines() {
            match std::panic::catch_unwind(|| check_table_out(f)) {
                Ok(Ok(())) => ok += 1,
                Ok(Err(e)) => bad.push(e),
                Err(_) => bad.push(format!("{f}: panicked")),
            }
        }
        for e in &bad {
            eprintln!("{e}");
        }
        eprintln!("{ok} identical, {} different", bad.len());
    }

    /// Write a DEFINITIONS module's whole file again: the BCD by Pass4B, the
    /// symbol segment by TableOut, the fixups by EndObjectFile. The module
    /// id is the root body's; the DIRECTORY items are the other ids of the
    /// directory context, in order.
    fn check_definitions(path: &str) -> Result<(), String> {
        let Some((bytes, words, bcd, start)) = read(path) else { return Ok(()) };
        if !bcd.definitions() || bcd.n_modules() != 1 {
            return Ok(());
        }
        let mut c = compiler_for(&words[start..]);
        c.data.source_file = bcd.file_name(bcd.source_file());
        // The switches the file was compiled with, as its MTRecord shows them.
        use super::super::pass4::bcddefs as b;
        let flags = bcd.modules()[0].flags;
        for (ch, on) in [
            ('s', flags & b::MF_INITIAL == 0),
            ('b', flags & b::MF_BOUNDS_CHECKS != 0),
            ('n', flags & b::MF_NIL_CHECKS != 0),
            ('j', flags & b::MF_CROSS_JUMPED != 0),
            ('o', flags & b::MF_NEW_MESA == 0),
        ] {
            c.data.set_switch(ch, on);
        }
        let module = c.own.bb_id(ROOT_BTI);
        let ids = Link::symbol(module);
        let mut n = 0;
        let mut sei = c.own.first_ctx_se(c.data.module_ctx);
        while sei != ISE_NULL {
            if sei != module {
                c.own.push_tree(Link::symbol(sei));
                c.own.push_node(nn::ITEM, 1);
                n += 1;
            }
            sei = c.own.next_se(sei);
        }
        c.own.push_list(n);
        let directory = c.own.pop_tree();

        c.start_object_file();
        c.p4_init_bcd(ids);
        c.p4_assign_imports(TREE_NULL);
        c.p4_process_directory(directory);
        c.p4_process_imports(TREE_NULL);
        c.p4_process_exports(TREE_NULL);
        c.p4_finish_bcd(ids);
        c.table_out();
        c.end_object_file(true);

        // The pad byte after an odd-length name string is whatever the
        // compiler's heap held there ('o' in IZ.bcd); it is not compared.
        let mut out = c.obj.bytes.clone();
        let ss = bcd.table(crate::bcd::T::Ss).0 as usize * 2;
        let n = ((bytes[ss] as usize) << 8) | bytes[ss + 1] as usize;
        if n % 2 == 1 && ss + 4 + n < out.len() {
            out[ss + 4 + n] = bytes[ss + 4 + n];
        }
        let out = &out;
        if let Some(i) = first_diff(out, &bytes) {
            let j = i & !1;
            return Err(format!(
                "{path}: first difference at byte {i} (word {}): wrote {:?}, file has {:?} (lengths {} and {})",
                i / 2,
                &out[j.min(out.len())..(j + 8).min(out.len())],
                &bytes[j.min(bytes.len())..(j + 8).min(bytes.len())],
                out.len(),
                bytes.len()
            ));
        }
        Ok(())
    }

    #[test]
    fn rewrite_iz_bcd() {
        check_definitions(IZ).unwrap();
    }

    /// The whole file of every DEFINITIONS BCD named in
    /// $MESAC_DEFS_FILES (one path a line): `cargo test definitions_many
    /// -- --ignored`.
    #[test]
    #[ignore]
    fn definitions_many() {
        let Ok(list) = std::env::var("MESAC_DEFS_FILES") else { return };
        let files = std::fs::read_to_string(list).unwrap();
        let (mut ok, mut bad) = (0, Vec::new());
        for f in files.lines() {
            match std::panic::catch_unwind(|| check_definitions(f)) {
                Ok(Ok(())) => ok += 1,
                Ok(Err(e)) => bad.push(e),
                Err(_) => bad.push(format!("{f}: panicked")),
            }
        }
        for e in &bad {
            eprintln!("{e}");
        }
        eprintln!("{ok} identical (or skipped), {} different", bad.len());
    }
}
