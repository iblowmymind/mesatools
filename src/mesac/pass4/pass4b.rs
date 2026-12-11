//! Pass4B: the BCD (Pass4B.mesa): the directory, imports, exports, the type
//! map and the header that pass 4 writes through CompilerUtil.
//!
//! The header (BcdDefs.BCD) is kept as its 48 words in `self.p4.bcd_header`
//! and the name string (BcdOps.NameString) as the bytes of its text in
//! `self.p4.n_string`: a NameRecord is the index of a name's first character
//! in that text, and the name's length is the byte before it (PackedString's
//! `size` overlay).

use super::super::alloc;
use super::super::log::ec;
use super::super::objout::sg_record_words;
use super::super::types;
use super::super::symops::BitAddress;
use super::super::symtab::*;
use super::super::treeops::H;
use super::super::Compiler;
use super::bcddefs::{self, hdr, mt};
use super::*;

/// An entry of typeMap: [opaque: BcdDefs.TMRecord, concrete: BcdDefs.TYPRecord].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeMapEntry {
    pub opaque: [u16; 5],
    pub concrete: [u16; 4],
}

/// firstPorted: FIRST[MDIndex] + SIZE[MDRecord].
const FIRST_PORTED: MDIndex = SIZE_MD;

fn eq_bytes(a: &[u8], b: &[u8], ignore_case: bool) -> bool {
    if ignore_case { a.eq_ignore_ascii_case(b) } else { a == b }
}

impl Compiler {
    // service routines

    pub fn p4_make_dummy_link(&mut self, ep: u32, gfi: u32) -> u32 { dummy_link(ep, gfi) }

    fn p4b_hdr(&self, i: usize) -> u32 { self.p4.bcd_header[i] as u32 }
    fn p4b_set_hdr(&mut self, i: usize, v: u32) { self.p4.bcd_header[i] = v as u16 }
    fn p4b_set_hdr_flag(&mut self, bit: u16, v: bool) {
        let w = &mut self.p4.bcd_header[hdr::FLAGS];
        if v { *w |= bit } else { *w &= !bit }
    }

    fn p4b_mdi_for_ctx(&self, ctx: CTXIndex) -> MDIndex {
        match self.own.ctx_tag(ctx) {
            ctx_tag::INCLUDED => self.own.ctx_module(ctx),
            ctx_tag::IMPORTED => self.own.ctx_module(self.own.ctx_include_link(ctx)),
            _ => OWN_MDI,
        }
    }

    fn p4b_ported_ctx(&mut self, ctx: CTXIndex) -> u32 {
        let mdi = self.p4b_mdi_for_ctx(ctx);
        self.p4b_ported_file(mdi)
    }

    fn p4b_ported_file(&mut self, mdi: MDIndex) -> u32 {
        if mdi == OWN_MDI {
            return bcddefs::FT_SELF;
        }
        let n = if mdi >= FIRST_PORTED && mdi < self.p4.last_ported {
            (mdi - FIRST_PORTED) / SIZE_MD
        } else {
            let n = (self.p4.last_ported - FIRST_PORTED) / SIZE_MD;
            let lp = self.p4.last_ported;
            self.p4b_swap_mdi(mdi, lp);
            self.p4.last_ported = lp + SIZE_MD;
            n
        };
        n * bcddefs::FT_SIZE
    }

    fn p4b_swap_mdi(&mut self, mdi1: MDIndex, mdi2: MDIndex) {
        if mdi1 == mdi2 {
            return;
        }
        let mut ctx = self.own.md_ctx(mdi1);
        while ctx != CTX_NULL {
            self.own.set_ctx_module(ctx, mdi2);
            ctx = self.own.ctx_chain(ctx);
        }
        let mut ctx = self.own.md_ctx(mdi2);
        while ctx != CTX_NULL {
            self.own.set_ctx_module(ctx, mdi1);
            ctx = self.own.ctx_chain(ctx);
        }
        for k in 0..SIZE_MD {
            let a = self.own.word(alloc::MD, mdi1 + k);
            let b = self.own.word(alloc::MD, mdi2 + k);
            self.own.set_word(alloc::MD, mdi1 + k, b);
            self.own.set_word(alloc::MD, mdi2 + k, a);
        }
    }

    fn p4b_enter_id(&mut self, id: &[u8], ignore_case: bool) -> u32 {
        let s = &mut self.p4.n_string;
        let mut i = 0usize;
        loop {
            if i == s.len() {
                // FINISHED: append [length, text]
                s.push(id.len() as u8);
                i = s.len();
                s.extend_from_slice(id);
                break;
            }
            i += 1;
            let len = s[i - 1] as usize;
            if eq_bytes(id, &s[i..i + len], ignore_case) {
                break;
            }
            i += len;
        }
        i as u32
    }

    fn p4b_enter_symbol_id(&mut self, sei: ISEIndex) -> u32 {
        let s = self.own.ht_bytes(self.own.id_hash(sei));
        self.p4b_enter_id(&s, false)
    }

    fn p4b_enter_file_id(&mut self, mdi: MDIndex) -> u32 {
        const EXT: &[u8] = b".bcd";
        let mut s = self.own.ht_bytes(self.own.md_file_id(mdi));
        if s.last() == Some(&b'.') {
            s.pop();
        }
        if s.len() > EXT.len() && s[s.len() - EXT.len()..].eq_ignore_ascii_case(EXT) {
            s.truncate(s.len() - EXT.len());
        }
        // the first Mesa 14 compiler named the files with their extension
        if self.opts.compiler == crate::mesac::compilers::MESA_14 && !s.contains(&b'.') {
            s.extend_from_slice(EXT);
        }
        self.p4b_enter_id(&s, true)
    }

    // processing directory entries (to file table)

    pub fn p4_process_directory(&mut self, t: Link) {
        self.scan_list(t, &mut |c, t| {
            let node = c.own.get_node(t);
            let sei = c.own.get_se(c.own.son(node, 1));
            let typ = c.own.under_type(c.own.id_type(sei));
            match c.own.cons_tag(typ) {
                tc::DEFINITION => {
                    let ctx = c.own.def_ctx(typ);
                    c.p4b_ported_ctx(ctx);
                }
                tc::TRANSFER => {
                    let bti = c.own.id_info(sei);
                    if bti != BT_NULL {
                        let ctx = c.own.bb_local_ctx(bti);
                        c.p4b_ported_ctx(ctx);
                    }
                }
                _ => {}
            }
        });
    }

    // relocating imported control links

    fn p4b_relocate_imports(&mut self, ctx: CTXIndex, gfi: u32) {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) {
                let ep_n = self.own.id_value(sei);
                self.own.set_id_value(sei, dummy_link(ep_n, gfi));
            }
            sei = self.own.next_se(sei);
        }
    }

    pub fn p4_assign_imports(&mut self, _t: Link) {
        let save_index = self.data.text_index;
        let mut gfi = 2;
        self.p4b_set_hdr(hdr::FIRSTDUMMY, gfi);
        if !self.data.interface {
            let mut sei = self.own.first_ctx_se(self.data.import_ctx);
            while sei != ISE_NULL {
                let node = self.own.id_value(sei);
                let typ = self.own.normal_type(self.own.under_type(self.own.id_type(sei)));
                if node != 0 {
                    // Tree.NullIndex
                    self.data.text_index = self.own.tn_info(node);
                }
                match self.own.cons_tag(typ) {
                    tc::DEFINITION => {
                        let ctx = self.own.def_ctx(typ);
                        if self.own.ctx_se_list(ctx) == ISE_NULL {
                            self.log_warning_sei(ec::UNUSED_IMPORT, sei);
                        }
                        self.p4b_relocate_imports(ctx, gfi);
                        gfi += 1;
                    }
                    tc::REF => {
                        self.own.set_id_value(sei, dummy_link(0, gfi));
                        gfi += 1;
                    }
                    _ => {}
                }
                self.own.set_se_mark4(sei, true);
                sei = self.own.next_se(sei);
            }
        }
        let first = self.p4b_hdr(hdr::FIRSTDUMMY);
        self.p4b_set_hdr(hdr::N_DUMMIES, gfi - first);
        self.data.text_index = save_index;
    }

    // writing frame fragments (link fragment written by Pass4L)

    pub fn p4_process_sym_literals(&mut self) {
        let offset = self.read_bcd_offset();
        let lf = self.p4b_hdr(hdr::LF_OFFSET);
        self.p4b_set_hdr(hdr::LF_LIMIT, offset.wrapping_sub(lf));
    }

    // writing import records

    /// ProcessImports.ProcessSei; `st` is [nImports, nextGfi, anyNamed].
    fn p4b_process_import_sei(&mut self, sei: ISEIndex, t_sei: ISEIndex, st: &mut (u32, u32, bool)) {
        let typ = self.own.normal_type(self.own.under_type(self.own.id_type(sei)));
        let name = self.p4b_enter_symbol_id(t_sei);
        let mut port = bcddefs::PORT_INTERFACE;
        let named_instance = self.own.id_hash(sei) != self.own.id_hash(t_sei);
        let mut file = 0;
        let gfi = st.1;
        match self.own.cons_tag(typ) {
            tc::DEFINITION => {
                file = self.p4b_ported_ctx(self.own.def_ctx(typ));
                self.own.set_id_value(sei, st.1);
                st.1 = self.own.id_value(sei) + 1;
            }
            tc::REF => {
                let r_type = self.own.under_type(self.own.ref_type(typ));
                port = bcddefs::PORT_MODULE;
                file = self.p4b_ported_ctx(self.own.rec_field_ctx(r_type));
                st.1 += 1;
            }
            _ => {}
        }
        st.0 += 1;
        if named_instance {
            st.2 = true;
        }
        self.append_bcd_words(&bcddefs::imp_words(name, port, named_instance, file, gfi));
    }

    pub fn p4_process_imports(&mut self, t: Link) {
        // N.B. nextGfi must be regenerated to match AssignImports
        let offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::IMP_OFFSET, offset);
        let mut st = (0u32, self.p4b_hdr(hdr::FIRSTDUMMY), false);
        if !self.data.interface {
            let mut sei = self.own.first_ctx_se(self.data.import_ctx);
            self.scan_list(t, &mut |c, t| {
                let node = c.own.get_node(t);
                let t_sei = c.own.get_se(c.own.son(node, 2));
                c.p4b_process_import_sei(sei, t_sei, &mut st);
                sei = c.own.next_se(sei);
            });
            while sei != ISE_NULL {
                self.p4b_process_import_sei(sei, sei, &mut st);
                sei = self.own.next_se(sei);
            }
        }
        self.p4b_set_hdr(hdr::N_IMPORTS, st.0);
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::IMP_LIMIT, limit);
        let offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::NT_OFFSET, offset);
        if st.2 {
            // matches importCtx prefix
            let mut impi = 0u32;
            self.scan_list(t, &mut |c, t| {
                let node = c.own.get_node(t);
                let sei = c.own.get_se(c.own.son(node, 1));
                let t_sei = c.own.get_se(c.own.son(node, 2));
                if c.own.id_hash(sei) != c.own.id_hash(t_sei) {
                    let name = c.p4b_enter_symbol_id(sei);
                    c.append_bcd_words(&bcddefs::nt_words(name, bcddefs::NAMEE_IMPORT, impi));
                }
                impi += bcddefs::IMP_SIZE;
            });
        }
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::NT_LIMIT, limit);
    }

    // the type map

    fn p4b_enter_type(&mut self, mdi: MDIndex, offset: u32, sei: ISEIndex) -> u32 {
        let entry = self.p4b_make_type_id(sei);
        let n = self.p4.map_index as usize;
        let type_id = match self.p4.type_map[..n].iter().find(|m| m.concrete == entry) {
            Some(m) => m.opaque[4] as u32,
            None => {
                let id = self.p4.type_index;
                self.p4.type_index += bcddefs::TYP_SIZE;
                id
            }
        };
        let v = self.own.md_stamp(mdi).to_words();
        let e = TypeMapEntry { opaque: [v[0], v[1], v[2], offset as u16, type_id as u16], concrete: entry };
        if self.p4.type_map.len() <= n {
            self.p4.type_map.resize(n + 1, TypeMapEntry::default());
        }
        self.p4.type_map[n] = e;
        self.p4.map_index += 1;
        type_id
    }

    /// MakeTypeId: [version: the stamp of the defining module, id: the idValue].
    fn p4b_make_type_id(&mut self, id: ISEIndex) -> [u16; 4] {
        let mut sei = id;
        loop {
            let next = self.own.id_info(sei);
            if !self.own.se_is_cons(next) {
                sei = next;
            } else {
                break;
            }
        }
        let mdi = self.p4b_mdi_for_ctx(self.own.id_ctx(sei));
        let v = self.own.md_stamp(mdi).to_words();
        [v[0], v[1], v[2], self.own.id_value(sei) as u16]
    }

    fn p4b_write_type_table(&mut self) {
        let offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::TYP_OFFSET, offset);
        let n = self.p4.map_index as usize;
        for i in 0..n {
            let map = self.p4.type_map[i].opaque[4];
            if !self.p4.type_map[..i].iter().any(|m| m.opaque[4] == map) {
                let w = self.p4.type_map[i].concrete;
                self.append_bcd_words(&w);
            }
        }
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::TYP_LIMIT, limit);
        let offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::TM_OFFSET, offset);
        for i in 0..n {
            let w = self.p4.type_map[i].opaque;
            self.append_bcd_words(&w);
        }
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::TM_LIMIT, limit);
    }

    // exports

    fn p4b_export_id(&mut self, t: Link) -> Link {
        let exp_type = self.p4_operand_type(t);
        let id = self.own.get_se(t);
        if self.own.cons_tag(exp_type) != tc::DEFINITION {
            return t;
        }
        let def_ctx = self.own.def_ctx(exp_type);
        let ctx = def_ctx;
        let module = self.own.ctx_module(ctx);
        let Some(ib) = self.copier_get_symbol_table(module) else { return t };
        let ih = H::Ext(ib);
        let map = self.own.ctx_map(ctx);
        {
            let name = self.p4b_enter_symbol_id(id);
            let mut size = 0;
            let mut type_exported = false;
            let mut i_sei = self.st(ih).first_ctx_se(map);
            while i_sei != ISE_NULL {
                match self.st(ih).link_mode(i_sei) {
                    linkage::VAL | linkage::REF => size += 1,
                    linkage::TYPE => {
                        type_exported = true;
                        size += 1;
                    }
                    _ => {}
                }
                i_sei = self.st(ih).next_se(i_sei);
            }
            let file = self.p4b_ported_ctx(def_ctx);
            self.append_bcd_words(&bcddefs::exp_words(name, size, bcddefs::PORT_INTERFACE, false, type_exported, file));
        }
        let mut used = false;
        let mut ep_n = 0u32;
        let mut i_sei = self.st(ih).first_ctx_se(map);
        while i_sei != ISE_NULL {
            let mode = self.st(ih).link_mode(i_sei);
            let mut link = bcddefs::NULL_LINK;
            let sei = {
                let ss = self.st(ih).ht_bytes(self.st(ih).id_hash(i_sei));
                let hti = self.own.find_string(&ss);
                if hti == HT_NULL {
                    ISE_NULL
                } else {
                    let s = self.own.search_context(hti, self.data.main_ctx);
                    if s == ISE_NULL { self.own.search_context(hti, self.data.module_ctx) } else { s }
                }
            };
            if sei != ISE_NULL {
                let public = self.own.id_public(sei);
                let i_type = self.st(ih).under_type(self.st(ih).id_type(i_sei));
                let private_main = !public && self.own.id_ctx(sei) == self.data.main_ctx;
                match mode {
                    linkage::VAL => {
                        let r = types::Handle { stb: H::Own, sei: self.own.under_type(self.own.id_type(sei)) };
                        if !self.types_assignable(types::Handle { stb: ih, sei: i_type }, r) {
                            if public {
                                self.log_error_sei(ec::EXPORT_CLASH, sei);
                            }
                        } else if private_main {
                            self.log_warning_sei(ec::PRIVATE_EXPORT, sei);
                        }
                        if public {
                            if !self.own.id_constant(sei) || self.own.id_extended(sei) {
                                self.log_error_sei(ec::VAR_EXPORT, sei);
                            }
                            let value = self.own.id_value(sei);
                            match self.own.xfer_mode(self.own.id_type(sei)) {
                                xm::PROGRAM => link = bcddefs::frame_link(OWN_GFI, 0),
                                xm::PROC => link = bcddefs::proc_link(OWN_GFI, dummy_link_ep(value)),
                                xm::SIGNAL | xm::ERROR => link = bcddefs::signal_link(OWN_GFI, dummy_link_ep(value)),
                                _ => {}
                            }
                        }
                    }
                    linkage::REF => {
                        let mut i_target = i_type;
                        let mut i_const = self.st(ih).id_immutable(i_sei);
                        if self.st(ih).cons_tag(i_type) == tc::LONG {
                            let r_type = self.st(ih).under_type(self.st(ih).long_range_type(i_type));
                            if self.st(ih).cons_tag(r_type) == tc::REF && self.st(ih).ref_var(r_type) {
                                i_target = self.st(ih).under_type(self.st(ih).ref_type(r_type));
                                i_const = self.st(ih).ref_read_only(r_type);
                            }
                        }
                        let r = types::Handle { stb: H::Own, sei: self.own.under_type(self.own.id_type(sei)) };
                        if !self.types_equivalent(types::Handle { stb: ih, sei: i_target }, r) {
                            if public {
                                self.log_error_sei(ec::EXPORT_CLASH, sei);
                            }
                        } else if private_main {
                            self.log_warning_sei(ec::PRIVATE_EXPORT, sei);
                        }
                        if public {
                            if self.own.id_constant(sei) {
                                self.log_error_sei(ec::VAR_EXPORT, sei);
                            } else if self.own.id_immutable(sei) && !i_const {
                                self.log_error_sei(ec::EXPORT_CLASH, sei);
                            }
                            let wd = BitAddress::from_unspec(self.own.id_value(sei)).wd;
                            link = bcddefs::frame_link(OWN_GFI, wd);
                        }
                    }
                    linkage::TYPE => {
                        if self.own.id_type(sei) != TYPE_TYPE || self.own.type_form(sei) == tc::OPAQUE {
                            if public {
                                self.log_error_sei(ec::EXPORT_CLASH, sei);
                            }
                        } else {
                            let i_value = self.st(ih).under_type(i_sei);
                            if private_main {
                                self.log_warning_sei(ec::PRIVATE_EXPORT, sei);
                            } else if self.st(ih).cons_tag(i_value) == tc::OPAQUE {
                                if self.st(ih).opq_length_known(i_value) {
                                    let len = self.st(ih).opq_length(i_value);
                                    if !self.p4_default_basic_ops(sei, len) {
                                        self.log_error_sei(ec::EXPORT_ATTR, sei);
                                    }
                                }
                            } else {
                                panic!("ExportId: exported type is not opaque");
                            }
                            if public {
                                let index = self.p4b_enter_type(module, ep_n, sei);
                                link = bcddefs::type_link(index);
                                self.p4b_set_hdr_flag(bcddefs::HF_TYPE_EXPORTED, true);
                            }
                        }
                    }
                    linkage::MANIFEST => {
                        if public && (self.own.id_type(sei) != TYPE_TYPE || self.st(ih).id_type(i_sei) != TYPE_TYPE) {
                            self.log_warning_sei(ec::VOID_EXPORT, sei);
                        }
                    }
                    _ => {}
                }
            }
            if link != bcddefs::NULL_LINK {
                used = true;
            }
            if mode != linkage::MANIFEST {
                self.append_bcd_words(&link);
                ep_n += 1;
            }
            i_sei = self.st(ih).next_se(i_sei);
        }
        self.copier_free_symbol_table(ib);
        if !used {
            self.log_warning_sei(ec::UNUSED_EXPORT, id);
        }
        t
    }

    pub fn p4_process_exports(&mut self, t: Link) -> Link {
        let n = self.own.list_length(t);
        self.p4b_set_hdr(hdr::N_EXPORTS, n);
        let offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::EXP_OFFSET, offset);
        self.p4.type_index = 0;
        self.p4.map_index = 0;
        self.p4.type_map = Vec::new();
        self.scan_list(t, &mut |c, t| {
            let node = c.own.get_node(t);
            let save_index = c.data.text_index;
            c.data.text_index = c.own.tn_info(node);
            let s = c.own.son(node, 2);
            let v = c.p4b_export_id(s);
            c.own.set_son(node, 2, v);
            c.data.text_index = save_index;
        });
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::EXP_LIMIT, limit);
        self.p4b_write_type_table();
        self.p4.type_map = Vec::new();
        t
    }

    // initialization/finalization

    fn p4b_process_files(&mut self) {
        let limit = self.own.a.top(alloc::MD) as MDIndex;
        let offset = self.read_bcd_offset();
        let mut mdi = self.p4.last_ported;
        while mdi != limit {
            if self.own.md_file(mdi) != NULL_FILE_INDEX {
                self.p4b_ported_file(mdi); // add any files opened during compilation
            }
            mdi += SIZE_MD;
        }
        self.p4b_set_hdr(hdr::FT_OFFSET, offset);
        let mut mdi = FIRST_PORTED;
        while mdi != self.p4.last_ported {
            let name = self.p4b_enter_file_id(mdi);
            let v = self.own.md_stamp(mdi).to_words();
            self.append_bcd_words(&[name as u16, v[0], v[1], v[2]]);
            mdi += SIZE_MD;
        }
        let src = self.data.source_file.clone().into_bytes();
        let name = self.p4b_enter_id(&src, true);
        let v = self.data.source_version.to_words();
        let sf = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::SOURCE_FILE, sf);
        self.append_bcd_words(&[name as u16, v[0], v[1], v[2]]);
        let limit = self.read_bcd_offset() - offset;
        self.p4b_set_hdr(hdr::FT_LIMIT, limit);
    }

    pub fn p4_init_bcd(&mut self, ids: Link) {
        let mut n_ids = self.own.list_length(ids);
        if n_ids > 1 && !self.data.interface {
            self.log_error_n(ec::LIST_LONG, (n_ids - 1) as i32);
            n_ids = 1;
        }
        self.p4.last_ported = FIRST_PORTED;
        // allocate the null name
        self.p4.n_string = vec![0];
        let ov = self.data.object_version;
        self.own.set_md_stamp(OWN_MDI, ov); // update from DIRECTORY processing
        self.start_bcd();
        self.p4.bcd_header = vec![0; bcddefs::BCD_SIZE as usize];
        self.p4b_set_hdr(hdr::VERSION_IDENT, bcddefs::VERSION_ID);
        let v = self.data.object_version.to_words();
        self.p4.bcd_header[hdr::VERSION..hdr::VERSION + 3].copy_from_slice(&v);
        let c = self.data.compiler_version.to_words();
        self.p4.bcd_header[hdr::CREATOR..hdr::CREATOR + 3].copy_from_slice(&c);
        self.p4b_set_hdr(hdr::UNPACKAGED_FILE, bcddefs::FT_NULL);
        self.p4b_set_hdr(hdr::N_CONFIGS, 0);
        self.p4b_set_hdr(hdr::N_MODULES, n_ids);
        let interface = self.data.interface;
        self.p4b_set_hdr_flag(bcddefs::HF_DEFINITIONS, interface);
        self.p4.bcd_offset = self.read_bcd_offset();
        let h = self.p4.bcd_header.clone();
        self.append_bcd_words(&h);
        // a header text (copyright notice) sits between the header and the
        // segment table; nothing points at it
        if !self.opts.header_text.is_empty() {
            let t = self.opts.header_text.clone();
            let w: Vec<u16> = t.chunks(2).map(|c| u16::from_be_bytes([c[0], *c.get(1).unwrap_or(&0)])).collect();
            self.append_bcd_words(&w);
            // the builds that wrote one left the empty tables' offsets at its length
            for k in [hdr::CT_OFFSET, hdr::SP_OFFSET, hdr::FP_OFFSET, hdr::AT_OFFSET, hdr::AP_OFFSET] {
                self.p4b_set_hdr(k, w.len() as u32);
            }
        }
        self.data.fixup_loc = self.read_bcd_index();
        let sg_offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::SG_OFFSET, sg_offset);
        let cs = sg_record_words(&self.data.code_seg);
        self.append_bcd_words(&cs);
        let ss = sg_record_words(&self.data.sym_seg);
        self.append_bcd_words(&ss);
        let mt_offset = self.read_bcd_offset();
        self.p4.mt_offset = mt_offset;
        self.p4b_set_hdr(hdr::MT_OFFSET, mt_offset);
        self.p4b_set_hdr(hdr::SG_LIMIT, mt_offset - sg_offset);
        self.data.mt_root_size = bcddefs::MT_SIZE;
        self.data.mt_root = vec![0; bcddefs::MT_SIZE as usize];
        self.data.mt_root[mt::LINKS] = if interface { bcddefs::LF_NULL as u16 } else { 0 };
        for _ in 0..n_ids {
            let r = self.data.mt_root.clone();
            self.append_bcd_words(&r);
        }
        let en_offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::EN_OFFSET, en_offset);
        self.p4b_set_hdr(hdr::MT_LIMIT, en_offset - mt_offset);
        if !interface {
            let n = self.data.n_bodies;
            self.data.entry_vector = vec![0; n as usize];
            self.append_bcd_word(n);
            // garbage for now, will be fixed up
            let ev = self.data.entry_vector.clone();
            self.append_bcd_words(&ev);
        }
        let lf_offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::LF_OFFSET, lf_offset);
        self.p4b_set_hdr(hdr::EN_LIMIT, lf_offset - en_offset);
    }

    pub fn p4_finish_bcd(&mut self, ids: Link) {
        const PAGE_SIZE: u32 = 256;
        // fill MTRecord
        if self.own.list_length(ids) > 1 {
            // complete nString now
            self.scan_list(ids, &mut |c, t| {
                let sei = c.own.get_se(t);
                c.p4b_enter_symbol_id(sei);
            });
        }
        let name = self.p4b_enter_symbol_id(self.own.bb_id(ROOT_BTI));
        let file = self.p4b_ported_ctx(self.data.main_ctx);
        self.data.code_seg.file = file as u16;
        self.data.sym_seg.file = file as u16;
        let sw = |c: &Compiler, ch: char| c.data.switch(ch);
        let mut flags: u16 = (bcddefs::LINK_LOC_DONTCARE << bcddefs::MF_LINK_LOC_SHIFT) as u16;
        // namedInstance FALSE, tableCompiled FALSE, linkspace FALSE, packed FALSE
        if !sw(self, 's') { flags |= bcddefs::MF_INITIAL }
        if self.p4.resident { flags |= bcddefs::MF_RESIDENT_FRAME }
        if sw(self, 'b') { flags |= bcddefs::MF_BOUNDS_CHECKS }
        if sw(self, 'n') { flags |= bcddefs::MF_NIL_CHECKS }
        if sw(self, 'j') { flags |= bcddefs::MF_CROSS_JUMPED }
        flags |= bcddefs::MF_PACKAGEABLE;
        // spare: OldMesaModule if /o, else NewMesaModule
        if !sw(self, 'o') { flags |= bcddefs::MF_NEW_MESA }
        let interface = self.data.interface;
        let r = &mut self.data.mt_root;
        if r.len() < bcddefs::MT_SIZE as usize {
            r.resize(bcddefs::MT_SIZE as usize, 0);
        }
        r[mt::NAME] = name as u16;
        r[mt::FILE] = file as u16;
        r[mt::CONFIG] = bcddefs::CT_NULL as u16;
        // code: [sgi: FIRST[SGIndex], offset: 0, length: 0], will be updated
        r[mt::CODE_SGI] = 0;
        r[mt::CODE_OFFSET] = 0;
        r[mt::CODE_LENGTH] = 0;
        r[mt::SSEG] = bcddefs::SG_SIZE as u16;
        r[mt::FLAGS] = flags;
        r[mt::FRAMESIZE] = 0; // will be updated
        r[mt::ENTRIES] = if interface { bcddefs::EN_NULL as u16 } else { 0 };
        r[mt::ATOMS] = bcddefs::AT_NULL as u16;
        self.p4b_process_files();
        let ss_offset = self.read_bcd_offset();
        self.p4b_set_hdr(hdr::SS_OFFSET, ss_offset);
        let ns = self.p4.n_string.clone();
        self.append_bcd_string(&ns);
        let ss_limit = self.read_bcd_offset() - ss_offset;
        self.p4b_set_hdr(hdr::SS_LIMIT, ss_limit);
        let n_pages = (self.read_bcd_offset() + (PAGE_SIZE - 1)) / PAGE_SIZE;
        let f = self.p4.bcd_header[hdr::FLAGS];
        self.p4.bcd_header[hdr::FLAGS] = (f & 0x00FF) | (((n_pages & 0xFF) as u16) << 8);
        let (off, h) = (self.p4.bcd_offset, self.p4.bcd_header.clone());
        self.update_bcd_words(off, &h);
        if interface && self.own.list_length(ids) > 1 {
            let save_name = self.data.mt_root[mt::NAME];
            let mut offset = self.p4.mt_offset;
            self.scan_list(ids, &mut |c, t| {
                let sei = c.own.get_se(t);
                let name = c.p4b_enter_symbol_id(sei);
                c.data.mt_root[mt::NAME] = name as u16;
                let size = c.data.mt_root_size as usize;
                let r = c.data.mt_root[..size].to_vec();
                c.update_bcd_words(offset, &r);
                offset += c.data.mt_root_size;
            });
            self.data.mt_root[mt::NAME] = save_name;
        }
        self.end_bcd();
        self.p4.n_string = Vec::new();
        self.p4.bcd_header = Vec::new();
    }

    pub fn p4_match_bcd(&mut self) -> bool { false }
}
