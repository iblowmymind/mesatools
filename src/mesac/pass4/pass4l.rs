//! Pass4L: storage layout (Pass4L.mesa): sizes of types, entry point
//! assignment, frame layout, parameter records and record layout.

use super::super::log::ec;
use super::super::symops::{bits_for_range, BitAddress};
use super::super::symtab::*;
use super::super::Compiler;
use super::bcddefs;
use super::*;

// address assignment (machine sensitive and subject to change)

const WORD_LENGTH: u32 = 16;
const BYTE_LENGTH: u32 = 8;
const WORD_FILL: u32 = WORD_LENGTH - 1;

/// PrincOps.localbase, globalbase, MaxFrameSize and SIZE[LocalOverhead].
const PRINCOPS_LOCALBASE: u32 = 0;
const PRINCOPS_GLOBALBASE: u32 = 0;
const PRINCOPS_MAX_FRAME_SIZE: u32 = 4092;
const SIZE_LOCAL_OVERHEAD: u32 = 4;

const LOCAL_ORIGIN: u32 = PRINCOPS_LOCALBASE * WORD_LENGTH;
const LOCAL_SLOTS: u32 = 8;
const GLOBAL_ORIGIN: u32 = PRINCOPS_GLOBALBASE * WORD_LENGTH;
const FRAME_LIMIT: u32 = (PRINCOPS_MAX_FRAME_SIZE - SIZE_LOCAL_OVERHEAD) * WORD_LENGTH;

const ENTRY_LIMIT: u32 = 256; // fix this for Whitney

/// SIZE[PrincOps.ControlLink].
const LINK_LENGTH: u32 = 2;

/// SymbolOps.PackedSize: ARRAY PackedBitCount [1..ByteLength] OF CARDINAL.
const PACKED_SIZE: [u32; 8] = [1, 2, 4, 4, 8, 8, 8, 8];

// profile utilities

/// VarLink.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VarLink {
    Symbol(ISEIndex),
    Body(CBTIndex),
    Empty,
}

/// VarInfo.
#[derive(Clone, Copy, Debug)]
struct VarInfo {
    link: VarLink,
    key: u32,
}

/// AllocateProfile[n].
fn allocate_profile(n: u32) -> Vec<VarInfo> { vec![VarInfo { link: VarLink::Empty, key: 0 }; n as usize] }

/// SortProfile: Shell sort, decreasing keys.
fn sort_profile(v: &mut [VarInfo]) {
    let len = v.len() as i32;
    let mut h = len;
    loop {
        h /= 2;
        for j in h..len {
            let mut i = j - h;
            let k = v[j as usize].key;
            let t = v[j as usize];
            while k > v[i as usize].key {
                v[(i + h) as usize] = v[i as usize];
                i -= h;
                if i < 0 {
                    break;
                }
            }
            v[(i + h) as usize] = t;
        }
        if h <= 1 {
            break;
        }
    }
}

/// The variables a LayoutFields frame shares with its local procedures.
struct FieldFrame {
    r_sei: RecordSEIndex,
    w: u32,
    b: u32,
    last_fillable: bool,
    last_sei: ISEIndex,
    v_origin: u32,
    max_length: u32,
    eq_lengths: bool,
    pad_end: u32,
}

/// A VarScan: [sei, output].
type VarScan<'a> = &'a mut dyn FnMut(&mut Compiler, ISEIndex, bool);

impl Compiler {
    /// BitsForType: assumes (an attempt at) prior processing by P4.DeclItem.
    pub fn p4_bits_for_type(&mut self, type_: SEIndex) -> u32 {
        let sei = self.own.under_type(type_);
        match self.own.cons_tag(sei) {
            tc::BASIC => self.own.basic_length(sei),
            tc::ENUMERATED => bits_for_range(self.own.cardinality(sei).wrapping_sub(1)),
            tc::REF => WORD_LENGTH,
            tc::TRANSFER => {
                WORD_LENGTH
                    * match self.own.xfer_mode_of(sei) {
                        xm::PORT => 4,
                        xm::PROCESS => 1,
                        _ => 2,
                    }
            }
            tc::ARRAYDESC => 2 * WORD_LENGTH,
            tc::RELATIVE => {
                let t = self.own.rel_offset_type(sei);
                self.p4_bits_for_type(t)
            }
            tc::ZONE => (if self.own.zone_mds(sei) { 1 } else { 2 }) * WORD_LENGTH,
            tc::LONG => {
                let t = self.own.long_range_type(sei);
                ((self.p4_bits_for_type(t) + WORD_FILL) / WORD_LENGTH + 1) * WORD_LENGTH
            }
            tc::REAL => 2 * WORD_LENGTH,
            _ => {
                // processing of se entry must be complete
                if !self.own.se_mark4(sei) {
                    // P4declitem has not been able to complete
                    let id = if !self.own.se_is_cons(type_) { type_ } else { ISE_NULL };
                    self.log_error_sei(ec::TYPE_LENGTH, id);
                    return 0;
                }
                match self.own.cons_tag(sei) {
                    tc::RECORD => self.own.rec_length(sei),
                    tc::ARRAY => {
                        let n = check_over(self.own.cardinality(self.own.arr_index_type(sei)));
                        let ct = self.own.arr_component_type(sei);
                        let mut b = check_over(self.p4_bits_for_type(ct));
                        if self.own.arr_packed(sei) && b <= BYTE_LENGTH {
                            b = PACKED_SIZE[(b as usize).saturating_sub(1)];
                            if n <= WORD_LENGTH / b {
                                n * b
                            } else {
                                (((n + (WORD_LENGTH / b - 1)) & 0xFFFF) / (WORD_LENGTH / b) * WORD_LENGTH) & 0xFFFF
                            }
                        } else {
                            b = ((b + WORD_FILL) / WORD_LENGTH * WORD_LENGTH) & 0xFFFF;
                            if n > 0xFFFF / b {
                                self.log_error(ec::FIELD_SIZE);
                            }
                            (n * b) & 0xFFFF
                        }
                    }
                    tc::OPAQUE => self.own.opq_length(sei),
                    tc::SUBRANGE => {
                        if self.own.sub_empty(sei) {
                            0
                        } else {
                            bits_for_range(self.own.cardinality(sei).wrapping_sub(1))
                        }
                    }
                    _ => 0,
                }
            }
        }
    }

    // entry point assignment

    fn p4l_gen_bodies(&mut self, root: BTIndex, proc_: &mut dyn FnMut(&mut Compiler, CBTIndex)) {
        let mut bti = root;
        while bti != BT_NULL {
            if self.own.bb_kind(bti) == body::CALLABLE && self.own.bb_nesting(bti) != body::CATCH {
                proc_(self, bti);
            }
            let mut next;
            if self.own.bb_first_son(bti) != BT_NULL {
                next = self.own.bb_first_son(bti);
            } else {
                loop {
                    next = self.own.bb_link_index(bti);
                    if next == BT_NULL || self.own.bb_link_which(bti) != body::PARENT {
                        break;
                    }
                    bti = next;
                }
            }
            bti = next;
        }
    }

    fn p4l_body_refs(&mut self, bti: CBTIndex) -> u32 {
        let mut count = 0u32;
        let sei = self.own.bb_id(bti);
        if sei != ISE_NULL {
            let node = self.own.id_value(sei);
            self.scan_list(self.own.son(node, 1), &mut |c, t| {
                count = match t.kind() {
                    L::Symbol(index) => (count + c.own.id_info(index)) & 0xFFFF,
                    k => panic!("BodyRefs: {k:?}"),
                };
            });
        }
        count
    }

    pub fn p4_assign_entries(&mut self, root_bti: BTIndex) {
        let n_entries = self.data.n_bodies.max(self.data.n_sig_codes);
        if n_entries > ENTRY_LIMIT {
            self.log_error_n(ec::BODY_ENTRIES, (n_entries - ENTRY_LIMIT) as i32);
        }
        let mut profile = allocate_profile(self.data.n_bodies);
        let mut k = 0usize;
        self.p4l_gen_bodies(root_bti, &mut |c, bti| {
            // AssignSlot
            if !c.own.bb_inline(bti) && c.own.bb_info_mark(bti) == body::INTERNAL {
                let n = c.p4l_body_refs(bti);
                profile[k].link = VarLink::Body(bti);
                if c.own.bb_nesting(bti) == body::INNER {
                    c.own.set_bb_frame_offset(bti, n);
                    profile[k].key = 0;
                } else {
                    profile[k].key = n;
                }
                k += 1;
            }
        });
        if self.data.switch('s') {
            sort_profile(&mut profile);
        }
        let mut i = 1u32;
        for p in &profile {
            let bti = match p.link {
                VarLink::Body(index) => index,
                l => panic!("AssignEntries: {l:?}"),
            };
            if bti == ROOT_BTI {
                self.own.set_bb_entry_index(bti, 0);
            } else {
                self.own.set_bb_entry_index(bti, i);
                i += 1;
            }
        }
    }

    // frame layout

    fn p4l_gen_ctx_vars(&mut self, ctx: CTXIndex, p: VarScan, output: bool) {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) {
                p(self, sei, output);
            }
            sei = self.own.next_se(sei);
        }
    }

    fn p4l_gen_body_vars(&mut self, bti: CBTIndex, p: VarScan) {
        let type_ = self.own.bb_io_type(bti);
        if self.own.se_is_cons(type_) && self.own.cons_tag(type_) == tc::TRANSFER {
            let ctx = self.own.arg_ctx(self.own.xfer_type_in(type_));
            self.p4l_gen_ctx_vars(ctx, p, false);
            let ctx = self.own.arg_ctx(self.own.xfer_type_out(type_));
            self.p4l_gen_ctx_vars(ctx, p, true);
        }
        let ctx = self.own.bb_local_ctx(bti);
        self.p4l_gen_ctx_vars(ctx, p, false);
    }

    fn p4l_gen_body_procs(&mut self, bti: BTIndex, proc_: &mut dyn FnMut(&mut Compiler, CBTIndex)) {
        let mut son_bti = self.own.bb_first_son(bti);
        if son_bti != BT_NULL {
            loop {
                if self.own.bb_kind(son_bti) == body::CALLABLE
                    && !self.own.bb_inline(son_bti)
                    && self.own.bb_nesting(son_bti) != body::CATCH
                {
                    proc_(self, son_bti);
                }
                if self.own.bb_link_which(son_bti) == body::PARENT {
                    break;
                }
                son_bti = self.own.bb_link_index(son_bti);
            }
        }
    }

    fn p4l_gen_imported_vars(&mut self, p: VarScan) {
        let ctx = self.data.import_ctx;
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) {
                p(self, sei, false);
            } else {
                let type_ = self.own.under_type(self.own.id_type(sei));
                if self.own.cons_tag(type_) == tc::DEFINITION {
                    let ctx = self.own.def_ctx(type_);
                    self.p4l_gen_ctx_vars(ctx, p, false);
                }
            }
            sei = self.own.next_se(sei);
        }
    }

    fn p4l_mark_args(&mut self, sei: SEIndex) {
        let type_ = self.own.under_type(sei);
        if self.own.cons_tag(type_) == tc::TRANSFER {
            let r_sei = self.own.arg_record(self.own.xfer_type_in(type_));
            if r_sei != SE_NULL {
                let ctx = self.own.rec_field_ctx(r_sei);
                self.p4l_gen_ctx_vars(ctx, &mut |c, sei, _| c.own.set_se_mark4(sei, true), false);
                let l = self.p4_layout_args(r_sei, 0, true);
                self.own.set_rec_length(r_sei, (l * WORD_LENGTH) & 0xFFFF);
                self.own.set_se_mark4(r_sei, true);
            }
            let r_sei = self.own.arg_record(self.own.xfer_type_out(type_));
            if r_sei != SE_NULL {
                let ctx = self.own.rec_field_ctx(r_sei);
                self.p4l_gen_ctx_vars(ctx, &mut |c, sei, _| c.own.set_se_mark4(sei, true), true);
                let l = self.p4_layout_args(r_sei, 0, true);
                self.own.set_rec_length(r_sei, (l * WORD_LENGTH) & 0xFFFF);
                self.own.set_se_mark4(r_sei, true);
            }
            self.own.set_se_mark4(type_, true);
        }
    }

    /// The words of a variable's type, in bits: FromCard[nW*WordLength].
    fn p4l_var_size(&mut self, sei: ISEIndex) -> u32 {
        let t = self.own.id_type(sei);
        let n_w = check_over((self.p4_bits_for_type(t) + WORD_FILL) / WORD_LENGTH);
        (n_w * WORD_LENGTH) & 0xFFFF
    }

    /// A procedure's profile entry: InsertProc.
    fn p4l_proc_info(&self, bti: CBTIndex) -> VarInfo {
        let key = if self.own.bb_nesting(bti) == body::INNER { self.own.bb_frame_offset(bti) } else { 0 };
        VarInfo { link: VarLink::Body(bti), key }
    }

    pub fn p4_layout_locals(&mut self, bti: CBTIndex) -> u32 {
        let body_type = self.own.bb_io_type(bti);
        let mut origin = if self.own.bb_level(bti) == LL { LOCAL_ORIGIN } else { LOCAL_ORIGIN + WORD_LENGTH };
        if !self.own.se_mark4(body_type) {
            self.p4l_mark_args(body_type);
        }
        let mut v_i = 0usize;
        self.p4l_gen_body_vars(bti, &mut |c, sei, output| {
            if c.own.id_hash(sei) != HT_NULL || c.own.id_extended(sei) || !output {
                v_i += 1;
            }
        });
        self.p4l_gen_body_procs(bti, &mut |c, bti| {
            if c.own.bb_info_mark(bti) == body::INTERNAL {
                v_i += 1;
            }
        });
        let mut v_profile = allocate_profile(v_i as u32);
        v_i = 0;
        self.p4l_gen_body_vars(bti, &mut |c, sei, output| {
            let save_index = c.data.text_index;
            let node = c.own.id_value(sei);
            if node != 0 {
                c.data.text_index = c.own.tn_info(node);
            }
            if c.own.id_hash(sei) != HT_NULL || c.own.id_extended(sei) || !output {
                v_profile[v_i] = VarInfo { link: VarLink::Symbol(sei), key: c.own.id_info(sei) };
                v_i += 1;
            }
            // (the output test suppresses the message for the return record)
            if c.own.id_info(sei) == 0 && c.own.id_hash(sei) != HT_NULL && !output && node != 0 {
                c.log_warning_sei(ec::UNUSED_ID, sei);
            }
            let size = c.p4l_var_size(sei);
            c.own.set_id_info(sei, size);
            c.own.set_id_value(sei, 0);
            c.data.text_index = save_index;
        });
        self.p4l_gen_body_procs(bti, &mut |c, bti| {
            if c.own.bb_info_mark(bti) == body::INTERNAL {
                v_profile[v_i] = c.p4l_proc_info(bti);
                v_i += 1;
            }
        });
        let id = self.own.bb_id(bti);
        let name = self.own.ht_name(self.own.id_hash(id));
        self.p4l_note_locals(name, &v_profile);
        sort_profile(&mut v_profile);
        origin = self.p4l_assign_vars(&mut v_profile, origin, LOCAL_ORIGIN + LOCAL_SLOTS * WORD_LENGTH);
        let length = self.p4l_assign_vars(&mut v_profile, origin, FRAME_LIMIT);
        self.p4l_check_frame_overflow(&v_profile);
        length
    }

    /// Keep how often the variables of a frame, or of a block, are named.
    fn p4l_note_locals(&mut self, of: String, v: &[VarInfo]) {
        let v = v.iter().map(|p| match p.link {
            VarLink::Symbol(sei) => (self.own.ht_name(self.own.id_hash(sei)), p.key),
            VarLink::Body(bti) => (self.own.ht_name(self.own.id_hash(self.own.bb_id(bti))), p.key),
            VarLink::Empty => (String::new(), p.key),
        }).collect();
        self.data.locals.push((of, v));
    }

    pub fn p4_layout_globals(&mut self, bti: CBTIndex, stopping: bool, fragments: bool) -> u32 {
        let mut origin = GLOBAL_ORIGIN;
        if !self.own.se_mark4(self.own.bb_io_type(bti)) {
            panic!("LayoutGlobals: body type not processed");
        }
        let (mut v_i, mut x_i) = (0usize, 0usize);
        {
            let mut count_var = |c: &mut Compiler, sei: ISEIndex, output: bool| {
                let ctx = c.own.id_ctx(sei);
                if c.own.ctx_tag(ctx) == ctx_tag::IMPORTED || ctx == c.data.import_ctx {
                    x_i += 1;
                } else if c.own.id_hash(sei) != HT_NULL || c.own.id_extended(sei) || !output {
                    v_i += 1;
                }
            };
            self.p4l_gen_body_vars(bti, &mut count_var);
            self.p4l_gen_imported_vars(&mut count_var);
        }
        let mut v_profile = allocate_profile(v_i as u32);
        let mut x_profile = allocate_profile(x_i as u32);
        v_i = 0;
        x_i = 0;
        {
            let mut insert_var = |c: &mut Compiler, sei: ISEIndex, output: bool| {
                let ctx = c.own.id_ctx(sei);
                if c.own.ctx_tag(ctx) == ctx_tag::IMPORTED || ctx == c.data.import_ctx {
                    x_profile[x_i] = VarInfo { link: VarLink::Symbol(sei), key: c.own.id_info(sei) };
                    x_i += 1;
                    if c.own.id_info(sei) == 0 && !c.own.id_public(sei) {
                        c.log_warning_sei(ec::UNUSED_ID, sei);
                    }
                    let t = c.own.id_type(sei);
                    let size = check_over((c.p4_bits_for_type(t) + WORD_FILL) / WORD_LENGTH * WORD_LENGTH);
                    c.own.set_id_info(sei, size);
                } else {
                    let save_index = c.data.text_index;
                    let node = c.own.id_value(sei);
                    if node != 0 {
                        c.data.text_index = c.own.tn_info(node);
                    }
                    if c.own.id_hash(sei) != HT_NULL || c.own.id_extended(sei) || !output {
                        v_profile[v_i] = VarInfo { link: VarLink::Symbol(sei), key: c.own.id_info(sei) };
                        v_i += 1;
                    }
                    if c.own.id_info(sei) == 0
                        && !c.data.interface
                        && !c.own.id_public(sei)
                        && c.own.id_hash(sei) != HT_NULL
                        && node != 0
                    {
                        c.log_warning_sei(ec::UNUSED_ID, sei);
                    }
                    let size = c.p4l_var_size(sei);
                    c.own.set_id_info(sei, size);
                    c.own.set_id_value(sei, 0);
                    c.data.text_index = save_index;
                }
            };
            self.p4l_gen_body_vars(bti, &mut insert_var);
            self.p4l_gen_imported_vars(&mut insert_var);
        }
        for (import, l) in [(true, &x_profile), (false, &v_profile)] {
            for p in l.iter() {
                let VarLink::Symbol(sei) = p.link else { continue };
                let (name, class) = self.own.mentioned(sei);
                let class = if import { class } else { 2 + self.own.id_info(sei) / WORD_LENGTH };
                self.data.mentions.push((class, name, p.key));
            }
        }
        if self.data.switch('s') {
            sort_profile(&mut v_profile);
            sort_profile(&mut x_profile);
        }
        self.p4l_assign_imports(&mut x_profile, 0, 256 * WORD_LENGTH * LINK_LENGTH);
        // adjust for system uses of global 0
        if stopping {
            origin += WORD_LENGTH;
        } else if fragments {
            // avoid fragment (length >= 2*WordLength) overlay of global 0 (used for start traps)
            origin = self.p4l_assign_vars(&mut v_profile, origin, GLOBAL_ORIGIN + WORD_LENGTH).max(GLOBAL_ORIGIN + WORD_LENGTH);
        }
        origin = self.p4l_assign_vars(&mut v_profile, origin, FRAME_LIMIT);
        let length = origin.max(GLOBAL_ORIGIN + WORD_LENGTH);
        self.p4l_check_frame_overflow(&v_profile);
        self.p4l_check_frame_overflow(&x_profile);
        length
    }

    pub fn p4_check_block(&mut self, bti: BTIndex) {
        let ctx = self.own.bb_local_ctx(bti);
        self.p4l_gen_ctx_vars(
            ctx,
            &mut |c, sei, _| {
                let save_index = c.data.text_index;
                let node = c.own.id_value(sei);
                if node != 0 {
                    c.data.text_index = c.own.tn_info(node);
                    if c.own.id_info(sei) == 0 {
                        c.log_warning_sei(ec::UNUSED_ID, sei);
                    }
                }
                c.data.text_index = save_index;
            },
            false,
        );
    }

    pub fn p4_layout_block(&mut self, bti: BTIndex, origin: u32) -> u32 {
        let ctx = self.own.bb_local_ctx(bti);
        let mut v_i = 0usize;
        self.p4l_gen_ctx_vars(ctx, &mut |_, _, _| v_i += 1, false);
        self.p4l_gen_body_procs(bti, &mut |c, bti| {
            if c.own.bb_info_mark(bti) == body::INTERNAL {
                v_i += 1;
            }
        });
        let mut v_profile = allocate_profile(v_i as u32);
        v_i = 0;
        self.p4l_gen_ctx_vars(
            ctx,
            &mut |c, sei, _| {
                v_profile[v_i] = VarInfo { link: VarLink::Symbol(sei), key: c.own.id_info(sei) };
                v_i += 1;
                let size = c.p4l_var_size(sei);
                c.own.set_id_info(sei, size);
                c.own.set_id_value(sei, 0);
            },
            false,
        );
        self.p4l_gen_body_procs(bti, &mut |c, bti| {
            if c.own.bb_info_mark(bti) == body::INTERNAL {
                v_profile[v_i] = c.p4l_proc_info(bti);
                v_i += 1;
            }
        });
        self.p4l_note_locals(String::new(), &v_profile);
        sort_profile(&mut v_profile);
        let length = self.p4l_assign_vars(&mut v_profile, origin, FRAME_LIMIT);
        self.p4l_check_frame_overflow(&v_profile);
        length
    }

    pub fn p4_layout_interface(&mut self, bti: CBTIndex) -> u32 {
        let mut ep_n = 0u32;
        let mut sei = self.own.first_ctx_se(self.own.bb_local_ctx(bti));
        while sei != ISE_NULL {
            match self.own.link_mode(sei) {
                linkage::VAL | linkage::REF => {
                    self.own.set_id_link_space(sei, true);
                    self.own.set_id_value(sei, ep_n);
                    ep_n += 1;
                }
                linkage::TYPE => {
                    self.own.set_id_value(sei, ep_n);
                    ep_n += 1;
                }
                _ => {}
            }
            sei = self.own.next_se(sei);
        }
        let n_entries = ep_n;
        if n_entries > ENTRY_LIMIT {
            self.log_error_n(ec::INTERFACE_ENTRIES, (n_entries - ENTRY_LIMIT) as i32);
        }
        n_entries
    }

    fn p4l_check_frame_overflow(&mut self, profile: &[VarInfo]) {
        for p in profile {
            match p.link {
                VarLink::Symbol(index) => self.log_error_sei(ec::ADDRESS_OVERFLOW, index),
                VarLink::Body(index) => {
                    let id = self.own.bb_id(index);
                    self.log_error_sei(ec::ADDRESS_OVERFLOW, id);
                }
                VarLink::Empty => {}
            }
        }
    }

    fn p4l_align(&self, offset: u32, item: VarLink) -> u32 {
        let quad = |o: u32| (((o + WORD_LENGTH) & 0xFFFF) / (4 * WORD_LENGTH) * (4 * WORD_LENGTH) + 2 * WORD_LENGTH) & 0xFFFF;
        match item {
            VarLink::Body(_) => quad(offset),
            VarLink::Symbol(index) => {
                if self.own.xfer_mode(self.own.id_type(index)) == xm::PORT {
                    quad(offset)
                } else {
                    offset
                }
            }
            VarLink::Empty => offset,
        }
    }

    fn p4l_bit_width(&self, item: VarLink) -> u32 {
        match item {
            VarLink::Symbol(index) => self.own.id_info(index),
            VarLink::Body(_) => WORD_LENGTH * 2,
            VarLink::Empty => 0,
        }
    }

    fn p4l_assign_base(&mut self, item: VarLink, base: u32) {
        match item {
            VarLink::Symbol(sei) => {
                self.own.set_id_value(sei, BitAddress { wd: base / WORD_LENGTH, bd: 0 }.to_unspec());
                self.own.set_se_mark4(sei, true);
            }
            VarLink::Body(bti) => {
                if self.own.bb_nesting(bti) == body::INNER {
                    self.own.set_bb_frame_offset(bti, base / WORD_LENGTH);
                } else {
                    panic!("AssignBase: not an inner body");
                }
            }
            VarLink::Empty => {}
        }
    }

    fn p4l_assign_vars(&mut self, profile: &mut [VarInfo], origin: u32, limit: u32) -> u32 {
        let len = profile.len() as i32;
        let mut next = 0i32;
        let mut start = origin;
        let mut remainder = if origin < limit { limit - origin } else { 0 };
        while next < len {
            let mut i = next;
            let mut found = false;
            let mut skips = false;
            while !found && i < len {
                let t = profile[i as usize].link;
                if t != VarLink::Empty {
                    let base = self.p4l_align(start, t);
                    let length = self.p4l_bit_width(t);
                    let delta = base.wrapping_sub(start) & 0xFFFF;
                    if ((length + delta) & 0xFFFF) <= remainder {
                        let limit = (base + length) & 0xFFFF;
                        let mut sub_base = start;
                        let mut n_refs = 0u32;
                        let mut j = i + 1;
                        while j < len && sub_base < limit {
                            let l = profile[j as usize].link;
                            if l != VarLink::Empty {
                                let sub_length = self.p4l_bit_width(l);
                                let sub_delta = self.p4l_align(sub_base, l).wrapping_sub(sub_base) & 0xFFFF;
                                if ((sub_delta + sub_length) & 0xFFFF) > (limit.wrapping_sub(sub_base) & 0xFFFF) {
                                    break;
                                }
                                sub_base = (sub_base + sub_delta + sub_length) & 0xFFFF;
                                n_refs = (n_refs + profile[j as usize].key) & 0xFFFF;
                            }
                            j += 1;
                        }
                        if n_refs <= profile[i as usize].key || !self.data.switch('s') {
                            found = true;
                            self.p4l_assign_base(t, base);
                            profile[i as usize].link = VarLink::Empty;
                            if base != start && self.data.switch('s') {
                                self.p4l_assign_vars(profile, start, base);
                            }
                            start = limit;
                            remainder = remainder.wrapping_sub(length + delta) & 0xFFFF;
                        } else if !skips {
                            skips = true;
                            next = i;
                        }
                    }
                }
                i += 1;
                if !skips {
                    next = i;
                }
            }
        }
        start
    }

    fn p4l_assign_imports(&mut self, profile: &mut [VarInfo], origin: u32, limit: u32) {
        let len = profile.len() as u32;
        let mut i = len;
        let mut n_procs = len;
        while i != 0 {
            i -= 1;
            if let VarLink::Symbol(index) = profile[i as usize].link {
                if self.own.xfer_mode(self.own.id_type(index)) != xm::PROC {
                    n_procs -= 1;
                    let v = profile[i as usize];
                    for j in i..n_procs {
                        profile[j as usize] = profile[(j + 1) as usize];
                    }
                    profile[n_procs as usize] = v;
                }
            }
        }
        // the frame link fragment begins at origin
        self.data.link_count = len;
        if !self.data.interface {
            self.append_bcd_word(len);
        }
        i = len;
        let mut next = ((origin + len * WORD_LENGTH * LINK_LENGTH) & 0xFFFF).min(limit);
        while !(i == 0 || next == origin) {
            i -= 1;
            let t = profile[i as usize].link;
            profile[i as usize].link = VarLink::Empty;
            if !self.data.interface {
                if let VarLink::Symbol(sei) = t {
                    let dlink = self.own.id_value(sei);
                    if self.own.id_info(sei) != LINK_LENGTH * WORD_LENGTH {
                        panic!("AssignImports: link size");
                    }
                    let link = bcddefs::proc_link(dummy_link_gfi(dlink), dummy_link_ep(dlink));
                    next -= LINK_LENGTH * WORD_LENGTH;
                    self.append_bcd_words(&link);
                    self.own.set_id_value(sei, BitAddress { wd: next / WORD_LENGTH, bd: 0 }.to_unspec());
                    self.own.set_id_link_space(sei, true);
                }
            }
        }
    }

    // parameter record layout

    pub fn p4_layout_args(&mut self, arg_record: RecordSEIndex, origin: u32, body: bool) -> u32 {
        let mut w = origin;
        if arg_record != SE_NULL {
            let ctx = self.own.rec_field_ctx(arg_record);
            let mut sei = self.own.first_ctx_se(ctx);
            while sei != ISE_NULL {
                let t = self.own.id_type(sei);
                let n_w = check_over((self.p4_bits_for_type(t) + WORD_FILL) / WORD_LENGTH);
                if n_w == 0 {
                    self.log_error_sei(ec::SIZE_CLASH, sei);
                }
                if !body {
                    self.own.set_id_info(sei, (n_w * WORD_LENGTH) & 0xFFFF);
                    self.own.set_id_value(sei, BitAddress { wd: w, bd: 0 }.to_unspec());
                }
                w = (w + n_w) & 0xFFFF;
                sei = self.own.next_se(sei);
            }
        }
        w
    }

    // record layout

    fn p4l_bit_offset(&self, sei: ISEIndex) -> u32 {
        let t = BitAddress::from_unspec(self.own.id_value(sei));
        (t.wd * WORD_LENGTH + t.bd) & 0xFFFF
    }

    fn p4l_scan_variants(&mut self, case_ctx: CTXIndex, proc_: &mut dyn FnMut(&mut Compiler, RecordSEIndex) -> bool) -> bool {
        let mut sei = self.own.first_ctx_se(case_ctx);
        while sei != ISE_NULL {
            let r_sei: SEIndex = self.own.id_info(sei);
            if self.own.se_is_cons(r_sei) {
                if self.own.cons_tag(r_sei) == tc::RECORD {
                    if proc_(self, r_sei) {
                        return true;
                    }
                } else {
                    panic!("ScanVariants: not a record");
                }
            }
            // (ids are skipped: multiple identifiers)
            sei = self.own.next_se(sei);
        }
        false
    }

    pub fn p4_layout_fields(&mut self, r_sei: RecordSEIndex, offset: u32) {
        let mut fr = FieldFrame {
            r_sei,
            w: offset / WORD_LENGTH,
            b: offset % WORD_LENGTH,
            last_fillable: false,
            last_sei: ISE_NULL,
            v_origin: 0,
            max_length: 0,
            eq_lengths: false,
            pad_end: 0,
        };
        let ctx = self.own.rec_field_ctx(r_sei);
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) {
                let type_ = self.own.under_type(self.own.id_type(sei));
                match self.own.cons_tag(type_) {
                    tc::UNION => {
                        let controlled = self.own.union_controlled(type_);
                        let tag_sei = self.own.union_tag_sei(type_);
                        let case_ctx = self.own.union_case_ctx(type_);
                        if !controlled {
                            self.own.set_id_value(sei, BitAddress { wd: fr.w, bd: fr.b }.to_unspec());
                        } else {
                            self.p4l_assign_field(&mut fr, tag_sei);
                            let v = self.own.id_value(tag_sei);
                            self.own.set_id_value(sei, v);
                        }
                        if fr.last_fillable && fr.b != 0 && !self.p4l_scan_variants(case_ctx, &mut |c, v| c.p4l_find_fit(&fr, v)) {
                            self.p4l_fill_word(&fr, fr.last_sei);
                            fr.w += 1;
                            fr.b = 0;
                        }
                        fr.v_origin = (fr.w * WORD_LENGTH + fr.b) & 0xFFFF;
                        fr.max_length = fr.v_origin;
                        self.p4l_scan_variants(case_ctx, &mut |c, v| {
                            // AssignVariant
                            c.p4_layout_fields(v, fr.v_origin);
                            fr.max_length = c.own.rec_length(v).max(fr.max_length);
                            false
                        });
                        fr.pad_end = if fr.max_length < WORD_LENGTH {
                            fr.max_length
                        } else {
                            (((fr.v_origin + WORD_FILL) / WORD_LENGTH).max(1) * WORD_LENGTH) & 0xFFFF
                        };
                        fr.eq_lengths = true;
                        self.p4l_scan_variants(case_ctx, &mut |c, v| c.p4l_pad_variant(&mut fr, v));
                        self.own.set_union_equal_lengths(type_, fr.eq_lengths);
                        let tag_size = if controlled { self.own.id_info(tag_sei) } else { 0 };
                        self.own.set_id_info(sei, (fr.max_length.wrapping_sub(fr.v_origin) + tag_size) & 0xFFFF);
                        fr.w = fr.max_length / WORD_LENGTH;
                        fr.b = fr.max_length % WORD_LENGTH;
                        fr.last_fillable = false;
                    }
                    tc::SEQUENCE => {
                        if !self.own.seq_controlled(type_) {
                            self.own.set_id_value(sei, BitAddress { wd: fr.w, bd: fr.b }.to_unspec());
                        } else {
                            let tag_sei = self.own.seq_tag_sei(type_);
                            self.p4l_assign_field(&mut fr, tag_sei);
                            let v = self.own.id_value(tag_sei);
                            self.own.set_id_value(sei, v);
                        }
                        if fr.last_fillable && fr.b != 0 {
                            self.p4l_fill_word(&fr, fr.last_sei);
                            fr.w += 1;
                            fr.b = 0;
                        }
                        let info = (fr.w * WORD_LENGTH + fr.b).wrapping_sub(self.p4l_bit_offset(sei)) & 0xFFFF;
                        self.own.set_id_info(sei, info);
                        fr.last_fillable = false;
                    }
                    _ => self.p4l_assign_field(&mut fr, sei),
                }
            }
            sei = self.own.next_se(sei);
        }
        if fr.last_fillable && fr.b != 0 && fr.w > 0 {
            self.p4l_fill_word(&fr, fr.last_sei);
            fr.b = 0;
            fr.w += 1;
        }
        self.own.set_rec_length(r_sei, (fr.w * WORD_LENGTH + fr.b) & 0xFFFF);
    }

    /// LayoutFields' AssignField.
    fn p4l_assign_field(&mut self, fr: &mut FieldFrame, sei: ISEIndex) {
        const MAX_RECORD_SIZE: u32 = 0xFFFF / WORD_LENGTH + 1;
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(self.own.id_value(sei));
        let t = self.own.id_type(sei);
        let n = check_over(self.p4_bits_for_type(t));
        let mut n_w = n / WORD_LENGTH;
        let mut n_b = n % WORD_LENGTH;
        if n_w > 0 && n_b != 0 {
            n_w += 1;
            n_b = 0;
        }
        if (n_w > 0 || fr.b + n_b > WORD_LENGTH || n == 0) && fr.b != 0 {
            fr.w += 1;
            fr.b = 0;
        }
        self.data.text_index = save_index;
        if fr.b == 0 && fr.last_fillable {
            self.p4l_fill_word(fr, fr.last_sei);
        }
        if fr.w >= MAX_RECORD_SIZE {
            self.log_error_sei(ec::ADDRESS_OVERFLOW, sei);
        }
        self.own.set_id_info(sei, (n_w * WORD_LENGTH + n_b) & 0xFFFF);
        self.own.set_id_value(sei, BitAddress { wd: fr.w, bd: fr.b }.to_unspec());
        fr.last_sei = sei;
        fr.last_fillable = n_w == 0 && n != 0;
        fr.w = (fr.w + n_w) & 0xFFFF;
        fr.b += n_b;
        if fr.b >= WORD_LENGTH {
            fr.w += 1;
            fr.b -= WORD_LENGTH;
        }
    }

    /// LayoutFields' FillWord.
    fn p4l_fill_word(&mut self, fr: &FieldFrame, sei: ISEIndex) {
        let t = BitAddress::from_unspec(self.own.id_value(sei));
        let width = WORD_LENGTH - t.bd;
        if self.own.rec_machine_dep(fr.r_sei) && width != self.own.id_info(sei) {
            self.log_warning_sei(ec::RECORD_GAP, sei);
        }
        self.own.set_id_info(sei, width);
    }

    /// LayoutFields' FindFit.
    fn p4l_find_fit(&mut self, fr: &FieldFrame, v_sei: RecordSEIndex) -> bool {
        let mut sei = self.own.first_ctx_se(self.own.rec_field_ctx(v_sei));
        if sei == ISE_NULL {
            return false;
        }
        let type_ = self.own.under_type(self.own.id_type(sei));
        match self.own.cons_tag(type_) {
            tc::UNION => {
                if self.own.union_controlled(type_) {
                    sei = self.own.union_tag_sei(type_);
                } else {
                    let case_ctx = self.own.union_case_ctx(type_);
                    return self.p4l_scan_variants(case_ctx, &mut |c, v| c.p4l_find_fit(fr, v));
                }
            }
            tc::SEQUENCE => {
                if self.own.seq_controlled(type_) {
                    sei = self.own.seq_tag_sei(type_);
                } else {
                    return false;
                }
            }
            _ => {}
        }
        let t = self.own.id_type(sei);
        self.p4_bits_for_type(t) + fr.b <= WORD_LENGTH
    }

    /// LayoutFields' PadVariant.
    fn p4l_pad_variant(&mut self, fr: &mut FieldFrame, v_sei: RecordSEIndex) -> bool {
        let mut fill_sei = ISE_NULL;
        let ctx = self.own.rec_field_ctx(v_sei);
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if BitAddress::from_unspec(self.own.id_value(sei)).wd != fr.w {
                break;
            }
            fill_sei = sei;
            sei = self.own.next_se(sei);
        }
        if fill_sei != ISE_NULL {
            let fill_origin = self.p4l_bit_offset(fill_sei);
            let current_end = (fill_origin + self.own.id_info(fill_sei)) & 0xFFFF;
            if current_end < fr.pad_end && (current_end != 0 || fr.pad_end < WORD_LENGTH) {
                let type_ = self.own.under_type(self.own.id_type(fill_sei));
                if self.own.cons_tag(type_) == tc::UNION {
                    let save_last_sei = fr.last_sei;
                    if self.own.union_controlled(type_) {
                        fr.last_sei = self.own.union_tag_sei(type_); // for messages only
                    }
                    let case_ctx = self.own.union_case_ctx(type_);
                    self.p4l_scan_variants(case_ctx, &mut |c, v| c.p4l_pad_variant(fr, v));
                    fr.last_sei = save_last_sei;
                } else if self.own.rec_machine_dep(fr.r_sei) {
                    self.log_warning_sei(ec::RECORD_GAP, fill_sei);
                }
                self.own.set_id_info(fill_sei, fr.pad_end.wrapping_sub(fill_origin) & 0xFFFF);
            }
        } else if fr.v_origin < fr.pad_end && (fr.v_origin != 0 || fr.pad_end < WORD_LENGTH) {
            if self.own.rec_machine_dep(fr.r_sei) {
                self.log_warning_sei(ec::RECORD_GAP, fr.last_sei);
            }
            let fill_sei = self.own.make_ctx_se(HT_NULL, CTX_NULL);
            self.own.set_id_public(fill_sei, true);
            self.own.set_id_extended(fill_sei, false);
            self.own.set_id_constant(fill_sei, false);
            self.own.set_id_immutable(fill_sei, false);
            self.own.set_id_link_space(fill_sei, false);
            let id_any = self.data.id_any;
            self.own.set_id_type(fill_sei, id_any);
            self.own.set_id_value(fill_sei, BitAddress { wd: fr.w, bd: fr.b }.to_unspec());
            self.own.set_id_info(fill_sei, fr.pad_end - fr.v_origin);
            self.own.set_se_mark3(fill_sei, true);
            self.own.set_se_mark4(fill_sei, true);
            if self.own.id_linked(fill_sei) {
                let l = self.own.ctx_se_list(ctx);
                self.own.set_id_link(fill_sei, l);
            } else {
                panic!("PadVariant: fill entry not linked");
            }
            self.own.set_ctx_se_list(ctx, fill_sei);
        }
        let len = fr.max_length.min((self.own.rec_length(v_sei) + WORD_FILL) / WORD_LENGTH * WORD_LENGTH);
        self.own.set_rec_length(v_sei, len);
        if self.own.rec_length(v_sei) != fr.max_length {
            fr.eq_lengths = false;
        }
        false
    }

    pub fn p4_check_fields(&mut self, r_sei: RecordSEIndex, origin: u32) {
        let ctx = self.own.rec_field_ctx(r_sei);
        let mut v_i = 0usize;
        self.p4l_gen_ctx_vars(ctx, &mut |_, _, _| v_i += 1, false);
        let mut v_profile = allocate_profile(v_i as u32);
        v_i = 0;
        self.p4l_gen_ctx_vars(
            ctx,
            &mut |c, sei, _| {
                v_profile[v_i] = VarInfo { link: VarLink::Symbol(sei), key: c.p4l_bit_offset(sei) };
                v_i += 1;
            },
            false,
        );
        sort_profile(&mut v_profile);
        let mut b = origin;
        let mut last_sei = ISE_NULL;
        for v_i in (0..v_profile.len()).rev() {
            let sei = match v_profile[v_i].link {
                VarLink::Symbol(index) => index,
                l => panic!("CheckFields: {l:?}"),
            };
            match self.own.type_form(self.own.id_type(sei)) {
                tc::UNION => self.p4l_check_variants(sei),
                tc::SEQUENCE => {
                    if v_i != 0 {
                        self.log_error_sei(ec::RECORD_OVERLAP, sei);
                    }
                    self.p4l_check_sequence(sei);
                }
                _ => {}
            }
            let new_b = v_profile[v_i].key;
            if new_b > b {
                self.log_error_sei(ec::RECORD_GAP, last_sei);
            } else if new_b < b {
                self.log_error_sei(ec::RECORD_OVERLAP, sei);
            }
            b = (new_b + self.own.id_info(sei)) & 0xFFFF;
            last_sei = sei;
        }
        if b > WORD_LENGTH && b % WORD_LENGTH != 0 {
            self.log_error_sei(ec::RECORD_GAP, last_sei);
            b = ((b + WORD_FILL) / WORD_LENGTH * WORD_LENGTH) & 0xFFFF;
        }
        self.own.set_rec_length(r_sei, b);
    }

    fn p4l_check_variants(&mut self, sei: ISEIndex) {
        let type_ = self.own.under_type(self.own.id_type(sei));
        let mut started = false;
        let mut eq_lengths = true;
        let mut gaps = false;
        let mut max_length = 0u32;
        let mut origin = self.p4l_bit_offset(sei);
        if self.own.cons_tag(type_) != tc::UNION {
            panic!("CheckVariants: not a union");
        }
        if self.own.union_controlled(type_) {
            let tag_sei = self.own.union_tag_sei(type_);
            let new_origin = self.p4l_bit_offset(tag_sei);
            if origin != new_origin {
                self.log_error_sei(ec::FIELD_POSITION, tag_sei);
                // Don't attempt checking the variants if tag not at beginning of union.
                return;
            }
            origin = (new_origin + self.own.id_info(tag_sei)) & 0xFFFF;
        }
        let case_ctx = self.own.union_case_ctx(type_);
        self.p4l_scan_variants(case_ctx, &mut |c, r_sei| {
            // CheckVariant
            c.p4_check_fields(r_sei, origin);
            let length = c.own.rec_length(r_sei);
            if !started {
                max_length = length;
                started = true;
            } else {
                if length % WORD_LENGTH != 0 || max_length % WORD_LENGTH != 0 {
                    gaps = true;
                }
                if length != max_length {
                    max_length = length.max(max_length);
                    eq_lengths = false;
                }
            }
            false
        });
        let size = max_length.wrapping_sub(self.p4l_bit_offset(sei)) & 0xFFFF;
        self.own.set_union_equal_lengths(type_, eq_lengths);
        if gaps {
            self.log_error_sei(ec::RECORD_GAP, sei);
        }
        if self.own.id_info(sei) == 0 {
            self.own.set_id_info(sei, size);
        } else if size != self.own.id_info(sei) {
            self.log_error_sei(ec::FIELD_POSITION, sei);
        }
    }

    fn p4l_check_sequence(&mut self, sei: ISEIndex) {
        let type_ = self.own.under_type(self.own.id_type(sei));
        let mut origin = self.p4l_bit_offset(sei);
        if self.own.cons_tag(type_) != tc::SEQUENCE {
            panic!("CheckSequence: not a sequence");
        }
        if self.own.seq_controlled(type_) {
            let tag_sei = self.own.seq_tag_sei(type_);
            let new_origin = self.p4l_bit_offset(tag_sei);
            if origin != new_origin {
                self.log_error_sei(ec::FIELD_POSITION, tag_sei);
                // Don't attempt checking the variants if tag not at beginning of union.
                return;
            }
            origin = (new_origin + self.own.id_info(tag_sei)) & 0xFFFF;
        }
        if origin % WORD_LENGTH != 0 {
            self.log_error_sei(ec::FIELD_POSITION, sei);
        }
        let length = origin.wrapping_sub(self.p4l_bit_offset(sei)) & 0xFFFF;
        match self.own.id_info(sei) {
            0 => self.own.set_id_info(sei, length),
            l if l == length => {}
            _ => self.log_error_sei(ec::FIELD_POSITION, sei),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shell_sort_decreasing() {
        let mut v: Vec<VarInfo> = [3u32, 9, 1, 9, 4, 0, 7]
            .iter()
            .map(|&k| VarInfo { link: VarLink::Empty, key: k })
            .collect();
        sort_profile(&mut v);
        let keys: Vec<u32> = v.iter().map(|x| x.key).collect();
        assert_eq!(keys, vec![9, 9, 7, 4, 3, 1, 0]);
        let mut e: Vec<VarInfo> = Vec::new();
        sort_profile(&mut e);
        let mut one = vec![VarInfo { link: VarLink::Empty, key: 5 }];
        sort_profile(&mut one);
        assert_eq!(one[0].key, 5);
    }
}
