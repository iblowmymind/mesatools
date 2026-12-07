//! SymbolPack: queries on a symbol table (own or read from a segment).

use super::alloc::{BODY, EXT};
use super::symtab::*;

/// HashValue of a name.
pub fn hash_value(s: &[u8]) -> usize {
    // EnterHashMark's empty name (offset 1 in "  ") reads two blanks, which mask to 0.
    if s.is_empty() { return 0 }
    let n = s.len() as u16;
    let mask = 0o337u16;
    let v = ((s[0] as u16 & mask).wrapping_mul(0o177)).wrapping_add(s[s.len() - 1] as u16 & mask);
    ((v ^ n.wrapping_mul(0o17)) as usize) % HV_LENGTH
}

/// SymbolOps.PackedSize, indexed by PackedBitCount [1..ByteLength]: use `PACKED_SIZE[n - 1]`.
pub const PACKED_SIZE: [u32; 8] = [1, 2, 4, 4, 8, 8, 8, 8];

/// BitAddress: word and bit offset, packed as an Unspec (wd 12 bits, bd 4 bits).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct BitAddress { pub wd: u32, pub bd: u32 }
impl BitAddress {
    pub fn from_unspec(u: u32) -> BitAddress { BitAddress { wd: (u >> 4) & 0xFFF, bd: u & 0xF } }
    pub fn to_unspec(self) -> u32 { ((self.wd & 0xFFF) << 4) | (self.bd & 0xF) }
}

pub fn bits_for_range(max_value: u32) -> u32 {
    let mut n_bits = 1u32;
    let mut field_max = 1u32;
    while n_bits < WORD_LENGTH && field_max < max_value { n_bits += 1; field_max = 2 * field_max + 1 }
    n_bits
}

impl SymTab {
    pub fn find_string(&self, s: &[u8]) -> HTIndex {
        let mut hti = self.hash_vec[hash_value(s)] as u32;
        while hti != HT_NULL {
            if self.ht_bytes(hti) == s { break }
            hti = self.ht_link(hti);
        }
        hti
    }
    pub fn ctx_entries(&self, ctx: CTXIndex) -> u32 {
        if ctx == CTX_NULL { return 0 }
        if self.ctx_tag(ctx) == ctx_tag::INCLUDED && !self.ctx_reset(ctx) { return 0 }
        let mut n = 0;
        let mut sei = self.first_ctx_se(ctx);
        while sei != SE_NULL { n += 1; sei = self.next_se(sei) }
        n
    }
    pub fn first_ctx_se(&self, ctx: CTXIndex) -> ISEIndex { if ctx == CTX_NULL { ISE_NULL } else { self.ctx_se_list(ctx) } }
    pub fn next_se(&self, sei: ISEIndex) -> ISEIndex {
        if sei == SE_NULL || self.se_is_cons(sei) { return ISE_NULL }
        match self.id_link_tag(sei) {
            link_tag::SEQUENTIAL => sei + SIZE_ID_SEQUENTIAL,
            link_tag::LINKED => self.id_link(sei),
            _ => ISE_NULL,
        }
    }
    pub fn search_context(&self, hti: HTIndex, ctx: CTXIndex) -> ISEIndex {
        if ctx != CTX_NULL && hti != HT_NULL {
            let root = self.ctx_se_list(ctx);
            let mut sei = root;
            loop {
                if sei == SE_NULL { break }
                if self.id_hash(sei) == hti { return sei }
                match self.id_link_tag(sei) {
                    link_tag::SEQUENTIAL => sei += SIZE_ID_SEQUENTIAL,
                    link_tag::LINKED => { sei = self.id_link(sei); if sei == root { break } }
                    _ => break,
                }
            }
        }
        ISE_NULL
    }
    pub fn sei_for_value(&self, value: u32, ctx: CTXIndex) -> ISEIndex {
        let mut sei = self.first_ctx_se(ctx);
        while sei != ISE_NULL { if self.id_value(sei) == value { return sei } sei = self.next_se(sei) }
        ISE_NULL
    }
    pub fn find_mdi(&self, stamp: Stamp) -> MDIndex {
        let mut mdi = 0;
        while mdi != self.md_limit { if self.md_stamp(mdi) == stamp { return mdi } mdi += SIZE_MD }
        MD_NULL
    }
    pub fn arg_ctx(&self, typ: CSEIndex) -> CTXIndex {
        let sei = self.arg_record(typ);
        if sei == RECORD_SE_NULL { CTX_NULL } else { self.rec_field_ctx(sei) }
    }
    pub fn arg_record(&self, typ: CSEIndex) -> RecordSEIndex {
        if typ == SE_NULL { return RECORD_SE_NULL }
        if self.se_is_cons(typ) && self.cons_tag(typ) == tc::RECORD { typ } else { RECORD_SE_NULL }
    }
    pub fn cluster_se(&self, typ: SEIndex) -> SEIndex {
        if self.se_is_cons(typ) { return typ }
        let next = self.id_info(typ);
        if self.id_extended(typ) { return typ }
        if !self.se_is_cons(next) && self.id_hash(typ) == self.id_hash(next) { self.cluster_se(next) } else { typ }
    }
    pub fn normal_type(&self, typ: CSEIndex) -> CSEIndex {
        match self.cons_tag(typ) {
            tc::SUBRANGE => self.normal_type(self.under_type(self.sub_range_type(typ))),
            tc::LONG | tc::REAL => self.normal_type(self.under_type(self.long_range_type(typ))),
            _ => typ,
        }
    }
    pub fn record_link(&self, typ: RecordSEIndex) -> RecordSEIndex {
        if self.rec_linked(typ) { self.under_type(self.rec_link_type(typ)) } else { RECORD_SE_NULL }
    }
    pub fn record_root(&self, typ: RecordSEIndex) -> RecordSEIndex {
        let mut root = typ;
        loop { let next = self.record_link(root); if next == SE_NULL { break } root = next }
        root
    }
    pub fn referent_type(&self, typ: CSEIndex) -> CSEIndex {
        let sei = self.normal_type(typ);
        if self.cons_tag(sei) == tc::REF { self.under_type(self.ref_type(sei)) } else { TYPE_ANY }
    }
    pub fn transfer_types(&self, typ: SEIndex) -> (RecordSEIndex, RecordSEIndex) {
        let sei = self.under_type(typ);
        if self.cons_tag(sei) == tc::TRANSFER {
            (self.arg_record(self.xfer_type_in(sei)), self.arg_record(self.xfer_type_out(sei)))
        } else { (RECORD_SE_NULL, RECORD_SE_NULL) }
    }
    pub fn type_form(&self, typ: SEIndex) -> u32 { if typ == SE_NULL { tc::NIL } else { self.cons_tag(self.under_type(typ)) } }
    pub fn type_link(&self, typ: SEIndex) -> SEIndex {
        let sei = self.under_type(typ);
        if self.cons_tag(sei) == tc::RECORD && self.rec_linked(sei) { self.rec_link_type(sei) } else { SE_NULL }
    }
    pub fn type_root(&self, typ: SEIndex) -> SEIndex {
        let mut root = typ;
        loop { let next = self.type_link(root); if next == SE_NULL { break } root = next }
        root
    }
    pub fn under_type(&self, typ: SEIndex) -> CSEIndex {
        let mut sei = typ;
        while sei != SE_NULL {
            if self.se_is_cons(sei) { break }
            if self.id_type(sei) != TYPE_TYPE { panic!("UnderType: id {sei} is not a type") }
            sei = self.id_info(sei);
        }
        sei
    }
    pub fn xfer_mode(&self, typ: SEIndex) -> u32 {
        let sei = self.under_type(typ);
        if self.cons_tag(sei) == tc::TRANSFER { self.xfer_mode_of(sei) } else { xm::NONE }
    }

    pub fn bits_for_type(&self, typ: SEIndex) -> u32 {
        let sei = self.under_type(typ);
        if sei == SE_NULL { return 0 }
        match self.cons_tag(sei) {
            tc::BASIC => self.basic_length(sei),
            tc::ENUMERATED => bits_for_range(self.cardinality(sei).wrapping_sub(1)),
            tc::RECORD => self.rec_length(sei),
            tc::ARRAY => {
                let n = self.bits_per_element(self.arr_component_type(sei), self.arr_packed(sei)).wrapping_mul(self.cardinality(self.arr_index_type(sei)));
                if n > WORD_LENGTH { ((n + (WORD_LENGTH - 1)) / WORD_LENGTH) * WORD_LENGTH } else { n }
            }
            tc::OPAQUE => self.opq_length(sei),
            tc::SUBRANGE => if self.sub_empty(sei) { 0 } else { bits_for_range(self.cardinality(sei).wrapping_sub(1)) },
            _ => self.words_for_type(sei) * WORD_LENGTH,
        }
    }
    pub fn bits_per_element(&self, typ: SEIndex, packed: bool) -> u32 {
        let n_bits = self.bits_for_type(typ);
        if packed && n_bits <= BYTE_LENGTH { PACKED_SIZE[(n_bits.max(1) - 1) as usize] }
        else { (n_bits + (WORD_LENGTH - 1)) / WORD_LENGTH * WORD_LENGTH }
    }
    pub fn cardinality(&self, typ: SEIndex) -> u32 {
        let sei = self.under_type(typ);
        match self.cons_tag(sei) {
            tc::ENUMERATED => self.enum_n_values(sei),
            // range+1 is CARDINAL arithmetic in Mesa: a full range wraps to 0.
            tc::SUBRANGE => if self.sub_empty(sei) { 0 } else { (self.sub_range(sei) + 1) & 0xFFFF },
            tc::BASIC => if self.basic_code(sei) == CODE_CHAR { 256 } else { 0 },
            tc::RELATIVE => self.cardinality(self.rel_offset_type(sei)),
            _ => 0,
        }
    }
    pub fn find_extension(&self, sei: ISEIndex) -> (u32, Link) {
        let mut exti = 0;
        while exti != self.ext_limit {
            if self.ext_sei(exti) == sei { return (self.ext_type(exti), self.ext_tree(exti)) }
            exti += SIZE_EXT;
        }
        (ext_type::NONE, TREE_NULL)
    }
    pub fn fn_field(&self, field: ISEIndex) -> (BitAddress, u32) {
        let mut word = 0;
        let mut sei = self.first_ctx_se(self.id_ctx(field));
        let mut n_w;
        loop {
            n_w = self.words_for_type(self.id_type(sei));
            if sei == field { break }
            word += n_w;
            sei = self.next_se(sei);
        }
        (BitAddress { wd: word, bd: 0 }, n_w * WORD_LENGTH)
    }
    pub fn rec_field(&self, field: ISEIndex) -> (BitAddress, u32) {
        (BitAddress::from_unspec(self.id_value(field)), self.id_info(field))
    }
    pub fn hash_for_se(&self, sei: ISEIndex) -> HTIndex { if sei == ISE_NULL { HT_NULL } else { self.id_hash(sei) } }
    pub fn link_mode(&self, sei: ISEIndex) -> u32 {
        if self.id_type(sei) == TYPE_TYPE {
            if self.type_form(self.id_info(sei)) == tc::OPAQUE { linkage::TYPE } else { linkage::MANIFEST }
        } else {
            match self.xfer_mode(self.id_type(sei)) {
                xm::PROC | xm::PROGRAM => if self.id_constant(sei) { if self.id_extended(sei) { linkage::VAL } else { linkage::MANIFEST } } else { linkage::VAL },
                xm::SIGNAL | xm::ERROR => if self.id_constant(sei) { linkage::MANIFEST } else { linkage::VAL },
                _ => if self.id_constant(sei) { linkage::MANIFEST } else { linkage::REF },
            }
        }
    }
    pub fn rc_type(&self, typ: CSEIndex) -> u32 {
        let mut struc = ref_class::SIMPLE;
        let mut sei = typ;
        loop {
            let next = match self.cons_tag(sei) {
                tc::RECORD => {
                    if !self.rec_ref_field(sei) { return ref_class::NONE }
                    if self.rec_unifield(sei) { self.id_type(self.ctx_se_list(self.rec_field_ctx(sei))) } else { return ref_class::COMPOSITE }
                }
                tc::REF => return if self.ref_counted(sei) { struc } else { ref_class::NONE },
                tc::ARRAY => { struc = ref_class::COMPOSITE; self.arr_component_type(sei) }
                tc::RELATIVE => self.rel_offset_type(sei),
                tc::SUBRANGE => self.sub_range_type(sei),
                tc::LONG => self.long_range_type(sei),
                tc::UNION => return if self.union_ref_field(sei) { ref_class::COMPOSITE } else { ref_class::NONE },
                tc::SEQUENCE => { struc = ref_class::COMPOSITE; self.seq_component_type(sei) }
                tc::ZONE => return if self.zone_counted(sei) { struc } else { ref_class::NONE },
                _ => return ref_class::NONE,
            };
            sei = self.under_type(next);
        }
    }
    pub fn variant_field(&self, typ: CSEIndex) -> ISEIndex {
        if self.cons_tag(typ) != tc::RECORD { return ISE_NULL }
        let root = self.first_ctx_se(self.rec_field_ctx(typ));
        let mut sei = root;
        while sei != ISE_NULL {
            match self.type_form(self.id_type(sei)) { tc::SEQUENCE | tc::UNION => return sei, _ => {} }
            sei = self.next_se(sei);
            if sei == root { return ISE_NULL }
        }
        sei
    }
    pub fn words_for_type(&self, typ: SEIndex) -> u32 {
        let sei = self.under_type(typ);
        if sei == SE_NULL { return 0 }
        let wf = WORD_LENGTH - 1;
        match self.cons_tag(sei) {
            tc::MODE => 1,
            tc::BASIC => (self.basic_length(sei) + wf) / WORD_LENGTH,
            tc::ENUMERATED => 1,
            tc::RECORD => (self.rec_length(sei) + wf) / WORD_LENGTH,
            tc::REF => 1,
            tc::ARRAY => {
                let b = self.bits_per_element(self.arr_component_type(sei), self.arr_packed(sei));
                let c = self.cardinality(self.arr_index_type(sei));
                if b < WORD_LENGTH { (c + (WORD_LENGTH / b - 1)) / (WORD_LENGTH / b) } else { c * ((b + wf) / WORD_LENGTH) }
            }
            tc::ARRAYDESC => 2,
            tc::TRANSFER => match self.xfer_mode_of(sei) {
                xm::PROC | xm::SIGNAL | xm::ERROR | xm::PROGRAM => 2,
                xm::PORT => 4,
                xm::PROCESS => 1,
                m => panic!("WordsForType: transfer mode {m}"),
            },
            tc::RELATIVE => self.words_for_type(self.rel_offset_type(sei)),
            tc::OPAQUE => (self.opq_length(sei) + wf) / WORD_LENGTH,
            tc::ZONE => if self.zone_mds(sei) { 1 } else { 2 },
            tc::SUBRANGE => if self.sub_empty(sei) { 0 } else { 1 },
            tc::LONG => self.words_for_type(self.long_range_type(sei)) + 1,
            tc::REAL => 2,
            _ => 0,
        }
    }
    pub fn parent_bti(&self, mut bti: BTIndex) -> BTIndex {
        while self.bb_link_which(bti) != body::PARENT { bti = self.bb_link_index(bti) }
        self.bb_link_index(bti)
    }
    pub fn sibling_bti(&self, bti: BTIndex) -> BTIndex {
        if self.bb_link_which(bti) == body::SIBLING { self.bb_link_index(bti) } else { BT_NULL }
    }
    pub fn son_bti(&self, bti: BTIndex) -> BTIndex { self.bb_first_son(bti) }
    /// The body link index (15 bits) with BTNull as stored (16383).
    pub fn bb_link_bti(&self, bti: BTIndex) -> BTIndex { self.bb_link_index(bti) }

    /// EnumerateBodies in preorder from `root`; the walk stops when `proc_`
    /// returns true, and the body it stopped at is returned (BTNull if none).
    pub fn enumerate_bodies(&self, root: BTIndex, proc_: &mut dyn FnMut(&SymTab, BTIndex) -> bool) -> BTIndex {
        let mut bti = root;
        while bti != BT_NULL {
            if proc_(self, bti) { return bti }
            if self.bb_first_son(bti) != BT_NULL { bti = self.bb_first_son(bti) }
            else {
                loop {
                    if bti == root { return BT_NULL }
                    let prev = bti;
                    bti = self.bb_link_index(bti);
                    if self.bb_link_which(prev) != body::PARENT { break }
                }
            }
        }
        BT_NULL
    }
    /// The bodies from `root` in EnumerateBodies order.
    pub fn bodies(&self, root: BTIndex) -> Vec<BTIndex> {
        let mut v = Vec::new();
        self.enumerate_bodies(root, &mut |_, b| { v.push(b); false });
        v
    }
}

#[allow(dead_code)]
const _: usize = BODY + EXT;
