//! SymbolTable.Object: one symbol table (the compiler's own, or one read from
//! a symbol segment) with word-level accessors for every record in Symbols,
//! Tree, Literals and SymbolSegment.
//!
//! Every record keeps the original word layout, so a table written out is the
//! original compiler's table. Bit positions are MSB first: `w:b` below means
//! word `w`, bit `b`, bit 0 being the high bit. A field that was widened to
//! fill its word (a BOOLEAN that ends a word, for example) is declared with
//! its widened width, because its value sits in the low bits.
//!
//! Naming: `<rec>_<field>(i)` reads a field of the record at index `i`, and
//! `set_<rec>_<field>(i, v)` writes it. Flags read as `bool`; everything else
//! reads as `u32`. Prefixes: `se_` (any SE), `id_` (id SE), `cons_`, `basic_`,
//! `enum_`, `rec_`, `ref_`, `arr_`, `ad_` (arraydesc), `xfer_`, `def_`,
//! `union_`, `seq_`, `rel_` (relative), `sub_` (subrange), `long_`, `real_`,
//! `opq_`, `zone_`, `bits_`, `ctx_`, `md_`, `bb_`, `ht_`, `tn_` (tree node),
//! `lt_`, `st_`, `ext_`.

use super::alloc::{self, Alloc};

pub type HTIndex = u32;
pub type SEIndex = u32;
pub type ISEIndex = u32;
pub type CSEIndex = u32;
pub type RecordSEIndex = u32;
pub type CTXIndex = u32;
pub type MDIndex = u32;
pub type BTIndex = u32;
pub type CBTIndex = u32;
pub type TreeIndex = u32;
pub type LTIndex = u32;
pub type STIndex = u32;
pub type ExtIndex = u32;

pub const WORD_LENGTH: u32 = 16;
pub const BYTE_LENGTH: u32 = 8;
pub const HV_LENGTH: usize = 71;
pub const LIT_HV_LENGTH: usize = 53;
pub const SLIT_HV_LENGTH: usize = 23;

pub const HT_NULL: HTIndex = 0;
pub const SE_NULL: SEIndex = 0;
pub const ISE_NULL: ISEIndex = 0;
pub const CSE_NULL: CSEIndex = 0;
pub const RECORD_SE_NULL: RecordSEIndex = 0;
pub const TYPE_TYPE: CSEIndex = 1; // SIZE[nil cons SERecord]
pub const TYPE_ANY: CSEIndex = 2; // + SIZE[mode cons SERecord]
pub const CTX_NULL: CTXIndex = 0;
pub const MD_NULL: MDIndex = 16383;
pub const OWN_MDI: MDIndex = 0;
pub const BT_NULL: BTIndex = 16383;
pub const CBT_NULL: CBTIndex = 16383;
pub const ROOT_BTI: BTIndex = 0;
pub const LT_NULL: LTIndex = 8191;
pub const ST_NULL: STIndex = 8191;
pub const EXT_NULL: ExtIndex = 16383;
pub const NULL_FILE_INDEX: u32 = 0x7FFF;

pub const CODE_ANY: u32 = 0;
pub const CODE_INT: u32 = 1;
pub const CODE_CHAR: u32 = 2;

/// Context levels.
pub const LZ: u32 = 0;
pub const LG: u32 = 1;
pub const LL: u32 = 2;

/// Record sizes in words.
pub const SIZE_ID_LINKED: u32 = 6;
pub const SIZE_ID_SEQUENTIAL: u32 = 5;
pub const SIZE_ID_TERMINAL: u32 = 5;
pub const SIZE_MODE: u32 = 1;
pub const SIZE_NIL: u32 = 1;
pub const SIZE_ANY: u32 = 1;
pub const SIZE_ZONE: u32 = 1;
pub const SIZE_BASIC: u32 = 2;
pub const SIZE_ENUMERATED: u32 = 3;
pub const SIZE_RECORD_NOT_LINKED: u32 = 3;
pub const SIZE_RECORD_LINKED: u32 = 4;
pub const SIZE_REF: u32 = 2;
pub const SIZE_ARRAY: u32 = 3;
pub const SIZE_ARRAYDESC: u32 = 2;
pub const SIZE_TRANSFER: u32 = 3;
pub const SIZE_DEFINITION: u32 = 2;
pub const SIZE_UNION: u32 = 3;
pub const SIZE_SEQUENCE: u32 = 3;
pub const SIZE_RELATIVE: u32 = 4;
pub const SIZE_SUBRANGE: u32 = 4;
pub const SIZE_LONG: u32 = 2;
pub const SIZE_REAL: u32 = 2;
pub const SIZE_OPAQUE: u32 = 3;
pub const SIZE_BITS: u32 = 3;
pub const SIZE_CTX_SIMPLE: u32 = 2;
pub const SIZE_CTX_INCLUDED: u32 = 4;
pub const SIZE_CTX_IMPORTED: u32 = 2;
pub const SIZE_CTX_NIL: u32 = 2;
pub const SIZE_MD: u32 = 8;
pub const SIZE_BODY_OUTER: u32 = 12;
pub const SIZE_BODY_INNER: u32 = 12;
pub const SIZE_BODY_CATCH: u32 = 13;
pub const SIZE_BODY_OTHER: u32 = 9;
pub const SIZE_HT: u32 = 2;
pub const SIZE_EXT: u32 = 2;
pub const SIZE_TREE_NODE: u32 = 2;
pub const SIZE_LT_SHORT: u32 = 2;
pub const SIZE_LT_LONG: u32 = 3;
pub const SIZE_ST_PREFIX: u32 = 3;
pub const SIZE_ST_COPY: u32 = 1;
pub const SIZE_ST_HEAP: u32 = 3;
pub const SIZE_STRING_BODY0: u32 = 2;
pub const SIZE_ST_HEADER: u32 = 47;

/// Symbols.TypeClass.
pub mod tc {
    pub const MODE: u32 = 0;
    pub const BASIC: u32 = 1;
    pub const ENUMERATED: u32 = 2;
    pub const RECORD: u32 = 3;
    pub const REF: u32 = 4;
    pub const ARRAY: u32 = 5;
    pub const ARRAYDESC: u32 = 6;
    pub const TRANSFER: u32 = 7;
    pub const DEFINITION: u32 = 8;
    pub const UNION: u32 = 9;
    pub const SEQUENCE: u32 = 10;
    pub const RELATIVE: u32 = 11;
    pub const SUBRANGE: u32 = 12;
    pub const LONG: u32 = 13;
    pub const REAL: u32 = 14;
    pub const OPAQUE: u32 = 15;
    pub const ZONE: u32 = 16;
    pub const ANY: u32 = 17;
    pub const NIL: u32 = 18;
    pub const BITS: u32 = 19;
    pub const FIXED_SEQUENCE: u32 = 20;
}

/// Symbols.TransferMode.
pub mod xm {
    pub const PROC: u32 = 0;
    pub const PORT: u32 = 1;
    pub const SIGNAL: u32 = 2;
    pub const ERROR: u32 = 3;
    pub const PROCESS: u32 = 4;
    pub const PROGRAM: u32 = 5;
    pub const NONE: u32 = 6;
}

/// Symbols.ExtensionType.
pub mod ext_type {
    pub const VALUE: u32 = 0;
    pub const FORM: u32 = 1;
    pub const DEFAULT: u32 = 2;
    pub const NONE: u32 = 3;
}

/// Symbols.Linkage.
pub mod linkage {
    pub const VAL: u32 = 0;
    pub const REF: u32 = 1;
    pub const TYPE: u32 = 2;
    pub const MANIFEST: u32 = 3;
    pub const NONE: u32 = 4;
}

/// Symbols.RefClass.
pub mod ref_class {
    pub const NONE: u32 = 0;
    pub const SIMPLE: u32 = 1;
    pub const COMPOSITE: u32 = 2;
}

/// Symbols.Closure.
pub mod closure {
    pub const NONE: u32 = 0;
    pub const UNIT: u32 = 1;
    pub const RC: u32 = 2;
    pub const FULL: u32 = 3;
}

/// CTXRecord tags.
pub mod ctx_tag {
    pub const SIMPLE: u32 = 0;
    pub const INCLUDED: u32 = 1;
    pub const IMPORTED: u32 = 2;
    pub const NIL: u32 = 3;
}

/// SE id link tags.
pub mod link_tag {
    pub const TERMINAL: u32 = 0;
    pub const SEQUENTIAL: u32 = 1;
    pub const LINKED: u32 = 2;
}

/// BodyRecord tags.
pub mod body {
    pub const SIBLING: u32 = 0;
    pub const PARENT: u32 = 1;
    pub const INTERNAL: u32 = 0;
    pub const EXTERNAL: u32 = 1;
    pub const CALLABLE: u32 = 0;
    pub const OTHER: u32 = 1;
    pub const OUTER: u32 = 0;
    pub const INNER: u32 = 1;
    pub const CATCH: u32 = 2;
}

/// LTRecord and STRecord tags.
pub mod lit {
    pub const SHORT: u32 = 0;
    pub const LONG: u32 = 1;
    pub const MASTER: u32 = 0;
    pub const COPY: u32 = 1;
    pub const HEAP: u32 = 2;
}

// ---------------------------------------------------------------- tree links

/// Tree.Link: tag in bits 0-1 (subtree 0, hash 1, symbol 2, literal 3) and
/// the index in bits 2-15; a literal holds litTag (word 0, string 1) in bit 2
/// and its LTIndex or STIndex in bits 3-15.
///
/// That word is the low half here. The shipped compiler took trees of more
/// than 16384 words (Script8 and Script9 of the archive have them), so the
/// upper half has the bits of a subtree's index above the 14.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Link(pub u32);

/// A Tree.Link taken apart, for `match`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum L {
    Subtree(TreeIndex),
    Hash(HTIndex),
    Symbol(ISEIndex),
    Lit(LTIndex),
    Str(STIndex),
}

pub const TREE_NULL: Link = Link(0);
pub const NULL_ID: Link = Link(0x4000);
pub const END_INDEX: TreeIndex = 0x3FFF_FFFF;
pub const END_MARK: Link = Link(0xFFFF_3FFF);
pub const MAX_N_SONS: u32 = 7;

impl Link {
    pub fn subtree(i: TreeIndex) -> Link {
        if i > 0xFFFF { panic!("Alloc.Failure: the tree is too large") }
        Link(i & 0x3FFF | (i >> 14) << 16)
    }
    pub fn hash(i: HTIndex) -> Link { Link(0x4000 | (i & 0x3FFF)) }
    pub fn symbol(i: ISEIndex) -> Link { Link(0x8000 | (i & 0x3FFF)) }
    pub fn lit(i: LTIndex) -> Link { Link(0xC000 | (i & 0x1FFF)) }
    pub fn string(i: STIndex) -> Link { Link(0xE000 | (i & 0x1FFF)) }
    /// The link in a word of a symbol segment.
    pub fn from_word(w: u16) -> Link { if w == 0x3FFF { END_MARK } else { Link(w as u32) } }
    /// The word of it in a symbol segment.
    pub fn word(self) -> u16 { self.0 as u16 }
    /// The tag: 0 subtree, 1 hash, 2 symbol, 3 literal.
    pub fn tag(self) -> u32 { (self.0 >> 14) & 3 }
    pub fn index(self) -> u32 { (self.0 & 0x3FFF) | (self.0 >> 16) << 14 }
    pub fn is_subtree(self) -> bool { self.tag() == 0 }
    pub fn is_null(self) -> bool { self == TREE_NULL }
    pub fn kind(self) -> L {
        match self.tag() {
            0 => L::Subtree(self.index()),
            1 => L::Hash(self.index()),
            2 => L::Symbol(self.index()),
            _ => if self.0 & 0x2000 == 0 { L::Lit(self.0 & 0x1FFF) } else { L::Str(self.0 & 0x1FFF) },
        }
    }
}

impl std::fmt::Debug for Link {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{:?}", self.kind()) }
}

/// The TimeStamp.Stamp of a file: net, host (one byte each) and a 32-bit time.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct Stamp { pub net: u8, pub host: u8, pub time: u32 }

impl Stamp {
    /// Three words as stored in tables: [net,host], time low word, time high word.
    pub fn to_words(self) -> [u16; 3] { [((self.net as u16) << 8) | self.host as u16, self.time as u16, (self.time >> 16) as u16] }
    pub fn from_words(w: &[u16]) -> Stamp { Stamp { net: (w[0] >> 8) as u8, host: w[0] as u8, time: w[1] as u32 | ((w[2] as u32) << 16) } }
}

// ---------------------------------------------------------------- the table object

/// SymbolTable.Object. For the compiler's own table `a` is the Alloc that
/// holds all 13 tables; for a table read from a symbol segment it holds that
/// segment's blocks.
#[derive(Clone, Debug)]
pub struct SymTab {
    pub a: Alloc,
    pub hash_vec: [u16; HV_LENGTH],
    /// ht.LENGTH: the number of HT entries.
    pub ht_len: u32,
    /// The next word of the ss table (h.ssw).
    pub ssw: u32,
    pub md_limit: MDIndex,
    pub ext_limit: ExtIndex,
    pub main_ctx: CTXIndex,
    pub source_file: String,
    /// The STHeader words of a symbol segment that was read in.
    pub header: Vec<u16>,
    /// The fine grain table of a symbol segment (FGTEntry words).
    pub fg_table: Vec<u16>,
    pub lit_hash_vec: [u32; LIT_HV_LENGTH],
    pub lit_shash_vec: [u32; SLIT_HV_LENGTH],
    pub local_strings: bool,
    pub strings_mark_bit: bool,
    pub st_limit: STIndex,
    pub local_start: STIndex,
    pub tree_stack: Vec<Link>,
    /// The upper halves of the links in the tree and the extension tables.
    pub link_high: [Vec<u8>; 2],
    pub current_body: BTIndex,
    /// True for a table read from a symbol segment (it is never changed).
    pub pickled: bool,
}

impl Default for SymTab {
    fn default() -> SymTab {
        SymTab {
            a: Alloc::new(), hash_vec: [0; HV_LENGTH], ht_len: 0, ssw: 0, md_limit: 0, ext_limit: 0,
            main_ctx: CTX_NULL, source_file: String::new(), header: Vec::new(), fg_table: Vec::new(),
            lit_hash_vec: [LT_NULL; LIT_HV_LENGTH], lit_shash_vec: [ST_NULL; SLIT_HV_LENGTH],
            local_strings: false, strings_mark_bit: false, st_limit: 0, local_start: 0,
            tree_stack: Vec::new(), link_high: Default::default(), current_body: BT_NULL, pickled: false,
        }
    }
}

impl SymTab {
    /// A whole word of a table.
    #[inline] pub fn word(&self, table: usize, i: u32) -> u16 { self.a.t[table].get(i as usize).copied().unwrap_or(0) }
    #[inline] pub fn set_word(&mut self, table: usize, i: u32, v: u16) {
        let t = &mut self.a.t[table];
        if t.len() <= i as usize { t.resize(i as usize + 1, 0); }
        t[i as usize] = v;
    }
    /// A field of `n` bits at bit `b` (MSB = 0) of word `w`.
    #[inline] pub fn rd(&self, table: usize, w: u32, b: u32, n: u32) -> u32 {
        let x = self.word(table, w) as u32;
        if n == 16 { x } else { (x >> (16 - b - n)) & ((1 << n) - 1) }
    }
    #[inline] pub fn wr(&mut self, table: usize, w: u32, b: u32, n: u32, v: u32) {
        if n == 16 { self.set_word(table, w, v as u16); return; }
        let shift = 16 - b - n;
        let mask = ((1u32 << n) - 1) << shift;
        let x = self.word(table, w) as u32;
        self.set_word(table, w, ((x & !mask) | ((v << shift) & mask)) as u16);
    }
    /// Clear `n` words of a table from `i`.
    pub fn zero(&mut self, table: usize, i: u32, n: u32) { for k in 0..n { self.set_word(table, i + k, 0); } }
    /// Copy `n` words of a table from `from` to `to` (records are copied whole in Mesa).
    pub fn copy_words(&mut self, table: usize, to: u32, from: u32, n: u32) {
        for k in 0..n { let v = self.word(table, from + k); self.set_word(table, to + k, v); }
    }
    /// A LONG CARDINAL stored low word first.
    pub fn long_word(&self, table: usize, i: u32) -> u32 { self.word(table, i) as u32 | ((self.word(table, i + 1) as u32) << 16) }
    pub fn set_long_word(&mut self, table: usize, i: u32, v: u32) { self.set_word(table, i, v as u16); self.set_word(table, i + 1, (v >> 16) as u16); }
}

macro_rules! fields {
    ($tab:expr; $($get:ident, $set:ident : $w:expr, $b:expr, $n:expr;)*) => {
        impl SymTab { $(
            #[inline] pub fn $get(&self, i: u32) -> u32 { self.rd($tab, i + $w, $b, $n) }
            #[inline] pub fn $set(&mut self, i: u32, v: u32) { self.wr($tab, i + $w, $b, $n, v) }
        )* }
    };
}
macro_rules! flags {
    ($tab:expr; $($get:ident, $set:ident : $w:expr, $b:expr, $n:expr;)*) => {
        impl SymTab { $(
            #[inline] pub fn $get(&self, i: u32) -> bool { self.rd($tab, i + $w, $b, $n) != 0 }
            #[inline] pub fn $set(&mut self, i: u32, v: bool) { self.wr($tab, i + $w, $b, $n, v as u32) }
        )* }
    };
}

// ---------------------------------------------------------------- SERecord

flags!(alloc::SE;
    se_mark3, set_se_mark3: 0, 0, 1;
    se_mark4, set_se_mark4: 0, 1, 1;
    se_is_cons, set_se_is_cons: 0, 2, 1;   // seTag: id = FALSE, cons = TRUE
    // id
    id_extended, set_id_extended: 0, 3, 1;
    id_public, set_id_public: 0, 4, 1;
    id_immutable, set_id_immutable: 1, 0, 1;
    id_constant, set_id_constant: 1, 1, 1;
    id_link_space, set_id_link_space: 4, 13, 1;
    // basic
    basic_ordered, set_basic_ordered: 0, 8, 1;
    // enumerated
    enum_ordered, set_enum_ordered: 0, 8, 1;
    enum_machine_dep, set_enum_machine_dep: 0, 9, 1;
    enum_unpainted, set_enum_unpainted: 0, 10, 1;
    enum_sparse, set_enum_sparse: 0, 11, 5;
    // record: hints
    rec_comparable, set_rec_comparable: 0, 8, 1;
    rec_assignable, set_rec_assignable: 0, 9, 1;
    rec_unifield, set_rec_unifield: 0, 10, 1;
    rec_variant, set_rec_variant: 0, 11, 1;
    rec_private_fields, set_rec_private_fields: 0, 12, 1;
    rec_ref_field, set_rec_ref_field: 0, 13, 1;
    rec_default, set_rec_default: 0, 14, 1;
    rec_voidable, set_rec_voidable: 0, 15, 1;
    rec_argument, set_rec_argument: 2, 0, 1;
    rec_monitored, set_rec_monitored: 2, 1, 1;
    rec_machine_dep, set_rec_machine_dep: 2, 2, 1;
    rec_painted, set_rec_painted: 2, 3, 1;
    // ref
    ref_counted, set_ref_counted: 0, 8, 1;
    ref_ordered, set_ref_ordered: 0, 9, 1;
    ref_read_only, set_ref_read_only: 0, 10, 1;
    ref_list, set_ref_list: 0, 11, 1;
    ref_var, set_ref_var: 0, 12, 1;
    ref_basing, set_ref_basing: 0, 13, 3;
    // array
    arr_packed, set_arr_packed: 0, 8, 8;
    // arraydesc
    ad_var, set_ad_var: 0, 8, 1;
    ad_read_only, set_ad_read_only: 0, 9, 7;
    // transfer
    xfer_safe, set_xfer_safe: 0, 8, 1;
    // definition
    def_named, set_def_named: 0, 8, 8;
    // union
    union_equal_lengths, set_union_equal_lengths: 0, 8, 1;
    union_ref_field, set_union_ref_field: 0, 9, 1;
    union_default, set_union_default: 0, 10, 1;
    union_voidable, set_union_voidable: 0, 11, 1;
    union_overlaid, set_union_overlaid: 0, 12, 1;
    union_controlled, set_union_controlled: 0, 13, 1;
    union_machine_dep, set_union_machine_dep: 0, 14, 2;
    // sequence
    seq_packed, set_seq_packed: 0, 8, 1;
    seq_controlled, set_seq_controlled: 0, 9, 1;
    seq_machine_dep, set_seq_machine_dep: 0, 10, 6;
    // subrange
    sub_filled, set_sub_filled: 0, 8, 1;
    sub_empty, set_sub_empty: 0, 9, 7;
    // opaque
    opq_length_known, set_opq_length_known: 0, 8, 8;
    // zone
    zone_counted, set_zone_counted: 0, 8, 1;
    zone_mds, set_zone_mds: 0, 9, 7;
);

fields!(alloc::SE;
    // id
    id_ctx, set_id_ctx: 0, 5, 11;
    id_type, set_id_type: 1, 2, 14;
    id_info, set_id_info: 2, 0, 16;
    id_value, set_id_value: 3, 0, 16;
    id_hash, set_id_hash: 4, 0, 13;
    id_link_tag, set_id_link_tag: 4, 14, 2;
    id_link, set_id_link: 5, 0, 16;
    // cons
    cons_tag, set_cons_tag: 0, 3, 5;
    basic_code, set_basic_code: 0, 9, 7;
    basic_length, set_basic_length: 1, 0, 16;
    enum_value_ctx, set_enum_value_ctx: 1, 0, 16;
    enum_n_values, set_enum_n_values: 2, 0, 16;
    rec_hints, set_rec_hints: 0, 8, 8;
    rec_length, set_rec_length: 1, 0, 16;
    rec_field_ctx, set_rec_field_ctx: 2, 4, 11;
    rec_link_tag, set_rec_link_tag: 2, 15, 1;   // notLinked 0, linked 1
    rec_link_type, set_rec_link_type: 3, 0, 16;
    ref_type, set_ref_type: 1, 0, 16;
    arr_index_type, set_arr_index_type: 1, 0, 16;
    arr_component_type, set_arr_component_type: 2, 0, 16;
    ad_described_type, set_ad_described_type: 1, 0, 16;
    xfer_mode_of, set_xfer_mode_of: 0, 9, 7;
    xfer_type_in, set_xfer_type_in: 1, 0, 16;
    xfer_type_out, set_xfer_type_out: 2, 0, 16;
    def_ctx, set_def_ctx: 1, 0, 16;
    union_hints, set_union_hints: 0, 8, 4;
    union_case_ctx, set_union_case_ctx: 1, 0, 16;
    union_tag_sei, set_union_tag_sei: 2, 0, 16;
    seq_tag_sei, set_seq_tag_sei: 1, 0, 16;
    seq_component_type, set_seq_component_type: 2, 0, 16;
    rel_base_type, set_rel_base_type: 1, 0, 16;
    rel_offset_type, set_rel_offset_type: 2, 0, 16;
    rel_result_type, set_rel_result_type: 3, 0, 16;
    sub_range_type, set_sub_range_type: 1, 0, 16;
    sub_origin, set_sub_origin: 2, 0, 16;
    sub_range, set_sub_range: 3, 0, 16;
    long_range_type, set_long_range_type: 1, 0, 16;
    real_range_type, set_real_range_type: 1, 0, 16;
    opq_length, set_opq_length: 1, 0, 16;
    opq_id, set_opq_id: 2, 0, 16;
);

impl SymTab {
    /// bits.length, a LONG CARDINAL in words 1-2.
    pub fn bits_length(&self, i: u32) -> u32 { self.long_word(alloc::SE, i + 1) }
    pub fn set_bits_length(&mut self, i: u32, v: u32) { self.set_long_word(alloc::SE, i + 1, v) }
    /// The record a cons SE describes is `record` and linked.
    pub fn rec_linked(&self, i: u32) -> bool { self.rec_link_tag(i) == 1 }
    /// The id SE is linked (has a link word).
    pub fn id_linked(&self, i: u32) -> bool { self.id_link_tag(i) == link_tag::LINKED }
    /// The type class of a cons SE.
    pub fn type_tag(&self, i: u32) -> u32 { self.cons_tag(i) }
    /// Size of the id SE at `i`.
    pub fn id_size(&self, i: u32) -> u32 { if self.id_linked(i) { SIZE_ID_LINKED } else { SIZE_ID_SEQUENTIAL } }
    /// Size of the cons SE at `i`.
    pub fn cons_size(&self, i: u32) -> u32 {
        match self.cons_tag(i) {
            tc::MODE | tc::NIL | tc::ANY | tc::ZONE => 1,
            tc::BASIC | tc::REF | tc::ARRAYDESC | tc::DEFINITION | tc::LONG | tc::REAL => 2,
            tc::ENUMERATED | tc::ARRAY | tc::TRANSFER | tc::UNION | tc::SEQUENCE | tc::OPAQUE | tc::BITS => 3,
            tc::RECORD => if self.rec_linked(i) { SIZE_RECORD_LINKED } else { SIZE_RECORD_NOT_LINKED },
            tc::RELATIVE | tc::SUBRANGE => 4,
            t => panic!("cons_size: type class {t}"),
        }
    }
}

// ---------------------------------------------------------------- CTXRecord

flags!(alloc::CTX;
    ctx_mark, set_ctx_mark: 0, 0, 1;
    ctx_var_updated, set_ctx_var_updated: 0, 1, 1;
    ctx_closed, set_ctx_closed: 3, 11, 1;
    ctx_complete, set_ctx_complete: 3, 12, 1;
    ctx_restricted, set_ctx_restricted: 3, 13, 1;
    ctx_reset, set_ctx_reset: 3, 14, 2;
);
fields!(alloc::CTX;
    ctx_se_list, set_ctx_se_list: 0, 2, 14;
    ctx_level, set_ctx_level: 1, 0, 3;
    ctx_tag, set_ctx_tag: 1, 3, 2;
    ctx_new, set_ctx_new: 1, 5, 11;            // simple
    ctx_chain, set_ctx_chain: 1, 5, 11;        // included
    ctx_copied, set_ctx_copied: 2, 0, 2;
    ctx_module, set_ctx_module: 2, 2, 14;
    ctx_map, set_ctx_map: 3, 0, 11;
    ctx_include_link, set_ctx_include_link: 1, 5, 11; // imported
);

impl SymTab {
    /// An import by its interface and name, and 1 if it isn't a procedure.
    pub fn mentioned(&self, sei: u32) -> (String, u32) {
        let (name, ctx) = (self.ht_name(self.id_hash(sei)), self.id_ctx(sei));
        if self.ctx_tag(ctx) != ctx_tag::IMPORTED { return (name, 1); }
        let of = self.ht_name(self.md_module_id(self.ctx_module(self.ctx_include_link(ctx))));
        (format!("{of}.{name}"), (self.xfer_mode(self.id_type(sei)) != xm::PROC) as u32)
    }
    pub fn ctx_size(&self, i: u32) -> u32 { if self.ctx_tag(i) == ctx_tag::INCLUDED { SIZE_CTX_INCLUDED } else { 2 } }
}

// ---------------------------------------------------------------- MDRecord

flags!(alloc::MD;
    md_shared, set_md_shared: 4, 13, 1;
    md_exported, set_md_exported: 4, 14, 2;
);
fields!(alloc::MD;
    md_module_id, set_md_module_id: 3, 0, 16;
    md_file_id, set_md_file_id: 4, 0, 13;
    md_ctx, set_md_ctx: 5, 0, 16;
    md_default_import, set_md_default_import: 6, 0, 16;
    md_file, set_md_file: 7, 0, 16;
);

impl SymTab {
    pub fn md_stamp(&self, i: u32) -> Stamp {
        Stamp::from_words(&[self.word(alloc::MD, i), self.word(alloc::MD, i + 1), self.word(alloc::MD, i + 2)])
    }
    pub fn set_md_stamp(&mut self, i: u32, s: Stamp) {
        let w = s.to_words();
        for k in 0..3 { self.set_word(alloc::MD, i + k, w[k as usize]); }
    }
}

// ---------------------------------------------------------------- BodyRecord

flags!(alloc::BODY;
    bb_inline, set_bb_inline: 8, 1, 1;
    bb_monitored, set_bb_monitored: 9, 14, 1;
    bb_no_xfers, set_bb_no_xfers: 9, 15, 1;
    bb_resident, set_bb_resident: 10, 0, 1;
    bb_entry, set_bb_entry: 10, 1, 1;
    bb_internal, set_bb_internal: 10, 2, 1;
    bb_safe, set_bb_safe: 10, 12, 1;
    bb_arg_updated, set_bb_arg_updated: 10, 13, 1;
    bb_name_safe, set_bb_name_safe: 10, 14, 1;
    bb_needs_fixup, set_bb_needs_fixup: 10, 15, 1;
);
fields!(alloc::BODY;
    bb_link_which, set_bb_link_which: 0, 1, 1;   // sibling 0, parent 1 (BodyLink is 15 bits, right-justified)
    bb_link_index, set_bb_link_index: 0, 2, 14;
    bb_first_son, set_bb_first_son: 1, 0, 16;
    bb_type, set_bb_type: 2, 0, 16;
    bb_local_ctx, set_bb_local_ctx: 3, 0, 11;
    bb_level, set_bb_level: 3, 11, 5;
    bb_source_index, set_bb_source_index: 4, 0, 16;
    bb_info_mark, set_bb_info_mark: 5, 0, 1;      // Internal 0, External 1
    bb_body_tree, set_bb_body_tree: 5, 1, 15;     // Internal
    bb_thread, set_bb_thread: 6, 0, 16;
    bb_frame_size, set_bb_frame_size: 7, 0, 16;
    bb_bytes, set_bb_bytes: 5, 1, 15;             // External
    bb_start_index, set_bb_start_index: 6, 0, 16;
    bb_index_length, set_bb_index_length: 7, 0, 16;
    bb_kind, set_bb_kind: 8, 0, 1;                // Callable 0, Other 1
    bb_id, set_bb_id: 8, 2, 14;
    bb_io_type, set_bb_io_type: 9, 0, 14;
    bb_entry_index, set_bb_entry_index: 10, 3, 8;
    bb_hints, set_bb_hints: 10, 12, 4;            // bit 11 is a gap (archive BCDs)
    bb_nesting, set_bb_nesting: 11, 0, 2;         // Outer 0, Inner 1, Catch 2
    bb_frame_offset, set_bb_frame_offset: 11, 2, 14;
    bb_catch_index, set_bb_catch_index: 12, 0, 16;
    bb_rel_offset, set_bb_rel_offset: 8, 1, 15;   // Other
);

impl SymTab {
    /// The size of the body record at `i`.
    pub fn bb_size(&self, i: u32) -> u32 {
        if self.bb_kind(i) == body::OTHER { SIZE_BODY_OTHER }
        else if self.bb_nesting(i) == body::CATCH { SIZE_BODY_CATCH } else { SIZE_BODY_OUTER }
    }
}

// ---------------------------------------------------------------- HTRecord

flags!(alloc::HT;
    ht_any_internal, set_ht_any_internal: 0, 0, 1;
    ht_any_public, set_ht_any_public: 0, 1, 1;
);
fields!(alloc::HT;
    ht_link_w, set_ht_link_w: 0, 2, 14;
    ht_ss_index_w, set_ht_ss_index_w: 1, 0, 16;
);

impl SymTab {
    /// ht[hti].link (hti is an HTIndex, not a word index).
    pub fn ht_link(&self, hti: HTIndex) -> HTIndex { self.ht_link_w(hti * SIZE_HT) }
    pub fn set_ht_link(&mut self, hti: HTIndex, v: HTIndex) { self.set_ht_link_w(hti * SIZE_HT, v) }
    pub fn ht_ss_index(&self, hti: HTIndex) -> u32 { self.ht_ss_index_w(hti * SIZE_HT) }
    pub fn set_ht_ss_index(&mut self, hti: HTIndex, v: u32) { self.set_ht_ss_index_w(hti * SIZE_HT, v) }
    pub fn ht_internal(&self, hti: HTIndex) -> bool { self.ht_any_internal(hti * SIZE_HT) }
    pub fn set_ht_internal(&mut self, hti: HTIndex, v: bool) { self.set_ht_any_internal(hti * SIZE_HT, v) }
    pub fn ht_public(&self, hti: HTIndex) -> bool { self.ht_any_public(hti * SIZE_HT) }
    pub fn set_ht_public(&mut self, hti: HTIndex, v: bool) { self.set_ht_any_public(hti * SIZE_HT, v) }

    /// ssb.length and ssb.maxlength (the StringBody at the start of the ss table).
    pub fn ss_length(&self) -> u32 { self.word(alloc::SS, 0) as u32 }
    pub fn set_ss_length(&mut self, v: u32) { self.set_word(alloc::SS, 0, v as u16) }
    pub fn ss_maxlength(&self) -> u32 { self.word(alloc::SS, 1) as u32 }
    pub fn set_ss_maxlength(&mut self, v: u32) { self.set_word(alloc::SS, 1, v as u16) }
    /// Character `k` of the ss text.
    pub fn ss_char(&self, k: u32) -> u8 {
        let w = self.word(alloc::SS, 2 + k / 2);
        if k % 2 == 0 { (w >> 8) as u8 } else { w as u8 }
    }
    pub fn set_ss_char(&mut self, k: u32, c: u8) {
        let i = 2 + k / 2;
        let w = self.word(alloc::SS, i);
        self.set_word(alloc::SS, i, if k % 2 == 0 { (w & 0x00FF) | ((c as u16) << 8) } else { (w & 0xFF00) | c as u16 });
    }
    /// The name of a hash entry (SubStringForHash).
    pub fn ht_name(&self, hti: HTIndex) -> String {
        if hti == HT_NULL { return String::new(); }
        let (start, end) = (self.ht_ss_index(hti - 1), self.ht_ss_index(hti));
        (start..end).map(|k| self.ss_char(k) as char).collect()
    }
    pub fn ht_bytes(&self, hti: HTIndex) -> Vec<u8> {
        if hti == HT_NULL { return Vec::new(); }
        (self.ht_ss_index(hti - 1)..self.ht_ss_index(hti)).map(|k| self.ss_char(k)).collect()
    }
}

// ---------------------------------------------------------------- Tree.Node

flags!(alloc::TREE;
    tn_free, set_tn_free: 0, 0, 1;
    tn_attr1, set_tn_attr1: 0, 9, 1;
    tn_attr2, set_tn_attr2: 0, 10, 1;
    tn_attr3, set_tn_attr3: 0, 11, 1;
    tn_shared, set_tn_shared: 0, 12, 1;
);
fields!(alloc::TREE;
    tn_name, set_tn_name: 0, 1, 8;
    tn_n_sons, set_tn_n_sons: 0, 13, 3;
    tn_info, set_tn_info: 1, 0, 16;
);

impl SymTab {
    /// tb[node].son[n], n from 1.
    #[inline] pub fn son(&self, node: TreeIndex, n: u32) -> Link { self.link(alloc::TREE, node + 1 + n) }
    #[inline] pub fn set_son(&mut self, node: TreeIndex, n: u32, v: Link) { self.set_link(alloc::TREE, node + 1 + n, v) }
    /// A link in a table, and the upper half of it from beside the table
    /// (0x80: the node at END_MARK's index).
    fn link(&self, table: usize, i: u32) -> Link {
        let w = self.word(table, i);
        let high = self.link_high[(table == alloc::EXT) as usize].get(i as usize).copied().unwrap_or(0) as u32;
        if high == 0 || w >> 14 != 0 { Link::from_word(w) } else { Link(w as u32 | (high & 0x7F) << 16) }
    }
    fn set_link(&mut self, table: usize, i: u32, v: Link) {
        self.set_word(table, i, v.word());
        let high = &mut self.link_high[(table == alloc::EXT) as usize];
        let h = if v == END_MARK || v.tag() != 0 { 0 } else if v.0 == 0x3FFF { 0x80 } else { (v.0 >> 16) as u8 };
        if high.len() <= i as usize { if h == 0 { return; } high.resize(i as usize + 1024, 0); }
        high[i as usize] = h;
    }
    pub fn tn_attr(&self, node: TreeIndex, attr: u32) -> bool {
        match attr { 1 => self.tn_attr1(node), 2 => self.tn_attr2(node), _ => self.tn_attr3(node) }
    }
    pub fn set_tn_attr(&mut self, node: TreeIndex, attr: u32, v: bool) {
        match attr { 1 => self.set_tn_attr1(node, v), 2 => self.set_tn_attr2(node, v), _ => self.set_tn_attr3(node, v) }
    }
}

// ---------------------------------------------------------------- literals

fields!(alloc::LT;
    lt_link, set_lt_link: 0, 0, 13;
    lt_kind, set_lt_kind: 0, 13, 3;       // short 0, long 1
    lt_value, set_lt_value: 1, 0, 16;     // short
    lt_code_index, set_lt_code_index: 1, 0, 16; // long
    lt_length, set_lt_length: 2, 0, 16;
);
impl SymTab {
    /// ltb[lti].value[k] of a long literal.
    pub fn lt_long_value(&self, lti: LTIndex, k: u32) -> u16 { self.word(alloc::LT, lti + 3 + k) }
    pub fn set_lt_long_value(&mut self, lti: LTIndex, k: u32, v: u16) { self.set_word(alloc::LT, lti + 3 + k, v) }
}

flags!(alloc::ST;
    st_local, set_st_local: 0, 15, 1;     // master
    st_mark, set_st_mark: 0, 2, 1;        // copy
);
fields!(alloc::ST;
    st_kind, set_st_kind: 0, 0, 2;        // master 0, copy 1, heap 2
    st_master_link, set_st_master_link: 0, 2, 13;
    st_info, set_st_info: 1, 0, 16;       // master
    st_code_index, set_st_code_index: 2, 0, 16;
    st_length, set_st_length: 3, 0, 16;   // master string body
    st_maxlength, set_st_maxlength: 4, 0, 16;
    st_copy_link, set_st_copy_link: 0, 3, 13;
    st_heap_link, set_st_heap_link: 0, 2, 14;
    st_heap_type, set_st_heap_type: 1, 0, 16;
    st_heap_info, set_st_heap_info: 2, 0, 16;
);
impl SymTab {
    /// Character k of a master string.
    pub fn st_char(&self, sti: STIndex, k: u32) -> u8 {
        let w = self.word(alloc::ST, sti + 5 + k / 2);
        if k % 2 == 0 { (w >> 8) as u8 } else { w as u8 }
    }
    pub fn set_st_char(&mut self, sti: STIndex, k: u32, c: u8) {
        let i = sti + 5 + k / 2;
        let w = self.word(alloc::ST, i);
        self.set_word(alloc::ST, i, if k % 2 == 0 { (w & 0x00FF) | ((c as u16) << 8) } else { (w & 0xFF00) | c as u16 });
    }
    /// The link of any STRecord (master, copy or heap).
    pub fn st_link(&self, sti: STIndex) -> u32 {
        match self.st_kind(sti) { lit::MASTER => self.st_master_link(sti), lit::COPY => self.st_copy_link(sti), _ => self.st_heap_link(sti) }
    }
}

fields!(alloc::EXT;
    ext_type, set_ext_type: 0, 0, 2;
    ext_sei, set_ext_sei: 0, 2, 14;
);
impl SymTab {
    pub fn ext_tree(&self, i: ExtIndex) -> Link { self.link(alloc::EXT, i + 1) }
    pub fn set_ext_tree(&mut self, i: ExtIndex, t: Link) { self.set_link(alloc::EXT, i + 1, t) }
}

// ---------------------------------------------------------------- STHeader

/// Word offsets in SymbolSegment.STHeader.
pub mod sth {
    pub const VERSION_IDENT: u32 = 0;
    pub const VERSION: u32 = 1;
    pub const CREATOR: u32 = 4;
    pub const SOURCE_VERSION: u32 = 7;
    /// Word 10: definitionsFile (bit 0) and directoryCtx (bits 1-15).
    pub const FLAGS: u32 = 10;
    pub const IMPORT_CTX: u32 = 11;
    pub const OUTER_CTX: u32 = 12;
    /// Block descriptors (offset, size) from word 13, in this order.
    pub const HV: u32 = 13;
    pub const HT: u32 = 15;
    pub const SS: u32 = 17;
    pub const OUTER_PACK: u32 = 19;
    pub const INNER_PACK: u32 = 21;
    pub const CONST: u32 = 23;
    pub const SE: u32 = 25;
    pub const CTX: u32 = 27;
    pub const MD: u32 = 29;
    pub const BODY: u32 = 31;
    pub const EXT: u32 = 33;
    pub const TREE: u32 = 35;
    pub const LIT: u32 = 37;
    pub const SLIT: u32 = 39;
    pub const EP_MAP: u32 = 41;
    pub const SPARE: u32 = 43;
    pub const FG_REL_PG_BASE: u32 = 45;
    pub const FG_PG_COUNT: u32 = 46;
}
/// definitionsFile is bit 0 of header word 10 and directoryCtx bits 5-15
/// (an 11-bit CTXIndex widened to 15 bits).
pub fn sth_definitions_file(h: &[u16]) -> bool { h[10] & 0x8000 != 0 }
pub fn sth_directory_ctx(h: &[u16]) -> u32 { (h[10] & 0x7FFF) as u32 }
/// Tree.NodeName, in the compiler's order (NODE_NAMES in compile.rs).
pub mod nn {
    pub const LIST: u32 = 0; // list
    pub const ITEM: u32 = 1; // item
    pub const DECL: u32 = 2; // decl
    pub const TYPEDECL: u32 = 3; // typedecl
    pub const BASIC_TC: u32 = 4; // basicTC
    pub const ENUMERATED_TC: u32 = 5; // enumeratedTC
    pub const RECORD_TC: u32 = 6; // recordTC
    pub const MONITORED_TC: u32 = 7; // monitoredTC
    pub const VARIANT_TC: u32 = 8; // variantTC
    pub const REF_TC: u32 = 9; // refTC
    pub const POINTER_TC: u32 = 10; // pointerTC
    pub const LIST_TC: u32 = 11; // listTC
    pub const ARRAY_TC: u32 = 12; // arrayTC
    pub const ARRAYDESC_TC: u32 = 13; // arraydescTC
    pub const SEQUENCE_TC: u32 = 14; // sequenceTC
    pub const PROC_TC: u32 = 15; // procTC
    pub const PROCESS_TC: u32 = 16; // processTC
    pub const PORT_TC: u32 = 17; // portTC
    pub const SIGNAL_TC: u32 = 18; // signalTC
    pub const ERROR_TC: u32 = 19; // errorTC
    pub const PROGRAM_TC: u32 = 20; // programTC
    pub const ANY_TC: u32 = 21; // anyTC
    pub const DEFINITION_TC: u32 = 22; // definitionTC
    pub const UNION_TC: u32 = 23; // unionTC
    pub const RELATIVE_TC: u32 = 24; // relativeTC
    pub const SUBRANGE_TC: u32 = 25; // subrangeTC
    pub const LONG_TC: u32 = 26; // longTC
    pub const OPAQUE_TC: u32 = 27; // opaqueTC
    pub const ZONE_TC: u32 = 28; // zoneTC
    pub const LINK_TC: u32 = 29; // linkTC
    pub const VAR_TC: u32 = 30; // varTC
    pub const IMPLICIT_TC: u32 = 31; // implicitTC
    pub const FRAME_TC: u32 = 32; // frameTC
    pub const DISCRIM_TC: u32 = 33; // discrimTC
    pub const ENTRY: u32 = 34; // entry
    pub const INTERNAL: u32 = 35; // internal
    pub const UNIT: u32 = 36; // unit
    pub const DIRITEM: u32 = 37; // diritem
    pub const MODULE: u32 = 38; // module
    pub const BODY: u32 = 39; // body
    pub const INLINE: u32 = 40; // inline
    pub const LAMBDA: u32 = 41; // lambda
    pub const BLOCK: u32 = 42; // block
    pub const ASSIGN: u32 = 43; // assign
    pub const EXTRACT: u32 = 44; // extract
    pub const IF: u32 = 45; // if
    pub const CASE: u32 = 46; // case
    pub const CASETEST: u32 = 47; // casetest
    pub const CASESWITCH: u32 = 48; // caseswitch
    pub const BIND: u32 = 49; // bind
    pub const DO: u32 = 50; // do
    pub const FORSEQ: u32 = 51; // forseq
    pub const UPTHRU: u32 = 52; // upthru
    pub const DOWNTHRU: u32 = 53; // downthru
    pub const RETURN: u32 = 54; // return
    pub const RESULT: u32 = 55; // result
    pub const GOTO: u32 = 56; // goto
    pub const EXIT: u32 = 57; // exit
    pub const LOOP: u32 = 58; // loop
    pub const FREE: u32 = 59; // free
    pub const RESUME: u32 = 60; // resume
    pub const REJECT: u32 = 61; // reject
    pub const CONTINUE: u32 = 62; // continue
    pub const RETRY: u32 = 63; // retry
    pub const CATCHMARK: u32 = 64; // catchmark
    pub const RESTART: u32 = 65; // restart
    pub const STOP: u32 = 66; // stop
    pub const LOCK: u32 = 67; // lock
    pub const WAIT: u32 = 68; // wait
    pub const NOTIFY: u32 = 69; // notify
    pub const BROADCAST: u32 = 70; // broadcast
    pub const UNLOCK: u32 = 71; // unlock
    pub const NULL: u32 = 72; // null
    pub const LABEL: u32 = 73; // label
    pub const OPEN: u32 = 74; // open
    pub const ENABLE: u32 = 75; // enable
    pub const CATCH: u32 = 76; // catch
    pub const DSK: u32 = 77; // dsk
    pub const LSK: u32 = 78; // lsk
    pub const XE: u32 = 79; // xe
    pub const XF: u32 = 80; // xf
    pub const SYSCALL: u32 = 81; // syscall
    pub const CHECKED: u32 = 82; // checked
    pub const SPARE_S2: u32 = 83; // spareS2
    pub const SPARE_S3: u32 = 84; // spareS3
    pub const SUBST: u32 = 85; // subst
    pub const CALL: u32 = 86; // call
    pub const PORTCALL: u32 = 87; // portcall
    pub const SIGNAL: u32 = 88; // signal
    pub const ERROR: u32 = 89; // error
    pub const SYSERROR: u32 = 90; // syserror
    pub const XERROR: u32 = 91; // xerror
    pub const START: u32 = 92; // start
    pub const JOIN: u32 = 93; // join
    pub const APPLY: u32 = 94; // apply
    pub const CALLX: u32 = 95; // callx
    pub const PORTCALLX: u32 = 96; // portcallx
    pub const SIGNALX: u32 = 97; // signalx
    pub const ERRORX: u32 = 98; // errorx
    pub const SYSERRORX: u32 = 99; // syserrorx
    pub const STARTX: u32 = 100; // startx
    pub const FORK: u32 = 101; // fork
    pub const JOINX: u32 = 102; // joinx
    pub const INDEX: u32 = 103; // index
    pub const DINDEX: u32 = 104; // dindex
    pub const SEQINDEX: u32 = 105; // seqindex
    pub const RELOC: u32 = 106; // reloc
    pub const CONSTRUCT: u32 = 107; // construct
    pub const UNION: u32 = 108; // union
    pub const ROWCONS: u32 = 109; // rowcons
    pub const SEQUENCE: u32 = 110; // sequence
    pub const LISTCONS: u32 = 111; // listcons
    pub const SUBSTX: u32 = 112; // substx
    pub const IFX: u32 = 113; // ifx
    pub const CASEX: u32 = 114; // casex
    pub const BINDX: u32 = 115; // bindx
    pub const ASSIGNX: u32 = 116; // assignx
    pub const EXTRACTX: u32 = 117; // extractx
    pub const OR: u32 = 118; // or
    pub const AND: u32 = 119; // and
    pub const REL_E: u32 = 120; // relE
    pub const REL_N: u32 = 121; // relN
    pub const REL_L: u32 = 122; // relL
    pub const REL_GE: u32 = 123; // relGE
    pub const REL_G: u32 = 124; // relG
    pub const REL_LE: u32 = 125; // relLE
    pub const IN: u32 = 126; // in
    pub const NOTIN: u32 = 127; // notin
    pub const PLUS: u32 = 128; // plus
    pub const MINUS: u32 = 129; // minus
    pub const TIMES: u32 = 130; // times
    pub const DIV: u32 = 131; // div
    pub const MOD: u32 = 132; // mod
    pub const DOT: u32 = 133; // dot
    pub const CDOT: u32 = 134; // cdot
    pub const DOLLAR: u32 = 135; // dollar
    pub const CREATE: u32 = 136; // create
    pub const NOT: u32 = 137; // not
    pub const UMINUS: u32 = 138; // uminus
    pub const ADDR: u32 = 139; // addr
    pub const UPARROW: u32 = 140; // uparrow
    pub const MIN: u32 = 141; // min
    pub const MAX: u32 = 142; // max
    pub const LENGTHEN: u32 = 143; // lengthen
    pub const ABS: u32 = 144; // abs
    pub const ALL: u32 = 145; // all
    pub const SIZE: u32 = 146; // size
    pub const FIRST: u32 = 147; // first
    pub const LAST: u32 = 148; // last
    pub const PRED: u32 = 149; // pred
    pub const SUCC: u32 = 150; // succ
    pub const ARRAYDESC: u32 = 151; // arraydesc
    pub const LENGTH: u32 = 152; // length
    pub const BASE: u32 = 153; // base
    pub const LOOPHOLE: u32 = 154; // loophole
    pub const NIL: u32 = 155; // nil
    pub const NEW: u32 = 156; // new
    pub const VOID: u32 = 157; // void
    pub const CLIT: u32 = 158; // clit
    pub const LLIT: u32 = 159; // llit
    pub const CAST: u32 = 160; // cast
    pub const CHECK: u32 = 161; // check
    pub const FLOAT: u32 = 162; // float
    pub const PAD: u32 = 163; // pad
    pub const CHOP: u32 = 164; // chop
    pub const SAFEN: u32 = 165; // safen
    pub const SYSCALLX: u32 = 166; // syscallx
    pub const NARROW: u32 = 167; // narrow
    pub const ISTYPE: u32 = 168; // istype
    pub const OPENX: u32 = 169; // openx
    pub const MWCONST: u32 = 170; // mwconst
    pub const CONS: u32 = 171; // cons
    pub const ATOM: u32 = 172; // atom
    pub const TYPECODE: u32 = 173; // typecode
    pub const STRINGINIT: u32 = 174; // stringinit
    pub const TEXTLIT: u32 = 175; // textlit
    pub const SIGNALINIT: u32 = 176; // signalinit
    pub const PROCINIT: u32 = 177; // procinit
    pub const INT_OO: u32 = 178; // intOO
    pub const INT_OC: u32 = 179; // intOC
    pub const INT_CO: u32 = 180; // intCO
    pub const INT_CC: u32 = 181; // intCC
    pub const THREAD: u32 = 182; // thread
    pub const NONE: u32 = 183; // none
    pub const EXLIST: u32 = 184; // exlist
    pub const INITLIST: u32 = 185; // initlist
    pub const DITEM: u32 = 186; // ditem
    pub const SHORTEN: u32 = 187; // shorten
    pub const SELF_: u32 = 188; // self
    pub const GCRT: u32 = 189; // gcrt
    pub const PROCCHECK: u32 = 190; // proccheck
    pub const ORD: u32 = 191; // ord
    pub const VAL: u32 = 192; // val
    pub const MERGECONS: u32 = 193; // mergecons
}
