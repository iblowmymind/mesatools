//! Pass 4: storage layout, constant folding and the BCD (P4, Pass4*).
//!
//! This module holds the P4 interface (P4.mesa: Repr, Prop, Attr,
//! ValueDescriptor and the inline procedures), the variables of every pass 4
//! module (`State`, reached as `self.p4`) and Pass4.mesa itself (P4Unit and
//! Module). The other modules are one file each:
//!
//! | Mesa      | file          | private prefix |
//! |-----------|---------------|----------------|
//! | Pass4     | `mod.rs`      | `pass4_`       |
//! | Pass4B    | `pass4b.rs`   | `p4b_`         |
//! | Pass4D    | `pass4d.rs`   | `p4d_`         |
//! | Pass4L    | `pass4l.rs`   | `p4l_`         |
//! | Pass4Ops  | `pass4ops.rs` | `p4ops_`       |
//! | Pass4S    | `pass4s.rs`   | `p4s_`         |
//! | Pass4Xa   | `pass4xa.rs`  | `p4xa_`        |
//! | Pass4Xb   | `pass4xb.rs`  | `p4xb_`        |
//! | Pass4Xc   | `pass4xc.rs`  | `p4xc_`        |
//!
//! Every procedure P4 exports is a `Compiler` method `p4_<name>`, with the
//! SymbolTable.Handle parameter dropped (it is always the own table). The
//! PassNInit procedures only set `syms`, except Pass4XbInit, which makes the
//! value stack (`p4_xb_init`); P4Unit calls them in Mesa's order.
//!
//! Signals: VarInit (raised in Pass4D, caught with RESUME in Pass4 and
//! Pass4D) is the handler stack `self.p4.var_init`: a handler pushes the
//! value it resumes with for the extent of its ENABLE and pops it after, and
//! the raise (`p4_var_init`) reads the top. EmptyInterval (raised in
//! Pass4Xc's ConstantInterval, always caught and RESUMEd) is the third result
//! of `p4_constant_interval`.

use super::symtab::*;
use super::Compiler;

pub mod bcddefs;
pub mod pass4b;
pub mod pass4d;
pub mod pass4l;
pub mod pass4ops;
pub mod pass4s;
pub mod pass4xa;
pub mod pass4xb;
pub mod pass4xc;

/// P4.mark: the attr3 value DeclItem leaves on a processed declaration.
pub const MARK: bool = false;
/// P4.ownGfi.
pub const OWN_GFI: u32 = 1;

/// P4.Repr: a set of representations (4 bits).
pub mod repr {
    pub const NONE: u32 = 0;
    pub const SIGNED: u32 = 1;
    pub const UNSIGNED: u32 = 2;
    pub const LONG: u32 = 4;
    pub const OTHER: u32 = 8;
    pub const BOTH: u32 = SIGNED + UNSIGNED;
    pub const ALL: u32 = OTHER + LONG + BOTH;
}

/// P4.CommonRep (BITAND).
pub fn common_rep(a: u32, b: u32) -> u32 { a & b }

/// P4.Prop: synthesized properties.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Prop {
    pub no_assign: bool,
    pub no_xfer: bool,
    pub no_select: bool,
    pub no_free_var: bool,
}

pub const FULL_PROP: Prop = Prop { no_assign: true, no_xfer: true, no_select: true, no_free_var: true };
pub const EMPTY_PROP: Prop = Prop { no_assign: false, no_xfer: false, no_select: false, no_free_var: false };
pub const VOID_PROP: Prop = FULL_PROP;

/// P4.CommonProp (BITAND).
pub fn common_prop(a: Prop, b: Prop) -> Prop {
    Prop {
        no_assign: a.no_assign && b.no_assign,
        no_xfer: a.no_xfer && b.no_xfer,
        no_select: a.no_select && b.no_select,
        no_free_var: a.no_free_var && b.no_free_var,
    }
}

/// P4.Attr: [prop, rep].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Attr {
    pub prop: Prop,
    pub rep: u32,
}

pub const VOID_ATTR: Attr = Attr { prop: VOID_PROP, rep: repr::NONE };

/// P4.CommonAttr (BITAND).
pub fn common_attr(a: Attr, b: Attr) -> Attr {
    Attr { prop: common_prop(a.prop, b.prop), rep: common_rep(a.rep, b.rep) }
}

/// P4.ValueDescriptor: an entry of the value stack.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ValueDescriptor {
    /// Bias in the representation (scalars only).
    pub bias: i32,
    /// Estimate of the register requirement (RegCount, [0..32)).
    pub n_regs: u32,
    /// Synthesized attributes.
    pub attr: Attr,
}

/// P4.maxRegs = LAST[RegCount].
pub const MAX_REGS: u32 = 31;

/// P4.CheckOver: a LONG CARDINAL that must fit a CARDINAL (else ERROR).
pub fn check_over(lc: u32) -> u32 {
    if lc > 0xFFFF {
        panic!("P4.CheckOver: {lc} does not fit a CARDINAL")
    }
    lc
}

/// P4.Covering.
pub mod covering {
    pub const NONE: u32 = 0;
    pub const PARTIAL: u32 = 1;
    pub const FULL: u32 = 2;
}

/// MDRDefs.MDStatus, one word: machineDep (bit 0), bitOption (bit 1;
/// lsBit 0, msBit 1), unitOption (bits 2-3; word8 0, word16 1, word32 2).
/// The Default is MDRDefs.defaultMD, which Pass4D's mdStatus starts with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MdStatus(pub u32);

impl Default for MdStatus {
    fn default() -> MdStatus { MdStatus::DEFAULT_MD }
}

impl MdStatus {
    /// MDRDefs.defaultMD = [machineDep: TRUE, bitOption: msBit, unitOption: word16].
    pub const DEFAULT_MD: MdStatus = MdStatus(0xD000);
    pub const LS_BIT: u32 = 0;
    pub const MS_BIT: u32 = 1;
    pub const WORD8: u32 = 0;
    pub const WORD16: u32 = 1;
    pub const WORD32: u32 = 2;
    pub fn machine_dep(self) -> bool { self.0 & 0x8000 != 0 }
    pub fn bit_option(self) -> u32 { (self.0 >> 14) & 1 }
    pub fn unit_option(self) -> u32 { (self.0 >> 12) & 3 }
}

/// An INTEGER result: Mesa's 16-bit two's-complement arithmetic (biases,
/// shifts and interval bounds wrap at 16 bits).
pub fn int16(x: i32) -> i32 { x as i16 as i32 }

/// Symbols.DummyLink = RECORD [gfi, ep: [0..377B]] as it is kept in an id's
/// idValue (FromLink/ToLink are identity casts): gfi in the high byte.
pub fn dummy_link(ep: u32, gfi: u32) -> u32 { ((gfi & 0xFF) << 8) | (ep & 0xFF) }
pub fn dummy_link_gfi(v: u32) -> u32 { (v >> 8) & 0xFF }
pub fn dummy_link_ep(v: u32) -> u32 { v & 0xFF }

/// The variables of every pass 4 module.
#[derive(Clone, Debug, Default)]
pub struct State {
    // ---- Pass4
    pub t_true: Link,
    pub t_false: Link,
    pub return_record: RecordSEIndex,
    pub resume_record: RecordSEIndex,
    /// Assumed type, bias and attributes of an empty (implicit) operand.
    pub implicit_type: CSEIndex,
    pub implicit_bias: i32,
    pub implicit_attr: Attr,
    pub lock_node: TreeIndex,
    pub resident: bool,

    // ---- Pass4B
    /// The BCD header (BcdDefs.BCD, `bcddefs::BCD_SIZE` words).
    pub bcd_header: Vec<u16>,
    pub bcd_offset: u32,
    pub mt_offset: u32,
    /// The text of nString, the packed name string: each name is a length
    /// byte followed by its characters, and a NameRecord is the text index
    /// of the first character.
    pub n_string: Vec<u8>,
    /// Imported and exported files are the MDRecords in [firstPorted..lastPorted).
    pub last_ported: MDIndex,
    pub type_map: Vec<pass4b::TypeMapEntry>,
    pub map_index: u32,
    pub type_index: u32,

    // ---- Pass4D
    /// The handlers of the signal VarInit: the value each RESUMEs with.
    pub var_init: Vec<bool>,
    pub md_status: MdStatus,
    pub split_fields: bool,

    // ---- Pass4L

    // ---- Pass4Ops

    // ---- Pass4S
    pub current_level: u32,
    pub current_body: CBTIndex,
    pub checked: bool,
    pub catch_scope: bool,
    pub catch_base: u32,
    pub catch_bound: u32,

    // ---- Pass4Xa

    // ---- Pass4Xb
    /// vStack (its LENGTH is `v_stack.len()`) and vI, the index of its top.
    pub v_stack: Vec<ValueDescriptor>,
    pub v_i: i32,

    // ---- Pass4Xc
}

impl Compiler {
    /// P4.BoolValue (INLINE): RValue[t, 0, unsigned].
    pub fn p4_bool_value(&mut self, t: Link) -> Link { self.p4_r_value(t, 0, repr::UNSIGNED) }

    /// SIGNAL P4.VarInit: the innermost handler's RESUME value.
    pub fn p4_var_init(&mut self) -> bool { *self.p4.var_init.last().expect("uncaught signal P4.VarInit") }

    // ---------------------------------------------------------------- Pass4

    /// Pass4.P4Unit.
    pub fn p4_unit(&mut self, t: Link) {
        self.p4.t_true = self.data.t_c1;
        self.p4.t_false = self.data.t_c0;
        self.p4.implicit_type = TYPE_ANY;
        self.p4.implicit_bias = 0;
        self.p4.implicit_attr = VOID_ATTR;
        self.p4.resume_record = RECORD_SE_NULL;
        self.p4_xb_init();
        let node = self.own.get_node(t);
        self.p4.var_init.push(true);
        self.pass4_module(node);
        self.p4.var_init.pop();
        self.p4_exp_reset();
        self.own.free_node(node);
    }

    /// Pass4.Module.
    fn pass4_module(&mut self, node: TreeIndex) {
        let sub_node = self.own.get_node(self.own.son(node, 6));
        let save_index = self.data.text_index;
        self.data.text_index = self.own.tn_info(sub_node);
        self.p4_init_bcd(self.own.son(sub_node, 1));
        self.data.text_index = self.own.tn_info(node);
        self.p4.lock_node = if !self.data.monitored { 0 } else { self.own.get_node(self.own.son(node, 5)) };
        self.p4.resident = self.own.tn_attr1(node);
        self.p4_assign_entries(ROOT_BTI);
        self.p4_assign_imports(self.own.son(node, 2));
        self.p4_decl_item(self.own.son(node, 6));
        self.p4_body(ROOT_BTI);
        self.p4_process_directory(self.own.son(node, 1));
        self.p4_process_imports(self.own.son(node, 2));
        let v = self.p4_process_exports(self.own.son(node, 3));
        self.own.set_son(node, 3, v);
        self.p4_finish_bcd(self.own.son(sub_node, 1));
        self.data.text_index = save_index;
    }
}
