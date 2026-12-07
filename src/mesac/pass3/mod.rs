//! Pass 3: name binding and type checking (P3, P3S, P3POps; Pass3, Pass3B,
//! Pass3D, Pass3I, Pass3M, Pass3P, Pass3POps, Pass3S, Pass3T, Pass3V,
//! Pass3Xa, Pass3Xb, Pass3Xc).
//!
//! This module holds the definitions of the interfaces P3, P3S and P3POps
//! (records become structs, enumerations `u32` constants in submodules),
//! the module variables of every pass 3 module (`State`, kept in
//! `Compiler::p3`), the InsertCatchLabel signal, and Pass3.P3Unit. Each
//! implementation module is a file of its own, its procedures in Mesa order:
//! exported ones are `p3_<name>`, private ones `p3<module>_<name>`.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

pub mod pass3b;
pub mod pass3d;
pub mod pass3i;
pub mod pass3m;
pub mod pass3p;
pub mod pass3pops;
pub mod pass3s;
pub mod pass3t;
pub mod pass3v;
pub mod pass3xa;
pub mod pass3xb;
pub mod pass3xc;

#[cfg(test)]
mod tests;

// Types that agent A's Copier and Types interfaces declare; they come from
// the stubs until the merge (then: `super::copier::{SEToken, NULL_SE_TOKEN}`
// and `super::types::Handle`).
pub use super::stubs::b::types::Handle as TypesHandle;
pub use super::stubs::b::{SEToken, NULL_SE_TOKEN};

/// A Types.Handle on the compiler's own table (`[syms, sei]`).
pub fn th(sei: CSEIndex) -> TypesHandle { TypesHandle { stb: super::H::Own, sei } }

// ---------------------------------------------------------------- P3

/// P3.mark: mark in tree as set by pass 3.
pub const MARK: bool = true;

/// P3.DefaultForm.
pub mod default_form {
    pub const NONE: u32 = 0;
    pub const VOID: u32 = 1;
    pub const NON_VOID: u32 = 2;
}

/// P3.TextForm.
pub mod text_form {
    pub const TEXT: u32 = 0;
    pub const ROPE: u32 = 1;
    pub const ROPE_TEXT: u32 = 2;
}

/// P3.Attr.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Attr {
    pub no_assign: bool,
    pub no_xfer: bool,
    pub const_: bool,
}

pub const EMPTY_ATTR: Attr = Attr { no_assign: false, no_xfer: false, const_: false };
pub const FULL_ATTR: Attr = Attr { no_assign: true, no_xfer: true, const_: true };
pub const VOID_ATTR: Attr = Attr { no_assign: true, no_xfer: true, const_: false };

/// P3.And (a BITAND of the two records).
pub fn and(a: Attr, b: Attr) -> Attr {
    Attr { no_assign: a.no_assign && b.no_assign, no_xfer: a.no_xfer && b.no_xfer, const_: a.const_ && b.const_ }
}

/// P3.LhsMode.
pub mod lhs_mode {
    pub const NONE: u32 = 0;
    pub const UNCOUNTED: u32 = 1;
    pub const COUNTED: u32 = 2;
}

/// P3.Safety.
pub mod safety {
    pub const NONE: u32 = 0;
    pub const ASSERTED: u32 = 1;
    pub const CHECKED: u32 = 2;
}

/// P3.NarrowOp.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NarrowOp {
    pub error: bool,
    pub indirect: bool,
    pub rt_test: bool,
    pub tag_test: bool,
    pub computed: bool,
    pub un_impl: bool,
}

/// P3.NPUse: (name) parameter use.
pub mod np_use {
    pub const NONE: u32 = 0;
    pub const REF: u32 = 1;
    pub const SET: u32 = 2;
    pub const REFSET: u32 = 3;
    pub const UNSAFE: u32 = 4;
}

use np_use::{NONE as N0, REF as NR, REFSET as NRS, SET as NS, UNSAFE as NU};

/// P3.NPMap.
pub type NPMap = [[u32; 5]; 5];

pub const SET_NP: [u32; 5] = [NS, NRS, NS, NRS, NU];

pub const MERGE_NP: NPMap = [
    [N0, NR, NS, NRS, NU],
    [NR, NR, NU, NU, NU],
    [NS, NU, NS, NU, NU],
    [NRS, NU, NU, NU, NU],
    [NU, NU, NU, NU, NU],
];

pub const SEQUENCE_NP: NPMap = [
    [N0, NR, NS, NRS, NU],
    [NR, NR, NRS, NRS, NU],
    [NS, NU, NS, NU, NU],
    [NRS, NU, NRS, NU, NU],
    [NU, NU, NU, NU, NU],
];

pub const BOUND_NP: NPMap = [
    [N0, NR, NS, NRS, NU],
    [NR, NR, NU, NRS, NU],
    [NS, NU, NS, NRS, NU],
    [NRS, NRS, NRS, NRS, NU],
    [NU, NU, NU, NU, NU],
];

/// MergeNP[a][b] and friends, with u32 indexes.
pub fn merge_np(a: u32, b: u32) -> u32 { MERGE_NP[a as usize][b as usize] }
pub fn sequence_np(a: u32, b: u32) -> u32 { SEQUENCE_NP[a as usize][b as usize] }
pub fn bound_np(a: u32, b: u32) -> u32 { BOUND_NP[a as usize][b as usize] }
pub fn set_np(a: u32) -> u32 { SET_NP[a as usize] }

/// P3.OpLevel.
pub mod op_level {
    pub const GLOBAL: u32 = 0;
    pub const LOCAL: u32 = 1;
    pub const UNKNOWN: u32 = 2;
}

/// P3.OperandDescriptor: intermediate result bookkeeping.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OperandDescriptor {
    pub type_: CSEIndex,
    pub attr: Attr,
}

// ---------------------------------------------------------------- P3S

/// P3S.BodyData: the shared communication record.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BodyData {
    pub level: u32,
    pub body_node: TreeIndex,
    pub arg_ctx: CTXIndex,
    pub input_record: RecordSEIndex,
    pub return_record: RecordSEIndex,
    pub entry: bool,
    pub lock_held: bool,
    pub no_xfers: bool,
    pub reachable: bool,
    pub label_list: Link,
    pub loop_depth: u32,
    pub catch_depth: u32,
    pub unwind_enabled: bool,
    pub resume_flag: bool,
    pub resume_record: RecordSEIndex,
}

/// P3S.ImplicitInfo: info about a subtree used as an expression.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ImplicitInfo {
    pub type_: CSEIndex,
    pub tree: Link,
    pub attr: Attr,
}

/// P3S.SelfInfo: info about x in x.op[args] => op[x, args].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SelfInfo {
    pub tree: Link,
    pub type_: CSEIndex,
    pub attr: Attr,
    pub np: u32,
}

// ---------------------------------------------------------------- P3POps

/// P3POps.AItem.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AItem {
    pub id: ISEIndex,
    pub name: bool,
    pub val: Link,
}

/// P3POps.ANode; an AList is an ANode owned by the association stack
/// (`State::a_stack`, top last), so `next` is implicit and `n_items` is
/// `map.len()`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ANode {
    pub ctx: CTXIndex,
    pub map: Vec<AItem>,
}

// ---------------------------------------------------------------- signals

/// The catch phrases for P3.InsertCatchLabel, innermost last in
/// `State::insert_catch_label`. Each one is pushed where its ENABLE or `!`
/// clause starts and popped where it ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatchLabelHandler {
    /// Pass3S: `InsertCatchLabel => {Log.Error[catchLabel]; RESUME}`.
    LogResume,
    /// Pass3S: `InsertCatchLabel => {IF ~catchSeen THEN Log.Error[catchLabel]; RESUME}`.
    LogUnlessSeenResume,
    /// Pass3M.CatchBody: `InsertCatchLabel => {IF catchSeen THEN RESUME}`.
    ResumeIfSeen,
    /// Pass3M.CatchPhrase: `IF ~catchSeen THEN {setLabel ← TRUE; IF exit
    /// THEN continued ← TRUE; SIGNAL InsertCatchLabel[TRUE, exit]; RESUME}`,
    /// with that frame's setLabel and continued.
    CatchPhrase { set_label: bool, continued: bool },
}

// ---------------------------------------------------------------- module variables

/// The module variables of pass 3 (all modules).
#[derive(Clone, Debug, Default)]
pub struct State {
    // Pass3
    pub lock_node: TreeIndex,
    pub checked_any: CSEIndex,
    pub insert_catch_label: Vec<CatchLabelHandler>,
    // Pass3B
    pub mdi_map: Vec<MDIndex>,
    // Pass3D: the catch phrases for its signals, innermost last
    pub check_type_loop: Vec<pass3d::TypeLoopHandler>,
    pub log_type_loop: Vec<pass3d::LogTypeLoopHandler>,
    pub find_link_type: Vec<CSEIndex>,
    // Pass3I
    pub ref_stack: Vec<pass3i::RefItem>,
    pub ref_index: u32,
    pub ctx_stack: Vec<pass3i::ContextEntry>,
    pub ctx_index: i32,
    pub ctx_id_table: Vec<pass3i::CtxRestriction>,
    // Pass3P
    pub current_master: CBTIndex,
    pub master_body: TreeIndex,
    pub copy_ctx: CTXIndex,
    pub copying: bool,
    pub subst_safe: bool,
    pub current_enclosing: BTIndex,
    pub body_nesting: u32,
    pub sharing_map: Vec<pass3p::SharingItem>,
    // Pass3POps
    pub a_stack: Vec<ANode>,
    // Pass3S
    pub path_np: u32,
    pub current_body: BodyData,
    pub current_scope: BTIndex,
    pub safety: u32,
    pub exits: bool,
    pub continued: bool,
    pub mark_catch: bool,
    // Pass3Xa
    pub implicit_record: RecordSEIndex,
    pub self_: SelfInfo,
    // Pass3Xb
    pub r_stack: Vec<OperandDescriptor>,
    pub r_i: i32,
    pub long_unsigned: CSEIndex,
    pub text_type: [CSEIndex; 3],
    pub implicit: ImplicitInfo,
    /// The catch phrases for Pass3Xb.UnresolvedTypes, innermost last.
    pub unresolved_types: Vec<pass3xb::UnresolvedHandler>,
    // Pass3Xc
    pub phrase_np: u32,
}

// ---------------------------------------------------------------- Pass3

impl Compiler {
    /// SIGNAL P3.InsertCatchLabel[catchSeen, exit]: offered to the catch
    /// phrases from the innermost out, until one resumes.
    pub fn p3_insert_catch_label(&mut self, catch_seen: bool, exit: bool) {
        let n = self.p3.insert_catch_label.len();
        self.p3_signal_insert_catch_label(n, catch_seen, exit)
    }

    /// Raise InsertCatchLabel to the catch phrases below `level` (a catch
    /// phrase that raises it again is not in the scope of its own ENABLE).
    fn p3_signal_insert_catch_label(&mut self, level: usize, catch_seen: bool, exit: bool) {
        let mut k = level;
        while k > 0 {
            k -= 1;
            match self.p3.insert_catch_label[k] {
                CatchLabelHandler::LogResume => { self.log_error(super::log::ec::CATCH_LABEL); return }
                CatchLabelHandler::LogUnlessSeenResume => {
                    if !catch_seen { self.log_error(super::log::ec::CATCH_LABEL) }
                    return
                }
                CatchLabelHandler::ResumeIfSeen => { if catch_seen { return } }
                CatchLabelHandler::CatchPhrase { .. } => {
                    if !catch_seen {
                        if let CatchLabelHandler::CatchPhrase { set_label, continued } = &mut self.p3.insert_catch_label[k] {
                            *set_label = true;
                            if exit { *continued = true }
                        }
                        self.p3_signal_insert_catch_label(k, true, exit);
                        return
                    }
                }
            }
        }
        panic!("InsertCatchLabel: uncaught signal")
    }

    /// Pass3.P3Unit: overall control.
    pub fn p3_unit(&mut self, t: Link) -> Link {
        let save_index = self.data.text_index;
        self.p3.checked_any = CSE_NULL;
        let node = self.own.get_node(t);
        self.data.text_index = self.own.tn_info(node);
        self.copier_copier_init(false);
        self.p3_pass3b_init(); self.p3_pass3d_init(); self.p3_pass3m_init();
        self.p3_pass3s_init(); self.p3_pass3t_init(); self.p3_pass3v_init();
        self.p3_pass3xa_init(); self.p3_pass3xc_init();
        self.p3_pass3xb_init(); self.p3_pass3i_init();
        {
            // The ENABLE clause for Copier.FileProblem, FileVersion,
            // FileVersionMix, TableRelocated and CopyingInline is in the
            // Copier now (it logs fileName, fileWrong and fileVersion and
            // resumes, as this clause did).
            self.data.stopping = false;
            self.p3_header(node);
            self.p3_push_ctx(self.data.outer_ctx); self.p3_push_ctx(self.data.module_ctx);
            self.p3_push_ctx(self.data.import_ctx);
            self.p3.lock_node = if !self.data.monitored { 0 } else { self.own.get_node(self.own.son(node, 5)) };
            self.p3_decl_list(self.own.son(node, 6));
            self.p3_body_list(ROOT_BTI);
            self.p3_pop_ctx(); // import context
            self.p3_pop_ctx(); self.p3_pop_ctx();
            self.p3_id_reset(self.own.son(node, 1)); self.p3_exp_reset();
        }
        self.copier_copier_reset();
        // SymLiteralOps.Reset is empty in Mesa 14.
        self.data.text_index = save_index;
        t
    }
}

/// `ctx IN Symbols.StandardContext`: [CTXNull+SIZE[simple CTXRecord] ..
/// CTXNull+6*SIZE[simple CTXRecord]].
pub fn standard_context(ctx: CTXIndex) -> bool { (SIZE_CTX_SIMPLE..=6 * SIZE_CTX_SIMPLE).contains(&ctx) }
