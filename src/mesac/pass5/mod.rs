//! Pass 5: code generation, peephole optimisation and code output (Code,
//! CodeDefs, P5, P5S, P5U, P5L, P5F, Stack, PeepholeDefs, OpTableDefs,
//! Counting and their implementations).
//!
//! The module variables of Code (the variables shared by all the code
//! generation modules) are the fields of `State`; each implementation module
//! keeps its own variables in a struct of its own inside `State`.
//!
//! The code table (CodeDefs.codeType, selector `alloc::CODE`) holds the code
//! chunks (CCItem), VarItems, StackItems, EnableItems, LabelInfoRecords and
//! CrossJump's CJItems, allocated through Alloc's chunk allocator with the
//! sizes the Mesa records had, so the indexes are the original compiler's.
//! `codedefs` has their word layouts and accessors. Value records (Lexeme,
//! VarComponent, StackBackup, ConsDestination, ...) are Rust values here.
//!
//! Naming: P5.Module (Driver) is `p5drv_module`, because `p5_module` is
//! Code.P5module, the entry the sequencer calls.

#![allow(dead_code, unused_variables, unused_mut, unused_imports, unused_assignments, non_snake_case, non_upper_case_globals, clippy::all)]

pub mod optable;
pub mod opparams;
pub mod codedefs;
pub mod cgenutil;
pub mod stackimpl;
pub mod temp;
pub mod counting;
pub mod varutils;
pub mod varbasics;
pub mod varmove;
pub mod peepholeu;
pub mod peepholez;
pub mod peepholea;
pub mod peepholeq;
pub mod final_;
pub mod djumps;
pub mod crossjump;
pub mod outcode;
pub mod driver;
pub mod statement;
pub mod expression;
pub mod address;
pub mod store;
pub mod calls;
pub mod flow;
pub mod flowexp;
pub mod selection;
pub mod constructor;
#[cfg(test)]
mod tests;

use super::symtab::*;
use super::Compiler;

pub use codedefs::*;
pub use optable::{fop, mop, esc};

// ---------------------------------------------------------------- CodeDefs

pub type Byte = u32;
pub const WORD_LENGTH5: u32 = 16;

pub type CCIndex = u32;
pub type JumpCCIndex = u32;
pub type LabelCCIndex = u32;
pub type CodeCCIndex = u32;
pub type OtherCCIndex = u32;
pub type TableCCIndex = u32;
pub type VarIndex = u32;
pub type OVarIndex = u32;
pub type BoVarIndex = u32;
pub type BdoVarIndex = u32;
pub type IndVarIndex = u32;
pub type StackIndex = u32;
pub type DataStackIndex = u32;
pub type EnableIndex = u32;
pub type LabelInfoIndex = u32;
pub type NamedLabelInfoIndex = u32;
pub type ChunkIndex = u32;
pub type RelativePC = u32;
pub type TempAddr = u32;

pub const CC_NULL: CCIndex = 0;
pub const JUMP_CC_NULL: JumpCCIndex = 0;
pub const LABEL_CC_NULL: LabelCCIndex = 0;
pub const CODE_CC_NULL: CodeCCIndex = 0;
pub const TABLE_CC_NULL: TableCCIndex = 0;
pub const VAR_NULL: VarIndex = 0;
pub const STACK_NULL: StackIndex = 0;
pub const EI_NULL: EnableIndex = 0;
pub const LABEL_INFO_NULL: LabelInfoIndex = 0;

/// CodeDefs.TableCodeBytes: for JIB or JIW.
pub const TABLE_CODE_BYTES: u32 = 3;
/// CodeDefs.NULLfileindex.
pub const NULL_FILE_INDEX5: u32 = 0xFFFF;
/// CodeDefs.MaxParmsInStack (PrincOps.MaxParamsInStack).
pub const MAX_PARMS_IN_STACK: u32 = 12;

/// CodeDefs.Lexeme.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lexeme {
    /// se[lexsei]
    Se(ISEIndex),
    /// literal[word[lexlti]]
    Lit(LTIndex),
    /// literal[string[lexsti]]
    Str(STIndex),
    /// bdo[lexbdoi]
    Bdo(VarIndex),
    /// stack[lexsti]
    Stack(StackIndex),
}

impl Default for Lexeme { fn default() -> Lexeme { NULL_LEX } }

/// CodeDefs.NullLex.
pub const NULL_LEX: Lexeme = Lexeme::Se(ISE_NULL);

impl Lexeme {
    /// lexsei of an se Lexeme.
    pub fn sei(self) -> ISEIndex { match self { Lexeme::Se(s) => s, _ => panic!("Lexeme {self:?} is not se") } }
    /// lexbdoi of a bdo Lexeme.
    pub fn bdo(self) -> VarIndex { match self { Lexeme::Bdo(r) => r, _ => panic!("Lexeme {self:?} is not bdo") } }
    /// lexlti of a literal word Lexeme.
    pub fn lti(self) -> LTIndex { match self { Lexeme::Lit(l) => l, _ => panic!("Lexeme {self:?} is not a word literal") } }
    /// lexsti of a stack Lexeme.
    pub fn stack_sti(self) -> StackIndex { match self { Lexeme::Stack(s) => s, _ => panic!("Lexeme {self:?} is not stack") } }
}

/// CodeDefs.MoveDirection.
pub mod md { pub const LOAD: u32 = 0; pub const STORE: u32 = 1; }

/// CodeDefs.VarSpace.
pub mod vs {
    pub const FADDR: u32 = 0;
    pub const FRAME: u32 = 1;
    pub const FRAMEUP: u32 = 2;
    pub const CADDR: u32 = 3;
    pub const CODE: u32 = 4;
    pub const LINK: u32 = 5;
    pub const LINKUP: u32 = 6;
    pub const STACK: u32 = 7;
    pub const CONST: u32 = 8;
    pub const PDESC: u32 = 9;
    pub const SIGDESC: u32 = 10;
    pub const LFADDR: u32 = 11;
}

/// CodeDefs.PDescPart.
pub mod pdp { pub const ALL: u32 = 0; pub const LOW: u32 = 1; pub const HIGH: u32 = 2; }

/// CodeDefs.VarTag.
pub mod vt { pub const O: u32 = 0; pub const BO: u32 = 1; pub const BDO: u32 = 2; pub const IND: u32 = 3; }

/// CodeDefs.AddrOp.
pub mod aop { pub const PAD: u32 = 0; pub const LENGTHEN: u32 = 1; }

/// CodeDefs.VarComponent: wSize, bSize and the variant `tag` (VarSpace) with
/// the union of the variants' fields. Mesa's defaults are those of
/// `VarComponent::new` (level lZ, pwSize 1, lti LTNull, part all, the rest 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VarComponent {
    pub w_size: u32,
    pub b_size: u32,
    pub tag: u32,
    /// frame, frameup
    pub immutable: bool,
    /// frame, faddr, lfaddr, frameup
    pub level: u32,
    /// all but const, pdesc, sigdesc
    pub wd: u32,
    /// frame, code, stack, const
    pub bd: u32,
    /// code
    pub lti: LTIndex,
    /// lfaddr
    pub op: u32,
    /// frameup
    pub pw_size: u32,
    /// frameup, linkup
    pub delta: u32,
    /// stack
    pub sti: StackIndex,
    /// const
    pub d1: u32,
    pub d2: u32,
    /// pdesc
    pub ep: u32,
    pub part: u32,
    /// sigdesc
    pub sig: u32,
}

impl Default for VarComponent { fn default() -> VarComponent { VarComponent::new(vs::FRAME) } }

impl VarComponent {
    /// A component of the given space with every field at its default.
    pub const fn new(tag: u32) -> VarComponent {
        VarComponent {
            w_size: 0, b_size: 0, tag, immutable: false, level: LZ, wd: 0, bd: 0, lti: LT_NULL, op: 0,
            pw_size: 1, delta: 0, sti: STACK_NULL, d1: 0, d2: 0, ep: 0, part: pdp::ALL, sig: 0,
        }
    }
}

/// CodeDefs.CCInfoType.
pub mod cci { pub const GENERATING: u32 = 0; pub const BINDING: u32 = 1; pub const CODING: u32 = 2; }

/// CodeDefs.CodeChunkType (the cctag of a CCItem).
pub mod cct { pub const CODE: u32 = 0; pub const LABEL: u32 = 1; pub const JUMP: u32 = 2; pub const OTHER: u32 = 3; }

/// The otag of an other CCItem.
pub mod ot {
    pub const TABLE: u32 = 0;
    pub const MARKBODY: u32 = 1;
    pub const MARK_ENABLE: u32 = 2;
    pub const SOURCE: u32 = 3;
    pub const LOCAL_CALL: u32 = 4;
}

/// CodeDefs.CompareClass.
pub mod cmpc { pub const WORD: u32 = 0; pub const BYTE: u32 = 1; }

/// CodeDefs.JumpType.
pub mod jt {
    pub const JUMP_E: u32 = 0;
    pub const JUMP_N: u32 = 1;
    pub const JUMP_L: u32 = 2;
    pub const JUMP_GE: u32 = 3;
    pub const JUMP_G: u32 = 4;
    pub const JUMP_LE: u32 = 5;
    pub const UJUMP_L: u32 = 6;
    pub const UJUMP_GE: u32 = 7;
    pub const UJUMP_G: u32 = 8;
    pub const UJUMP_LE: u32 = 9;
    pub const ZJUMP_E: u32 = 10;
    pub const ZJUMP_N: u32 = 11;
    pub const JUMP: u32 = 12;
    pub const JUMP_A: u32 = 13;
    pub const JUMP_ENABLE: u32 = 14;
    pub const JUMP_C: u32 = 15;
    pub const JUMP_CA: u32 = 16;
    pub const JUMP_RET: u32 = 17;
    pub const BYTE_JUMP_E: u32 = 18;
    pub const BYTE_JUMP_N: u32 = 19;
    pub const JUMP_LIO: u32 = 20;
    pub const JUMP_DESC: u32 = 21;
}

/// The tag of a LabelInfoRecord.
pub mod lir { pub const NAMED: u32 = 0; pub const LOOP: u32 = 1; pub const STMT: u32 = 2; }

/// CodeDefs.StackBackupLoc.
pub mod sbl { pub const NONE: u32 = 0; pub const FRAME: u32 = 1; pub const LINK: u32 = 2; pub const CONST: u32 = 3; pub const FADDR: u32 = 4; }

/// CodeDefs.StackBackup: `where` and the fields of its variants (frame and
/// faddr: tLevel, tOffset; const: value).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StackBackup {
    pub where_: u32,
    pub t_level: u32,
    pub t_offset: u32,
    pub value: u32,
}

impl StackBackup {
    pub const NONE: StackBackup = StackBackup { where_: sbl::NONE, t_level: 0, t_offset: 0, value: 0 };
    pub fn frame(t_level: u32, t_offset: u32) -> StackBackup { StackBackup { where_: sbl::FRAME, t_level, t_offset, value: 0 } }
    pub fn faddr(t_level: u32, t_offset: u32) -> StackBackup { StackBackup { where_: sbl::FADDR, t_level, t_offset, value: 0 } }
    pub fn konst(value: u32) -> StackBackup { StackBackup { where_: sbl::CONST, t_level: 0, t_offset: 0, value } }
}

/// CodeDefs.StackPos.
pub type StackPos = u32;

/// CodeDefs.StackLocRec.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackLocRec {
    OnStack { depth: u32 },
    Stored,
    Contig { place: StackBackup },
    Mixed,
}

/// CodeDefs.TempStateRecord.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TempStateRecord {
    pub pendtemplist: ISEIndex,
    pub templist: ISEIndex,
    pub heaplist: ISEIndex,
    pub tempctxlvl: u32,
    pub first_temp: u32,
    pub tempstart: u32,
    pub framesz: u32,
}

/// SDDefs: the system dispatch indexes pass 5 calls through (KFCB).
pub mod sdd {
    pub const S_SIGNAL_LIST: u32 = 0o40;
    pub const S_SIGNAL: u32 = 0o41;
    pub const S_ERROR_LIST: u32 = 0o42;
    pub const S_ERROR: u32 = 0o43;
    pub const S_RETURN_ERROR_LIST: u32 = 0o44;
    pub const S_RETURN_ERROR: u32 = 0o45;
    pub const S_UNNAMED_ERROR: u32 = 0o46;
    pub const S_NARROW_FAULT: u32 = 0o47;
    pub const S_STRING_INIT: u32 = 0o50;
    pub const S_FORK: u32 = 0o52;
    pub const S_JOIN: u32 = 0o53;
    pub const S_COPY: u32 = 0o54;
    pub const S_UN_NEW: u32 = 0o55;
    pub const S_START: u32 = 0o56;
    pub const S_RESTART: u32 = 0o57;
}

/// CatchFormat: the catch frame's sigOffset and msgOffset, and CatchAction.
pub mod catchf {
    pub const SIG_OFFSET: u32 = 1;
    pub const MSG_OFFSET: u32 = 3;
    pub const REJECT: u32 = 0;
    pub const RESUME: u32 = 1;
    pub const ENABLE: u32 = 2;
    pub const EXIT: u32 = 3;
}

/// CodeDefs.CaseCVState.
pub mod ccvs { pub const SINGLE: u32 = 0; pub const SINGLE_LOADED: u32 = 1; pub const MULTI: u32 = 2; pub const NONE: u32 = 3; }

/// CodeDefs.StoreOptions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StoreOptions {
    pub expr: bool,
    pub init: bool,
    pub counted: bool,
    pub composite: bool,
}

/// CodeDefs.ConsDestination (fields Mesa leaves NULL are 0 here).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConsDestination {
    pub bd: u32,
    pub b_size: u32,
    pub in_frame: bool,
    pub f_level: u32,
    pub p_length: u32,
    pub ignore_safen: bool,
    pub f_offset: u32,
    pub p_loaded: bool,
    pub p_sti: StackIndex,
    pub p_delta: i32,
    pub remaining: u32,
    pub w_size: u32,
    pub options: StoreOptions,
    pub p_glob_addr: bool,
    pub p_backup: StackBackup,
}

impl ConsDestination {
    /// A ConsDestination with Mesa's defaults (pLength 1, the rest FALSE/0/none).
    pub fn new() -> ConsDestination { ConsDestination { p_length: 1, ..Default::default() } }
}

/// CodeDefs.StatementStateRecord.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StatementStateRecord {
    pub ret_label: LabelCCIndex,
    pub com_ret_label: LabelCCIndex,
    pub out_record: RecordSEIndex,
    pub pendtemplist: ISEIndex,
    pub stk_ptr: u32,
    pub inline_file_index: u32,
}

// ---------------------------------------------------------------- signals

/// Unwind payload of Code.CodeNotImplemented.
#[derive(Clone, Copy, Debug)]
pub struct CodeNotImplemented;

/// The catch phrases for P5.LogHeapFree (SIGNAL [calltree] RETURNS [BOOLEAN,
/// se Lexeme]) that are enabled, innermost last. Each is one of the handlers
/// the Mesa code wrote; the fields a handler sets in its caller's frame are
/// kept here and read back when the caller pops it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hf {
    /// => RESUME [FALSE, NullLex]
    Reject,
    /// => RESUME [TRUE, P5.GenHeapLex[]]
    HeapLex,
    /// Calls: IF calltree = t AND offStack THEN {frameExists ← TRUE; RESUME
    /// [TRUE, NullLex]} ELSE RESUME [FALSE, NullLex]
    OffStack { t: Link, off_stack: bool, frame_exists: bool },
    /// Expression: IF calltree = t THEN {[logged, lex] ← SIGNAL
    /// LogHeapFree[calltree]; IF logged THEN RESUME [TRUE, lex]; hlex ←
    /// GenTempLex[1]; RESUME [TRUE, hlex]} (else not handled)
    TempIfCall { t: Link, hlex: Lexeme },
    /// Flow: IF calltree = t THEN RESUME [TRUE, hLex ← GenAnonLex[1]] ELSE
    /// RESUME [FALSE, NullLex]
    AnonIfCall { t: Link, hlex: Lexeme },
    /// Store: IF calltree = t THEN {flag ← TRUE; RESUME [TRUE, NullLex]}
    /// (else not handled)
    FlagIfCall { t: Link, flag: bool },
    /// Store: IF calltree = t THEN RESUME [FALSE, NullLex] (else not handled)
    RejectIfCall { t: Link },
}

// ---------------------------------------------------------------- Code

/// The variables of Code (shared among the code generation modules) and the
/// module variables of the implementation modules.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub curctxlvl: u32,
    pub code_start: CCIndex,
    pub codeptr: CCIndex,
    pub body_recur_label: LabelCCIndex,
    pub body_ret_label: LabelCCIndex,
    pub body_com_ret_label: LabelCCIndex,
    pub body_in_record: RecordSEIndex,
    pub body_out_record: RecordSEIndex,
    pub body_file_index: u32,
    pub main_body: bool,
    /// The bits above 14 of the code table's indexes, by word (see codedefs).
    pub high: Vec<u8>,
    /// ZEROlexeme: word literal Lexeme
    pub zero_lexeme: Lexeme,
    pub stking: bool,
    pub case_cv_state: u32,
    pub mw_case_cv: Lexeme,
    pub fileindex: u32,
    pub inline_file_index: u32,
    pub tempcontext: CTXIndex,
    pub first_temp: u32,
    pub tempstart: u32,
    pub framesz: u32,
    pub xtracting: bool,
    pub xtractlex: Lexeme,
    pub xtractsei: ISEIndex,
    pub inline_ret_error_label: LabelCCIndex,
    pub inline_ret_error_list_label: LabelCCIndex,
    pub catchcount: u32,
    pub catchoutrecord: RecordSEIndex,
    pub actenable: CBTIndex,
    pub enable_level: u32,
    pub enable_list: [EnableIndex; 16],
    pub tail_jump_ok: bool,
    pub warn_stack_overflow: bool,
    pub extra_flag: [bool; 16],
    /// initialLabel: LONG DESCRIPTOR FOR ARRAY OF LabelCCIndex
    pub initial_label: Vec<LabelCCIndex>,
    /// P5.ccInfo (Final).
    pub cc_info: u32,
    /// The LogHeapFree catch phrases that are enabled.
    pub hf: Vec<Hf>,

    pub cgu: cgenutil::State,
    pub stk: stackimpl::State,
    pub tmp: temp::State,
    pub vu: varutils::State,
    pub peep: peepholeu::State,
    pub fin: final_::State,
    pub oc: outcode::State,
    pub drv: driver::State,
    pub stmt: statement::State,
    pub expr: expression::State,
    pub flow: flow::State,
    pub cons: constructor::State,
}

impl Compiler {
    /// Code.P5module: starts the code generation pass.
    pub fn p5_module(&mut self) {
        self.p5drv_module();
    }

    /// Code.P5Error: ERROR CodePassError[n].
    pub fn p5_error(&mut self, n: u32) -> ! { panic!("CodePassError[{n}]") }

    /// SIGNAL Code.CodeNotImplemented. Its only catch phrase (Statement's
    /// StatementTree, unless switch 'd') unwinds the statement, so the raise
    /// unwinds (without the panic hook) to `p5_catch_not_implemented`.
    pub fn p5_code_not_implemented(&mut self) -> ! {
        std::panic::resume_unwind(Box::new(CodeNotImplemented))
    }

    /// SIGNAL Code.StackNotEmptyAtStatement (never caught; resumed by the
    /// debugger in Mesa, so it is only a diagnostic here).
    pub fn p5_stack_not_empty_at_statement(&mut self) {}

    /// SIGNAL Code.CodePassInconsistency.
    pub fn p5_code_pass_inconsistency(&mut self) -> ! { panic!("CodePassInconsistency") }

    /// SIGNAL P5.LogHeapFree[calltree]: offered to the enabled catch phrases
    /// from the innermost out; returns what the one that resumes gives back.
    pub fn p5_log_heap_free(&mut self, calltree: Link) -> (bool, Lexeme) {
        let n = self.p5.hf.len();
        self.p5c_raise_log_heap_free(calltree, n)
    }

    /// Offer LogHeapFree to the catch phrases below `limit`.
    pub fn p5c_raise_log_heap_free(&mut self, calltree: Link, limit: usize) -> (bool, Lexeme) {
        let mut i = limit;
        while i > 0 {
            i -= 1;
            match self.p5.hf[i] {
                Hf::Reject => return (false, NULL_LEX),
                Hf::HeapLex => { let l = self.p5_gen_heap_lex(); return (true, l) }
                Hf::OffStack { t, off_stack, .. } => {
                    if calltree == t && off_stack {
                        if let Hf::OffStack { frame_exists, .. } = &mut self.p5.hf[i] { *frame_exists = true }
                        return (true, NULL_LEX);
                    }
                    return (false, NULL_LEX);
                }
                Hf::TempIfCall { t, .. } => {
                    if calltree == t {
                        let (logged, lex) = self.p5c_raise_log_heap_free(calltree, i);
                        if logged { return (true, lex) }
                        let hlex = self.p5_gen_temp_lex(1);
                        if let Hf::TempIfCall { hlex: h, .. } = &mut self.p5.hf[i] { *h = hlex }
                        return (true, hlex);
                    }
                }
                Hf::AnonIfCall { t, .. } => {
                    if calltree == t {
                        let l = self.p5_gen_anon_lex(1);
                        if let Hf::AnonIfCall { hlex, .. } = &mut self.p5.hf[i] { *hlex = l }
                        return (true, l);
                    }
                    return (false, NULL_LEX);
                }
                Hf::FlagIfCall { t, .. } => {
                    if calltree == t {
                        if let Hf::FlagIfCall { flag, .. } = &mut self.p5.hf[i] { *flag = true }
                        return (true, NULL_LEX);
                    }
                }
                Hf::RejectIfCall { t } => {
                    if calltree == t { return (false, NULL_LEX) }
                }
            }
        }
        panic!("uncaught signal LogHeapFree")
    }

    /// Run `f` with the catch phrase `h` enabled; return its result and the
    /// catch phrase as the signal left it.
    pub fn p5_with_hf<R>(&mut self, h: Hf, f: impl FnOnce(&mut Compiler) -> R) -> (R, Hf) {
        self.p5.hf.push(h);
        let r = f(self);
        let h = self.p5.hf.pop().expect("LogHeapFree catch phrases");
        (r, h)
    }
}
