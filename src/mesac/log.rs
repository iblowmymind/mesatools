//! CLog / LogPack / ErrorTab: error and warning messages.
//!
//! OWNER: agent A. This basic version counts errors and writes the error
//! code's name; agent A replaces it with the LogPack port (ErrorTab texts,
//! source line context).

use super::symtab::*;
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub text: String,
}

impl Compiler {
    pub fn log_text(&self) -> String { self.log.text.clone() }

    fn log_line(&mut self, warning: bool, code: u32, arg: &str) {
        use std::fmt::Write;
        if warning { self.data.n_warnings += 1 } else { self.data.n_errors += 1 }
        let _ = writeln!(self.log.text, "{}{}{}{}", if warning { "Warning: " } else { "Error: " },
            ec::NAMES.get(code as usize).unwrap_or(&"?"), if arg.is_empty() { "" } else { " " }, arg);
    }
    pub fn log_error(&mut self, code: u32) { self.log_line(false, code, "") }
    pub fn log_error_hti(&mut self, code: u32, hti: HTIndex) { let n = self.own.ht_name(hti); self.log_line(false, code, &n) }
    pub fn log_error_n(&mut self, code: u32, n: i32) { self.log_line(false, code, &n.to_string()) }
    pub fn log_error_node(&mut self, code: u32, node: TreeIndex) { self.log_line(false, code, &format!("node {node}")) }
    pub fn log_error_sei(&mut self, code: u32, sei: ISEIndex) { let n = self.own.ht_name(self.own.id_hash(sei)); self.log_line(false, code, &n) }
    pub fn log_error_string(&mut self, code: u32, s: &str) { self.log_line(false, code, s) }
    pub fn log_error_tree(&mut self, code: u32, t: Link) { self.log_line(false, code, &format!("{t:?}")) }
    pub fn log_warning(&mut self, code: u32) { if self.data.switch('w') { self.log_line(true, code, "") } }
    pub fn log_warning_node(&mut self, code: u32, node: TreeIndex) { if self.data.switch('w') { self.log_line(true, code, &format!("node {node}")) } }
    pub fn log_warning_sei(&mut self, code: u32, sei: ISEIndex) { if self.data.switch('w') { let n = self.own.ht_name(self.own.id_hash(sei)); self.log_line(true, code, &n) } }
    pub fn log_warning_string(&mut self, code: u32, s: &str) { if self.data.switch('w') { self.log_line(true, code, s) } }
    pub fn log_warning_sub_string(&mut self, code: u32, s: &[u8]) { if self.data.switch('w') { self.log_line(true, code, &String::from_utf8_lossy(s)) } }
    pub fn log_warning_tree(&mut self, code: u32, t: Link) { if self.data.switch('w') { self.log_line(true, code, &format!("{t:?}")) } }

    /// Debug.PrintTree (OWNER: agent A).
    pub fn print_tree_root(&mut self, _root: Link) {}
    /// Debug.PrintSymbols (OWNER: agent A).
    pub fn print_symbols(&mut self, _definitions: bool) {}
}

/// CLog.ErrorCode, in Mesa order.
pub mod ec {
    pub const COMPILER_ERROR: u32 = 0;
    pub const UNIMPLEMENTED: u32 = 1;
    pub const OTHER: u32 = 2;
    pub const ABORTED: u32 = 3;
    pub const BODY_ENTRIES: u32 = 4;
    pub const BODY_TYPE: u32 = 5;
    pub const CATCH_LABEL: u32 = 6;
    pub const DESCRIPTOR: u32 = 7;
    pub const DISCRIM_FORM: u32 = 8;
    pub const EXIT: u32 = 9;
    pub const EXPORTED_VARS: u32 = 10;
    pub const FIELD_SIZE: u32 = 11;
    pub const ILL_DEFINED_RETURN: u32 = 12;
    pub const IMPLICIT_CALL: u32 = 13;
    pub const INLINE_TYPE: u32 = 14;
    pub const INST_LENGTH: u32 = 15;
    pub const INTERFACE_ENTRIES: u32 = 16;
    pub const KEYS: u32 = 17;
    pub const LONG: u32 = 18;
    pub const MACH_DEP: u32 = 19;
    pub const MISPLACED_CATCH: u32 = 20;
    pub const MISPLACED_ENTRY: u32 = 21;
    pub const MISPLACED_MONITOR_REF: u32 = 22;
    pub const MISPLACED_RESUME: u32 = 23;
    pub const MISPLACED_RETURN: u32 = 24;
    pub const MISPLACED_STOP: u32 = 25;
    pub const MISPLACED_TYPE: u32 = 26;
    pub const MIXED_POSITIONS: u32 = 27;
    pub const NO_ACCESS: u32 = 28;
    pub const NON_ORDERED_TYPE: u32 = 29;
    pub const NO_OUTPUT: u32 = 30;
    pub const NO_PRESS: u32 = 31;
    pub const NON_TYPE_CONS: u32 = 32;
    pub const NON_VOID_STMT: u32 = 33;
    pub const RELATIVE: u32 = 34;
    pub const STATIC_NESTING: u32 = 35;
    pub const STRING_LENGTH: u32 = 36;
    pub const SUBRANGE_BOUNDS: u32 = 37;
    pub const SUBRANGE_NESTING: u32 = 38;
    pub const UNREACHABLE: u32 = 39;
    pub const UNSAFE_BLOCK: u32 = 40;
    pub const VAR: u32 = 41;
    pub const UNKNOWN_ID: u32 = 42;
    pub const UNKNOWN_FIELD: u32 = 43;
    pub const AMBIGUOUS_ID: u32 = 44;
    pub const DUPLICATE_ID: u32 = 45;
    pub const MISSING_IMPORT: u32 = 46;
    pub const UNKNOWN_TAG: u32 = 47;
    pub const DUPLICATE_TAG: u32 = 48;
    pub const UNKNOWN_VARIANT: u32 = 49;
    pub const UNKNOWN_KEY: u32 = 50;
    pub const DUPLICATE_KEY: u32 = 51;
    pub const OMITTED_KEY: u32 = 52;
    pub const OPEN_ID: u32 = 53;
    pub const FILE_NAME: u32 = 54;
    pub const FILE_VERSION: u32 = 55;
    pub const FILE_WRONG: u32 = 56;
    pub const MODULE_ID: u32 = 57;
    pub const ADDRESS_OVERFLOW: u32 = 58;
    pub const CIRCULAR_TYPE: u32 = 59;
    pub const CIRCULAR_VALUE: u32 = 60;
    pub const ELISION: u32 = 61;
    pub const ENUM_ORDER: u32 = 62;
    pub const EXPORT_ATTR: u32 = 63;
    pub const FIELD_POSITION: u32 = 64;
    pub const FORWARD_REF: u32 = 65;
    pub const INLINE_RHS: u32 = 66;
    pub const INTERNAL_CALL: u32 = 67;
    pub const MISSING_BASE: u32 = 68;
    pub const MISSING_INIT: u32 = 69;
    pub const MISSING_LOCK: u32 = 70;
    pub const NON_DEFINITION: u32 = 71;
    pub const NON_TAG_TYPE: u32 = 72;
    pub const NON_TYPE_ID: u32 = 73;
    pub const NOT_IMPORTED: u32 = 74;
    pub const POSITION: u32 = 75;
    pub const RECORD_GAP: u32 = 76;
    pub const RECORD_OVERLAP: u32 = 77;
    pub const RECURSIVE_INLINE: u32 = 78;
    pub const TYPE_LENGTH: u32 = 79;
    pub const VAR_EXPORT: u32 = 80;
    pub const VOIDED: u32 = 81;
    pub const NO_FRAME_PROCS: u32 = 82;
    pub const SPLIT_FIELD: u32 = 83;
    pub const BOUNDS_FAULT: u32 = 84;
    pub const CONTROL_ID: u32 = 85;
    pub const DEFAULT_FORM: u32 = 86;
    pub const DUPLICATE_LABEL: u32 = 87;
    pub const EXPORT_CLASH: u32 = 88;
    pub const MISSING_BINDING: u32 = 89;
    pub const MISSING_COERCION: u32 = 90;
    pub const MISUSED_INLINE: u32 = 91;
    pub const MIXED_REPRESENTATION: u32 = 92;
    pub const NO_APPLICATION: u32 = 93;
    pub const NON_ADDRESSABLE: u32 = 94;
    pub const NON_CONSTANT: u32 = 95;
    pub const NON_LHS: u32 = 96;
    pub const NON_VARIANT_LABEL: u32 = 97;
    pub const NO_TARGET: u32 = 98;
    pub const NOT_PORTABLE: u32 = 99;
    pub const NO_VARIANTS: u32 = 100;
    pub const OVERFLOW: u32 = 101;
    pub const RELATION_TYPE: u32 = 102;
    pub const SCOPE_FAULT: u32 = 103;
    pub const SIZE_CLASH: u32 = 104;
    pub const SPURIOUS_BINDING: u32 = 105;
    pub const TYPE_CLASH: u32 = 106;
    pub const UNKNOWN_LABEL: u32 = 107;
    pub const UNSAFE_OPERATION: u32 = 108;
    pub const UNSAFE_SELECTION: u32 = 109;
    pub const LIST_SHORT: u32 = 110;
    pub const LIST_LONG: u32 = 111;
    pub const ATTR_CLASH: u32 = 112;
    pub const AWFUL_CODE: u32 = 113;
    pub const POINTER_INIT: u32 = 114;
    pub const STATE_VECTOR: u32 = 115;
    pub const UNSAFE_ARGS: u32 = 116;
    pub const PRIVATE_EXPORT: u32 = 117;
    pub const UNINITIALIZED: u32 = 118;
    pub const UNUSED_EXPORT: u32 = 119;
    pub const UNUSED_ID: u32 = 120;
    pub const UNUSED_IMPORT: u32 = 121;
    pub const VOID_EXPORT: u32 = 122;
    pub const REPL_STRING: u32 = 123;
    pub const REPL_ID: u32 = 124;
    pub const UNSIGNED_COMPARE: u32 = 125;
    pub const AUTO_SHORTEN: u32 = 126;
    /// The Mesa names, for messages before the error table is ported.
    pub const NAMES: [&str; 127] = ["compilerError", "unimplemented", "other", "aborted", "bodyEntries", "bodyType", "catchLabel", "descriptor", "discrimForm", "exit", "exportedVars", "fieldSize", "illDefinedReturn", "implicitCall", "inlineType", "instLength", "interfaceEntries", "keys", "long", "machDep", "misplacedCatch", "misplacedEntry", "misplacedMonitorRef", "misplacedResume", "misplacedReturn", "misplacedStop", "misplacedType", "mixedPositions", "noAccess", "nonOrderedType", "noOutput", "noPress", "nonTypeCons", "nonVoidStmt", "relative", "staticNesting", "stringLength", "subrangeBounds", "subrangeNesting", "unreachable", "unsafeBlock", "var", "unknownId", "unknownField", "ambiguousId", "duplicateId", "missingImport", "unknownTag", "duplicateTag", "unknownVariant", "unknownKey", "duplicateKey", "omittedKey", "openId", "fileName", "fileVersion", "fileWrong", "moduleId", "addressOverflow", "circularType", "circularValue", "elision", "enumOrder", "exportAttr", "fieldPosition", "forwardRef", "inlineRhs", "internalCall", "missingBase", "missingInit", "missingLock", "nonDefinition", "nonTagType", "nonTypeId", "notImported", "position", "recordGap", "recordOverlap", "recursiveInline", "typeLength", "varExport", "voided", "noFrameProcs", "splitField", "boundsFault", "controlId", "defaultForm", "duplicateLabel", "exportClash", "missingBinding", "missingCoercion", "misusedInline", "mixedRepresentation", "noApplication", "nonAddressable", "nonConstant", "nonLHS", "nonVariantLabel", "noTarget", "notPortable", "noVariants", "overflow", "relationType", "scopeFault", "sizeClash", "spuriousBinding", "typeClash", "unknownLabel", "unsafeOperation", "unsafeSelection", "listShort", "listLong", "attrClash", "awfulCode", "pointerInit", "stateVector", "unsafeArgs", "privateExport", "uninitialized", "unusedExport", "unusedId", "unusedImport", "voidExport", "replString", "replId", "unsignedCompare", "autoShorten"];
}
