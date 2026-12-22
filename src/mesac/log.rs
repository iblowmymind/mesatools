//! CLog / LogPack / ErrorTab: error and warning messages, written to the
//! log in the format of the Mesa compiler (LogPack.mesa).
//!
//! OWNER: agent A.

use super::symtab::*;
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {
    pub text: String,
}

/// ErrorTab.OpName, for Tree.NodeName[assignx..uparrow].
const OP_NAME: [&str; 25] = [
    "_", "_",
    " OR ", " AND ", "=", "#", "<", ">=", ">", "<=", " IN ", " ~IN ",
    "+", "-", "*", "/", " MOD ",
    ".", ".", ".",
    " NEW ", "~", "-", "@", "^"];

/// LogPack.OpPrec, for Tree.NodeName[assignx..uparrow].
const OP_PREC: [u32; 25] = [
    1, 1,
    2, 3, 5, 5, 5, 5, 5, 5, 5, 5,
    6, 6, 7, 7, 7,
    10, 10, 10,
    1, 4, 8, 9, 10];

/// ErrorTab.FnName, for Tree.NodeName[min..nil].
const FN_NAME: [&str; 15] = [
    "MIN", "MAX", "LONG", "ABS", "ALL", "SIZE",
    "FIRST", "LAST", "PRED", "SUCC",
    "DESCRIPTOR", "LENGTH", "BASE", "LOOPHOLE", "NIL"];

const CUTOFF: u32 = 3;

pub mod debug;

impl Compiler {
    pub fn log_text(&self) -> String { self.log.text.clone() }

    fn log_put(&mut self, s: &str) { self.log.text.push_str(s) }
    fn log_put_char(&mut self, c: char) { self.log.text.push(c) }

    // public interface

    pub fn log_error(&mut self, code: u32) { self.log_error_log(code, true) }
    pub fn log_error_hti(&mut self, code: u32, hti: HTIndex) { self.log_error_tree(code, Link::hash(hti)) }
    pub fn log_error_n(&mut self, code: u32, n: i32) {
        self.log_put(&n.to_string());
        self.log_put_char(' ');
        self.log_error_log(code, true)
    }
    pub fn log_error_node(&mut self, code: u32, node: TreeIndex) { self.log_error_tree(code, Link::subtree(node)) }
    pub fn log_error_sei(&mut self, code: u32, sei: ISEIndex) { self.log_error_tree(code, Link::symbol(sei)) }
    pub fn log_error_tree(&mut self, code: u32, t: Link) {
        self.log_print_operand(t, 0, 0);
        self.log_put("  ");
        self.log_error_log(code, true)
    }
    pub fn log_error_string(&mut self, code: u32, s: &str) {
        self.log_put(s);
        self.log_put_char(' ');
        self.log_error_log(code, true)
    }
    pub fn log_warning(&mut self, code: u32) {
        if self.data.switch('w') {
            self.log_put("warning: ");
            self.log_error_log(code, false)
        }
    }
    pub fn log_warning_node(&mut self, code: u32, node: TreeIndex) { self.log_warning_tree(code, Link::subtree(node)) }
    pub fn log_warning_sei(&mut self, code: u32, sei: ISEIndex) { self.log_warning_tree(code, Link::symbol(sei)) }
    pub fn log_warning_sub_string(&mut self, code: u32, s: &[u8]) {
        if self.data.switch('w') {
            self.log_put("warning: ");
            let s: String = s.iter().map(|&c| c as char).collect();
            self.log_put(&s);
            self.log_put_char(' ');
            self.log_error_log(code, false)
        }
    }
    pub fn log_warning_string(&mut self, code: u32, s: &str) {
        if self.data.switch('w') {
            self.log_put("warning: ");
            self.log_put(s);
            self.log_put_char(' ');
            self.log_error_log(code, false)
        }
    }
    pub fn log_warning_tree(&mut self, code: u32, t: Link) {
        if self.data.switch('w') {
            self.log_put("warning:  ");
            self.log_print_operand(t, 0, 0);
            self.log_put("  ");
            self.log_error_log(code, false)
        }
    }

    // source printing

    /// LogPack.PrintTextLine: the source line holding text index `i`.
    fn log_print_text_line(&mut self, i: u32) {
        let src = &self.source;
        let is_cr = |c: u8| c == b'\r' || c == b'\n';
        let i = (i as usize).min(src.len());
        let (mut start, mut line_index) = (i, i);
        for _ in 1..=100 {
            if line_index == 0 { break }
            line_index -= 1;
            if is_cr(src[line_index]) { break }
            start = line_index;
        }
        let mut line = String::new();
        for &c in src[start..].iter().take(100) {
            if is_cr(c) || c == 0x1A { break }
            line.push(c as char);
        }
        line.push('\n');
        self.log_put(&line);
    }

    fn log_write_hti(&mut self, hti: HTIndex) {
        if hti == HT_NULL { self.log_put("(anonymous)") } else { let s = self.own.ht_name(hti); self.log_put(&s) }
    }

    fn log_write_sei(&mut self, sei: ISEIndex) {
        let hti = if sei == SE_NULL { HT_NULL } else { self.own.id_hash(sei) };
        self.log_write_hti(hti)
    }

    fn log_write_lti(&mut self, t: Link) {
        match t.kind() {
            L::Lit(lti) => { let v = self.own.lit_value(lti) as i16; self.log_put(&v.to_string()) }
            L::Str(sti) => {
                let s: String = self.own.string_value(sti).iter().map(|&c| c as char).collect();
                self.log_put_char('"');
                self.log_put(&s);
                self.log_put_char('"');
            }
            _ => {}
        }
    }

    /// LogPack.PrintOperand.
    fn log_print_operand(&mut self, t: Link, t_prec: u32, depth: u32) {
        use super::nn::*;
        if t == TREE_NULL { return }
        let node = match t.kind() {
            L::Hash(hti) => return self.log_write_hti(hti),
            L::Symbol(sei) => return self.log_write_sei(sei),
            L::Lit(_) | L::Str(_) => return self.log_write_lti(t),
            L::Subtree(node) => node,
        };
        let op = self.own.tn_name(node);
        if depth > CUTOFF { self.log_put("..."); return }
        let son = |c: &Compiler, n: u32| c.own.son(node, n);
        match op {
            SYSERROR | SYSERRORX => self.log_put("ERROR"),
            LENGTHEN | FIRST..=SUCC | LENGTH..=BASE | NIL => {
                self.log_print_operand(son(self, 1), OP_PREC[(DOT - ASSIGNX) as usize], depth + 1);
                self.log_put_char('.');
                self.log_put(FN_NAME[(op - MIN) as usize]);
            }
            ORD => {
                self.log_print_operand(son(self, 1), OP_PREC[(DOT - ASSIGNX) as usize], depth + 1);
                self.log_put(".ORD");
            }
            CALL..=ROWCONS | STRINGINIT | MIN..=NIL | VAL => {
                let args;
                match op {
                    CALL..=ROWCONS | STRINGINIT => {
                        if son(self, 1) != TREE_NULL { self.log_print_operand(son(self, 1), 0, depth) }
                        args = son(self, 2);
                    }
                    MIN..=NIL => { self.log_put(FN_NAME[(op - MIN) as usize]); args = son(self, 1) }
                    _ => { self.log_put("VAL"); args = son(self, 1) }
                }
                if args != TREE_NULL || op != NIL {
                    self.log_put_char('[');
                    if depth == CUTOFF && args.is_subtree() { self.log_put("...") }
                    else { self.log_print_operand_list(args, depth + 1) }
                    if (CALL..=JOINX).contains(&op) && self.own.tn_n_sons(node) > 2 { self.log_put(" !...") }
                    self.log_put_char(']');
                }
            }
            ASSIGNX..=UPARROW => {
                let prec = OP_PREC[(op - ASSIGNX) as usize];
                if prec < t_prec { self.log_put_char('(') }
                match op {
                    CREATE..=ADDR => { self.log_put(OP_NAME[(op - ASSIGNX) as usize]); self.log_print_operand(son(self, 1), prec, depth) }
                    ASSIGNX..=DOLLAR => {
                        self.log_print_operand(son(self, 1), prec, depth + 1);
                        self.log_put(OP_NAME[(op - ASSIGNX) as usize]);
                        self.log_print_operand(son(self, 2), prec + 1, depth + 1);
                    }
                    UPARROW => { self.log_print_operand(son(self, 1), prec, depth); self.log_put_char('^') }
                    _ => self.log_put_char('?'),
                }
                if prec < t_prec { self.log_put_char(')') }
            }
            INT_OO..=INT_CC => {
                self.log_put_char(if op == INT_OO || op == INT_OC { '(' } else { '[' });
                self.log_print_operand(son(self, 1), 0, depth);
                self.log_put("..");
                self.log_print_operand(son(self, 2), 0, depth);
                self.log_put_char(if op == INT_OO || op == INT_CO { ')' } else { ']' });
            }
            CLIT => {
                let c = match son(self, 1).kind() {
                    L::Lit(lti) => self.own.lit_value(lti) as u32,
                    _ => panic!("PrintOperand: clit"),
                };
                if c >= 0x20 { self.log_put_char('\''); self.log_put_char((c as u8) as char) }
                else { self.log_put(&format!("{:o}", c)); self.log_put_char('c') }
            }
            NEW | CONS | LISTCONS => {
                if son(self, 1) != TREE_NULL {
                    self.log_print_operand(son(self, 1), OP_PREC[(DOT - ASSIGNX) as usize], depth + 1);
                    self.log_put_char('.');
                }
                self.log_put(match op { NEW => "NEW", CONS => "CONS", _ => "LIST" });
                self.log_put_char('[');
                if depth == CUTOFF { self.log_put("...") } else { self.log_print_operand_list(son(self, 2), depth + 1) }
                self.log_put_char(']');
            }
            ATOM => {
                self.log_put_char('$');
                if let L::Hash(hti) = son(self, 1).kind() { self.log_write_hti(hti) }
            }
            LLIT | CAST..=OPENX | THREAD => self.log_print_operand(son(self, 1), t_prec, depth),
            ITEM => self.log_print_operand(son(self, 2), t_prec, depth),
            _ => self.log_put("..."),
        }
    }

    fn log_print_operand_list(&mut self, t: Link, depth: u32) {
        let mut first_son = true;
        self.scan_list(t, &mut |c, t| {
            if !first_son { c.log_put(", ") }
            first_son = false;
            if t != TREE_NULL { c.log_print_operand(t, 0, depth) }
        });
    }

    // error-handling routines

    /// LogPack.ErrorLog.
    fn log_error_log(&mut self, code: u32, error: bool) {
        let index = self.data.text_index;
        let last = index >= 0xFFFF; // LAST[CARDINAL]
        self.log_put(ec::MESSAGES[code as usize]);
        if error { self.data.n_errors += 1 } else { self.data.n_warnings += 1 }
        self.log_put(", at ");
        if self.data.body_index != CBT_NULL {
            let body_id = self.own.bb_id(self.data.body_index);
            if body_id != SE_NULL { self.log_write_sei(body_id) }
        }
        if !last {
            self.log_put(&format!("[{index}]"));
        }
        self.log_put(":\n");
        if !last { self.log_print_text_line(index) }
        else { self.log_put("(source from inline)\n") }
        self.log_put("\n");
    }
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
    /// ErrorTab.ErrorMessages.
    pub const MESSAGES: [&str; 127] = [
        "FATAL COMPILER ERROR",
        "unimplemented construct",
        "unspecified error",
        "compilation aborted",
        "too many procedure or signal definitions",
        "illegal initialization to body",
        "misplaced RETRY or CONTINUE",
        "misused DESCRIPTOR",
        "incorrect discrimination",
        "illegal EXIT or LOOP",
        "too many exported variables",
        "variable or field too large",
        "default return of anonymous value",
        "implicit system call",
        "illegal initialization to inline",
        "instruction has incorrect length",
        "too many interface items",
        "keywords not permitted",
        "misused LONG",
        "type must be MACHINE DEPENDENT",
        "misplaced catch phrase",
        "unmonitored ENTRY or INTERNAL",
        "unmonitored WAIT or NOTIFY",
        "illegal REJECT or RESUME",
        "illegal RETURN",
        "illegal STOP",
        "misplaced exported type",
        "mixed explicit and implicit field positions",
        "attempt to access private fields",
        "index or interval type must be ordered",
        "output file cannot be acquired",
        "no Press package available",
        "unrecognizable type constructor",
        "procedure used as a statement returns a value",
        "misused RELATIVE",
        "body or catch phrase nested too deeply",
        "invalid string length",
        "interval bounds are not constant",
        "interval bounds are out of range",
        "unreachable code",
        "improper use of an unsafe block",
        "misused VAR",
        "is undeclared",
        "is not valid as a field selector",
        "is ambiguous without discrimination",
        "is multiply defined",
        "is an unmatched implicit import",
        "is not a legal variant tag",
        "labels multiple variants",
        "does not name a variant",
        "is not valid as a key",
        "is repeated as a key",
        "cannot be defaulted",
        "must label a record",
        "cannot be opened",
        "referenced in different versions",
        "found in wrong version",
        "is not a module name",
        "exceeds addressing limits",
        "leads to a circular type definition",
        "has ill-defined or circular value",
        "cannot be defaulted or voided",
        "is out of order",
        "is exported with incorrect attributes",
        "has invalid field width or alignment",
        "is used before set",
        "is a misused inline",
        "is a misused INTERNAL",
        "requires a base value",
        "requires an initial value",
        "required for lock",
        "improperly defined for a DEFINITIONS module",
        "has a type illegal for a tag",
        "is not a type",
        "must come from an imported interface",
        "cannot have a specified position",
        "is followed by a gap",
        "overlaps another field",
        "is INLINE and recursive",
        "has unknown or ill-defined length",
        "has no exportable value",
        "cannot be voided",
        "cannot be obtained from an imported module",
        "is a split field",
        "is out of range",
        "is an improper control variable",
        "has an invalid default",
        "is multiply defined",
        "is exported with incorrect type",
        "lacks a tag needed for discrimination",
        "requires an unimplemented coercion",
        "is an incorrectly used inline",
        "has signed/unsigned ambiguity",
        "does not allow an argument list",
        "does not allow indirect reference",
        "has nonconstant value",
        "cannot be updated",
        "specifies an inadmissable test",
        "requires explicit type",
        "is not importable/exportable",
        "has no variants",
        "overflows",
        "relational has inadmissable operands",
        "is being assigned out of scope",
        "has incorrect or ambiguous length",
        "explicit selection not permitted",
        "has incorrect type",
        "is undeclared",
        "is an unsafe operation",
        "is discriminated unsafely",
        "too few elements in list",
        "too many elements in list",
        "invalid attribute combination",
        "expression complicated, stack dumped and restored",
        "multiple initialization with a pointer",
        "state vector has improper offset",
        "long REF-containing arg/return record is unsafe",
        "is private but matches an export",
        "appears uninitialized",
        "receives no exported values",
        "is never referenced",
        "supplies no imported values",
        "matches a constant in an exported interface",
        "has global strings preventing replacement",
        "has incompatible attributes for replacement",
        "will use unsigned comparison",
        "will be truncated to a single word",
    ];
}
