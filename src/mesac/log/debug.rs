//! Debug / DebugTab: printing the tree and the symbol table (the /debug switch).

use std::fmt::Write;
use super::super::symops::BitAddress;
use super::super::symtab::*;
use super::super::Compiler;

/// DebugTab.NodePrintName.
const NODE_PRINT_NAME: [&str; 194] = [
    "list", "item", "decl", "typedecl", "basicTC", "enumeratedTC", "recordTC", "monitoredTC",
    "variantTC", "refTC", "pointerTC", "listTC", "arrayTC", "arraydescTC", "sequenceTC", "procTC",
    "processTC", "portTC", "signalTC", "errorTC", "programTC", "anyTC", "definitionTC", "unionTC",
    "relativeTC", "subrangeTC", "longTC", "opaqueTC", "zoneTC", "linkTC", "varTC", "implicitTC",
    "frameTC", "discrimTC", "entry", "internal", "unit", "diritem", "module", "body", "inline",
    "lambda", "block", "assign", "extract", "if", "case", "casetest", "caseswitch", "bind", "do",
    "forseq", "upthru", "downthru", "return", "result", "goto", "exit", "loop", "free", "resume",
    "reject", "continue", "retry", "catchmark", "restart", "stop", "lock", "wait", "notify",
    "broadcast", "unlock", "null", "label", "open", "enable", "catch", "dsk", "lsk", "xe", "xf",
    "syscall", "checked", "?", "?", "subst", "call", "portcall", "signal", "error", "syserror",
    "xerror", "start", "join", "apply", "callx", "portcallx", "signalx", "errorx", "syserrorx",
    "startx", "fork", "joinx", "index", "dindex", "seqindex", "reloc", "construct", "union",
    "rowcons", "sequence", "listcons", "substx", "ifx", "casex", "bindx", "assignx", "extractx",
    "or", "and", "relE", "relN", "relL", "relGE", "relG", "relLE", "in", "notin", "plus", "minus",
    "times", "div", "mod", "dot", "cdot", "dollar", "create", "not", "uminus", "addr", "uparrow",
    "min", "max", "lengthen", "abs", "all", "size", "first", "last", "pred", "succ", "arraydesc",
    "length", "base", "loophole", "nil", "new", "void", "clit", "llit", "cast", "check", "float",
    "pad", "chop", "safen", "syscallx", "narrow", "istype", "openx", "mwconst", "cons", "atom",
    "typecode", "stringinit", "textlit", "signalinit", "procinit", "intOO", "intOC", "intCO",
    "intCC", "thread", "none", "exlist", "initlist", "ditem", "shorten", "self", "gcrt",
    "proccheck", "ord", "val", "mergecons",
];
/// DebugTab.TypePrintName.
const TYPE_PRINT_NAME: [&str; 21] = [
    "mode", "basic", "enumerated", "record", "ref", "array", "arraydesc", "transfer", "definition",
    "union", "sequence", "relative", "subrange", "long", "real", "opaque", "zone", "any", "NIL",
    "bits", "fixedSequence",
];
/// DebugTab.ModePrintName.
const MODE_PRINT_NAME: [&str; 7] = [
    "proc", "port", "signal", "error", "process", "program", "none",
];

/// Format.Octal: octal, with a B after numbers above 7.
fn octal(n: u32) -> String { if n > 7 { format!("{n:o}B") } else { format!("{n:o}") } }

/// Format.Date[full] (Time.Append, in GMT here).
fn date(t: u32) -> String {
    // Pilot time counts seconds from 1 January 1901.
    let days = (t / 86400) as i64;
    let secs = t % 86400;
    let (mut y, mut m, mut d) = (1901i64, 1i64, 1i64);
    {
        let mut rem = days;
        loop {
            let ylen = if (y % 4 == 0 && y % 100 != 0) || y % 400 == 0 { 366 } else { 365 };
            if rem < ylen { break }
            rem -= ylen; y += 1;
        }
        let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
        let mlen = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
        for (i, &l) in mlen.iter().enumerate() {
            if rem < l { m = i as i64 + 1; d = rem + 1; break }
            rem -= l;
        }
    }
    const MONTHS: [&str; 12] = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
    format!("{}-{}-{:02} {:2}:{:02}:{:02} GMT", d, MONTHS[(m - 1) as usize], y % 100, secs / 3600, secs / 60 % 60, secs % 60)
}

/// The printer: the own table and the text written.
struct Debug<'a> {
    syms: &'a SymTab,
    out: String,
    definitions_only: bool,
}

impl<'a> Debug<'a> {
    fn write_char(&mut self, c: char) { self.out.push(c) }
    fn write_string(&mut self, s: &str) { self.out.push_str(s) }
    fn write_decimal(&mut self, n: i32) { let _ = write!(self.out, "{n}"); }
    fn write_octal(&mut self, n: u32) { let s = octal(n); self.out.push_str(&s) }
    /// PrintIndex: LOOPHOLE[WriteDecimal] of an index (a 16-bit INTEGER).
    fn print_index(&mut self, v: u32) { self.write_decimal(v as u16 as i16 as i32) }
    fn new_line(&mut self) { self.write_char('\n') }
    fn indent(&mut self, n: u32) {
        self.new_line();
        for _ in 0..n / 8 { self.write_char('\t') }
        for _ in 0..n % 8 { self.write_char(' ') }
    }

    // tree printing

    fn print_literal(&mut self, t: Link) {
        let syms = self.syms;
        match t.kind() {
            L::Str(index) => {
                let s = syms.string_value(index);
                self.write_char('"');
                for c in s { self.write_char(c as char) }
                self.write_char('"');
                if index != syms.master_string(index) { self.write_char('L') }
            }
            L::Lit(index) => {
                let words = syms.lit_words(index);
                if words.len() != 1 { self.write_char('[') }
                for (i, &v) in words.iter().enumerate() {
                    if v < 1000 { self.write_decimal(v as i32) } else { self.write_octal(v as u32) }
                    if i + 1 != words.len() { self.write_char(',') }
                }
                if words.len() != 1 { self.write_char(']') }
            }
            _ => {}
        }
    }

    fn print_sub_tree(&mut self, t: Link, n_blanks: u32) {
        let syms = self.syms;
        self.indent(n_blanks);
        match t.kind() {
            L::Hash(hti) => self.print_hti(hti),
            L::Symbol(sei) => { self.print_sei(sei); self.write_char('['); self.print_index(sei); self.write_char(']') }
            L::Lit(_) | L::Str(_) => self.print_literal(t),
            L::Subtree(node) => {
                if node == 0 { self.write_string("<empty>"); return }
                let name = syms.tn_name(node);
                self.write_string(NODE_PRINT_NAME.get(name as usize).copied().unwrap_or("?"));
                self.write_char('['); self.print_index(node); self.write_string("] ");
                let info = syms.tn_info(node);
                if info != 0 { self.write_string("  info="); self.print_index(info) }
                let (a1, a2, a3) = (syms.tn_attr1(node), syms.tn_attr2(node), syms.tn_attr3(node));
                if a1 || a2 || a3 {
                    if info == 0 { self.write_char(' ') }
                    self.write_char('(');
                    if a1 { self.write_char('1') }
                    if a2 { self.write_char('2') }
                    if a3 { self.write_char('3') }
                    self.write_char(')');
                }
                let n_blanks = n_blanks + 2;
                if name != super::super::nn::THREAD {
                    for i in 1..=syms.son_count(node) { self.print_sub_tree(syms.son(node, i), n_blanks) }
                } else {
                    self.write_string(" link=");
                    self.print_index(syms.get_node(syms.son(node, 2)));
                    self.print_sub_tree(syms.son(node, 1), n_blanks);
                }
            }
        }
    }

    // symbol printing

    fn print_context(&mut self, ctx: CTXIndex) {
        let syms = self.syms;
        self.write_string("Context: "); self.print_index(ctx);
        if syms.ctx_level(ctx) != LZ { self.write_string(", level: "); self.write_decimal(syms.ctx_level(ctx) as i32) }
        match syms.ctx_tag(ctx) {
            ctx_tag::INCLUDED => {
                let mdi = syms.ctx_module(ctx);
                self.write_string(", copied from: "); self.print_hti(syms.md_module_id(mdi));
                self.write_string(" ["); self.print_hti(syms.md_file_id(mdi));
                self.write_string(", "); self.print_version(syms.md_stamp(mdi));
                self.write_string("], context: "); self.print_index(syms.ctx_map(ctx));
            }
            ctx_tag::IMPORTED => {
                self.write_string(", imported from: ");
                self.print_hti(syms.md_module_id(syms.ctx_module(syms.ctx_include_link(ctx))));
            }
            _ => {}
        }
        let root = syms.ctx_se_list(ctx);
        let mut sei = root;
        loop {
            if sei == SE_NULL { break }
            self.print_se(sei, 2);
            sei = syms.next_se(sei);
            if sei == root { break }
        }
    }

    fn print_se(&mut self, sei: ISEIndex, n_blanks: u32) {
        let syms = self.syms;
        self.indent(n_blanks);
        self.print_sei(sei);
        self.write_string(" ["); self.print_index(sei); self.write_char(']');
        if syms.id_public(sei) { self.write_string(" [public]") }
        if syms.se_mark3(sei) {
            self.write_string(", type = ");
            let type_sei;
            if syms.id_type(sei) == TYPE_TYPE {
                type_sei = syms.id_info(sei);
                self.write_string("TYPE, equated to: ");
                self.print_type(type_sei);
                if syms.ctx_level(syms.id_ctx(sei)) == LZ && syms.type_link(sei) != SE_NULL {
                    self.write_string(", tag code: "); self.write_decimal(syms.id_value(sei) as i32);
                }
            } else {
                type_sei = syms.id_type(sei);
                self.print_type(type_sei);
                if syms.id_constant(sei) { self.write_string(" [const]") }
                else if syms.id_immutable(sei) { self.write_string(" [init only]") }
                if !syms.se_mark4(sei) {
                    self.write_string(", # refs: "); self.write_decimal(syms.id_info(sei) as i32);
                } else if syms.id_constant(sei) {
                    if !syms.id_extended(sei) {
                        self.write_string(", value: ");
                        let v = syms.id_value(sei);
                        match syms.xfer_mode(type_sei) {
                            xm::PROC | xm::PROGRAM | xm::SIGNAL | xm::ERROR => {
                                self.write_string("[gfi: "); self.write_decimal((v >> 8) as i32);
                                self.write_string(", ep: "); self.write_decimal((v & 0xFF) as i32);
                                self.write_char(']');
                            }
                            _ => if v < 1000 { self.write_decimal(v as i32) } else { self.write_octal(v) },
                        }
                    }
                } else if self.definitions_only && syms.ctx_level(syms.id_ctx(sei)) == LG {
                    self.write_string(", index: "); self.write_decimal(syms.id_value(sei) as i32);
                } else {
                    let addr = BitAddress::from_unspec(syms.id_value(sei));
                    self.write_string(", address: ");
                    self.write_decimal(addr.wd as i32); self.write_char(' ');
                    self.write_char('['); self.write_decimal(addr.bd as i32);
                    self.write_char(':'); self.write_decimal(syms.id_info(sei) as i32); self.write_char(']');
                    if syms.id_link_space(sei) { self.write_char('*') }
                }
            }
            self.print_type_info(type_sei, n_blanks + 2);
            if syms.id_extended(sei) {
                let (_, tree) = syms.find_extension(sei);
                self.print_sub_tree(tree, n_blanks + 4);
            }
        }
    }

    fn print_hti(&mut self, hti: HTIndex) {
        if hti == HT_NULL { self.write_string("(anon)") } else { let s = self.syms.ht_name(hti); self.write_string(&s) }
    }
    fn print_sei(&mut self, sei: ISEIndex) { let h = self.syms.hash_for_se(sei); self.print_hti(h) }

    fn write_type_name(&mut self, n: u32) { self.write_string(TYPE_PRINT_NAME.get(n as usize).copied().unwrap_or("?")) }
    fn write_mode_name(&mut self, n: u32) { self.write_string(MODE_PRINT_NAME.get(n as usize).copied().unwrap_or("?")) }

    fn print_type(&mut self, sei: SEIndex) {
        let syms = self.syms;
        if sei == SE_NULL { self.write_char('?') }
        else if syms.se_is_cons(sei) {
            if syms.cons_tag(sei) == tc::TRANSFER { self.write_mode_name(syms.xfer_mode_of(sei)) }
            else { self.write_type_name(syms.cons_tag(sei)) }
        } else {
            let mut t_sei = sei;
            while t_sei != SE_NULL {
                if !syms.se_is_cons(t_sei) {
                    if sei != t_sei { self.write_char(' ') }
                    self.print_sei(t_sei);
                    if !syms.se_mark3(t_sei) || syms.ctx_level(syms.id_ctx(t_sei)) != LZ { break }
                }
                t_sei = syms.type_link(t_sei);
            }
        }
        self.write_string(" ["); self.print_index(sei); self.write_char(']');
    }

    fn print_type_info(&mut self, sei: SEIndex, n_blanks: u32) {
        let syms = self.syms;
        if sei == SE_NULL || !syms.se_is_cons(sei) { return }
        self.indent(n_blanks);
        self.write_char('['); self.print_index(sei); self.write_string("] ");
        let tag = syms.cons_tag(sei);
        if tag == tc::TRANSFER { self.write_mode_name(syms.xfer_mode_of(sei)) } else { self.write_type_name(tag) }
        match tag {
            tc::ENUMERATED => {
                if syms.enum_machine_dep(sei) { self.write_string(" (md)") }
                else if syms.enum_unpainted(sei) { self.write_string(" (~painted)") }
                self.write_string(", value ctx: "); self.print_index(syms.enum_value_ctx(sei));
            }
            tc::RECORD => {
                if syms.rec_machine_dep(sei) { self.write_string(" (md)") }
                if syms.rec_monitored(sei) { self.write_string(" (monitored)") }
                if syms.rec_variant(sei) { self.write_string(" (variant)") }
                let ctx = syms.rec_field_ctx(sei);
                self.out_ctx(", field", ctx);
                match syms.ctx_tag(ctx) {
                    ctx_tag::INCLUDED => if !syms.ctx_complete(ctx) { self.write_string(" [partial]") },
                    ctx_tag::IMPORTED => self.write_string(" [partial]"),
                    _ => {}
                }
                if syms.rec_linked(sei) { self.write_string(", link: "); self.print_type(syms.rec_link_type(sei)) }
            }
            tc::REF => {
                if syms.ref_counted(sei) { self.write_string(" (counted)") }
                else if syms.ref_var(sei) { self.write_string(" (var)") }
                if syms.ref_ordered(sei) { self.write_string(" (ordered)") }
                if syms.ref_basing(sei) { self.write_string(" (base)") }
                self.write_string(", to: "); self.print_type(syms.ref_type(sei));
                if syms.ref_read_only(sei) { self.write_string(" (readonly)") }
                self.print_type_info(syms.ref_type(sei), n_blanks + 2);
            }
            tc::ARRAY => {
                if syms.arr_packed(sei) { self.write_string(" (packed)") }
                self.write_string(", index type: "); self.print_type(syms.arr_index_type(sei));
                self.write_string(", component type: "); self.print_type(syms.arr_component_type(sei));
                self.print_type_info(syms.arr_index_type(sei), n_blanks + 2);
                self.print_type_info(syms.arr_component_type(sei), n_blanks + 2);
            }
            tc::ARRAYDESC => {
                self.write_string(", described type: "); self.print_type(syms.ad_described_type(sei));
                if syms.ad_read_only(sei) { self.write_string(" (readonly)") }
                self.print_type_info(syms.ad_described_type(sei), n_blanks + 2);
            }
            tc::TRANSFER => {
                if syms.xfer_safe(sei) { self.write_string(" (safe)") }
                self.out_arg_type(", input", syms.xfer_type_in(sei));
                self.out_arg_type(", output", syms.xfer_type_out(sei));
            }
            tc::DEFINITION => { self.write_string(", ctx: "); self.print_index(syms.def_ctx(sei)) }
            tc::UNION => {
                let tag_sei = syms.union_tag_sei(sei);
                if syms.union_overlaid(sei) { self.write_string(" (overlaid)") }
                if syms.union_controlled(sei) { self.write_string(", tag: "); self.print_sei(tag_sei) }
                self.write_string(", tag type: "); self.print_type(syms.id_type(tag_sei));
                self.write_string(", case ctx: "); self.print_index(syms.union_case_ctx(sei));
                if syms.union_controlled(sei) { self.print_se(tag_sei, n_blanks + 2) }
            }
            tc::SEQUENCE => {
                let tag_sei = syms.seq_tag_sei(sei);
                if syms.seq_packed(sei) { self.write_string(" (packed)") }
                if syms.seq_controlled(sei) { self.write_string(", tag: "); self.print_sei(tag_sei) }
                else { self.write_string(", index type: "); self.print_type(syms.id_type(tag_sei)) }
                self.write_string(", component type: "); self.print_type(syms.seq_component_type(sei));
                if syms.seq_controlled(sei) { self.print_se(tag_sei, n_blanks + 2) }
                else { self.print_type_info(syms.id_type(tag_sei), n_blanks + 2) }
                self.print_type_info(syms.seq_component_type(sei), n_blanks + 2);
            }
            tc::RELATIVE => {
                self.write_string(", base type: "); self.print_type(syms.rel_base_type(sei));
                self.write_string(", offset type: "); self.print_type(syms.rel_offset_type(sei));
                self.print_type_info(syms.rel_base_type(sei), n_blanks + 2);
                self.print_type_info(syms.rel_offset_type(sei), n_blanks + 2);
            }
            tc::OPAQUE => {
                self.write_string(", id: "); self.print_sei(syms.opq_id(sei));
                if syms.opq_length_known(sei) { self.write_string(", size: "); self.write_decimal(syms.opq_length(sei) as i32) }
            }
            tc::ZONE => {
                if syms.zone_counted(sei) { self.write_string(" (counted)") }
                if syms.zone_mds(sei) { self.write_string(" (mds)") }
            }
            tc::SUBRANGE => {
                self.write_string(" of: "); self.print_type(syms.sub_range_type(sei));
                if syms.sub_filled(sei) {
                    self.write_string(" origin: "); self.write_decimal(syms.sub_origin(sei) as u16 as i16 as i32);
                    self.write_string(", range: "); self.write_decimal(syms.sub_range(sei) as u16 as i16 as i32);
                }
                self.print_type_info(syms.sub_range_type(sei), n_blanks + 2);
            }
            tc::LONG | tc::REAL => {
                let r = if tag == tc::LONG { syms.long_range_type(sei) } else { syms.real_range_type(sei) };
                self.write_string(" of: "); self.print_type(r);
                self.print_type_info(r, n_blanks + 2);
            }
            _ => {}
        }
    }

    fn out_ctx(&mut self, message: &str, ctx: CTXIndex) {
        self.write_string(message); self.write_string(" ctx: ");
        if ctx == CTX_NULL { self.write_string("NIL") } else { self.print_index(ctx) }
    }

    fn out_arg_type(&mut self, message: &str, sei: CSEIndex) {
        let syms = self.syms;
        if sei == SE_NULL { self.write_string(message); self.write_string(": NIL") }
        else if syms.se_is_cons(sei) {
            match syms.cons_tag(sei) {
                tc::RECORD => self.out_ctx(message, syms.rec_field_ctx(sei)),
                tc::ANY => { self.write_string(message); self.write_string(": ANY") }
                _ => {}
            }
        }
    }

    fn print_version(&mut self, stamp: Stamp) {
        self.write_char('[');
        let d = date(stamp.time);
        self.write_string(&d);
        self.write_string(" on ");
        self.write_octal(stamp.net as u32); self.write_char('#');
        self.write_octal(stamp.host as u32); self.write_string("#]");
    }
}

impl Compiler {
    /// Debug.PrintTree.
    pub fn print_tree_root(&mut self, root: Link) {
        let mut d = Debug { syms: &self.own, out: String::new(), definitions_only: false };
        d.print_sub_tree(root, 0);
        d.new_line(); d.new_line();
        let out = d.out;
        self.debug.push_str(&out);
    }

    /// Debug.PrintSymbols.
    pub fn print_symbols(&mut self, definitions: bool) {
        let mut d = Debug { syms: &self.own, out: String::new(), definitions_only: definitions };
        let limit = self.own.a.top(super::super::alloc::CTX);
        let mut ctx = SIZE_CTX_NIL;
        while ctx < limit {
            d.print_context(ctx); d.new_line(); d.new_line();
            ctx += self.own.ctx_size(ctx);
        }
        d.new_line();
        let out = d.out;
        self.debug.push_str(&out);
    }

    /// Debug.PrintBodies.
    pub fn print_bodies(&mut self) {
        let mut d = Debug { syms: &self.own, out: String::new(), definitions_only: false };
        for bti in self.own.bodies(ROOT_BTI) { d.print_body(bti) }
        d.new_line();
        let out = d.out;
        self.debug.push_str(&out);
    }
}

impl<'a> Debug<'a> {
    fn print_body(&mut self, bti: BTIndex) {
        let syms = self.syms;
        self.write_string("Body: ");
        if syms.bb_kind(bti) == body::CALLABLE {
            self.print_sei(syms.bb_id(bti));
            if syms.bb_inline(bti) { self.write_string(" [inline]") }
            else {
                self.write_string(", ep: "); self.write_decimal(syms.bb_entry_index(bti) as i32);
                if syms.bb_nesting(bti) == body::INNER {
                    self.write_string(", frame addr: "); self.write_decimal(syms.bb_frame_offset(bti) as i32);
                }
            }
            self.write_string(", attrs: ");
            self.write_char(if !syms.bb_no_xfers(bti) { 'x' } else { '-' });
            self.write_char(if syms.bb_safe(bti) { 's' } else { '-' });
            self.write_char(if syms.bb_name_safe(bti) { 'n' } else { '-' });
            if !syms.bb_needs_fixup(bti) { self.indent(2); self.write_string("needs fixup") }
        } else {
            self.write_string("(anon)");
        }
        self.indent(2);
        self.write_string("context: "); self.print_index(syms.bb_local_ctx(bti));
        self.write_string(", level: "); self.write_decimal(syms.bb_level(bti) as i32);
        if syms.bb_info_mark(bti) == body::INTERNAL {
            self.write_string(", frame size: "); self.write_decimal(syms.bb_frame_size(bti) as i32);
            if syms.bb_kind(bti) == body::CALLABLE { self.print_sub_tree(Link::subtree(syms.bb_body_tree(bti)), 0) }
            else { self.write_string(", tree root: "); self.print_index(syms.bb_body_tree(bti)) }
        }
        self.new_line(); self.new_line();
    }
}

/// The contexts and bodies of a symbol table read from a symbol segment
/// (for `decompile --dump-symbols`).
pub fn dump_symtab(st: &SymTab) -> String {
    let mut d = Debug { syms: st, out: String::new(), definitions_only: false };
    let limit = st.a.top[super::super::alloc::CTX];
    let mut ctx = SIZE_CTX_NIL;
    while ctx < limit { d.print_context(ctx); d.new_line(); d.new_line(); ctx += st.ctx_size(ctx); }
    for bti in st.bodies(ROOT_BTI) { d.print_body(bti) }
    d.out
}
