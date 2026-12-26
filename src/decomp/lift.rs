//! Stack code to expressions: every basic block is run with expressions on
//! the evaluation stack, giving statements and a jump.
//!
//! Values above the stack pointer are kept too, because REC and REC2 push
//! the last popped words again.  Where paths with different stacks meet, a
//! temporary is set at the end of each.

use super::ir::*;
use super::place::*;
use super::sym::*;
use crate::disasm::{decode, full_len, Inst};
use crate::mesac::symtab::*;
use anyhow::{anyhow, bail, Result};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind { Proc(u32), Catch(u32) }

/// The variables a pc can see.
#[derive(Clone, Debug, Default)]
pub struct Scope {
    /// For each level: variables with the pcs they are visible at.
    pub levels: Vec<Vec<(usize, usize, Field)>>,
    /// Blocks with declarations of their own: pcs and variables.
    pub blocks: Vec<(usize, usize, Vec<Field>)>,
}

/// A procedure or catch phrase as blocks.
#[derive(Clone, Debug)]
pub struct Proc {
    pub kind: Kind,
    pub b: Vec<Block>,
    pub body: u32,
    pub scope: Scope,
    pub params: u32,
    pub param_tmp: u32,
    pub results: u32,
    pub entry_lock: Option<X>,
    /// A catch phrase that gives back the lock when the frame is unwound.
    pub unwinds: bool,
    /// Loc words of string literals: (word in the frame, word in the code).
    pub strings: Vec<(u32, u32, u32)>,
    /// Variables of INLINE procedures whose value is written as an argument:
    /// at which pc, of which procedure and parameter.
    pub given: Vec<(usize, u32, usize, X)>,
    /// Temporaries that stay, though their value could stand where they are used.
    pub keep: Vec<u32>,
    /// Words of the frame that a nested procedure or a catch phrase uses, where
    /// no symbols say whose they are.
    pub reached: BTreeSet<u32>,
    /// How many levels out the procedure is that a catch phrase is in.
    pub deep: u32,
    pub start: usize,
    pub end: usize,
}

pub const NO_BODY: u32 = BT_NULL;

#[derive(Clone, Debug)]
struct Slot { e: X, k: u32, n: u32,
    /// Where it was pushed.
    at: usize }

pub struct Lifter<'c, 'a> {
    cx: &'c Cx<'a>,
    kind: Kind,
    body: u32,
    scope: Scope,
    has_link: bool,
    /// Instructions that have been dealt with.
    skip: BTreeSet<usize>,
    st: Vec<Slot>,
    sp: usize,
    /// The slot whose value the block found on the stack.
    again: Option<usize>,
    /// Some way into the block ends with a test.
    tested: bool,
    unwinds: bool,
    /// Whether this instruction, and the one before it, stored a value.
    stored: (bool, bool),
    /// The last store's variable, and where on the stack its value was.
    last: Vec<(X, usize)>,
    /// The slots of a value recovered just after it was stored.
    kept: Option<(usize, usize)>,
    /// Where the block starts.
    start: usize,
    out: Vec<(usize, S)>,
    pc: usize,
    taken: BTreeSet<(u32, u32)>,
    param: X,
    nparams: u32,
    entry: usize,
    results: Option<u32>,
    /// Blocks to write again for some of the ways into them.
    apart: Vec<(usize, Vec<usize>)>,
}

/// The bodies of the module in the symbol table.
pub fn bodies(s: &Sym) -> Vec<u32> { crate::sword::syms::bodies(s.st) }

pub fn body_of(s: &Sym, k: Kind) -> u32 {
    bodies(s).into_iter().find(|&b| s.st.bb_kind(b) == body::CALLABLE && !s.st.bb_inline(b) && match k {
        Kind::Proc(e) => s.st.bb_nesting(b) != body::CATCH && s.st.bb_entry_index(b) == e,
        Kind::Catch(c) => s.st.bb_nesting(b) == body::CATCH && s.st.bb_catch_index(b) == c,
    }).unwrap_or(NO_BODY)
}

pub fn parent(s: &Sym, mut b: u32) -> u32 {
    for _ in 0..100000 { if s.st.bb_link_which(b) == body::PARENT { return s.st.bb_link_index(b); } b = s.st.bb_link_index(b); if b == BT_NULL { break; } }
    BT_NULL
}
pub fn sons(s: &Sym, b: u32) -> Vec<u32> {
    let mut v = vec![];
    let mut c = s.st.bb_first_son(b);
    while c != BT_NULL && v.len() < 20000 { v.push(c); if s.st.bb_link_which(c) == body::PARENT { break; } c = s.st.bb_link_index(c); }
    v
}

/// The enclosing procedure or catch phrase of a body.
pub fn outer(s: &Sym, b: u32) -> u32 {
    let mut p = parent(s, b);
    while p != BT_NULL && s.st.bb_kind(p) == body::OTHER { p = parent(s, p); }
    p
}

/// The catch phrases inside a body, also those in one another.
pub fn catches_of(s: &Sym, b: u32) -> Vec<u32> {
    let mut v = vec![];
    for c in sons(s, b) { if s.st.bb_kind(c) == body::OTHER { v.extend(catches_of(s, c)); } else if s.st.bb_nesting(c) == body::CATCH { v.push(c); v.extend(catches_of(s, c)); } }
    v
}
/// The blocks inside a body, outer ones first.
pub fn blocks_of(s: &Sym, b: u32) -> Vec<u32> {
    let mut v = vec![];
    for c in sons(s, b) { if s.st.bb_kind(c) == body::OTHER { v.push(c); v.extend(blocks_of(s, c)); } }
    v
}
/// The same with those in catch phrases, and the catch phrases themselves.
pub fn all_blocks(s: &Sym, b: u32) -> Vec<u32> {
    let mut v = vec![];
    for c in sons(s, b) { if s.st.bb_kind(c) == body::OTHER || s.st.bb_nesting(c) == body::CATCH { v.push(c); v.extend(all_blocks(s, c)); } }
    v
}
/// The blocks inside a body that have procedures in them, and their code.
pub fn with_procs(s: &Sym, b: u32, start: usize) -> Vec<(u32, usize, usize)> {
    if b == NO_BODY { return vec![]; }
    blocks_of(s, b).into_iter().filter(|&c| has_inner(s, c) && s.st.bb_info_mark(c) == body::EXTERNAL).map(|c| {
        let lo = start + s.st.bb_rel_offset(c) as usize;
        (c, lo, lo + s.st.bb_bytes(c) as usize)
    }).collect()
}
/// Whether a body has procedures inside it.
pub fn has_inner(s: &Sym, b: u32) -> bool {
    sons(s, b).into_iter().any(|c| if s.st.bb_kind(c) == body::CALLABLE && s.st.bb_nesting(c) != body::CATCH { !s.st.bb_inline(c) } else { has_inner(s, c) })
}

pub fn result_vars(s: &Sym, b: u32) -> Vec<Field> {
    if b == NO_BODY { return vec![]; }
    let u = s.under(s.st.bb_io_type(b));
    if u == 0 || s.st.cons_tag(u) != tc::TRANSFER { return vec![]; }
    let r = s.under(s.st.xfer_type_out(u));
    if r != 0 && s.st.cons_tag(r) == tc::RECORD { s.vars(s.st.rec_field_ctx(r)) } else { vec![] }
}
pub fn arg_vars(s: &Sym, b: u32) -> Vec<Field> {
    let t = s.st.bb_io_type(b);
    let u = s.under(t);
    if u == 0 || s.st.cons_tag(u) != tc::TRANSFER { return vec![]; }
    let mut v = vec![];
    for r in [s.st.xfer_type_in(u), s.st.xfer_type_out(u)] {
        let r = s.under(r);
        if r != 0 && s.st.cons_tag(r) == tc::RECORD { v.extend(s.vars(s.st.rec_field_ctx(r))); }
    }
    v
}

pub fn scope(s: &Sym, b: u32, start: usize) -> Scope {
    let mut sc = scope_all(s, b, start);
    // nothing in the text can name these
    for l in sc.levels.iter_mut() { l.retain(|f| !f.2.name.is_empty()); }
    for b in sc.blocks.iter_mut() { b.2.retain(|f| !f.name.is_empty()); }
    sc
}
fn scope_all(s: &Sym, b: u32, start: usize) -> Scope {
    let mut sc = Scope::default();
    if b == NO_BODY { return sc; }
    let whole = |v: Vec<Field>| -> Vec<(usize, usize, Field)> { v.into_iter().map(|f| (0, usize::MAX, f)).collect() };
    // its own frame
    let mut own = vec![];
    if s.st.bb_nesting(b) != body::CATCH { own.extend(whole(arg_vars(s, b))); }
    if b != ROOT_BTI { own.extend(whole(s.vars(s.st.bb_local_ctx(b)))); }
    let mut stack = sons(s, b);
    while let Some(c) = stack.pop() {
        if s.st.bb_kind(c) != body::OTHER { continue; }
        stack.extend(sons(s, c));
        let v = s.vars(s.st.bb_local_ctx(c));
        if v.is_empty() || s.st.bb_info_mark(c) != body::EXTERNAL { continue; }
        let lo = start + s.st.bb_rel_offset(c) as usize;
        let hi = lo + s.st.bb_bytes(c) as usize;
        for f in &v { own.push((lo, hi, f.clone())); }
        sc.blocks.push((lo, hi, v));
    }
    sc.levels.push(own);
    // the frames around it
    let catch = s.st.bb_nesting(b) == body::CATCH;
    let mut b = b;
    while b != ROOT_BTI && s.st.bb_nesting(b) != body::OUTER {
        let mut v = vec![];
        let mut p = parent(s, b);
        while p != BT_NULL && s.st.bb_kind(p) == body::OTHER { v.extend(whole(s.vars(s.st.bb_local_ctx(p)))); p = parent(s, p); }
        if p == BT_NULL { break; }
        if p != ROOT_BTI { v.extend(whole(s.vars(s.st.bb_local_ctx(p)))); }
        if s.st.bb_nesting(p) != body::CATCH { v.extend(whole(arg_vars(s, p))); }
        // inline procedures that a catch phrase calls have theirs in that frame
        if catch {
            let named = v.len();
            let mut stack = sons(s, p);
            while let Some(c) = stack.pop() {
                if s.st.bb_kind(c) != body::OTHER { continue; }
                stack.extend(sons(s, c));
                if s.st.bb_info_mark(c) != body::EXTERNAL { continue; }
                let lo = start + s.st.bb_rel_offset(c) as usize;
                let hi = lo + s.st.bb_bytes(c) as usize;
                let fs = s.vars(s.st.bb_local_ctx(c));
                if fs.is_empty() || fs.iter().any(|f| v[..named].iter().any(|(_, _, g)| f.bit < g.bit + g.bits && g.bit < f.bit + f.bits)) { continue; }
                // (the arguments are stored before it begins)
                for f in &fs { v.push((start, hi, f.clone())); v.push((lo, hi, f.clone())); }
                sc.blocks.push((lo, hi, fs));
            }
        }
        sc.levels.push(v);
        b = p;
    }
    sc
}

impl Scope {
    /// The variable at word `wd` of level `lvl`, the innermost at `pc`.
    pub fn var(&self, lvl: u32, wd: u32, pc: usize) -> Option<&Field> {
        let bit = wd * 16;
        self.levels.get(lvl as usize)?.iter()
            .filter(|(lo, hi, f)| *lo <= pc && pc <= *hi && f.bit < bit + 16 && bit < f.bit + f.bits.max(1))
            .min_by_key(|(lo, hi, _)| hi - lo).map(|v| &v.2)
    }
}

/// `LL5` as ("LL", 5).
pub fn split(name: &str) -> (&str, Option<u32>) {
    let i = name.trim_end_matches(|c: char| c.is_ascii_digit()).len();
    (&name[..i], name[i..].parse().ok())
}

/// The words of the frame an instruction loads or stores: first, count, whether it only stores.
fn local(i: &Inst) -> Option<(u32, u32, bool)> {
    let (n, k) = split(&i.name);
    let (n, k) = match (n, k, i.operands.as_slice()) { (n, Some(k), _) => (n, k), (n, None, [b]) => (n.strip_suffix('B')?, *b as u32), _ => return None };
    Some(match n { "LL" => (k, 1, false), "LLD" => (k, 2, false), "SL" | "PL" => (k, 1, true), "SLD" | "PLD" => (k, 2, true), "LA" => (k, 1, false), _ => return None })
}

struct Flow { leaders: BTreeSet<usize>, insts: BTreeMap<usize, Inst> }

pub fn jump_target(i: &Inst) -> Option<usize> {
    let rel = |d: i32| Some((i.pc as i64 + d as i64) as usize);
    let sb = |b: u8| b as i8 as i32;
    match (i.name.as_str(), i.operands.as_slice()) {
        ("JZ3" | "JNZ3", _) => rel(3),
        ("JZ4" | "JNZ4", _) => rel(4),
        ("JEP" | "JNEP", [b]) => rel((b & 15) as i32 + 4),
        ("JEBB" | "JNEBB", [_, d]) => rel(sb(*d)),
        ("JW", [h, l]) => rel(i16::from_be_bytes([*h, *l]) as i32),
        ("JB" | "JEB" | "JNEB" | "JLB" | "JGEB" | "JGB" | "JLEB" | "JULB" | "JUGEB" | "JUGB" | "JULEB" | "JZB" | "JNZB" | "JDEB" | "JDNEB", [d]) => rel(sb(*d)),
        (n, _) => match split(n) { ("J", Some(k)) => rel(k as i32), _ => None },
    }
}

fn is_goto(n: &str) -> bool { n == "JB" || n == "JW" || matches!(split(n), ("J", Some(_))) }
fn never_returns(i: &Inst) -> bool { i.name == "KFCB" && (0o42..=0o47).contains(&i.operands[0]) || i.name == "XF/L" }

pub fn word(code: &[u8], wd: usize) -> Option<u16> { Some((*code.get(wd * 2)? as u16) << 8 | *code.get(wd * 2 + 1)? as u16) }

fn table(code: &[u8], i: &Inst, n: usize) -> Result<Vec<usize>> {
    let wd = (i.operands[0] as usize) << 8 | i.operands[1] as usize;
    (0..n).map(|k| {
        let d = if i.name == "JIB" { code.get(wd * 2 + k).map(|&b| b as i64) } else { word(code, wd + k).map(|w| w as i16 as i64) };
        let t = i.pc as i64 + d.ok_or_else(|| anyhow!("jump table past the code"))?;
        if t < 0 || t as usize >= code.len() { bail!("jump table entry out of the code") }
        Ok(t as usize)
    }).collect()
}

/// Every instruction reachable from `start`, and where blocks begin.
fn flow(code: &[u8], start: usize, extra: &[usize]) -> Result<Flow> {
    let mut f = Flow { leaders: BTreeSet::new(), insts: BTreeMap::new() };
    let mut work = vec![start];
    work.extend(extra);
    f.leaders.extend(work.iter());
    while let Some(mut pc) = work.pop() {
        loop {
            if f.insts.contains_key(&pc) { break; }
            if pc >= code.len() { bail!("the code runs off its end") }
            let i = decode(code, pc);
            let len = full_len(code, pc);
            if pc + len > code.len() || i.name.starts_with('?') && code[pc] != VMFIND || i.name.starts_with("ESC") && !(code[pc] == 0o370 && (code[pc + 1] >= 0o330 || esc_shape(code[pc + 1]).is_some())) { bail!("undefined instruction at {pc:#x}") }
            let next = pc + len;
            let mut stop = is_goto(&i.name) || i.name == "RET" || i.name == "JS";
            if let Some(t) = jump_target(&i) {
                if t >= code.len() { bail!("a jump out of the code at {pc:#x}") }
                f.leaders.insert(t);
                work.push(t);
                if !stop { f.leaders.insert(next); }
            }
            if i.name == "JIB" || i.name == "JIW" {
                // the limit was just loaded
                let lim = f.insts.range(..pc).next_back().map(|(_, l)| konst(l)).unwrap_or(None).ok_or_else(|| anyhow!("jump table without a limit"))?;
                for t in table(code, &i, lim as usize)? { f.leaders.insert(t); work.push(t); }
                f.leaders.insert(next);
            }
            if never_returns(&i) { stop = true; }
            f.insts.insert(pc, i);
            if stop { break; }
            pc = next;
        }
    }
    Ok(f)
}

pub fn konst(i: &Inst) -> Option<u16> {
    Some(match (i.name.as_str(), i.operands.as_slice()) {
        ("LIN1", _) => 0xFFFF,
        ("LINI", _) => 0x8000,
        ("LIB", [b]) => *b as u16,
        ("LIW", [h, l]) => (*h as u16) << 8 | *l as u16,
        ("LINB", [b]) => 0xFF00 | *b as u16,
        ("LIHB", [b]) => (*b as u16) << 8,
        (n, _) => match split(n) { ("LI", Some(k)) => k as u16, _ => return None },
    })
}

thread_local! {
    /// Whether the code being lifted is for the Dicentra (`Cx::dicentra`).
    static DICENTRA: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether a procedure returned with more on the stack than its results.
    static LEFT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
/// The instructions of the Dicentra, a processor for the Multibus, that differ
/// from the 8010's (DicentraInputOutput.mesa).
fn dicentra_shape(a: u8) -> Option<(&'static [u32], u32)> {
    Some(match a {
        0o200 | 0o204 | 0o214 | 0o216 => (&[2], 1),
        0o201 | 0o205 | 0o215 | 0o217 => (&[1, 2], 0),
        0o202 | 0o207 | 0o211 | 0o212 => (&[1], 0),
        0o206 => (&[], 1),
        0o210 => (&[1, 1], 0),
        0o213 => (&[2], 0),
        0o220..=0o225 => (&[2, 2, 1], 0),
        // its encryption chip (DESDLion.mesa)
        0o300 | 0o301 => (&[1], 0),
        0o302 => (&[], 1),
        0o303 => (&[4], 0),
        0o304 => (&[], 4),
        0o305 => (&[2], 0),
        0o306 => (&[], 2),
        _ => return None,
    })
}

/// Words popped and pushed by ESC instructions lifted as they are: operand
/// widths, result words.
fn esc_shape(a: u8) -> Option<(&'static [u32], u32)> {
    if DICENTRA.get() { if let Some(s) = dicentra_shape(a) { return Some(s); } }
    Some(match a {
        0o6 => (&[2, 2, 1], 0), 0o7 => (&[2, 2, 1], 0), 0o10 => (&[2, 1], 3), 0o11 => (&[2], 3),
        0o12 => (&[1], 1), 0o13 => (&[1], 0), 0o17 => (&[1], 0), 0o20 | 0o21 => (&[], 0),
        0o76 => (&[2], 1), 0o77 => (&[2, 1], 0), 0o47 => (&[2, 1, 2], 0), 0o50 => (&[2, 1, 2], 1), 0o51 => (&[1, 1, 2], 1),
        0o52 => (&[1, 1, 2], 1), 0o53 => (&[1], 0), 0o54 => (&[1, 1, 1, 1, 1], 5), 0o55 | 0o56 => (&[2, 1, 1, 2, 1], 0), 0o57 => (&[], 2),
        0o100..=0o103 | 0o112 => (&[2, 2], 2), 0o104 => (&[2, 2], 1), 0o105 | 0o106 | 0o113 | 0o116 => (&[2], 2), 0o107 | 0o110 | 0o114 | 0o115 => (&[2], 1), 0o111 => (&[1], 1), 0o117 => (&[2, 1], 2),
        // the same for numbers of four words, which only the C compiler has
        0o120..=0o123 | 0o131 => (&[4, 4], 4), 0o124 => (&[4, 4], 1), 0o125 | 0o137 => (&[4], 2), 0o126 | 0o136 => (&[2], 4), 0o127 => (&[4], 1),
        0o165 => (&[2], 0), 0o175 => (&[], 2), 0o160..=0o163 | 0o167 => (&[1], 0), 0o164 => (&[1], 0), 0o166 => (&[1], 0), 0o170..=0o173 | 0o177 => (&[], 1), 0o174 | 0o176 => (&[], 1),
        0o200 => (&[1], 1), 0o201 => (&[1, 1], 0), 0o202 => (&[2, 1], 0), 0o203 => (&[1], 2), 0o207 => (&[1], 1), 0o210 => (&[1, 1, 1, 1], 1), 0o211 => (&[1], 0), 0o212 => (&[1, 2, 1, 1], 0), 0o206 => (&[2], 0),
        0o240 | 0o241 | 0o243 | 0o244 | 0o257 => (&[2], 0), 0o242 => (&[2], 2), 0o245 | 0o246 => (&[3, 1, 1], 4), 0o247 => (&[3, 1, 1, 1], 0),
        0o250 => (&[3, 3, 1, 3, 1], 0), 0o251 => (&[3, 1, 1], 0), 0o252 => (&[3, 1], 3), 0o253 | 0o254 => (&[2, 1], 0), 0o255 => (&[2, 1, 2, 1], 0),
        0o260 => (&[2, 2, 1], 2), 0o261 => (&[2, 1], 1), 0o262 => (&[2, 2, 1], 0), 0o263 => (&[2, 1, 1], 0), 0o300 => (&[2], 0), 0o353 => (&[2], 2), 0o213 => (&[], 0),
        _ => return None,
    })
}

impl<'c, 'a> Lifter<'c, 'a> {
    /// Lift a procedure or a catch phrase.
    pub fn lift(cx: &'c Cx<'a>, kind: Kind, start: usize, body: u32, extra: &[usize]) -> Result<Proc> {
        DICENTRA.set(cx.dicentra.get());
        Self::lift_for(cx, kind, start, body, extra)
    }
    /// Whether a module is for the Dicentra: whether more of its procedures
    /// make sense that way. `cx` is only for this.
    pub fn for_dicentra(cx: &'c Cx<'a>) -> bool {
        if !cx.u.code.windows(2).any(|w| w[0] == 0o370 && dicentra_shape(w[1]).is_some()) { return false; }
        // INPUT and OUTPUT have the address last, of two words there and of one
        // on the 8010
        let (mut long, mut short) = (0, 0);
        let mut starts: Vec<usize> = cx.u.entries.iter().copied().filter(|&pc| pc != 0 && pc < cx.u.code.len()).collect();
        starts.sort();
        for (k, &start) in starts.iter().enumerate() {
            let end = starts.get(k + 1).copied().unwrap_or(cx.u.code.len());
            // (the byte at an entry is its frame's size)
            let (mut pc, mut last) = (start + 1, [0, 0]);
            while pc + 1 < end {
                let i = decode(&cx.u.code, pc);
                if cx.u.code[pc] == 0o370 && matches!(cx.u.code[pc + 1], 0o200 | 0o201) {
                    match last { [_, 2] => long += 1, [1, 1] if i.name == "INPUT" => long += 1, [0, 1] if i.name == "INPUT" => short += 1, _ => {} }
                }
                last = [last[1], effect(&i).1];
                pc += full_len(&cx.u.code, pc).max(1);
            }
        }
        if long != short { return long > short; }
        let wrong = |other: bool| {
            DICENTRA.set(other);
            (0..cx.u.entries.len() as u32).filter(|&e| {
                let start = cx.u.entries[e as usize];
                if start == 0 || start >= cx.u.code.len() { return false; }
                LEFT.set(false);
                let kind = Kind::Proc(e);
                let r = Self::lift_for(cx, kind, start, cx.sym.map_or(NO_BODY, |s| body_of(s, kind)), &[]);
                r.is_err() || LEFT.get()
            }).count()
        };
        wrong(true) < wrong(false)
    }
    fn lift_for(cx: &'c Cx<'a>, kind: Kind, start: usize, body: u32, extra: &[usize]) -> Result<Proc> {
        let sc = cx.sym.map(|s| scope(s, body, start)).unwrap_or_default();
        *cx.frame.borrow_mut() = sc.levels.iter().map(|l| l.iter().map(|v| v.2.clone()).collect()).collect();
        let (mut np, mut nr) = (None, None);
        if let (Some(s), Kind::Proc(e)) = (cx.sym, kind) {
            let t = if e == 0 && body != NO_BODY { s.st.bb_io_type(body) } else { cx.procs.get(&e).map_or(if body != NO_BODY { s.st.bb_io_type(body) } else { 0 }, |&i| s.st.id_type(i)) };
            if let Some(a) = s.args(t, false) { np = Some(a.iter().map(|f| s.words(f.ty)).sum::<u32>()); }
            if let Some(a) = s.args(t, true) { nr = Some(a.iter().map(|f| s.words(f.ty)).sum::<u32>()); }
        }
        if matches!(kind, Kind::Catch(_)) { np = Some(0); }
        // a larger record comes as a pointer to it (see `big`)
        if np.is_some_and(|n| n > 12) { np = Some(1); }
        if nr.is_some_and(|n| n > 12) { nr = Some(1); }
        let tries = match np { Some(n) => n..=n, None => 0..=12 };
        let mut err = anyhow!("?");
        for n in tries {
            let mark = cx.next_tmp.get();
            let mut apart = vec![];
            loop {
                let param = cx.new_tmp(n.max(1), 0);
                let mut l = Lifter { cx, kind, body, scope: sc.clone(), has_link: matches!(kind, Kind::Catch(_)), skip: BTreeSet::new(), st: vec![], sp: 0, again: None, tested: false, unwinds: false, stored: (false, false), last: vec![], kept: None, apart: apart.clone(), start, out: vec![], pc: start, taken: BTreeSet::new(), param, nparams: n, entry: start, results: nr };
                match l.run(start, body, extra) {
                    Ok(p) => return Ok(p),
                    Err(_) if l.apart.len() > apart.len() => { cx.next_tmp.set(mark); apart = l.apart; }
                    Err(e) => { cx.next_tmp.set(mark); err = e; if !err.to_string().contains("underflow") { return Err(err); } break; }
                }
            }
        }
        Err(err)
    }

    /// The arguments of an inline procedure are stored before its block begins:
    /// take the last store of a word that nothing touches in between, and that
    /// belongs to no other variable, as one of the block's variable.
    fn early(&mut self, f: &Flow) {
        let Some(own) = self.scope.levels.first() else { return };
        let mut more: Vec<(usize, usize, Field)> = vec![];
        for (lo, hi, v) in own.iter().filter(|o| o.0 > 0) {
            let was = more.len();
            for wd in v.bit / 16..(v.bit + v.bits).div_ceil(16) {
                let Some((pc, _, _, true)) = f.insts.range(..lo).rev().filter_map(|(&pc, i)| local(i).map(|(w, n, st)| (pc, w, n, st))).find(|&(_, w, n, _)| w <= wd && wd < w + n) else { more.truncate(was); break };
                if self.scope.var(0, wd, pc).is_some() || hi <= lo { more.truncate(was); break; }
                more.push((pc, lo - 1, v.clone()));
            }
        }
        if let Some(own) = self.scope.levels.first_mut() { own.extend(more); }
    }

    fn run(&mut self, start: usize, body: u32, extra: &[usize]) -> Result<Proc> {
        let code = &self.cx.u.code;
        // the byte at a procedure's entry pc is its frame size index
        let first = if matches!(self.kind, Kind::Proc(_)) { start + 1 } else { start };
        self.entry = first;
        let f = flow(code, first, extra)?;
        self.early(&f);
        for i in f.insts.values() {
            let (n, k) = split(&i.name);
            let wd = match (n, k, i.operands.as_slice()) { ("LA", Some(k), _) => k, ("LAB" | "AL0IB", None, [b]) => *b as u32, ("LAW", None, [h, l]) => (*h as u32) << 8 | *l as u32, _ => continue };
            self.taken.insert((0, wd));
            if let Some(v) = self.scope.var(0, wd, i.pc) { for w in v.bit / 16..(v.bit + v.bits).div_ceil(16) { self.taken.insert((0, w)); } }
        }
        let leaders: Vec<usize> = f.leaders.iter().copied().filter(|p| f.insts.contains_key(p)).collect();
        let index: HashMap<usize, usize> = leaders.iter().enumerate().map(|(i, &p)| (p, i)).collect();
        let n = leaders.len();
        // successors, for an order that sees the jumps into a block first
        let mut succ: Vec<Vec<usize>> = vec![vec![]; n];
        let mut last: Vec<usize> = vec![0; n];
        for (i, &p) in leaders.iter().enumerate() {
            let mut pc = p;
            loop {
                let ins = &f.insts[&pc];
                let next = pc + ins.len;
                last[i] = pc;
                let t = jump_target(ins).map(|t| index[&t]);
                if ins.name == "RET" || never_returns(ins) || ins.name == "JS" { break; }
                if is_goto(&ins.name) { succ[i].extend(t); break; }
                if ins.name == "JIB" || ins.name == "JIW" {
                    let lim = f.insts.range(..pc).next_back().and_then(|(_, l)| konst(l)).unwrap_or(0);
                    for t in table(code, ins, lim as usize)? { succ[i].push(index[&t]); }
                    succ[i].push(index[&next]);
                    break;
                }
                if let Some(t) = t { succ[i].push(t); succ[i].push(index[&next]); break; }
                if let Some(&t) = index.get(&next) { succ[i].push(t); break; }
                pc = next;
            }
        }
        // calls and jumps that several ways share, whatever is on the stack below
        // them, are taken apart again
        let mut leaders = leaders;
        let mut redir: Vec<HashMap<usize, usize>> = vec![HashMap::new(); n];
        let mut base: Vec<usize> = (0..n).collect();
        for (x, ps) in self.apart.clone() {
            let y = leaders.len();
            leaders.push(leaders[x]); last.push(last[x]); succ.push(succ[x].clone()); redir.push(redir[x].clone()); base.push(base[x]);
            for p in ps {
                for t in succ[p].iter_mut() { if *t == x { *t = y; } }
                redir[p].insert(base[x], y);
            }
        }
        let n = leaders.len();
        let e0 = index[&first];
        let mut roots = vec![e0];
        roots.extend(extra.iter().filter_map(|p| index.get(p).copied()));
        let order = rpo(&succ, &roots);
        let pos: HashMap<usize, usize> = order.iter().enumerate().map(|(k, &b)| (b, k)).collect();
        let mut preds: Vec<Vec<usize>> = vec![vec![]; n];
        for &b in &order { for &t in &succ[b] { if !preds[t].contains(&b) { preds[t].push(b); } } }
        // words above the stack pointer each block pushes again first
        let need: Vec<usize> = leaders.iter().zip(&last).map(|(&p, &l)| stale_need(&f, p, l)).collect();

        let mut blocks: Vec<Option<Block>> = vec![None; n];
        let mut exits: Vec<Option<(Vec<Slot>, usize)>> = vec![None; n];
        // the temporaries that stand for a block's entry stack
        let mut phis: HashMap<usize, (usize, Vec<X>)> = HashMap::new();
        for &b in &order {
            let done: Vec<usize> = preds[b].iter().copied().filter(|p| exits[*p].is_some()).collect();
            let later = done.len() < preds[b].len();
            if b == e0 {
                self.st = (0..self.nparams).map(|k| Slot { e: self.param.clone(), k, n: self.nparams, at: 0 }).collect();
                self.sp = self.nparams as usize;
            } else if done.is_empty() { self.st = vec![]; self.sp = 0; }
            else {
                let sp = exits[done[0]].as_ref().unwrap().1;
                let others: Vec<usize> = done.iter().copied().filter(|p| exits[*p].as_ref().unwrap().1 != sp).collect();
                if !others.is_empty() {
                    if self.apart.len() >= 40 { bail!("stack depths differ at {:#x}", leaders[b]) }
                    self.apart.push((b, others));
                    bail!("stack depths differ at {:#x}", leaders[b])
                }
                let want = sp + need[b];
                let mut got: Vec<Vec<Slot>> = vec![];
                for p in &done {
                    let s = &exits[*p].as_ref().unwrap().0;
                    if s.len() < want { bail!("nothing to recover at {:#x}", leaders[b]) }
                    got.push(s[..want].to_vec());
                }
                // `v ← IF c THEN a ELSE ERROR`: the value waits while the code goes around the ERROR
                let around = done.len() == 1 && sp > 0 && {
                    let p = done[0];
                    let i = &f.insts[&last[p]];
                    let next = last[p] + i.len;
                    is_goto(&i.name) && preds[p].len() == 1 && next < leaders[b] && leaders.binary_search(&next).is_ok_and(|e| f.insts.get(&last[e]).is_some_and(|k| never_returns(k) && last[e] + k.len == leaders[b]))
                };
                let before = |s: &Slot| !around || s.at < leaders[done[0]];
                let around = around && !got[0].iter().all(before);
                let same = !later && !around && got.iter().all(|g| g.iter().zip(&got[0]).all(|(a, b)| a.k == b.k && a.n == b.n && a.e == b.e));
                if same { self.st = exits[done[0]].as_ref().unwrap().0.clone(); if done.len() > 1 { self.st.truncate(want.max(sp)); } self.sp = sp; }
                else if want == 0 { self.st = vec![]; self.sp = 0; }
                else {
                    // cut the slots where every way in has whole values
                    let mut cuts = vec![0];
                    for i in 1..=want { 
                        // a constant can be cut where another value starts
                        let fixed = |s: &Slot| matches!(&*s.e, E::K(_) | E::KK(_) | E::Code { i: None, .. });
                        let starts = |g: &Vec<Slot>| g[i].k == 0 || g[i].e != g[i - 1].e;
                        if i == want || got.iter().all(|g| starts(g) || fixed(&g[i])) && got.iter().any(|g| starts(g) && (!fixed(&g[i]) || got.iter().all(starts))) { cuts.push(i); }
                     }
                    let mut ts = vec![];
                    self.st = vec![];
                    for w in cuts.windows(2) {
                        let nw = (w[1] - w[0]) as u32;
                        // what was there before the ways parted is still there
                        if !later && (w[0]..w[1]).all(|i| before(&got[0][i]) && got.iter().all(|g| (g[i].k, g[i].n, g[i].at) == (got[0][i].k, got[0][i].n, got[0][i].at) && g[i].e == got[0][i].e)) {
                            self.st.extend(got[0][w[0]..w[1]].iter().cloned());
                            ts.push(join(&got[0][w[0]..w[1]]));
                            continue;
                        }
                        let ty = got.iter().map(|g| self.cx.ty(&join(&g[w[0]..w[1]]))).find(|&t| t != 0).unwrap_or(0);
                        let t = self.cx.new_tmp(nw, ty);
                        for k in 0..nw { self.st.push(Slot { e: t.clone(), k, n: nw, at: leaders[b] }); }
                        ts.push(t);
                    }
                    self.sp = sp;
                    phis.insert(b, (want, ts));
                }
            }
            self.out = vec![];
            let bpc = leaders[b];
            let test = |q: usize| { let i = &f.insts[&last[q]]; jump_target(i).is_some() && !is_goto(&i.name) || i.name.starts_with("JI") };
            // (or a jump that a test skips)
            self.tested = preds[b].iter().any(|&q| test(q) || last[q] == leaders[q] && is_goto(&f.insts[&last[q]].name) && preds[q].iter().any(|&q| test(q)));
            let mut t = self.block(&f, bpc, last[b], &index)?;
            t.retarget(&mut |t| redir[b].get(&t).copied().unwrap_or(t));
            let way = if let T::If(..) = &t {
                let i = &f.insts[&last[b]];
                let next = last[b] + i.len;
                match f.insts.get(&next) {
                    // (a jump far away is made of two, whatever the source)
                    Some(j) if is_goto(&j.name) => if j.len == 2 && jump_target(i) == Some(next + 2) { Way::Leaves } else { Way::Unknown },
                    _ => Way::Falls,
                }
            } else { Way::Unknown };
            blocks[b] = Some(Block { pc: bpc, end: last[b], jumps: is_goto(&f.insts[&last[b]].name), back: preds[b].iter().map(|&p| last[p]).filter(|&p| p >= bpc).max().unwrap_or(0), s: std::mem::take(&mut self.out), t, x: vec![], way });
            exits[b] = Some((self.st.clone(), self.sp));
        }
        let mut b: Vec<Block> = blocks.into_iter().enumerate().map(|(i, b)| b.unwrap_or(Block { pc: leaders[i], end: leaders[i], jumps: false, back: 0, s: vec![], t: T::Never, x: vec![], way: Way::Unknown })).collect();
        // set the temporaries on the way into each join
        for &j in &order {
            let Some((want, ts)) = phis.get(&j) else { continue };
            for &p in &preds[j] {
                let (st, sp) = exits[p].as_ref().unwrap();
                if st.len() < *want || *sp + need[j] != *want {
                    if self.apart.len() < 40 {
                        let bad = |p: &&usize| exits[**p].as_ref().is_some_and(|(st, sp)| st.len() < *want || *sp + need[j] != *want);
                        self.apart.push((j, preds[j].iter().filter(bad).copied().collect()));
                    }
                    bail!("stack depths differ at {:#x}", leaders[j])
                }
                let mut sets = vec![];
                let mut at = 0;
                for t in ts {
                    let w = t.words() as usize;
                    let v = join(&st[at..at + w]);
                    at += w;
                    if v != *t { sets.push((t.clone(), v)); }
                }
                if sets.is_empty() { continue; }
                // values that read a temporary set before them
                if (1..sets.len()).any(|i| sets[..i].iter().any(|(t, _)| if let E::Tmp { id, .. } = &**t { sets[i].1.uses_tmp(*id) > 0 } else { false })) {
                    let mut first = vec![];
                    for s in sets.iter_mut() { let t = self.cx.new_tmp(s.1.words(), self.cx.ty(&s.1)); first.push((t.clone(), s.1.clone())); s.1 = t; }
                    first.extend(sets);
                    sets = first;
                }
                let pc = last[p];
                let sets: Vec<(usize, S)> = sets.into_iter().map(|(t, v)| (pc, S::Set(t, v))).collect();
                if matches!(b[p].t, T::Jump(_)) { b[p].s.extend(sets); }
                else {
                    let nb = b.len();
                    b.push(Block { pc, end: pc, jumps: false, back: 0, s: sets, t: T::Jump(j), x: vec![], way: Way::Unknown });
                    b[p].t.retarget(&mut |t| if t == j { nb } else { t });
                }
            }
        }
        // the entry block first
        if e0 != 0 {
            b.swap(0, e0);
            for k in b.iter_mut() { k.t.retarget(&mut |t| if t == 0 { e0 } else if t == e0 { 0 } else { t }); }
        }
        let _ = pos;
        let end = f.insts.iter().next_back().map_or(first, |(p, i)| p + i.len);
        let E::Tmp { id, .. } = &*self.param else { unreachable!() };
        Ok(Proc { kind: self.kind, b, body, scope: self.scope.clone(), params: self.nparams, param_tmp: *id, results: self.results.unwrap_or(0), entry_lock: None, unwinds: self.unwinds, strings: vec![], given: vec![], keep: vec![], reached: BTreeSet::new(), deep: 0, start, end })
    }

    // ------------------------------------------------------ the stack

    fn push(&mut self, e: X) {
        let n = e.words();
        if self.again.is_some_and(|a| self.sp <= a) { self.again = None; }
        if self.kept.is_some_and(|k| self.sp < k.1) { self.kept = None; }
        for k in 0..n {
            let s = Slot { e: e.clone(), k, n, at: self.pc };
            if self.sp < self.st.len() { self.st[self.sp] = s; } else { self.st.push(s); }
            self.sp += 1;
        }
    }
    fn pop(&mut self, n: u32) -> Result<X> {
        if self.sp < n as usize { bail!("stack underflow at {:#x}", self.pc) }
        self.sp -= n as usize;
        Ok(desc(self.cx.u, join(&self.st[self.sp..self.sp + n as usize])))
    }
    fn recover(&mut self, n: usize) -> Result<()> {
        if self.sp + n > self.st.len() { bail!("nothing to recover at {:#x}", self.pc) }
        self.again = (n == 1 && self.pc == self.start && self.tested).then_some(self.sp);
        if self.stored.0 || self.stored.1 {
            self.kept = Some((self.sp, self.sp + n));
            // the variable it was stored in, if that is all there is to say
            for (d, at) in self.last.clone() {
                let v = &self.st[self.sp].e;
                let bare = matches!(&**v, E::K(_) | E::KK(_) | E::Tmp { .. }) || matches!(&**v, E::Sub { e, .. } if *e == self.param);
                if at == self.sp && d.words() as usize == n && bare && (matches!(&*d, E::Loc { v: 1.., .. } | E::Glo { .. }) || matches!((&*d, &**v), (E::Mem { p, .. }, E::Tmp { .. } | E::K(_) | E::KK(_)) if matches!(&**p, E::Loc { .. } | E::Glo { .. } | E::LA { .. }))) { for k in 0..n { self.st[self.sp + k] = Slot { e: d.clone(), k: k as u32, n: n as u32, at: self.pc }; } }
            }
        }
        self.sp += n;
        Ok(())
    }
    fn emit(&mut self, s: S) { let pc = self.pc; self.out.push((pc, s)); }

    /// Keep the values of slots that `hit` in temporaries.
    fn flush(&mut self, hit: &dyn Fn(&E) -> bool) -> Vec<(X, X)> {
        let mut i = 0;
        let mut out = vec![];
        while i < self.st.len() {
            let e = self.st[i].e.clone();
            if !hit(&e) { i += 1; continue; }
            let t = self.cx.new_tmp(e.words(), self.cx.ty(&e));
            self.emit(S::Set(t.clone(), e.clone()));
            for s in self.st.iter_mut() { if s.e == e { s.e = t.clone(); } }
            out.push((e, t));
        }
        out
    }
    fn flush_reads(&mut self) { self.flush(&|e| e.reads()); }

    /// `d ← v`; `keep`: v is wanted again after it.
    fn store(&mut self, d: E, v: X) {
        let dx = x(d);
        // the variable's old value
        if v != dx { let me = dx.clone(); self.flush(&move |e| *e == *me); }
        // the value on the stack is now also the variable's
        let whole = !matches!(&*dx, E::Bits { .. } | E::Byte { .. } | E::Elem { .. });
        if whole && !matches!(&*v, E::K(_) | E::KK(_) | E::Tmp { .. }) {
            let clash = dx.any(&mut |e| matches!(e, E::Call(_)));
            if !clash {
                for s in self.st.iter_mut() { if s.e == v { s.e = dx.clone(); } }
                // the words of a double stored one at a time
                let (sv, n) = (v.clone(), v.words());
                if n == 1 { for s in self.st.iter_mut() { if s.n > 1 && x(sub_e(s.e.clone(), s.k, 1)) == sv { *s = Slot { e: dx.clone(), k: 0, n: 1, at: s.at }; } } }
            }
        }
        let taken = &self.taken;
        let hit: Box<dyn Fn(&E) -> bool> = match &*dx {
            E::Loc { lvl, wd, n, .. } => {
                let (l, w, n) = (*lvl, *wd, *n);
                let far = l > 0 || (w..w + n).any(|k| taken.contains(&(0, k)));
                let me = dx.clone();
                Box::new(move |e: &E| *e != *me && e.any(&mut |k| match k { E::Loc { lvl, wd, n: m, .. } => *lvl == l && *wd < w + n && w < wd + m, E::Mem { .. } | E::Byte { .. } | E::Elem { .. } => far, _ => false }))
            }
            E::Bits { e, .. } if matches!(&**e, E::Loc { .. }) => {
                let E::Loc { lvl, wd, .. } = &**e else { unreachable!() };
                let (l, w) = (*lvl, *wd);
                Box::new(move |e: &E| e.any(&mut |k| match k { E::Loc { lvl, wd, n: m, .. } => *lvl == l && *wd <= w && w < wd + m, E::Mem { .. } | E::Byte { .. } | E::Elem { .. } => true, _ => false }))
            }
            E::Glo { wd, n } => {
                let (w, n) = (*wd, *n);
                let me = dx.clone();
                Box::new(move |e: &E| *e != *me && e.any(&mut |k| match k { E::Glo { wd, n: m } => *wd < w + n && w < wd + m, E::Mem { .. } | E::Byte { .. } | E::Elem { .. } => true, _ => false }))
            }
            _ => {
                let me = dx.clone();
                let taken = taken.clone();
                Box::new(move |e: &E| *e != *me && e.any(&mut |k| match k {
                    E::Mem { p, off, n } => match &*me { E::Mem { p: q, off: o, n: m } if p == q => *off < o + m && *o < off + n, _ => true },
                    E::Glo { .. } | E::Byte { .. } | E::Elem { .. } => true,
                    E::Loc { lvl, wd, n, .. } => *lvl > 0 || (*wd..wd + n).any(|w| taken.contains(&(0, w))),
                    _ => false,
                }))
            }
        };
        // the same value, kept for later too
        let v = match self.flush(&*hit).into_iter().find(|k| k.0 == v) { Some(k) => k.1, None => v };
        if self.kept == Some((self.sp, self.sp + v.words() as usize)) { self.cx.chained.borrow_mut().insert(self.pc); }
        self.stored.0 = true;
        self.last = vec![(dx.clone(), self.sp)];
        if let (E::Loc { lvl: 0, wd, v: 0, .. }, E::PDesc(e)) = (&*dx, &*v) { self.cx.nested.borrow_mut().insert((self.body, *wd), *e); }
        self.emit(S::Set(dx, v));
    }

    // ------------------------------------------------------ storage

    /// Name the variables of frame references, which split where the
    /// variables do.
    fn name(&self, e: E) -> E {
        match e {
            E::Loc { lvl, wd, n, v: 0 } => {
                if self.cx.sym.is_none() { return E::Loc { lvl, wd, n, v: 0 }; }
                let mut parts: Vec<(u32, u32, u32)> = vec![];
                for w in wd..wd + n {
                    let v = self.scope.var(lvl, w, self.pc).map_or(0, |f| f.sei);
                    match parts.last_mut() { Some(p) if p.2 == v => p.1 += 1, _ => parts.push((w, 1, v)) }
                }
                cat_e(parts.into_iter().map(|(w, n, v)| x(E::Loc { lvl, wd: w, n, v })).collect())
            }
            E::LA { lvl, wd, v: 0 } => { let v = self.scope.var(lvl, wd, self.pc).map_or(0, |f| f.sei); E::LA { lvl, wd, v } }
            e => e,
        }
    }
    fn loc(&self, wd: u32, n: u32) -> E {
        if self.has_link && wd == 0 && n == 1 { return self.name(E::LA { lvl: 1, wd: 0, v: 0 }); }
        if matches!(self.kind, Kind::Catch(_)) && wd == 3 && n == 1 { return E::MsgPtr; }
        self.name(E::Loc { lvl: 0, wd, n, v: 0 })
    }
    fn deref(&self, p: X, off: u32, n: u32) -> E {
        // a frame's word 0 is the link to the frame around it
        if let E::LA { lvl, wd: 0, .. } = &*p {
            let around = if self.cx.sym.is_some() { self.scope.levels.len() as u32 } else { self.cx.around() + 1 };
            if *lvl > 0 && off == 0 && n == 1 && around > lvl + 1 { return self.name(E::LA { lvl: lvl + 1, wd: 0, v: 0 }); }
        }
        match mem(p, off, n) { E::Loc { lvl, wd, n, .. } => self.name(E::Loc { lvl, wd, n, v: 0 }), e => e }
    }
    /// The parts of a destination, each with its part of the value.
    fn store_at(&mut self, d: E, v: X) {
        match d {
            E::Cat(ps) => {
                let (mut at, mut last) = (0, vec![]);
                for p in ps { let n = p.words(); self.store((*p).clone(), x(sub_e(v.clone(), at, n))); last.push((p, self.sp + at as usize)); at += n; }
                self.last = last;
            }
            d => self.store(d, v),
        }
    }
    fn field(&self, w: E, spec: u8) -> E {
        let (pos, size) = ((spec >> 4) as u32, (spec & 15) as u32 + 1);
        if size == 16 { w } else { E::Bits { e: x(w), pos, size } }
    }
    /// Store through a pointer.  `keep` pushes the pointer again.
    fn put(&mut self, p: X, off: u32, v: X, spec: Option<u8>, keep: bool) {
        let mut p = p;
        if keep && p.any(&mut |e| matches!(e, E::Glo { .. } | E::Loc { lvl: 1.., .. } | E::Mem { .. } | E::Call(_) | E::Bin { .. })) {
            // the pointer once for all the stores
            let t = self.cx.new_tmp(p.words(), self.cx.ty(&p));
            self.emit(S::Set(t.clone(), p.clone()));
            for s in self.st.iter_mut() { if s.e == p { s.e = t.clone(); } }
            p = t;
        }
        let mut d = self.deref(p.clone(), off, v.words());
        if let Some(f) = spec { d = self.field(d, f); }
        let (pos, bits) = spec.map_or((0, v.words() * 16), |f| ((f >> 4) as u32, (f & 15) as u32 + 1));
        self.cx.rows.borrow_mut().insert(self.pc, super::rows::Row { p: p.clone(), at: off * 16 + pos, bits, keep, under: false });
        if keep { self.push(p); let sp = self.sp; self.store_at(d, v); self.sp = sp; } else { self.store_at(d, v); }
    }

    // ------------------------------------------------------ blocks

    fn block(&mut self, f: &Flow, start: usize, last: usize, index: &HashMap<usize, usize>) -> Result<T> {
        let mut pc = start;
        self.again = None;
        self.start = start;
        (self.stored, self.kept) = ((false, false), None);
        loop {
            let i = &f.insts[&pc];
            let next = pc + i.len;
            self.pc = pc;
            self.stored = (false, self.stored.0);
            // a jump to the start with the parameters on the stack calls it again
            if let (Some(t), Kind::Proc(e)) = (jump_target(i), self.kind) {
                if is_goto(&i.name) && t == self.entry && self.nparams > 0 && self.sp == self.nparams as usize && pc != start || is_goto(&i.name) && t == self.entry && self.nparams > 0 {
                    let c = self.call(Callee::Entry(e), pc, None)?;
                    return Ok(T::Ret(c));
                }
            }
            if pc == last {
                let t = jump_target(i).map(|t| index[&t]);
                let fall = index.get(&next).copied();
                if is_goto(&i.name) { return Ok(T::Jump(t.unwrap())); }
                if let Some(t) = t { let c = self.cond(i)?; return Ok(T::If(c, t, fall.ok_or_else(|| anyhow!("no fall through"))?)); }
                match i.name.as_str() {
                    "RET" => return self.ret(),
                    "JIB" | "JIW" => {
                        let lim = self.pop(1)?;
                        let v = self.pop(1)?;
                        let E::K(lim) = &*lim else { bail!("jump table without a limit") };
                        let ts = table(&self.cx.u.code, i, *lim as usize)?.iter().map(|t| index[t]).collect();
                        return Ok(T::Switch(v, ts, fall.unwrap()));
                    }
                    "JS" => bail!("a computed jump at {pc:#x}"),
                    _ => {}
                }
                self.inst(i, f)?;
                if never_returns(i) { return Ok(T::Never); }
                return Ok(T::Jump(fall.ok_or_else(|| anyhow!("no fall through"))?));
            }
            self.inst(i, f)?;
            pc = next;
        }
    }

    fn cond(&mut self, i: &Inst) -> Result<X> {
        let again = self.again;
        let c = self.test(i)?;
        Ok(match &*c {
            E::Bin { op, num, w: 1, a, b } if op.is_rel() && again == Some(self.sp) => x(E::Bin { op: *op, num: match num { Num::Signed => Num::AgainS, Num::Unsigned => Num::AgainU, _ => Num::Again }, w: 1, a: a.clone(), b: b.clone() }),
            _ => c,
        })
    }

    fn test(&mut self, i: &Inst) -> Result<X> {
        let n = i.name.as_str();
        let k = |v: u16| x(E::K(v));
        if n == "JDEB" || n == "JDNEB" {
            let b = self.pop(2)?;
            let a = self.pop(2)?;
            return Ok(rel(if n == "JDEB" { Op::Eq } else { Op::Ne }, Num::Any, 2, a, b));
        }
        if n.starts_with("JZ") || n.starts_with("JNZ") {
            let a = self.pop(1)?;
            return Ok(rel(if n.starts_with("JZ") { Op::Eq } else { Op::Ne }, Num::Any, 1, a, k(0)));
        }
        if let ("JEP" | "JNEP" | "JEBB" | "JNEBB", [b, ..]) = (n, i.operands.as_slice()) {
            let a = self.pop(1)?;
            let v = if n.ends_with("EP") { (*b >> 4) as u16 } else { *b as u16 };
            return Ok(rel(if n.starts_with("JE") { Op::Eq } else { Op::Ne }, Num::Any, 1, a, k(v)));
        }
        let b = self.pop(1)?;
        let a = self.pop(1)?;
        let (op, num) = match n {
            "JEB" => (Op::Eq, Num::Any), "JNEB" => (Op::Ne, Num::Any),
            "JLB" => (Op::Lt, Num::Signed), "JGEB" => (Op::Ge, Num::Signed), "JGB" => (Op::Gt, Num::Signed), "JLEB" => (Op::Le, Num::Signed),
            "JULB" => (Op::Lt, Num::Unsigned), "JUGEB" => (Op::Ge, Num::Unsigned), "JUGB" => (Op::Gt, Num::Unsigned), "JULEB" => (Op::Le, Num::Unsigned),
            _ => bail!("jump {n}"),
        };
        Ok(rel(op, num, 1, a, b))
    }

    /// The whole live stack as values, cut where the values are.
    fn all(&mut self, widths: Option<Vec<u32>>) -> Result<Vec<X>> {
        let v = match widths {
            Some(w) if w.iter().sum::<u32>() as usize <= self.sp => {
                let mut at = self.sp - w.iter().sum::<u32>() as usize;
                let base = at;
                let v = w.iter().map(|&n| { let e = desc(self.cx.u, join(&self.st[at..at + n as usize])); at += n as usize; e }).collect();
                self.sp = base;
                v
            }
            Some(w) => bail!("stack underflow: {} words where {} are wanted at {:#x}", self.sp, w.iter().sum::<u32>(), self.pc),
            None => {
                let mut v = vec![];
                let mut i = 0;
                while i < self.sp {
                    let mut j = i + 1;
                    while j < self.sp && self.st[j].k == self.st[j - 1].k + 1 && self.st[j].e == self.st[i].e { j += 1; }
                    v.push(desc(self.cx.u, join(&self.st[i..j])));
                    i = j;
                }
                self.sp = 0;
                v
            }
        };
        Ok(v)
    }

    fn ret(&mut self) -> Result<T> {
        if matches!(self.kind, Kind::Catch(_)) {
            let c = self.pop(1)?;
            return Ok(match &*c {
                E::K(0) => T::Reject,
                E::K(1) => T::Resume(self.all(None)?),
                E::K(2) => { self.pop(1)?; T::Reject }
                E::K(3) => {
                    let pc = self.pop(1)?;
                    let fr = self.pop(1)?;
                    let (E::K(pc), E::LA { lvl, .. }) = (&*pc, &*fr) else { bail!("a catch phrase goes to {pc:?} {fr:?}") };
                    T::Leave { pc: *pc as usize, lvl: *lvl }
                }
                e => bail!("a catch phrase ends with {e:?}"),
            });
        }
        let widths = match (self.cx.sym, self.kind) {
            (Some(s), Kind::Proc(e)) => {
                let b = body_of(s, Kind::Proc(e));
                let t = self.cx.procs.get(&e).map_or(if b != NO_BODY { s.st.bb_io_type(b) } else { 0 }, |&i| s.st.id_type(i));
                s.args(t, true).map(|v| large(v.iter().map(|f| s.words(f.ty)).collect(), 12))
            }
            _ => None,
        };
        let own = widths.as_ref().map(|w| w.iter().sum::<u32>() as usize);
        if own.is_some_and(|n| n < self.sp) { LEFT.set(true); }
        let v = self.all(widths)?;
        if self.cx.sym.is_none() {
            let n: u32 = v.iter().map(|e| e.words()).sum();
            if let Kind::Proc(e) = self.kind { let mut sh = self.cx.shapes.borrow_mut(); let s = sh.entry(e).or_insert((self.nparams, n)); *s = (self.nparams, s.1.max(n)); }
        }
        Ok(T::Ret(v))
    }

    // ------------------------------------------------------ calls

    /// Result words of a call without a type, from what the code after it uses.
    fn guess(&self, f: &Flow, pc: usize) -> u32 {
        let (mut d, mut low) = (0i32, 0i32);
        let mut pc = pc;
        // (the two before this one on the way, which a jump can come between)
        let mut last: [Option<&Inst>; 2] = [None; 2];
        for _ in 0..200 {
            let Some(i) = f.insts.get(&pc) else { break };
            if i.name == "RET" {
                // (what is below the arguments is returned too)
                if let Some(r) = self.results.filter(|_| matches!(self.kind, Kind::Proc(_))) { low = low.min(d + self.sp as i32 - r as i32); }
                break;
            }
            if i.name.starts_with("EFC") || matches!(i.name.as_str(), "LFC" | "KFCB" | "SFC" | "PO") {
                if matches!(i.name.as_str(), "SFC" | "PO") { low = low.min(d - 2); }
                // the arguments of the next call can come from this one
                let ops = &i.operands;
                // (FORK takes the procedure as a call through a variable does)
                let value = i.name == "SFC" || i.name == "KFCB" && ops[..] == [0o52];
                let to = match (split(&i.name), &ops[..]) {
                    (("EFC", Some(k)), _) => Some(Callee::Link(k)),
                    (("EFCB", _), [k]) => Some(Callee::Link(*k as u32)),
                    (("LFC", _), [h, l]) => self.cx.u.entries.iter().position(|&p| p == (*h as usize) << 8 | *l as usize).map(|e| Callee::Entry(e as u32)),
                    _ if value => {
                        match (last[1].map(|i| i.name.as_str()), last[0].map(|i| (split(&i.name), &i.operands[..]))) {
                            (Some("LI0"), Some((("LA", Some(wd)), _))) => Some(Callee::Value(x(E::Cat(vec![x(E::LA { lvl: 0, wd, v: 0 }), x(E::K(0))])))),
                            (Some("LI0"), Some((("LAB", _), [wd]))) => Some(Callee::Value(x(E::Cat(vec![x(E::LA { lvl: 0, wd: *wd as u32, v: 0 }), x(E::K(0))])))),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let (Some(to), None, false) = (&to, self.cx.sym, self.cx.plain.get()) {
                    let takes = match self.held(to, f) { Some(e) => self.cx.shapes.borrow().get(&e).map(|s| s.0), None => match to { Callee::Link(k) => self.cx.takes.borrow().get(k).copied(), _ => None } };
                    // (more than the stack holds go in a record, by its address)
                    if let Some(n @ 1..=12) = takes { low = low.min(d + self.sp as i32 - if value { 2 } else { 0 } - n as i32); }
                }
                if let (Some(to), Some(s)) = (to, self.cx.sym) {
                    let t = self.local_proc(&to).unwrap_or_else(|| if matches!(to, Callee::Value(_)) { 0 } else { self.cx.callee_type(&to) });
                    let own = if value { 2 } else { 0 };
                    if let Some(a) = s.args(t, false) { low = low.min(d + self.sp as i32 - own - large(a.iter().map(|f| s.words(f.ty)).collect(), 12).iter().sum::<u32>() as i32); }
                }
                break;
            }
            let (pop, push) = effect(i);
            d -= pop as i32;
            low = low.min(d);
            d += push as i32;
            if is_goto(&i.name) { pc = jump_target(i).unwrap(); continue; }
            last = [last[1], Some(i)];
            pc += i.len;
        }
        (-low) as u32
    }

    /// The entry that is called, also through the descriptor in the frame that
    /// the code makes of a procedure inside this one.
    fn held(&self, to: &Callee, f: &Flow) -> Option<u32> {
        let d = match to { Callee::Entry(e) => return Some(*e), Callee::Value(d) if self.cx.sym.is_none() => d, _ => return None };
        let E::Cat(v) = &**d else { return None };
        let [a, z] = &v[..] else { return None };
        let (E::LA { lvl: 0, wd, v: 0 }, E::K(0)) = (&**a, &**z) else { return None };
        let all: Vec<&Inst> = f.insts.values().collect();
        let mut found = None;
        for w in all.windows(3) {
            let to = match (split(&w[2].name), &w[2].operands[..]) { (("SLD", Some(k)), _) => k, (("SLDB", _), [k]) => *k as u32, _ => continue };
            if to != *wd { continue; }
            let (("GA1", "LIW", [h, l]) | (_, "DESC", [h, l])) = (w[0].name.as_str(), w[1].name.as_str(), &w[1].operands[..]) else { return None };
            let e = self.cx.u.entries.iter().position(|&p| p == (*h as usize) << 8 | *l as usize)? as u32;
            if found.is_some_and(|f| f != e) { return None; }
            found = Some(e);
        }
        found
    }

    /// The type of a procedure in a frame, called with that frame's descriptor
    /// for it.
    fn local_proc(&self, to: &Callee) -> Option<Ty> {
        let (Callee::Value(d), Some(s)) = (to, self.cx.sym) else { return None };
        let E::Cat(v) = &**d else { return None };
        let [a, z] = &v[..] else { return None };
        let (E::LA { lvl, wd, v: 0 }, E::K(0)) = (&**a, &**z) else { return None };
        let mut b = self.body;
        for _ in 0..*lvl { if b == NO_BODY || b == BT_NULL { return None; } b = outer(s, b); }
        let e = *self.cx.nested.borrow().get(&(b, *wd))?;
        self.cx.procs.get(&e).map(|&i| s.st.id_type(i))
    }

    fn call(&mut self, to: Callee, pc: usize, f: Option<&Flow>) -> Result<Vec<X>> {
        let t = self.local_proc(&to).unwrap_or_else(|| self.cx.callee_type(&to));
        let sizes = |out: bool| -> Option<Vec<u32>> { let s = self.cx.sym?; Some(large(s.args(t, out)?.iter().map(|f| s.words(f.ty)).collect(), 12)) };
        let mut args_w = sizes(false);
        let res_w = sizes(true);
        if args_w.is_none() { if let Callee::Entry(e) = &to { if let Some((n, _)) = self.cx.shapes.borrow().get(e) { if *n as usize <= self.sp { let mut v = vec![]; let mut at = self.sp - *n as usize; while at < self.sp { let k = if self.st[at].k == 0 && at + 1 < self.sp && self.st[at].n == 2 { 2 } else { 1 }; v.push(k as u32); at += k; } args_w = Some(v); } } } }
        if let (Callee::Link(k), None) = (&to, self.cx.sym) { self.cx.given.borrow_mut().insert((*k, pc), self.sp as u32); }
        // (C code can call a procedure it has not declared with other arguments:
        // all that is on the stack is for the call)
        if args_w.as_ref().is_some_and(|w| w.iter().sum::<u32>() != self.sp as u32) && self.cx.u.is_c() { args_w = None; }
        let args = self.all(args_w)?;
        // the C compiler notes how many words are on the stack after a call
        let noted = f.and_then(|f| f.insts.get(&pc)).filter(|i| i.name == "STC").map(|i| i.operands[0] as u32);
        let n = match &res_w {
            // (nor are its results always those declared: what is not used is taken off)
            Some(w) => { let n = w.iter().sum(); if self.cx.u.is_c() { match f.map_or(0, |f| self.guess(f, pc)) { 0 => n, g => g } } else { n } }
            None if noted.is_some() => noted.unwrap(),
            None => {
                let g = f.map_or(0, |f| self.guess(f, pc));
                if let (Callee::Link(k), None) = (&to, self.cx.sym) {
                    self.cx.used.borrow_mut().insert((*k, self.pc), g);
                    self.cx.gives.borrow().get(k).filter(|_| !self.cx.plain.get()).map_or(g, |n| g.max(*n))
                } else { f.and_then(|f| self.held(&to, f)).and_then(|e| self.cx.shapes.borrow().get(&e).copied()).map_or(g, |s| s.1.max(g)) }
            }
        };
        self.finish(to, args, n, 0, f)
    }
    /// Emit a call and push its results.
    fn finish(&mut self, to: Callee, args: Vec<X>, n: u32, ty: Ty, f: Option<&Flow>) -> Result<Vec<X>> {
        self.flush_live();
        let next = f.and_then(|f| f.insts.range(self.pc + 1..).next());
        let catch = next.filter(|(_, i)| i.name == "CATCH").map(|(_, i)| i.operands[0] as u32);
        let c = Call { to, args, n, catch, pc: self.pc as u32 };
        let ty = if ty != 0 { ty } else { self.cx.result_ty(&c) };
        let c = x(E::Call(c.into()));
        self.st.truncate(self.sp);
        if n == 0 { self.emit(S::Do(c)); return Ok(vec![]); }
        let t = self.cx.new_tmp(n, ty);
        self.emit(S::Set(t.clone(), c));
        self.push(t.clone());
        Ok(vec![t])
    }
    /// A call can change what the values left on the stack read.
    fn flush_live(&mut self) { let sp = self.sp; self.st.truncate(sp); self.flush_reads(); }

    fn sfc(&mut self, f: &Flow) -> Result<()> {
        let d = self.pop(2)?;
        // zone.NEW and zone.FREE call through the zone's object
        if let E::Mem { p, off, n: 2 } = &*d {
            if let E::Mem { p: z, off: 0, n } = &**p {
                let zt = self.cx.ty(z);
                let is_zone = self.cx.sym.map_or(true, |s| zt == 0 || s.tag(zt) == tc::ZONE);
                if is_zone && *n == z.words() && (*off == 0 || *off == 2) && self.sp as u32 >= if *off == 0 { *n + 1 } else { 2 * *n } {
                    let new = *off == 0;
                    // (a call that gives something, of which the item before the last looks like the object)
                    let other = !new && self.cx.sym.is_none() && self.guess(f, self.pc + 1) > 0;
                    let args = self.all(Some(vec![*n, if new { 1 } else { *n }]))?;
                    if !other && (args[0] == *z || matches!(&*args[0], E::Tmp { .. }) || matches!(&**z, E::Tmp { .. })) {
                        let r = if new { *n } else { 0 };
                        self.finish(Callee::Sys(if new { SYS_NEW } else { SYS_FREE }), args, r, 0, Some(f))?;
                        return Ok(());
                    }
                    for a in args { self.push(a); }
                }
            }
        }
        // JOIN gives the process's results link
        self.call(Callee::Value(d), self.pc + 1, Some(f))?;
        Ok(())
    }

    fn sys(&mut self, k: u8, f: &Flow) -> Result<()> {
        let s = self.cx.sym;
        let k32 = k as u32;
        match k {
            0o41 | 0o43 | 0o45 | 0o40 | 0o42 | 0o44 => {
                let mut d = self.pop(2)?;
                // one of this module's signals
                if let E::Cat(v) = &*d { if let [g, k] = &v[..] { if let (E::GA { wd: 0 | 1, .. }, E::K(k)) = (&**g, &**k) { d = x(E::SDesc(*k as u32)); } } }
                let t = self.cx.ty(&d);
                let widths = |o: bool| -> Option<Vec<u32>> { Some(large(s?.args(t, o)?.iter().map(|f| s.unwrap().words(f.ty)).collect(), 11)) };
                let mut args = self.all(widths(false).filter(|_| t != 0))?;
                args.push(d);
                let n = if k > 0o41 { 0 } else { widths(true).map_or_else(|| self.guess(f, self.pc + 2), |w| w.iter().sum()) };
                self.finish(Callee::Sys(k32), args, n, 0, Some(f))?;
            }
            // an array of constant strings: where each is, from the first
            0o50 => {
                let (dest, base, n, c) = (self.pop(1)?, self.pop(1)?, self.pop(1)?, self.pop(1)?);
                let (E::K(n), E::K(c)) = (&*n, &*c) else { bail!("strings that aren't constants") };
                let v = (0..*n as usize).map(|i| {
                    let t = word(&self.cx.u.code, *c as usize + i)? as u32;
                    match &*base { E::LA { lvl: 0, wd, .. } => Some(x(E::LA { lvl: 0, wd: wd + t, v: 0 })), E::GA { wd, .. } => Some(x(E::GA { wd: wd + t, long: false })), _ => None }
                }).collect::<Option<Vec<X>>>().ok_or_else(|| anyhow!("strings with no place"))?;
                let to = self.deref(dest, 0, *n as u32);
                self.emit(S::Set(x(to), if v.len() == 1 { v[0].clone() } else { x(E::Cat(v)) }));
            }
            0o46 | 0o47 => { self.finish(Callee::Sys(k32), vec![], 0, 0, Some(f))?; }
            0o52 => {
                let d = self.pop(2)?;
                let t = self.cx.ty(&d);
                let widths = s.and_then(|s| Some(large(s.args(t, false)?.iter().map(|f| s.words(f.ty)).collect(), 11)));
                let mut args = self.all(widths)?;
                args.push(d);
                self.finish(Callee::Sys(k32), args, 1, 0, Some(f))?;
            }
            0o53 => {
                let p = self.pop(1)?;
                self.finish(Callee::Sys(k32), vec![p], 2, 0, Some(f))?;
            }
            0o54 => { let p = self.pop(2)?; self.finish(Callee::Sys(k32), vec![p], 2, 0, Some(f))?; }
            0o55 => { let p = self.pop(2)?; self.finish(Callee::Sys(k32), vec![p], 0, 0, Some(f))?; }
            0o56 | 0o57 => {
                let p = self.pop(2)?;
                let mut args = self.all(None)?;
                args.push(p);
                // (a program can have results)
                let n = if k == 0o56 { self.guess(f, self.pc + 2) } else { 0 };
                self.finish(Callee::Sys(k32), args, n, 0, Some(f))?;
            }
            _ => bail!("system call {k:o}B at {:#x}", self.pc),
        }
        Ok(())
    }

    // ------------------------------------------------------ instructions

    fn bin(&mut self, op: Op, num: Num, w: u32) -> Result<()> {
        let b = self.pop(w)?;
        let a = self.pop(w)?;
        self.push(bin(op, num, w, a, b));
        Ok(())
    }

    fn inst(&mut self, i: &Inst, f: &Flow) -> Result<()> {
        if self.skip.contains(&i.pc) { return Ok(()); }
        if let Some(k) = konst(i) { self.push(x(E::K(k))); return Ok(()); }
        let ops = i.operands.as_slice();
        let a = ops.first().copied().unwrap_or(0);
        let b = ops.get(1).copied().unwrap_or(0);
        let (hi, lo) = ((a >> 4) as u32, (a & 15) as u32);
        let w16 = (a as u32) << 8 | b as u32;
        let (base, k) = split(&i.name);
        // families with the operand in the opcode, in a byte, or in a word
        let (fam, n) = match k {
            Some(k) => (base, k),
            None if ops.len() == 1 && base.ends_with('B') && !matches!(base, "ADDSB" | "SHIFTSB" | "AL0IB" | "KFCB") => (&base[..base.len() - 1], a as u32),
            None if ops.len() == 2 && matches!(base, "LAW" | "GAW" | "LGAW") => (&base[..base.len() - 1], w16),
            None => (base, 0),
        };
        match fam {
            // (STC tells the depth of the stack, 0 where a statement of a C program starts)
            "NOOP" | "CATCH" | "STC" => {}
            // byte pointers, which only the C compiler uses
            "MBP" => { let p = self.pop(2)?; self.push(x(E::Inst { code: vec![0o175], args: vec![p], n: 2 })); }
            "RBP" => { let p = self.pop(2)?; let e = x(E::Inst { code: vec![0o176, a], args: vec![p], n: 1 }); self.flush_live(); let t = self.cx.new_tmp(1, 0); self.emit(S::Set(t.clone(), e)); self.push(t); }
            "WBP" => {
                let p = self.pop(2)?;
                let mut v = self.pop(1)?;
                self.flush_live();
                // (the value is wanted again)
                let mut to = i.pc + i.len;
                for _ in 0..4 { if let Some(j) = f.insts.get(&to).filter(|i| is_goto(&i.name)) { to = jump_target(j).unwrap(); } }
                let again = f.insts.get(&to).is_some_and(|i| i.name == "REC");
                if again && !matches!(&*v, E::K(_) | E::Tmp { .. }) { let t = self.cx.new_tmp(1, 0); self.emit(S::Set(t.clone(), v)); v = t; }
                self.emit(S::Do(x(E::Inst { code: vec![0o177, a], args: vec![v.clone(), p], n: 0 })));
                if again { self.push(v); self.sp -= 1; }
            }
            _ if self.cx.u.code[i.pc] == VMFIND => {
                let (top, base, page) = (self.pop(1)?, self.pop(2)?, self.pop(2)?);
                self.flush_live();
                let t = self.cx.new_tmp(2, 0);
                self.emit(S::Set(t.clone(), x(E::Inst { code: vec![VMFIND], args: vec![page, base, top], n: 2 })));
                self.push(t);
            }
            "LL" => { let e = self.loc(n, 1); self.push(x(e)); }
            "LLD" => { let e = self.loc(n, 2); self.push(x(e)); }
            "SL" => { let v = self.pop(1)?; let d = self.loc(n, 1); self.store_at(d, v); }
            "SLD" => { let v = self.pop(2)?; let d = self.loc(n, 2); self.store_at(d, v); }
            "PL" => { let v = self.pop(1)?; let d = self.loc(n, 1); self.store_at(d, v); self.recover(1)?; }
            "PLD" => { let v = self.pop(2)?; let d = self.loc(n, 2); let (dx, whole) = (x(d.clone()), matches!(&*v, E::Cat(p) if !p.iter().all(|e| matches!(&**e, E::K(_) | E::Tmp { .. })))); self.store_at(d, v); self.recover(2)?;
                // (two words that are one value now)
                if whole && matches!(&*dx, E::Loc { v: 1.., .. }) { let k = self.st.len() - 2; for i in 0..2 { let at = self.st[k + i].at; self.st[k + i] = Slot { e: dx.clone(), k: i as u32, n: 2, at }; } } }
            "LG" => self.push(x(E::Glo { wd: n, n: 1 })),
            "LGD" => self.push(x(self.glo(n, 2))),
            "SG" => { let v = self.pop(1)?; self.store(E::Glo { wd: n, n: 1 }, v); }
            "SGD" => { let v = self.pop(2)?; let d = self.glo(n, 2); self.store_at(d, v); }
            "LA" => { let e = self.name(E::LA { lvl: 0, wd: n, v: 0 }); self.push(x(e)); }
            "AL0IB" => { let p = self.loc(0, 1); let e = match p { E::LA { lvl, wd, .. } => self.name(E::LA { lvl, wd: wd + a as u32, v: 0 }), p => (*bin(Op::Add, Num::Any, 1, x(p), x(E::K(a as u16)))).clone() }; self.push(x(e)); }
            "GA" => self.push(x(E::GA { wd: n, long: false })),
            "LGA" => self.push(x(E::GA { wd: n, long: true })),
            "CAW" => self.push(x(E::CodeAddr(w16))),
            "LLK" => self.push(x(E::Link(n))),
            "RKI" => { let e = self.deref(x(E::Link(n)), 0, 1); self.push(x(e)); }
            "RKDI" => { let e = self.deref(x(E::Link(n)), 0, 2); self.push(x(e)); }
            // the caller's frame, recovered from above the parameters
            "LK" => {
                self.has_link = true;
                if let Kind::Proc(e) = self.kind { self.cx.linked.borrow_mut().insert(e); }
                // a frame so large that what it takes to get to its start is subtracted in two steps
                if n == 255 {
                    let next: Vec<(usize, &str)> = f.insts.range(i.pc + 1..).take(4).map(|(p, i)| (*p, &i.name[..])).collect();
                    let k = match next.iter().map(|x| x.1).collect::<Vec<_>>()[..] {
                        ["LL0", "ADDSB", "PL0" | "SL0", ..] => 3,
                        ["LL0", n, "SUB", "PL0" | "SL0"] if n.starts_with("LI") => 4,
                        _ => 0,
                    };
                    self.skip.extend(next[..k].iter().map(|x| x.0));
                    if k > 0 && next[k - 1].1 == "PL0" { let e = self.loc(0, 1); self.push(x(e)); }
                }
            }
            "DESC" => {
                // a signal's descriptor has its number, a procedure's its pc
                // (the main body, at 8 or so, is nobody's procedure)
                let e = self.cx.u.entries.iter().position(|&p| p == w16 as usize && p != 0);
                self.push(x(match e { Some(e) if w16 >= 8 && e > 0 => E::PDesc(e as u32), _ => E::SDesc(w16) }));
            }
            "R" | "RL" => { let p = self.pop(if fam == "R" { 1 } else { 2 })?; let e = self.deref(p, n, 1); self.push(x(e)); }
            "RD" | "RDL" => { let p = self.pop(if fam == "RD" { 1 } else { 2 })?; let e = self.deref(p, n, 2); self.push(x(e)); }
            "W" | "WD" => { let p = self.pop(1)?; let v = self.pop(if fam == "W" { 1 } else { 2 })?; self.put(p, n, v, None, false); }
            "WL" | "WDL" => { let p = self.pop(2)?; let v = self.pop(if fam == "WL" { 1 } else { 2 })?; self.put(p, n, v, None, false); }
            "PS" | "PSD" => { let v = self.pop(if fam == "PS" { 1 } else { 2 })?; let p = self.pop(1)?; self.put(p, n, v, None, true); }
            "PSL" | "PSDL" => { let v = self.pop(if fam == "PSL" { 1 } else { 2 })?; let p = self.pop(2)?; self.put(p, n, v, None, true); }
            "RLI" | "RLDI" if i.name.len() >= 5 && ops.is_empty() => { let e = self.indirect(n / 10, 1, false, n % 10, if fam == "RLI" { 1 } else { 2 }); self.push(x(e)); }
            "RLIP" => { let e = self.indirect(hi, 1, false, lo, 1); self.push(x(e)); }
            "RLILP" => { let e = self.indirect(hi, 2, false, lo, 1); self.push(x(e)); }
            "RLDIP" => { let e = self.indirect(hi, 1, false, lo, 2); self.push(x(e)); }
            "RLDILP" => { let e = self.indirect(hi, 2, false, lo, 2); self.push(x(e)); }
            "RGIP" => { let e = self.indirect(hi, 1, true, lo, 1); self.push(x(e)); }
            "RGILP" => { let e = self.indirect(hi, 2, true, lo, 1); self.push(x(e)); }
            "WLIP" => { let v = self.pop(1)?; let d = self.indirect(hi, 1, false, lo, 1); self.store_at(d, v); }
            "WLILP" => { let v = self.pop(1)?; let d = self.indirect(hi, 2, false, lo, 1); self.store_at(d, v); }
            "WLDILP" => { let v = self.pop(2)?; let d = self.indirect(hi, 2, false, lo, 2); self.store_at(d, v); }
            "RLIPF" => { let w = self.indirect(hi, 1, false, lo, 1); self.push(x(self.field(w, b))); }
            "RLILPF" => { let w = self.indirect(hi, 2, false, lo, 1); self.push(x(self.field(w, b))); }
            "RS" | "RLS" => { let ix = self.pop(1)?; let p = self.pop(if fam == "RS" { 1 } else { 2 })?; self.push(x(E::Byte { p, i: ix, off: a as u32 })); }
            "WS" | "WLS" => { let ix = self.pop(1)?; let p = self.pop(if fam == "WS" { 1 } else { 2 })?; let v = self.pop(1)?; self.store(E::Byte { p, i: ix, off: a as u32 }, v); }
            _ if fam.ends_with('F') && matches!(i.name.as_str(), "R0F" | "RF" | "RL0F" | "RLF") => {
                let (off, spec) = if ops.len() == 1 { (0, a) } else { (a as u32, b) };
                let p = self.pop(if i.name.contains('L') { 2 } else { 1 })?;
                let w = self.deref(p, off, 1);
                self.push(x(self.field(w, spec)));
            }
            _ if matches!(i.name.as_str(), "W0F" | "WF" | "WL0F" | "WLF" | "WS0F" | "PS0F" | "PSF" | "PSLF") => {
                let (off, spec) = if ops.len() == 1 { (0, a) } else { (a as u32, b) };
                let long = matches!(i.name.as_str(), "WL0F" | "WLF" | "PSLF");
                let under = i.name.starts_with("PS") || i.name == "WS0F";
                let pw = if long { 2 } else { 1 };
                let (p, v) = if under { let v = self.pop(1)?; (self.pop(pw)?, v) } else { let p = self.pop(pw)?; (p, self.pop(1)?) };
                self.put(p, off, v, Some(spec), i.name.starts_with("PS"));
                if i.name == "WS0F" { if let Some(r) = self.cx.rows.borrow_mut().get_mut(&self.pc) { r.under = true; } }
            }
            "RLFS" | "WLFS" => {
                let d = self.pop(1)?;
                let p = self.pop(2)?;
                let E::K(d) = &*d else {
                    let read = fam == "RLFS";
                    // an element of a packed array
                    if let Some(e) = self.cx.elem(&p, &d) {
                        if read { self.push(x(e)); } else { let v = self.pop(1)?; self.store(e, v); }
                        return Ok(());
                    }
                    // (the value stored, which the next instruction takes again)
                    let again = !read && f.insts.range(i.pc + 1..).next().is_some_and(|n| n.1.name == "REC");
                    let mut args = vec![p, d];
                    if !read { args.insert(0, self.pop(1)?); }
                    if again && !matches!(&*args[0], E::K(_) | E::Tmp { .. }) { let t = self.cx.new_tmp(1, 0); self.emit(S::Set(t.clone(), args[0].clone())); args[0] = t; }
                    let kept = args[0].clone();
                    let e = x(E::Inst { code: vec![if read { 0o151 } else { 0o164 }], args, n: read as u32 });
                    self.flush_live();
                    if again { self.push(kept); self.sp -= 1; }
                    if read { let t = self.cx.new_tmp(1, 0); self.emit(S::Set(t.clone(), e)); self.push(t); } else { self.emit(S::Do(e)); }
                    return Ok(());
                };
                if fam == "RLFS" { let w = self.deref(p, (d >> 8) as u32, 1); self.push(x(self.field(w, *d as u8))); }
                else { let v = self.pop(1)?; self.put(p, (d >> 8) as u32, v, Some(*d as u8), false); }
            }
            "REC" => self.recover(if k == Some(2) { 2 } else { 1 })?,
            "DIS" => {
                let e = self.pop(if k == Some(2) { 2 } else { 1 })?;
                // `UNWIND => NULL`, last in a catch phrase
                if matches!(self.kind, Kind::Catch(_)) && matches!(&*e, E::Bin { a, b, .. } if matches!(**b, E::KK(0x10000)) || matches!(**a, E::KK(0x10000))) { self.unwinds = true; }
                // the low word of a long value
                if k != Some(2) && self.sp > 0 && self.sp < self.st.len() {
                    let (lo, hi) = (&self.st[self.sp - 1], &self.st[self.sp]);
                    if lo.n == 2 && lo.k == 0 && hi.k == 1 && lo.e == hi.e && self.cx.sym.is_some_and(|s| { let t = self.cx.ty(&lo.e); t != 0 && s.tag(s.under(t)) == tc::LONG }) {
                        let e = x(E::Inst { code: vec![0o244], args: vec![lo.e.clone()], n: 1 });
                        self.st[self.sp - 1] = Slot { e, k: 0, n: 1, at: self.pc };
                    }
                }
            }
            // (the high word of a long value is EXCH; DIS)
            "EXCH" if self.sp > 1 && self.cx.u.code.get(i.pc + 1) != Some(&0o244) && { let (a, b) = (&self.st[self.sp - 2], &self.st[self.sp - 1]); a.n == 2 && a.k == 0 && b.k == 1 && a.e == b.e && !a.e.acts() } => {
                let e = self.pop(2)?;
                self.push(x(E::Inst { code: vec![0o246], args: vec![e], n: 2 }));
            }
            "EXCH" => { let b = self.pop(1)?; let a = self.pop(1)?; self.push(b); self.push(a); }
            "DEXCH" => { let b = self.pop(2)?; let a = self.pop(2)?; self.push(b); self.push(a); }
            "DUP" => { self.pop(1)?; let s = self.st[self.sp].clone(); self.sp += 1; if self.sp < self.st.len() { self.st[self.sp] = s; } else { self.st.push(s); } self.sp += 1; }
            "DDUP" => { let a = self.pop(2)?; self.push(a.clone()); self.push(a); }
            "EXDIS" => { let b = self.pop(1)?; self.pop(1)?; self.push(b); }
            "NEG" => { let a = self.pop(1)?; self.push(x(E::Neg(a))); }
            "INC" => { let a = self.pop(1)?; 
                // (what a SELECT has tried a table of jumps with, less its lowest key)
                if let E::Bin { op: Op::Sub, w: 1, a, b, .. } = &*a { if matches!(**b, E::K(1)) { let a = a.clone(); self.push(a); self.again = Some(self.sp - 1); return Ok(()); } }
                self.push(x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a, b: x(E::K(1)) })); }
            "DEC" => { let a = self.pop(1)?; self.push(x(E::Bin { op: Op::Sub, num: Num::Any, w: 1, a, b: x(E::K(1)) })); }
            "DINC" => { let a = self.pop(2)?; self.push(x(E::Bin { op: Op::Add, num: Num::Any, w: 2, a, b: x(E::K(1)) })); }
            "DBL" => { let a = self.pop(1)?; self.push(bin(Op::Mul, Num::Any, 1, a, x(E::K(2)))); }
            "DDBL" => { let a = self.pop(2)?; self.push(bin(Op::Mul, Num::Any, 2, a, x(E::K(2)))); }
            "TRPL" => { let a = self.pop(1)?; self.push(bin(Op::Mul, Num::Any, 1, a, x(E::K(3)))); }
            "AND" => self.bin(Op::And, Num::Any, 1)?,
            "IOR" => self.bin(Op::Or, Num::Any, 1)?,
            "ADDSB" => {
                let l = self.pop(1)?;
                let v = a as i8 as i16;
                if let E::Bin { op: Op::Sub, w: 1, a, b, .. } = &*l { if matches!(**b, E::K(k) if k as i16 == v) { let a = a.clone(); self.push(a); self.again = Some(self.sp - 1); return Ok(()); } }
                self.push(if v < 0 { x(E::Bin { op: Op::Sub, num: Num::Any, w: 1, a: l, b: x(E::K((-v) as u16)) }) } else { bin(Op::Add, Num::Any, 1, l, x(E::K(v as u16))) });
            }
            // (the compiler adds two constants itself, unless one is a pointer)
            "ADD" => {
                let b = self.pop(1)?;
                let a = self.pop(1)?;
                self.push(if matches!((&*a, &*b), (E::K(_), E::K(_))) { x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a, b }) } else { bin(Op::Add, Num::Any, 1, a, b) });
            }
            "SUB" => self.bin(Op::Sub, Num::Any, 1)?,
            "DADD" => self.bin(Op::Add, Num::Any, 2)?,
            "DSUB" => self.bin(Op::Sub, Num::Any, 2)?,
            "ADC" => { let b = self.pop(1)?; let a = self.pop(2)?; self.push(bin(Op::Add, Num::Any, 2, a, b)); }
            "ACD" => { let b = self.pop(2)?; let a = self.pop(1)?; self.push(bin(Op::Add, Num::Any, 2, a, b)); }
            "MUL" => { let b = self.pop(1)?; let a = self.pop(1)?; self.push(x(E::MulL(a, b))); self.sp -= 1; }
            "DCMP" | "UDCMP" => {
                let b = self.pop(2)?;
                let a = self.pop(2)?;
                self.push_cmp(x(E::Bin { op: Op::Sub, num: if fam == "DCMP" { Num::Signed } else { Num::Unsigned }, w: CMP, a, b }));
            }
            "SHIFT" => self.bin(Op::Shift, Num::Any, 1)?,
            // the compiler's own: a multiplication or division by a power of two
            "SHIFTSB" => { let l = self.pop(1)?; self.push(x(E::Bin { op: Op::Shift, num: Num::Unsigned, w: 1, a: l, b: x(E::K(a as i8 as i16 as u16)) })); }
            "LID" => self.push(x(E::KK(0))),
            "LP" => { let p = self.pop(1)?; self.push(x(E::Lp(p))); }
            "BNDCK" => { self.cx.u.bounds.set(true); if let E::K(1..) = &*self.pop(1)? { self.cx.u.checks.set(true); } }
            "EFC" => { self.call(Callee::Link(n), i.pc + i.len, Some(f))?; }
            // a procedure that the Packager left out: it has no code
            "LFC" if w16 == 0 && self.cx.sym.is_none() => {
                let args = self.all(None)?;
                let n = self.guess(f, i.pc + i.len);
                self.finish(Callee::Sys(SYS_GONE), args, n, 0, Some(f))?;
            }
            "LFC" => {
                let e = self.cx.u.entries.iter().position(|&p| p == w16 as usize).ok_or_else(|| anyhow!("a call to {w16:#x}, which is no entry"))?;
                self.call(Callee::Entry(e as u32), i.pc + i.len, Some(f))?;
            }
            "SFC" => self.sfc(f)?,
            "KFCB" => self.sys(a, f)?,
            "ME" => { let l = self.pop(2)?; self.push(x(E::Inst { code: vec![0o361], args: vec![l], n: 1 })); }
            "MX" => { let l = self.pop(2)?; self.flush_reads(); self.emit(S::Unlock(l)); }
            "BLT" | "BLTL" => {
                let w = if fam == "BLT" { 1 } else { 2 };
                let d = self.pop(w)?; let c = self.pop(1)?; let s = self.pop(w)?;
                self.blt(d, c, BltFrom::Ptr(s), vec![if w == 1 { 0o363 } else { 0o364 }]);
            }
            "BLTC" | "BLTCL" => {
                let w = if fam == "BLTC" { 1 } else { 2 };
                let d = self.pop(w)?; let c = self.pop(1)?; let s = self.pop(1)?;
                self.blt(d, c, BltFrom::Code(s), vec![if w == 1 { 0o365 } else { 0o366 }]);
            }
            _ => return self.esc(i, f),
        }
        Ok(())
    }

    fn push_cmp(&mut self, e: X) {
        let s = Slot { e, k: 0, n: 1, at: self.pc };
        if self.sp < self.st.len() { self.st[self.sp] = s; } else { self.st.push(s); }
        self.sp += 1;
    }
    fn glo(&self, wd: u32, n: u32) -> E {
        // a double load of two variables is two loads
        let of = |w: u32| self.cx.globals.iter().position(|g| g.bit < w * 16 + 16 && w * 16 < g.bit + g.bits.max(1));
        if n == 2 && of(wd) != of(wd + 1) { return E::Cat(vec![x(E::Glo { wd, n: 1 }), x(E::Glo { wd: wd + 1, n: 1 })]); }
        E::Glo { wd, n }
    }
    fn indirect(&self, v: u32, vw: u32, global: bool, off: u32, n: u32) -> E {
        let p = if global { self.glo(v, vw) } else { self.loc(v, vw) };
        self.deref(x(p), off, n)
    }

    fn blt(&mut self, d: X, c: X, s: BltFrom, code: Vec<u8>) {
        if let E::K(n) = &*c {
            let n = *n as u32;
            // (`rb ← XString.ReaderFromWriter[@wb]^`: a long pointer that needn't be one)
            let own = |p: &X| matches!(&**p, E::Lp(p) if matches!(&**p, E::LA { lvl: 0, .. }));
            let v = match &s { BltFrom::Ptr(s) if own(s) && own(&d) => Some(E::Mem { p: s.clone(), off: 0, n }), BltFrom::Ptr(s) => Some(self.deref(s.clone(), 0, n)), BltFrom::Code(s) => code_at(&self.table(s), 0).map(|c| if let E::Code { wd, i, .. } = c { E::Code { wd, i, n } } else { c }) };
            if let (Some(v), true) = (v, n > 0) {
                let d = self.deref(d.clone(), 0, n);
                // a copy from and to the same storage fills it
                self.flush_reads();
                self.emit(S::Set(x(d), x(v)));
                return;
            }
        }
        let s = match s { BltFrom::Ptr(s) | BltFrom::Code(s) => s };
        self.flush_reads();
        self.emit(S::Do(x(E::Inst { code, args: vec![s, c, d], n: 0 })));
    }

    /// The address of a table in the code that was put in a temporary.
    fn table(&self, p: &X) -> X {
        if !matches!(&**p, E::Loc { v: 0, lvl: 0, .. } | E::Tmp { .. }) { return p.clone(); }
        for (_, s) in self.out.iter().rev() {
            match s {
                S::Set(d, v) if d == p => return if code_at(v, 0).is_some() { v.clone() } else { p.clone() },
                S::Set(d, _) if matches!(&**d, E::Loc { v: 0, .. } | E::Tmp { .. }) => {}
                _ => break,
            }
        }
        p.clone()
    }

    fn esc(&mut self, i: &Inst, f: &Flow) -> Result<()> {
        let code = &self.cx.u.code;
        if code[i.pc] == 0o371 && matches!(code[i.pc + 1], 0o40..=0o43) {
            // a variable gets STATE, or STATE gets it; a transfer with one
            let wd = code[i.pc + 2] as u32;
            let p = x(self.name(E::LA { lvl: 0, wd, v: 0 }));
            self.flush_reads();
            self.emit(S::Do(x(E::Inst { code: vec![0o371, code[i.pc + 1]], args: vec![p], n: 0 })));
            return Ok(());
        }
        if code[i.pc] != 0o370 && code[i.pc] != 0o371 { bail!("{} at {:#x}", i.name, i.pc) }
        let a = code[i.pc + 1];
        let op = i.operands.first().copied().unwrap_or(0);
        match a {
            0o2 => { let t = self.pop(1)?; let c = self.pop(2)?; let l = self.pop(2)?; self.flush_reads(); self.emit(S::Do(x(E::Inst { code: vec![0o370, 2], args: vec![l, c, t], n: 0 }))); }
            0o3 => {
                let c = self.pop(2)?; let l = self.pop(2)?;
                let catch = f.insts.range(self.pc + 1..).next().filter(|(_, i)| i.name == "CATCH").map(|(_, i)| i.operands[0]);
                let mut code = vec![0o370, 3];
                code.extend(catch);
                self.push(x(E::Inst { code, args: vec![l, c], n: 1 }));
            }
            0o4 | 0o5 => { let c = self.pop(2)?; self.flush_reads(); self.emit(S::Notify(c, a == 5)); }
            // a call of a PORT, whose address is the control link
            0o15 => {
                let d = self.pop(2)?;
                let p = match &*d { E::Cat(v) if v.len() == 2 && matches!(&*v[1], E::K(0)) => v[0].clone(), _ => bail!("PO at {:#x}", i.pc) };
                let port = x(self.deref(p, 0, 4));
                self.call(Callee::Value(port), i.pc + i.len, Some(f))?;
                if self.st[..self.sp].iter().any(|s| s.at < i.pc) { bail!("a PORT called as one of another type") }
            }
            0o14 if i.pc >= 2 && code[i.pc - 2] == 0o370 && code[i.pc - 1] == 0o15 => {}
            // (written by hand, after a call that isn't a PORT's: it uses the
            // links that the call left above the stack)
            0o14 if self.cx.sym.is_none() => self.emit(S::Do(x(E::Inst { code: vec![0o370, a], args: vec![], n: 0 }))),
            0o22 => self.bin(Op::Xor, Num::Any, 1)?,
            0o23 => self.bin(Op::And, Num::Any, 2)?,
            0o24 => self.bin(Op::Or, Num::Any, 2)?,
            0o25 => self.bin(Op::Xor, Num::Any, 2)?,
            0o26 => self.bin(Op::Rotate, Num::Any, 1)?,
            0o27 => { let b = self.pop(1)?; let a = self.pop(2)?; self.push(bin(Op::Shift, Num::Any, 2, a, b)); }
            0o30 => { let e = self.pop(1)?; self.push(x(E::Lint(e))); }
            0o33 => {
                // read a word of the code
                let p = self.pop(1)?;
                let p = self.table(&p);
                self.push(x(code_at(&p, op as u32).unwrap_or(E::Inst { code: vec![0o371, 0o33, op], args: vec![p], n: 1 })));
            }
            0o32 => {
                let d = self.pop(1)?; let p = self.pop(1)?;
                let E::K(d) = &*d else {
                    let e = x(E::Inst { code: vec![0o370, 0o32], args: vec![p, d], n: 1 });
                    self.flush_live();
                    let t = self.cx.new_tmp(1, 0);
                    self.emit(S::Set(t.clone(), e));
                    self.push(t);
                    return Ok(());
                };
                let p = self.table(&p);
                let w = code_at(&p, (d >> 8) as u32).unwrap_or(E::Inst { code: vec![0o371, 0o33, (d >> 8) as u8], args: vec![p], n: 1 });
                self.push(x(self.field(w, *d as u8)));
            }
            0o34 | 0o61 => {
                let num = if a == 0o34 { Num::Unsigned } else { Num::Signed };
                let q = self.pop(1)?; let p = self.pop(1)?;
                self.push(x(E::Bin { op: Op::Div, num, w: 1, a: p.clone(), b: q.clone() }));
                self.push(x(E::Bin { op: Op::Mod, num, w: 1, a: p, b: q }));
                self.sp -= 1;
            }
            0o35 => {
                let q = self.pop(1)?; let p = self.pop(2)?;
                self.push(x(E::LDiv { rem: false, a: p.clone(), b: q.clone() }));
                self.push(x(E::LDiv { rem: true, a: p, b: q }));
                self.sp -= 1;
            }
            0o62 | 0o63 => {
                let num = if a == 0o63 { Num::Unsigned } else { Num::Signed };
                let q = self.pop(2)?; let p = self.pop(2)?;
                self.push(x(E::Bin { op: Op::Div, num, w: 2, a: p.clone(), b: q.clone() }));
                self.push(x(E::Bin { op: Op::Mod, num, w: 2, a: p, b: q }));
                self.sp -= 2;
            }
            0o60 => self.bin(Op::Mul, Num::Any, 2)?,
            0o44 => { self.pop(2)?; }
            0o45 | 0o46 => {}
            0o100..=0o103 => self.bin([Op::Add, Op::Sub, Op::Mul, Op::Div][a as usize - 0o100], Num::Real, 2)?,
            0o104 => { let b = self.pop(2)?; let a = self.pop(2)?; self.push_cmp(x(E::Bin { op: Op::Sub, num: Num::Real, w: CMP, a, b })); }
            0o36 | 0o37 => {
                let p = self.pop(1)?;
                let w = E::Inst { code: vec![0o371, a, op], args: vec![p], n: 1 };
                if a == 0o36 { self.push(x(w)); } else { let v = self.pop(1)?; self.flush_reads(); let E::Inst { code, mut args, .. } = w else { unreachable!() }; args.insert(0, v); self.emit(S::Do(x(E::Inst { code, args, n: 0 }))); }
            }
            // instructions of a processor whose operands aren't known: what is on
            // the stack, and what is used after
            0o72..=0o75 | 0o204 | 0o205 | 0o330..=0o377 if self.cx.sym.is_none() && esc_shape(a).is_none() => {
                let args = self.all(None)?;
                let n = self.guess(f, i.pc + i.len);
                self.flush_live();
                let e = x(E::Inst { code: vec![0o370, a], args, n });
                if n == 0 { self.emit(S::Do(e)); } else { let t = self.cx.new_tmp(n, 0); self.emit(S::Set(t.clone(), e)); self.push(t); }
            }
            _ => {
                let Some((w, n)) = esc_shape(a) else { bail!("{} at {:#x}", i.name, i.pc) };
                let mut args = vec![];
                for &k in w.iter().rev() { args.insert(0, self.pop(k)?); }
                // two blocks of a known length compared
                if let (0o50 | 0o51, E::K(c @ 1..)) = (a, args.get(1).map_or(&E::MsgPtr, |v| &**v)) {
                    let c = *c as u32;
                    // (the constant's place can have been kept while the other side was stored)
                    if a == 0o51 && c <= 12 { if let E::Tmp { .. } | E::Loc { lvl: 0, v: 0, .. } = &*args[0] { if let Some(k) = self.out.iter().rev().find_map(|(_, s)| match s { S::Set(d, v) if *d == args[0] => Some(v.clone()), _ => None }) { args[0] = k; } } }
                    let p = if a == 0o50 { Some(self.deref(args[0].clone(), 0, c)) } else if let E::K(w) = &*args[0] { Some(E::Code { wd: *w as u32, i: None, n: c }) } else { None };
                    if let Some(p) = p {
                        let q = self.deref(args[2].clone(), 0, c);
                        let (p, q) = if a == 0o51 { (q, p) } else { (p, q) };
                        self.push(x(E::Bin { op: Op::Eq, num: Num::Any, w: c, a: x(p), b: x(q) }));
                        return Ok(());
                    }
                }
                // an instruction with a value below it on the stack: the value goes through
                if a == 0o20 && self.sp == 1 && self.st[0].n == 1 {
                    let v = self.pop(1)?;
                    let t = self.cx.new_tmp(1, 0);
                    self.emit(S::Set(t.clone(), x(E::Inst { code: vec![0o370, a], args: vec![v], n: 1 })));
                    self.push(t);
                    return Ok(());
                }
                let e = x(E::Inst { code: vec![0o370, a], args, n });
                if n == 0 { self.flush_live(); self.emit(S::Do(e)); }
                else if e.acts() { self.flush_live(); let t = self.cx.new_tmp(n, 0); self.emit(S::Set(t.clone(), e)); self.push(t); }
                else { self.push(e); }
            }
        }
        Ok(())
    }
}

/// The widths of values on the stack; a record of more than `max` words is
/// elsewhere, and only its address is there.
fn large(w: Vec<u32>, max: u32) -> Vec<u32> { if w.iter().sum::<u32>() > max { vec![1] } else { w } }

/// The width that marks a comparison's -1, 0, 1 before it meets the 0.
pub const CMP: u32 = 3;

/// `Find[page, rBase, pRunTop] RETURNS [found, pRun]`: an instruction of the
/// Daybreak's Pilot (MopcodesExtras2) that the opcode tables don't have.
const VMFIND: u8 = 0o277;

enum BltFrom { Ptr(X), Code(X) }

/// The constant `off` words on from an address in the code.
pub fn code_at(p: &X, off: u32) -> Option<E> {
    if let E::K(w) = &**p { return Some(E::Code { wd: *w as u32 + off, i: None, n: 1 }); }
    // the table's address is the constant in the sum; the rest is the index
    fn without(p: &X) -> Option<(u16, Option<X>)> {
        if let E::Bin { op: Op::Sub, num, w: 1, a, b } = &**p { if let E::K(k) = &**b { return without(a).map(|(w, i)| (w, Some(x(E::Bin { op: Op::Sub, num: *num, w: 1, a: i.unwrap_or(x(E::K(0))), b: x(E::K(*k)) })))); } }
        let E::Bin { op: Op::Add, num, w: 1, a, b } = &**p else { return if let E::K(w) = &**p { Some((*w, None)) } else { None } };
        let both = |k: Option<X>, o: &X| match k { None => o.clone(), Some(k) => x(E::Bin { op: Op::Add, num: *num, w: 1, a: k, b: o.clone() }) };
        match (without(a), without(b)) {
            (Some((v, _)), Some((w, k))) if w > v => Some((w, Some(both(k, a)))),
            (Some((v, k)), _) => Some((v, Some(both(k, b)))),
            (None, Some((w, k))) => Some((w, Some(both(k, a)))),
            _ => None,
        }
    }
    let (w, i) = without(p)?;
    Some(E::Code { wd: w as u32 + off, i, n: 1 })
}

/// Compare, seeing through a three way comparison with 0.
fn rel(op: Op, num: Num, w: u32, a: X, b: X) -> X {
    if let (E::Bin { op: Op::Sub, num: n, w: CMP, a: p, b: q }, E::K(0)) = (&*a, &*b) {
        return x(E::Bin { op, num: *n, w: 2, a: p.clone(), b: q.clone() });
    }
    // `long # 0` tests both words ored
    if let (E::Bin { op: Op::Or, w: 1, a: p, b: q, .. }, E::K(0), Op::Eq | Op::Ne) = (&*a, &*b, op) {
        let c = cat_e(vec![p.clone(), q.clone()]);
        if !matches!(c, E::Cat(_)) && c.words() == 2 { return x(E::Bin { op, num: Num::Any, w: 2, a: x(c), b: x(E::KK(0)) }); }
    }
    x(E::Bin { op, num, w, a, b })
}

fn join(s: &[Slot]) -> X {
    if s.is_empty() { return x(E::Cat(vec![])); }
    let f = &s[0];
    if f.k == 0 && f.n as usize == s.len() && s.iter().enumerate().all(|(i, t)| t.k == i as u32 && t.n == f.n && t.e == f.e) { return f.e.clone(); }
    x(cat_e(s.iter().map(|t| if t.n == 1 { t.e.clone() } else { x(sub_e(t.e.clone(), t.k, 1)) }).collect()))
}
/// A descriptor made of the global frame's address and a constant.
pub fn desc(u: &super::input::Unit, e: X) -> X {
    let at = |g: &X, k: &X| -> Option<X> {
        let (E::GA { wd: 1, long: false }, E::K(k)) = (&**g, &**k) else { return None };
        if *k < 8 { return None; }
        u.entries.iter().position(|&p| p == *k as usize).map(|e| x(E::PDesc(e as u32)))
    };
    let E::Cat(v) = &*e else { return e };
    if !v.windows(2).any(|w| at(&w[0], &w[1]).is_some()) { return e; }
    let mut out = vec![];
    let mut i = 0;
    while i < v.len() { match v.get(i + 1).and_then(|k| at(&v[i], k)) { Some(d) => { out.push(d); i += 2; } None => { out.push(v[i].clone()); i += 1; } } }
    if out.len() == 1 { out.remove(0) } else { x(E::Cat(out)) }
}

/// Words popped and pushed by an instruction.
fn effect(i: &Inst) -> (u32, u32) {
    use crate::mesac::pass5::opparams::{p5_pop_stack, p5_push_stack};
    // (the compiler's table has these two the wrong way round)
    match i.name.as_str() { "RBP" => return (2, 1), "WBP" => return (3, 0), _ => {} }
    if let Some(op) = crate::opcodes::MOP.iter().position(|m| m.0 == i.name) { return (p5_pop_stack(op as u32), p5_push_stack(op as u32)); }
    let n = i.name.trim_end_matches("/L");
    // (those without a name are written with their number)
    let number = || n.strip_prefix("ESC")?.strip_suffix('B').and_then(|n| usize::from_str_radix(n, 8).ok());
    let Some(a) = crate::opcodes::ESC.iter().position(|m| m.0 == n).or_else(number) else { return (0, 0) };
    match a as u8 {
        0o2 => (5, 0), 0o3 => (4, 1), 0o4 | 0o5 => (2, 0), 0o22 | 0o26 | 0o34 | 0o61 => (2, 1), 0o23..=0o25 | 0o60 | 0o62 | 0o63 => (4, 2),
        0o27 => (3, 2), 0o30 => (1, 2), 0o35 => (3, 1), 0o36 | 0o33 => (1, 1), 0o37 => (2, 0), 0o44 => (4, 2), 0o32 => (2, 1),
        a => esc_shape(a).map_or((0, 0), |(w, n)| (w.iter().sum(), n)),
    }
}

/// How many words above its entry stack a block recovers before it writes them.
fn stale_need(f: &Flow, start: usize, last: usize) -> usize {
    let (mut d, mut need, mut top) = (0i32, 0i32, 0i32);
    let mut pc = start;
    loop {
        let i = &f.insts[&pc];
        match i.name.as_str() {
            "REC" => { d += 1; if d > top { need = need.max(d); top = top.max(d); } }
            "REC2" => { d += 2; if d > top { need = need.max(d); top = top.max(d); } }
            n if n.starts_with("EFC") || n == "LFC" || n == "SFC" || n == "KFCB" => break,
            _ => { let (p, q) = effect(i); d -= p as i32; d += q as i32; top = top.max(d); }
        }
        if pc == last { break; }
        pc += i.len;
    }
    need.max(0) as usize
}

pub fn rpo(succ: &[Vec<usize>], roots: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; succ.len()];
    let mut post = vec![];
    for &r in roots.iter().rev() {
        if seen[r] { continue; }
        seen[r] = true;
        let mut st = vec![(r, 0usize)];
        while let Some((b, i)) = st.last_mut() {
            // the later successor first, so that the earlier comes first in the result
            let n = succ[*b].len();
            if *i < n { let t = succ[*b][n - 1 - *i]; *i += 1; if !seen[t] { seen[t] = true; st.push((t, 0)); } }
            else { post.push(*b); st.pop(); }
        }
    }
    post.reverse();
    post
}
