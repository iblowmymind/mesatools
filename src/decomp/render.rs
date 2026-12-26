//! Expressions and statements as Mesa text.  Every expression is written
//! where a type is wanted: constants take that type's names, and a value of
//! another type gets a LOOPHOLE.

use super::ir::*;
use super::lift::word;
use super::place::*;
use super::sym::*;
use super::tree::{count, falls, Head, A};
use crate::mesac::symtab::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

/// Operator strengths, weakest first.
const ANY: u8 = 0;
const OR: u8 = 1;
const AND: u8 = 2;
const NOT: u8 = 3;
const REL: u8 = 4;
const ADD: u8 = 5;
const MUL: u8 = 6;
const UNARY: u8 = 7;
const PRIM: u8 = 8;

/// An expression's text, its strength, and what it is.
#[derive(Clone, Debug)]
pub struct V { pub s: String, pub p: u8, pub ty: Ty, addr: Option<(Ty, bool)>, fits: bool }

fn v(s: impl Into<String>, p: u8, ty: Ty) -> V { V { s: s.into(), p, ty, addr: None, fits: false } }
/// Text that has the wanted type whatever it is.
fn fit(s: impl Into<String>, p: u8, ty: Ty) -> V { V { s: s.into(), p, ty, addr: None, fits: true } }

pub struct Ren<'c, 'a> {
    pub cx: &'c Cx<'a>,
    pub s: &'a Sym<'a>,
    /// Catch phrases' statements, by catch index.
    pub catches: RefCell<HashMap<u32, Vec<A>>>,
    /// The catch phrases of ENTRY procedures with an arm for UNWIND.
    pub unwinds: RefCell<HashSet<u32>>,
    /// Procedures declared in catch phrases: name and text.
    pub inside: RefCell<HashMap<u32, Vec<(String, Vec<String>)>>>,
    /// The variables of a catch phrase that its procedures use.
    pub shared: RefCell<HashMap<u32, Vec<Field>>>,
    /// The arguments of the signal whose arm this is.
    msg: RefCell<Vec<Field>>,
    /// What could not be written as the code has it.
    pub trouble: RefCell<Vec<String>>,
    /// The type of one variant whose record's fields are being written.
    one: Cell<Ty>,
    /// Names that mean something else in this procedure.
    pub names: RefCell<HashMap<SEIndex, String>>,
    /// Declared here: FOR's own variables.
    pub declared: RefCell<HashSet<SEIndex>>,
    /// Variables whose only use is one FOR loop.
    pub loop_vars: RefCell<HashSet<SEIndex>>,
    pub loop_tmps: RefCell<HashSet<u32>>,
    /// Whether constants may go by their names: not where they are declared.
    pub naming: Cell<bool>,
    /// Temporaries declared in a block, by its number.
    pub scope_tmps: RefCell<HashMap<usize, Vec<u32>>>,
    /// The loop EXIT and LOOP belong to.
    inner: Cell<usize>,
    /// How deep the statement being written is.
    ind: Cell<usize>,
    /// How many INLINE procedures with a lock there are.
    pub locked: Cell<usize>,
    pub scopes: RefCell<Vec<Vec<Field>>>,
    /// Where the code of each is.
    pub scope_at: RefCell<HashMap<usize, (usize, usize)>>,
    /// The module's own INLINE procedures that the text calls.
    pub called: RefCell<std::collections::BTreeSet<SEIndex>>,
    /// The procedures declared in a scope: how far they are indented, and their text.
    pub scope_procs: RefCell<HashMap<usize, Vec<(usize, Vec<String>)>>>,
    pub results: RefCell<Vec<Field>>,
    /// The variables of the body's own that are its results.
    pub own_results: RefCell<Vec<SEIndex>>,
    pub consts: RefCell<BTreeMap<u32, (SEIndex, Ty, u32)>>,
    /// Without symbols: the words of the frame and of the global frame in use.
    pub frame: RefCell<Vec<(u32, u32, bool)>>,
    pub globs: RefCell<Vec<(u32, u32, bool)>>,
    /// How many catch phrases the text is in.
    pub depth: Cell<u32>,
    /// Constants of procedures, which are declared with the module when used.
    pub inner_consts: RefCell<HashMap<SEIndex, Vec<u16>>>,
    /// The declarations of those that the text uses, until they are placed.
    pub inner_used: RefCell<BTreeMap<SEIndex, String>>,
    /// The locks of the ENTRY procedures made up for the expanded ones.
    pub locked_by: RefCell<Vec<(String, String)>>,
    /// The one lock that ENTRY procedures have, where that is known.
    pub lock: RefCell<Option<String>>,
}

fn paren(v: &V, p: u8) -> String { if v.p < p { format!("({})", v.s) } else { v.s.clone() } }

impl<'c, 'a> Ren<'c, 'a> {
    pub fn new(cx: &'c Cx<'a>, s: &'a Sym<'a>) -> Self {
        Ren { shared: Default::default(), lock: Default::default(), cx, s, naming: Cell::new(true), scope_tmps: Default::default(), scope_at: Default::default(), called: Default::default(), own_results: Default::default(), scope_procs: Default::default(), locked: Cell::new(0), catches: Default::default(), unwinds: Default::default(), inside: Default::default(), msg: Default::default(), trouble: Default::default(), one: Default::default(), names: Default::default(), declared: Default::default(), loop_vars: Default::default(), loop_tmps: Default::default(), inner: Cell::new(usize::MAX), ind: Cell::new(0), scopes: Default::default(), results: Default::default(), consts: Default::default(), inner_consts: Default::default(), inner_used: Default::default(), locked_by: Default::default(), frame: Default::default(), globs: Default::default(), depth: Cell::new(0) }
    }
    fn bad(&self, s: impl Into<String>) { let s = s.into(); let mut t = self.trouble.borrow_mut(); if !t.contains(&s) { t.push(s); } }

    pub fn id(&self, id: SEIndex) -> String {
        if let Some(n) = self.names.borrow().get(&id) { return n.clone(); }
        let n = self.s.qualified(id);
        if n.is_empty() || n.ends_with('.') { format!("{n}v{id}") } else { n }
    }
    pub fn tmp(&self, id: u32) -> String { let t = self.cx.tmps.borrow(); match t.get(&id) { Some(t) if !t.name.is_empty() => t.name.clone(), _ => format!("t{id}") } }
    /// The type a temporary is declared with.
    pub fn tmp_type(&self, id: u32) -> String {
        let t = self.cx.tmps.borrow();
        let Some(t) = t.get(&id) else { return "UNSPECIFIED".into() };
        if t.ty != 0 && self.s.words(t.ty) == t.n && !self.transient(t.ty) { return self.s.type_text(t.ty); }
        raw_type(t.n)
    }
    /// The type for a declaration, which gives no first value even when the
    /// type has one.
    pub fn tmp_decl(&self, id: u32) -> String {
        if let Some(k) = self.cx.rooms.borrow().get(&id) { return format!("STRING = [{k}]"); }
        let t = self.tmp_type(id);
        let ty = self.cx.tmps.borrow().get(&id).map_or(0, |t| t.ty);
        if ty == 0 || t != self.s.type_text(ty) { return t; }
        let d = self.s.type_default_known(ty);
        if self.not_set(ty) || self.s.voidable(ty) && !d.is_empty() && !d.starts_with(" ← NULL") && !d.starts_with(" ← TRASH") { t + " ← NULL" } else { t }
    }
    /// A type that can't be written in a declaration here.
    fn transient(&self, t: Ty) -> bool { let u = self.s.under(t); u == 0 || matches!(self.s.st.cons_tag(u), tc::RECORD | tc::ENUMERATED) && self.s.st.se_is_cons(t) || matches!(self.s.st.cons_tag(u), tc::ANY | tc::UNION | tc::SEQUENCE | tc::DEFINITION | tc::MODE) }

    fn op(&self, name: &str, args: &str, res: &str, bytes: &[&[u8]]) -> String {
        let code: Vec<String> = bytes.iter().map(|i| i.iter().map(|b| format!("{b:o}B")).collect::<Vec<_>>().join(", ")).collect();
        let decl = format!("PROCEDURE{}{} = MACHINE CODE {{{}}}", if args.is_empty() { String::new() } else { format!(" [{args}]") }, if res.is_empty() { String::new() } else { format!(" RETURNS [{res}]") }, code.join("; "));
        let mut ops = self.cx.ops.borrow_mut();
        let mut n = name.to_string();
        let mut k = 2;
        while ops.get(&n).is_some_and(|d| *d != decl) { n = format!("{name}{k}"); k += 1; }
        ops.insert(n.clone(), decl);
        n
    }
    fn lock_op(&self, name: &str, res: &str, code: u8) -> String {
        if self.own(name) { return name.into(); }
        self.s.named("ProcessOperations", name).unwrap_or_else(|| self.op(name, "LONG POINTER", res, &[&[code]]))
    }
    fn type_op(&self, name: &str, text: String) -> String {
        // (the module may have something of that name)
        if self.s.global(name).is_some() && !self.cx.u.again {
            return self.type_op(&format!("{name}s"), text);
        }
        self.cx.ops.borrow_mut().insert(name.to_string(), format!("TYPE = {text}"));
        name.to_string()
    }

    /// Whether the module has an INLINE procedure of that name itself, as one
    /// that was decompiled before does.
    fn own(&self, name: &str) -> bool { self.cx.u.again && self.s.global(name).is_some_and(|g| self.s.st.id_constant(g) && self.s.mode(self.s.st.id_type(g)) == xm::PROC) }
    /// A procedure of Inline, or one like it declared here.
    fn inline(&self, name: &str, args: &str, res: &str, bytes: &[&[u8]]) -> String {
        if self.own(name) { return name.into(); }
        if let Some(n) = self.s.named("Inline", name) { return n; }
        self.op(name, args, res, bytes)
    }

    /// The low word of a long number, one of the values of an IF, as it is
    /// when the type says it: the compiler works all of the number out, and
    /// takes the low word after the IF.
    fn low(&self, t: String, want: Ty) -> String {
        if want != 0 && !self.s.is_num(want) && !self.s.is_unspec(want) { return t; }
        let Some(inner) = ["Inline.LowHalf[", "LowHalf[", "LowWord["].iter().find_map(|p| t.strip_prefix(p)).and_then(|r| r.strip_suffix(']')) else { return t };
        let mut deep = 0i32;
        for c in inner.chars() { deep += match c { '[' => 1, ']' => -1, _ => 0 }; if deep < 0 { return t; } }
        if inner.starts_with("LOOPHOLE[") { return t; }
        format!("CARDINAL[{inner}]")
    }

    /// Inline's LowHalf or HighHalf, or one like it.
    fn half(&self, low: bool) -> String {
        let (name, field) = if low { ("LowHalf", "low") } else { ("HighHalf", "high") };
        if self.own(name) { return name.into(); }
        if let Some(n) = self.s.named("Inline", name) { return n; }
        self.long_words();
        self.cx.ops.borrow_mut().insert(name.into(), format!("PROCEDURE [u: LONG UNSPECIFIED] RETURNS [UNSPECIFIED] = INLINE {{RETURN[LOOPHOLE[u, LongWords].{field}]}}"));
        name.into()
    }
    fn long_words(&self) -> String { self.type_op("LongWords", "RECORD [low, high: UNSPECIFIED]".into()) }

    // ------------------------------------------------------ values

    pub fn expr(&self, e: &E, want: Ty) -> String { self.at(e, want, ANY) }
    pub fn at(&self, e: &E, want: Ty, p: u8) -> String { let x = self.val(e, want); let x = self.coerce(x, want, e.words()); paren(&x, p) }

    /// A value for a place whose type says what the value is.
    fn given(&self, e: &E, want: Ty) -> String {
        let t = self.at(e, want, 1);
        if want == 0 || self.s.is_unspec(want) || !t.starts_with("LOOPHOLE[") { return t; }
        let Some(inner) = t.strip_suffix(&format!(", {}]", self.s.type_text(want))) else { return t };
        // the brackets around all of it
        let mut d = 0i32;
        let mut quote = false;
        for c in inner.bytes() { match c { b'"' => quote = !quote, b'[' if !quote => d += 1, b']' if !quote => { d -= 1; if d == 0 { return t; } } _ => {} } }
        if d != 1 { return t; }
        format!("{inner}]")
    }

    fn coerce(&self, x: V, want: Ty, words: u32) -> V {
        let s = self.s;
        if want == 0 || s.under(want) == 0 { return x; }
        // a condition where something else is stored
        if x.fits && x.ty == T_BOOL && !s.is_bool(want) && s.words(want) == 1 && !s.is_unspec(want) { return self.loophole(V { fits: false, ..x }, want); }
        if x.fits { return x; }
        if let Some((t, long)) = x.addr {
            if let Some((r, wl)) = s.referent(want).filter(|_| !s.is_base(want)) {
                if (wl || !long) && (s.is_unspec(r) || s.same(r, t) || s.variant_of(t, r)) { return x; }
            }
            if long == false && s.words(want) == 1 && s.is_unspec(want) { return x; }
            return self.loophole(x, want);
        }
        if x.ty != 0 && s.assignable(want, x.ty) { return x; }
        if x.ty == 0 && s.is_unspec(want) && words == 1 { return x; }
        // the one element of an array
        if s.tag(want) == tc::ARRAY && s.words(want) == words && x.s.starts_with('"') {
            let c = s.st.arr_component_type(s.under(want));
            if s.words(c) == words { let x = self.coerce(x, c, words); return fit(format!("[{}]", x.s), PRIM, want); }
        }
        if s.words(want) == words { return self.loophole(x, want); }
        // one word where a long number is wanted lengthens itself
        if words == 1 && s.is_num(want) && (x.ty == 0 || s.is_num(x.ty)) { return x; }
        if words == 1 && s.words(want) == 2 && s.referent(want).is_some() && x.ty != 0 && s.referent(x.ty).is_some_and(|(r, _)| s.referent(want).is_some_and(|(w, _)| s.is_unspec(w) || s.same(w, r))) { return x; }
        if self.cx.u.is_c() { return x; }
        self.bad(format!("{} of {words} words where {} is wanted", x.s, s.type_text(want)));
        self.loophole(x, want)
    }
    /// By an INLINE procedure that does that: `XString.ReaderFromWriter[@w]`.
    fn cast(&self, x: &V, want: Ty) -> Option<V> {
        if want == 0 || x.ty == 0 && x.addr.is_none() { return None; }
        let c = self.cx.casts.iter().find(|c| c.fits(self.s, x.ty, x.addr.map(|a| a.0), want))?;
        if c.private { self.s.shares.borrow_mut().insert(self.s.in_directory(&c.module)); }
        self.s.used.borrow_mut().insert(self.s.in_directory(&c.module));
        Some(fit(format!("{}.{}[{}]", c.module, c.name, x.s), PRIM, want))
    }
    fn loophole(&self, x: V, want: Ty) -> V {
        if let Some(y) = self.cast(&x, want) { return y; }
        if x.s.starts_with("LOOPHOLE[") && x.s.ends_with(']') && x.p == PRIM && x.ty == 0 { return x; }
        // a short address, or a small number, lengthened first
        let short = matches!(x.addr, Some((_, false))) && !x.s.starts_with("LONG[") || x.ty == 0 && !x.s.is_empty() && x.s.bytes().all(|c| c.is_ascii_digit() || b" +*".contains(&c)) && !x.s.contains("65536");
        let x = if short && self.s.words(want) == 2 { V { s: format!("LONG[{}]", x.s), p: PRIM, ..x } } else { x };
        if x.addr.is_none() && self.s.words(want) == 1 && self.ranged(want) && self.checked(&x.s) {
            if !self.s.is_num(want) || x.ty != 0 && self.s.tag(self.s.range_root(x.ty)) == tc::ENUMERATED && !self.s.is_char(x.ty) && !self.s.is_bool(x.ty) { return fit(format!("VAL[{}]", x.s), PRIM, want); }
            if x.ty != 0 && self.s.is_num(x.ty) { return V { ty: want, fits: true, ..x }; }
        }
        if self.transient(want) { return fit(format!("LOOPHOLE[{}]", x.s), PRIM, want); }
        fit(format!("LOOPHOLE[{}, {}]", x.s, self.s.type_text(want)), PRIM, want)
    }
    /// Whether a value of type `t` is one of a range.
    fn ranged(&self, t: Ty) -> bool { self.s.is_num(t) || self.s.is_char(t) || matches!(self.s.tag(self.s.range_root(t)), tc::ENUMERATED) }
    /// Whether to write `x`, of another type than what is wanted, so that the
    /// compiler checks its range: only where some value's range is checked.
    fn checked(&self, x: &str) -> bool {
        if !self.cx.u.checks.get() { return false; }
        let h = x.bytes().fold(0x811c9dc5u32, |h, b| (h ^ b as u32).wrapping_mul(0x01000193));
        self.cx.asks(super::ways::Kind::Ranged, &super::ir::x(E::KK(h)))
    }

    fn num_words(&self, n: u32) -> String { raw_type(n) }

    pub fn val(&self, e: &E, want: Ty) -> V {
        let s = self.s;
        // `(SELECT f[] FROM a, b => TRUE, ENDCASE => FALSE)`, a condition
        if let E::Bin { op: op @ (Op::Ne | Op::Eq), w: 1, a, b, .. } = e {
            if let (E::Case { arms, other, .. }, E::K(0)) = (&**a, &**b) {
                if arms.iter().map(|a| &a.1).chain([other]).all(|v| matches!(**v, E::K(0 | 1))) {
                    let k = self.val(a, T_BOOL);
                    let k = if matches!(**a, E::Case { .. }) && k.s.ends_with(')') { k.s } else { format!("({})", k.s) };
                    return fit(if *op == Op::Ne { k } else { format!("NOT {k}") }, if *op == Op::Ne { PRIM } else { NOT }, T_BOOL);
                }
            }
        }
        if !matches!(e, E::K(_) | E::KK(_) | E::Cond { .. } | E::Case { .. } | E::Set(..)) {
            let o = s.origin(want);
            if o != 0 && e.words() == 1 && s.origin(self.cx.ty(e)) != o {
                let y = self.val(&lin(Op::Add, Num::Any, 1, self.cx.un(&Rc::new(e.clone())), x(E::K(o))), 0);
                return if y.ty == 0 || s.assignable(s.range_root(want), y.ty) || s.is_num(want) && s.is_num(y.ty) { fit(y.s, y.p, want) } else { y };
            }
            if self.cx.off(e) { return self.val(&self.cx.un(&Rc::new(e.clone())), want); }
        }
        // a long number in an INTEGER, whose range is checked
        if let E::Bin { op: Op::Add, w: 1, a, b, .. } = e {
            if let (E::Inst { code, args, .. }, E::K(0x8000), true) = (&**a, &**b, self.cx.u.checks.get()) {
                if let ([0o244], E::Bin { op: Op::Add, w: 2, a: l, b, .. }) = (&code[..], &*args[0]) { if matches!(**b, E::K(0x8000) | E::KK(0x8000)) { return fit(format!("INTEGER[{}]", self.expr(l, 0)), PRIM, T_INT); } }
            }
        }
        // a condition where a number or another enumeration is stored
        if e.is_bool() && want != 0 && s.words(want) == 1 && !s.is_bool(want) && !s.is_unspec(want) && matches!(s.tag(s.range_root(want)), tc::ENUMERATED | tc::BASIC) && !s.is_char(want) {
            let c = Rc::new(e.clone());
            let k = |k: u16| x(E::K(k));
            return self.val(&if matches!(e, E::AndIf(..) | E::OrIf(..)) { E::Cond { c, a: k(1), b: k(0), n: 1 } } else { E::Cond { c: not(&c), a: k(0), b: k(1), n: 1 } }, want);
        }
        match e {
            E::Row { t: 0 | NO_TYPE, st, n } => {
                if want != 0 && s.words(want) == *n { if let Some(r) = self.split_constants(want, st.clone()).and_then(|st| self.fields_value(want, &st, 0)) { return v(r, PRIM, want); } }
                let (_, r) = self.widths(st);
                if want != 0 && s.words(want) == *n && !s.is_unspec(want) { fit(format!("LOOPHOLE[{r}, {}]", s.type_text(want)), PRIM, want) } else if *n <= 2 { v(format!("LOOPHOLE[{r}, {}]", raw_type(*n)), PRIM, if *n == 1 { T_UNSPEC } else { 0 }) } else { v(r, PRIM, 0) }
            }
            E::Row { t, st, .. } if st.is_empty() => v("NULL", PRIM, *t),
            E::Row { t, st, .. } => match self.fields_value(*t, st, 0).or_else(|| self.split_constants(*t, st.clone()).and_then(|st| self.fields_value(*t, &st, 0))) { Some(r) => v(r, PRIM, *t), None => self.by_words(*t, st) },
            E::Fill(a, n) if self.cx.sym.is_none() => {
                let t = self.type_op(&format!("Array{n}x{}", a.words()), format!("ARRAY [0..{n}) OF {}", raw_type(a.words())));
                v(self.all(&t, &format!("ALL[{}]", self.loose(a, a.words()))), PRIM, 0)
            }
            E::Fill(a, n) => {
                let u = s.under(want);
                if u == 0 || s.st.cons_tag(u) != tc::ARRAY || s.st.cardinality(s.st.arr_index_type(u)) != *n || s.st.bits_per_element(s.st.arr_component_type(u), s.st.arr_packed(u)) != a.words() * 16 { self.bad("a value repeated"); return v("NULL", PRIM, 0); }
                v(format!("ALL[{}]", self.given(a, s.st.arr_component_type(u))), PRIM, want)
            }
            E::All(a, n) => {
                if let E::K(k) = &**a { if want != 0 && s.words(want) == *n { if let Some(t) = self.const_words(want, &vec![*k; *n as usize]) { return fit(t, PRIM, want); } } }
                let u = s.under(want);
                if let (true, Some(w)) = (u != 0, self.words(a)) { if let Some(n) = self.named(want, &w.iter().copied().cycle().take(w.len() * *n as usize).collect::<Vec<_>>()) { return fit(n, PRIM, want); } }
                if u != 0 && s.words(want) == *n && s.st.cons_tag(u) == tc::ARRAY {
                    let c = s.st.arr_component_type(u);
                    if s.words(c) == 1 && !s.st.arr_packed(u) { return fit(format!("ALL[{}]", self.expr(a, c)), PRIM, want); }
                }
                let t = self.type_op(&format!("Words{n}"), format!("ARRAY [0..{n}) OF UNSPECIFIED"));
                let y = self.expr(a, T_UNSPEC);
                let t = if matches!(&**a, E::K(_)) || self.cx.sym.is_none() && (a.acts() || *n > 40) { self.all(&t, &format!("ALL[{y}]")) } else { if a.acts() || *n > 40 { self.bad("a value repeated"); } format!("{t}[{}]", vec![y; *n as usize].join(", ")) };
                if want != 0 && s.words(want) == *n { fit(format!("LOOPHOLE[{t}, {}]", s.type_text(want)), PRIM, want) } else if *n == 2 { v(format!("LOOPHOLE[{t}, LONG UNSPECIFIED]"), PRIM, 0) } else { v(t, PRIM, 0) }
            }
            E::Sem(a) => { let y = self.val(a, 0); V { ty: self.cx.ty(e), ..y } }
            E::K(k) => {
                if want != 0 && s.words(want) == 1 { return fit(self.konst(want, *k), PRIM, want); }
                if want != 0 && s.is_real(want) { return fit(num(*k), PRIM, want); }
                v(if (*k as i16) < 0 && want == 0 { num(*k) } else { num(*k) }, PRIM, T_UNSPEC)
            }
            E::KK(k) => {
                if want != 0 && s.words(want) == 2 {
                    if let Some(t) = self.const_words(want, &[*k as u16, (*k >> 16) as u16]) { return fit(t, PRIM, want); }
                    return fit(s.const2_text(want, *k as u16, (*k >> 16) as u16), PRIM, want);
                }
                fit(long_num(*k), PRIM, 0)
            }
            E::Loc { .. } | E::Glo { .. } | E::Mem { .. } | E::Bits { .. } | E::Byte { .. } | E::Elem { .. } => self.storage(e, want),
            E::Sub { e: x, off, n } => {
                if let Some(p) = self.cx.place(e, want) { if let Some(t) = self.place_value(&p) { return v(t, PRIM, p.ty); } }
                if matches!(&**x, E::Cond { .. } | E::Case { .. }) && self.cx.sym.is_some() {
                    let fs = self.results_of(x);
                    if let (true, Some(f)) = (fs.len() > 1, fs.iter().find(|f| f.bit == off * 16 && f.bits == n * 16 && !f.name.is_empty())) { return v(format!("({}).{}", self.several(x, &fs), f.name), PRIM, f.ty); }
                }
                let w = x.words();
                if w == 2 && *n == 1 {
                    let f = self.half(*off == 0);
                    return v(format!("{f}[{}]", self.loose(x, 2)), PRIM, T_UNSPEC);
                }
                if *n == 1 { return v(format!("LOOPHOLE[{}, {}][{off}]", self.expr(x, 0), raw_type(w)), PRIM, T_UNSPEC); }
                if matches!(&**x, E::Tmp { .. }) { return v(self.part_of(x, *off, &format!("{}]^", raw_type(*n))), PRIM, 0); }
                if self.cx.sym.is_none() { return v(format!("{}[{off}..{})", self.expr(x, 0), off + n), PRIM, 0); }
                v(self.words_of(&self.expr(x, 0), w, *off, *n), PRIM, 0)
            }
            E::Code { wd, i, n } => {
                let t = self.code(*wd, i, *n, want);
                if self.cx.u.hole(*wd, *n) { V { s: format!("{} -- not in the listing --", t.s), ..t } } else { t }
            }
            E::Str { wd, local } => {
                let t = self.cx.u.string(*wd as usize).unwrap_or_default();
                let t = format!("{}{}", string_text(&t), if *local { "L" } else { "" });
                let ok = s.referent(want).is_some_and(|(r, _)| s.is_string_body(r));
                if ok { fit(t, PRIM, want) } else { v(t, PRIM, T_STRING) }
            }
            E::Room(n) if self.cx.sym.is_none() => v(format!("[{n}]"), PRIM, want),
            E::Room(n) => { self.bad(format!("a string of {n} characters made in the middle")); v(format!("[{n}]"), PRIM, want) }
            E::CodeAddr(_) => { self.bad("the address of a constant"); v("NIL", PRIM, 0) }
            E::LA { .. } | E::GA { .. } => self.short_address(e, self.address(e, want, false)),
            E::Lp(p) if matches!(&**p, E::Cond { .. }) => { let E::Cond { c, a, b, .. } = &**p else { unreachable!() }; self.val(&E::Cond { c: c.clone(), a: longer(a), b: longer(b), n: 2 }, want) }
            E::Lp(p) => {
                if let E::Str { .. } = &**p { if s.referent(want).is_some_and(|(r, _)| s.is_string_body(r)) { return self.val(p, want); } return if s.long_string != 0 { v(self.expr(p, 0), PRIM, s.long_string) } else { v(format!("LONG[{}]", self.expr(p, 0)), PRIM, 0) }; }
                if matches!(&**p, E::LA { .. } | E::GA { .. }) || matches!(&**p, E::Bin { op: Op::Add, .. }) {
                    let x = self.address(p, want, false);
                    if self.global(p) && (x.addr.is_some() || matches!(&**p, E::GA { .. })) { return x; }
                    if x.addr.is_some() { return if s.referent(want).is_some_and(|r| r.1) { x } else { V { s: format!("LONG[{}]", x.s), p: PRIM, ..x } }; }
                }
                if !self.cx.casts.is_empty() && want != 0 { if let Some(y) = self.cast(&self.val(p, 0), want) { return y; } }
                // where a long pointer is wanted a short one will do
                let t = self.cx.ty(p);
                if let (Some((r, true)), Some((q, _)), true) = (s.referent(want), s.referent(t), s.read_only(want) || !s.read_only(t)) { if s.is_unspec(r) || s.same(r, q) || s.variant_of(q, r) { let mut x = self.val(p, 0); x.fits = true; return x; } }
                // (only a pointer or a number can be)
                let vt = if t == 0 || s.is_unspec(t) || s.is_num(t) { let y = self.val(p, 0); y.addr.is_none() && (y.ty == 0 || s.is_unspec(y.ty) || s.is_num(y.ty)) } else { false };
                let mut x = v(if vt || t != 0 && matches!(s.tag(t), tc::RECORD | tc::ARRAY | tc::TRANSFER) { format!("LONG[LOOPHOLE[{}, POINTER]]", self.expr(p, 0)) } else { format!("LONG[{}]", self.expr(p, 0)) }, PRIM, 0);
                if let (Some((r, true)), Some((q, _))) = (s.referent(want), s.referent(t)) { x.fits = s.same(r, q) && (s.read_only(want) || !s.read_only(t)); }
                x
            }
            E::Lint(a) => { if s.is_num(want) && s.words(want) == 2 { let mut x = self.as_int(a, true, ANY); x.fits = true; return x; } fit(format!("LONG[{}]", self.as_int(a, true, ANY).s), PRIM, 0) }
            E::Link(n) if self.cx.sym.is_none() => { let t = self.cx.u.link_text(*n as usize); if self.cx.u.links.get(*n as usize).is_some_and(|l| l.kind == "var") { v(format!("@{t}"), UNARY, 0) } else { v(t, PRIM, 0) } }
            E::PDesc(k) if self.cx.sym.is_none() => v(self.cx.u.proc_name(*k), PRIM, 0),
            E::SDesc(k) if self.cx.sym.is_none() => v(format!("Signal{k}"), PRIM, 0),
            E::MsgPtr if self.cx.sym.is_none() => v("@message", UNARY, 0),
            E::Link(n) => match s.link_id(*n as usize) {
                Some(id) if s.tag(s.st.id_type(id)) == tc::TRANSFER => v(self.id(id), PRIM, s.st.id_type(id)),
                // a module imported as a whole: its name is the pointer
                Some(id) if s.st.id_ctx(id) == s.import_ctx() => v(self.id(id), PRIM, s.st.id_type(id)),
                Some(id) => V { s: format!("@{}", self.id(id)), p: UNARY, ty: 0, addr: Some((var_type(s, id), true)), fits: false },
                // (the C compiler's symbols don't have them all)
                None => match self.cx.u.links.get(*n as usize) {
                    Some(l) => { let t = self.cx.u.link_text(*n as usize); if l.kind == "var" { v(format!("@{t}"), UNARY, 0) } else { v(t, PRIM, 0) } }
                    None => { self.bad(format!("link {n} is not in the symbols")); v(format!("link{n}"), PRIM, 0) }
                },
            },
            E::PDesc(k) => match self.cx.procs.get(k) { Some(&id) => v(self.id(id), PRIM, s.st.id_type(id)), None => { self.bad(format!("procedure {k} has no name")); v(format!("Proc{k}"), PRIM, 0) } },
            E::SDesc(k) => match self.signal(*k) { Some(id) => v(self.id(id), PRIM, s.st.id_type(id)), None => { self.bad(format!("signal {k} has no name")); v(format!("Signal{k}"), PRIM, 0) } },
            E::MsgPtr => { self.bad("the message pointer"); v("message", PRIM, 0) }
            E::Neg(a) => { let x = if e.words() == 1 { self.as_int(a, true, UNARY) } else { let x = self.val(a, self.long_int(want)); V { s: paren(&x, UNARY), ..x } }; let ty = if x.ty != 0 { x.ty } else { want }; V { s: format!("-{}", x.s), p: UNARY, ty, addr: None, fits: x.fits && s.is_num(want) } }
            E::Not(a) => fit(format!("NOT {}", self.at(a, T_BOOL, NOT)), NOT, T_BOOL),
            E::AndIf(..) => self.both(e, true),
            E::OrIf(..) => self.both(e, false),
            E::Bin { op, num, w, a, b } => if op.is_rel() { self.relation(*op, *num, *w, a, b) } else { self.arith(e, *op, *num, *w, a, b, want) },
            E::MulL(a, b) => {
                let f = self.inline("LongMult", "CARDINAL, CARDINAL", "LONG CARDINAL", &[&[0o274], &[0o242]]);
                v(format!("{f}[{}, {}]", self.as_int(a, false, ANY).s, self.as_int(b, false, ANY).s), PRIM, self.long_card())
            }
            E::LDiv { rem, a, b } => {
                let f = if *rem { self.op("LongMod", "LONG CARDINAL, CARDINAL", "CARDINAL", &[&[0o370, 0o35], &[0o242], &[0o246], &[0o244]]) } else { self.inline("LongDiv", "num: LONG CARDINAL, den: CARDINAL", "CARDINAL", &[&[0o370, 0o35]]) };
                v(format!("{f}[{}, {}]", self.loose(a, 2), self.as_int(b, false, ANY).s), PRIM, T_CARD)
            }
            E::Cat(parts) => self.cat(e, parts, want),
            E::Call(c) => self.call(c, want),
            E::Tmp { id, .. } => { let t = self.cx.tmp_ty(*id); v(self.tmp(*id), PRIM, if t != 0 && self.tmp_type(*id) == raw_type(e.words()) { if e.words() == 1 { T_UNSPEC } else { 0 } } else { t }) }
            E::Cond { c, a, b, .. } => {
                let t = if want != 0 { want } else { self.cx.ty(e) };
                if let Some(m) = self.size_of(c, a, b) { return m; }
                if let Some(m) = self.least(c, a, b, want) { return m; }
                if let Some(k) = super::tree::case(e) { return self.val(&k, want); }
                let plain = |e: &X| !matches!(&**e, E::Lp(p) if matches!(&**p, E::Cond { .. } | E::Case { .. })) && matches!(&**e, E::LA { .. } | E::GA { .. } | E::Lp(_) | E::Bin { .. } | E::Loc { .. });
                let at = |e: &X| if t == 0 && plain(a) && plain(b) { self.val(e, 0).addr } else { None };
                if let (Some((p, l)), Some((q, m))) = (at(a), at(b)) {
                    if p != 0 && q != 0 && l == m && !s.same(p, q) {
                        let one = |e: &X| format!("LOOPHOLE[{}, {}POINTER TO UNSPECIFIED]", self.expr(e, 0), if l { "LONG " } else { "" });
                        return v(format!("IF {} THEN {} ELSE {}", self.expr(c, T_BOOL), one(a), one(b)), ANY, 0);
                    }
                }
                V { s: format!("IF {} THEN {} ELSE {}", self.expr(c, T_BOOL), self.low(self.way(a, t), t), self.low(self.way(b, t), t)), p: ANY, ty: t, addr: None, fits: want != 0 }
            }
            E::Case { .. } if super::tree::case(e).is_some() => self.val(&super::tree::case(e).unwrap(), want),
            E::Case { on: Some(on), arms, other, n } if self.arms_fit(on, arms) < arms.len() => {
                // (the first two or more that do are a SELECT)
                let k = Some(self.arms_fit(on, arms)).filter(|&k| k > 1).unwrap_or(0);
                let (first, arms) = arms.split_at(k);
                let whole = |rest: E| if k == 0 { rest } else { E::Case { on: Some(on.clone()), arms: first.to_vec(), other: x(rest), n: *n } };
                self.val(&whole(arms.iter().rev().fold((**other).clone(), |o, a| E::Cond { c: super::tree::untest(on, &a.0), a: a.1.clone(), b: x(o), n: e.words() })), want)
            }
            E::Case { on, arms, other, .. } => {
                let t = if want != 0 { want } else { self.cx.ty(e) };
                let (head, kt) = match on { Some(x) => self.numbered(x, arms).unwrap_or_else(|| self.head(x, arms.iter().flat_map(|a| &a.0))), None => ("TRUE".into(), T_BOOL) };
                let mut o = format!("SELECT {head} FROM ");
                for (ks, a) in arms { o += &format!("{} => {}, ", ks.iter().map(|k| if on.is_none() { self.expr(k, T_BOOL) } else { self.test(on.as_ref(), k, kt) }).collect::<Vec<_>>().join(", "), self.way(a, t)); }
                o += &format!("ENDCASE => {}", self.way(other, t));
                V { s: o, p: ANY, ty: t, addr: None, fits: want != 0 }
            }
            E::Set(d, x) => { let (t, ty) = self.dest(d); V { s: format!("{t} ← {}", self.expr(x, ty)), p: ANY, ty, addr: None, fits: false } }
            E::Inst { code, args, n } => self.inst(code, args, *n, want),
        }
    }

    /// A record with fields of just these widths: its type and the record.
    fn widths(&self, st: &[(u32, u32, X)]) -> (String, String) {
        let s = self.s;
        let mut names = vec![];
        let mut f = vec![];
        let mut vs = vec![];
        for (i, (at, bits, val)) in st.iter().enumerate() {
            let (w, b) = (at / 16, at % 16);
            names.push(format!("{bits}"));
            let t = if *bits < 16 { nbits(*bits) } else { raw_type(bits / 16) };
            f.push(format!("f{i}({w}:{b}..{}): {t}", b + bits - 1));
            vs.push(if *bits < 16 { self.as_int(val, false, ANY).s } else { let x = self.val(val, 0); if *bits == 16 && (x.ty == 0 || s.assignable(T_UNSPEC, x.ty)) { x.s } else { format!("LOOPHOLE[{}, {t}]", x.s) } });
        }
        let t = self.type_op(&format!("Fields{}", names.join("x")), format!("MACHINE DEPENDENT RECORD [{}]", f.join(", ")));
        let r = format!("{t}[{}]", vs.join(", "));
        (t, r)
    }

    /// A record of type `t` whose values fit none of its fields: its words,
    /// those nothing is known of as 0, taken for a `t`.
    fn by_words(&self, t: Ty, st: &[(u32, u32, X)]) -> V {
        let bits = self.s.words(t) * 16;
        let mut all: Vec<(u32, u32, X)> = vec![];
        let mut at = 0;
        let zeros = |all: &mut Vec<(u32, u32, X)>, at: &mut u32, to: u32| while *at < to {
            let n = if *at % 16 == 0 && to - *at >= 16 { 16 } else { (16 - *at % 16).min(to - *at) };
            all.push((*at, n, Rc::new(E::K(0))));
            *at += n;
        };
        for x in st {
            if x.0 < at || x.0 + x.1 > bits { self.bad("a record's fields"); return v("[]", PRIM, t); }
            zeros(&mut all, &mut at, x.0);
            all.push(x.clone());
            at += x.1;
        }
        zeros(&mut all, &mut at, bits);
        fit(format!("LOOPHOLE[{}, {}]", self.widths(&all).1, self.s.type_text(t)), PRIM, t)
    }

    fn signal(&self, k: u32) -> Option<SEIndex> { self.cx.signals.get(&k).copied() }
    fn long_card(&self) -> Ty { 0 }
    fn long_int(&self, want: Ty) -> Ty { if self.s.is_num(want) && self.s.words(want) == 2 { want } else { 0 } }

    /// `n` words at `off` of the value `text`, which has `w`.
    fn words_of(&self, text: &str, w: u32, off: u32, n: u32) -> String {
        let mut f = vec![];
        if off > 0 { f.push(format!("a: ARRAY [0..{off}) OF CARDINAL")); }
        f.push(format!("f: {}", raw_type(n)));
        if off + n < w { f.push(format!("b: ARRAY [0..{}) OF CARDINAL", w - off - n)); }
        let t = self.type_op(&format!("Part{off}x{n}Of{w}"), format!("RECORD [{}]", f.join(", ")));
        format!("LOOPHOLE[{text}, {t}].f")
    }

    /// A name for a type of `n` words, the same wherever it is used.
    fn words_type(&self, n: u32) -> String { if n > 2 { self.type_op(&format!("Words{n}"), raw_type(n)) } else { raw_type(n) } }
    /// A value whose type doesn't matter to the inline procedure it goes to.
    fn loose(&self, e: &E, words: u32) -> String {
        let x = self.val(e, 0);
        if words == 1 { if x.ty != 0 && !self.s.assignable(T_UNSPEC, x.ty) { return format!("LOOPHOLE[{}, UNSPECIFIED]", x.s); } return x.s; }
        if x.ty != 0 && self.s.is_num(x.ty) || x.fits { return x.s; }
        if words > 2 { return format!("LOOPHOLE[{}, {}]", x.s, self.words_type(words)); }
        // a literal is a short string by itself
        format!("LOOPHOLE[{}, LONG UNSPECIFIED]", if x.s.starts_with('"') && x.ty != self.s.long_string { format!("LONG[{}]", x.s) } else { x.s })
    }

    /// A value whose type its context doesn't give: a constructor says its own.
    fn typed(&self, e: &E, t: Ty, p: u8) -> String {
        let x = self.at(e, t, p);
        if t == 0 || self.s.st.se_is_cons(t) { return x; }
        if x.starts_with("ALL[") { return self.all(&self.s.type_text(t), &x); }
        if !x.starts_with('[') { return x; }
        // one variant's is written as the whole record's
        let u = self.s.under(t);
        let t = if u != 0 && self.s.st.cons_tag(u) == tc::RECORD && self.s.st.rec_linked(u) { self.s.st.rec_link_type(u) } else { t };
        format!("{}{x}", self.s.type_text(t))
    }
    /// `ALL[x]` where nothing gives its type: a constant declared for it.
    fn all(&self, t: &str, x: &str) -> String {
        let name: String = format!("{}{}", t.rsplit('.').next().unwrap_or(t), x.trim_start_matches("ALL")).chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        let mut name = format!("all{name}");
        let decl = format!("{t} = {x}");
        let mut ops = self.cx.ops.borrow_mut();
        while ops.get(&name).is_some_and(|d| *d != decl) { name.push('x'); }
        ops.insert(name.clone(), decl);
        name
    }

    /// The name of a number, if a constant that the text names has it.
    fn number(&self, w: &[u16]) -> Option<V> { if self.naming.get() { self.s.text_const(0, w).map(|n| v(n, PRIM, 0)) } else { None } }
    fn konst(&self, t: Ty, k: u16) -> String { if let (true, Some(n)) = (t != 0 && self.s.is_num(t) && self.s.words(t) == 1, self.number(&[k.wrapping_add(self.s.origin(t))])) { n.s } else if let Some(x) = self.const_words(t, &[k]) { x } else { self.s.const_text(t, k) } }

    /// A constant by its name in the interface that `t` is from.
    fn named(&self, t: Ty, w: &[u16]) -> Option<String> {
        let s = self.s;
        if w.len() as u32 != s.words(t) || w.len() == 1 && !s.const_text(t, w[0]).starts_with("LOOPHOLE[") || w.len() == 2 && s.const2_text(t, w[0], w[1]) == "NIL" || s.is_num(t) { return None; }
        let n = s.named_const(t, w).or_else(|| if self.naming.get() { s.text_const(t, w) } else { None })?;
        if let Some((m, _)) = n.split_once('.') { s.used.borrow_mut().insert(m.to_string()); }
        Some(n)
    }
    /// Constant words as a `t`: records and arrays as constructors.
    pub fn const_words(&self, t: Ty, w: &[u16]) -> Option<String> {
        let s = self.s;
        let u = s.under(t);
        if u == 0 { return None; }
        if let Some(n) = self.named(t, w) { return Some(n); }
        match s.st.cons_tag(u) {
            tc::RECORD if !s.is_string_body(t) => {
                // one variant: with its tag, as a record of the whole type
                if s.st.rec_linked(u) && s.st.rec_link_type(u) != t && w.len() as u32 == s.words(t) {
                    let b = s.st.rec_link_type(u);
                    return if s.enough(b) { self.with_variant(b, s.words(t), &|off, n| Some(x(cat_e(w.get(off as usize..(off + n) as usize)?.iter().map(|&k| x(E::K(k))).collect())))) } else { None };
                }
                let fs = s.fields(t);
                if fs.is_empty() || !s.complete(t) { return None; }
                let whole = s.bits(t);
                let pad = if w.len() == 1 && whole < 16 { 16 - whole } else { 0 };
                let mut out = vec![];
                if fs.iter().any(|f| s.tag(f.ty) == tc::UNION) { return if pad == 0 && w.len() as u32 == s.words(t) { self.with_variant(t, s.words(t), &|off, n| Some(x(cat_e(w.get(off as usize..(off + n) as usize)?.iter().map(|&k| x(E::K(k))).collect())))) } else { None }; }
                for f in &fs { if matches!(s.tag(f.ty), tc::SEQUENCE) { return None; } s.share(f.sei); out.push(self.const_bits(f.ty, w, f.bit + pad, f.bits)?); }
                Some(format!("[{}]", out.join(", ")))
            }
            tc::ARRAY => {
                let n = s.st.cardinality(s.st.arr_index_type(u));
                let c = s.st.arr_component_type(u);
                let eb = s.st.bits_per_element(c, s.st.arr_packed(u));
                if n == 0 || eb == 0 || n > 4096 { return None; }
                // a short array is at the right of its word
                let pad = if w.len() == 1 && n * eb < 16 { 16 - n * eb } else { 0 };
                let mut out = vec![];
                for i in 0..n { out.push(self.const_bits(c, w, i * eb + pad, eb)?); }
                if n > 1 && out.iter().all(|x| *x == out[0]) { return Some(format!("ALL[{}]", out[0])); }
                Some(format!("[{}]", out.join(", ")))
            }
            tc::UNION | tc::SEQUENCE | tc::OPAQUE => None,
            _ if w.len() == 3 && s.descriptor(t).is_some() => w.iter().all(|&k| k == 0).then(|| "NIL".into()),
            _ => match w { [a] => Some(s.const_text(t, *a)), [a, b] => Some(s.const2_text(t, *a, *b)), _ => None },
        }
    }
    /// The same by its words, where they can't be told apart.
    pub fn raw_const(&self, t: Ty, w: &[u16]) -> Option<String> {
        if self.s.words(t) != w.len() as u32 || w.len() < 2 { return None; }
        let r = self.type_op(&format!("Words{}", w.len()), format!("ARRAY [0..{}) OF UNSPECIFIED", w.len()));
        Some(format!("LOOPHOLE[{r}[{}]]", w.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(", ")))
    }
    fn const_bits(&self, t: Ty, w: &[u16], bit: u32, bits: u32) -> Option<String> {
        let i = (bit / 16) as usize;
        if bits % 16 == 0 && bit % 16 == 0 { return self.const_words(t, w.get(i..i + bits as usize / 16)?); }
        if bit % 16 + bits > 16 { return None; }
        let x = (*w.get(i)? >> (16 - bit % 16 - bits)) & ((1u32 << bits) - 1) as u16;
        self.const_words(t, &[x])
    }

    fn code(&self, wd: u32, i: &Option<X>, n: u32, want: Ty) -> V {
        let u = &self.cx.u.code;
        if let Some((_, &(id, t, _))) = self.consts.borrow().range(..=wd).next_back().filter(|(&w, c)| wd < w + c.2) {
            let base = *self.consts.borrow().range(..=wd).next_back().unwrap().0;
            let mut at = (wd - base) as i64 * 16;
            let mut d: Vec<(X, u32)> = vec![];
            if let Some(i) = i { self.cx.terms(i, 16, &mut at, &mut d); }
            if let Some((sel, ty)) = self.cx.inside(t, at, n * 16, &d, want) {
                if let Some(w) = self.inner_consts.borrow().get(&id) {
                    if let Some(x) = self.const_words(t, w).or_else(|| self.raw_const(t, w)) { self.inner_used.borrow_mut().insert(id, format!("{} = {x}", self.s.type_text(t))); }
                }
                if let Some(x) = self.place_text(&Place { root: Root::Var(id), sel, ty }) { return v(x, PRIM, ty); }
            }
        }
        if i.is_none() {
            let w: Option<Vec<u16>> = (0..n).map(|k| word(u, (wd + k) as usize)).collect();
            if let (Some(w), true) = (w, want != 0) { if self.s.words(want) == n { if let Some(t) = self.const_words(want, &w) { return fit(t, PRIM, want); } } }
        }
        if let (Some(i), 2.., None) = (i, n, self.cx.sym) {
            let one = |k: u32| x(E::Code { wd, i: Some(if k == 0 { i.clone() } else { x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a: i.clone(), b: x(E::K(k as u16)) }) }), n: 1 });
            return self.val(&x(E::Cat((0..n).map(one).collect())), want);
        }
        if i.is_none() {
            if let Some(w) = (0..n).map(|k| word(u, (wd + k) as usize)).collect::<Option<Vec<u16>>>() {
                let t = self.type_op(&format!("Words{n}"), format!("ARRAY [0..{n}) OF UNSPECIFIED"));
                let t = format!("{t}[{}]", w.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(", "));
                return v(if want != 0 && self.s.words(want) == n { format!("LOOPHOLE[{t}, {}]", self.s.type_text(want)) } else { t }, PRIM, want);
            }
        }
        // a table that nothing names: as far as the next procedure, at most
        if let (Some(i), 1) = (i, n) {
            let end = self.cx.u.entries.iter().map(|&e| e as u32 / 2).filter(|&e| e > wd).min().unwrap_or(u32::MAX).min(wd + 64);
            let w: Vec<u16> = (wd..end).map_while(|k| word(u, k as usize)).collect();
            if !w.is_empty() {
                let t = format!("table{wd}");
                self.cx.ops.borrow_mut().insert(t.clone(), format!("ARRAY [0..{}) OF UNSPECIFIED = [{}]", w.len(), w.iter().map(|&w| num(w)).collect::<Vec<_>>().join(", ")));
                return v(format!("{t}[{}]", self.as_int(i, false, ANY).s), PRIM, T_UNSPEC);
            }
        }
        // the same of two word elements
        if let (Some(i), 2, Some(_)) = (i, n, self.cx.sym) {
            let mut at = 0;
            let mut d: Vec<(X, u32)> = vec![];
            self.cx.terms(i, 1, &mut at, &mut d);
            if let ([(k, 2)], 0) = (&d[..], at) {
                let end = self.cx.u.entries.iter().map(|&e| e as u32 / 2).filter(|&e| e > wd).min().unwrap_or(u32::MAX).min(wd + 128);
                let w: Vec<u16> = (wd..end).map_while(|k| word(u, k as usize)).collect();
                if w.len() > 1 {
                    let t = format!("table{wd}");
                    let w: Vec<String> = w.chunks_exact(2).map(|w| (w[0] as u32 | (w[1] as u32) << 16).to_string()).collect();
                    self.cx.ops.borrow_mut().insert(t.clone(), format!("ARRAY [0..{}) OF LONG CARDINAL = [{}]", w.len(), w.join(", ")));
                    let t = format!("{t}[{}]", self.as_int(k, false, ANY).s);
                    return v(if want != 0 && self.s.words(want) == 2 { format!("LOOPHOLE[{t}, {}]", self.s.type_text(want)) } else { t }, PRIM, want);
                }
            }
            let one = |k: u32| x(E::Code { wd, i: Some(if k == 0 { i.clone() } else { x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a: i.clone(), b: x(E::K(k as u16)) }) }), n: 1 });
            return self.val(&x(E::Cat((0..n).map(one).collect())), want);
        }
        // (the code of several modules is one segment, and the listing or the
        // BCD can have only this one's part of it)
        if self.cx.sym.is_none() {
            let t = self.type_op(&format!("Words{n}"), format!("ARRAY [0..{n}) OF UNSPECIFIED"));
            let at = i.as_ref().map_or(String::new(), |i| format!(" + {}", self.as_int(i, false, ADD).s));
            return v(format!("{t}[ALL[NULL] -- word {wd:#x}{at} of the code, past the end of what there is --]"), PRIM, 0);
        }
        self.bad(format!("the constant at word {wd:#x} of the code"));
        v("NULL", PRIM, 0)
    }

    /// An INTEGER (or CARDINAL): the operand of an instruction that takes it so.
    fn as_int(&self, e: &E, signed: bool, p: u8) -> V {
        let s = self.s;
        if let E::K(k) = e { if let Some(n) = self.number(&[*k]) { return fit(n.s, PRIM, if signed { T_INT } else { T_CARD }); } return fit(if signed { signed_dec(*k, true) } else { num(*k) }, if signed && (*k as i16) < 0 { UNARY } else { PRIM }, if signed { T_INT } else { T_CARD }); }
        if s.origin(self.cx.ty(e)) != 0 { return self.as_int(&self.cx.un(&Rc::new(e.clone())), signed, p); }
        let x = self.val(e, 0);
        let ok = x.ty != 0 && (s.is_num(x.ty) && s.words(x.ty) == 1 && (s.is_nat(x.ty) || s.is_signed(x.ty) == signed) || s.is_unspec(x.ty));
        let t = if signed { T_INT } else { T_CARD };
        if ok && !(t == T_CARD && s.is_unspec(x.ty) && matches!(e, E::Bin { op: Op::Add | Op::Sub, .. })) { return V { s: paren(&x, p), ..x }; }
        if ok { return fit(format!("CARDINAL[{}]", x.s), PRIM, t); }
        // (the conversion checks its range)
        if x.ty != 0 && s.is_num(x.ty) && s.words(x.ty) == 1 && self.checked(&x.s) { fit(format!("{}[{}]", s.type_text(t), x.s), PRIM, t) } else { fit(format!("LOOPHOLE[{}, {}]", x.s, s.type_text(t)), PRIM, t) }
    }

    /// A word to be made long: one with no type would have to be long itself.
    fn card(&self, e: &E, p: u8) -> V {
        let x = self.as_int(e, false, p);
        if s_unspec(self.s, x.ty) { fit(format!("LOOPHOLE[{}, CARDINAL]", x.s), PRIM, T_CARD) } else { x }
    }

    fn arith(&self, e: &E, op: Op, num: Num, w: u32, a: &X, b: &X, want: Ty) -> V {
        let s = self.s;
        if w == super::lift::CMP {
            let (n, code) = match num { Num::Signed => ("DCMP", vec![0o275u8]), Num::Real => ("FCOMP", vec![0o370, 0o104]), _ => ("UDCMP", vec![0o276]) };
            let t = if num == Num::Real { "REAL" } else { "LONG UNSPECIFIED" };
            let f = self.op(n, &format!("{t}, {t}"), "INTEGER", &[&code]);
            let one = |e: &X| if num == Num::Real { self.at(e, T_REAL, 1) } else { self.loose(e, 2) };
            return v(format!("{f}[{}, {}]", one(a), one(b)), PRIM, T_INT);
        }
        if num == Num::Real { return self.real(op, a, b); }
        let sign = match op { Op::Add => "+", Op::Sub => "-", Op::Mul => "*", Op::Div => "/", Op::Mod => "MOD", _ => "" };
        let prec = if matches!(op, Op::Add | Op::Sub) { ADD } else { MUL };
        let (ta, tb) = (self.cx.ty(a), self.cx.ty(b));
        // the next value of an enumeration
        if let (1, E::K(k @ (1 | 0xFFFF)), true) = (w, &**b, s.tag(ta) == tc::ENUMERATED && !s.is_bool(ta)) {
            if matches!(op, Op::Add | Op::Sub) { return v(format!("{}[{}]", if (op == Op::Add) == (*k == 1) { "SUCC" } else { "PRED" }, self.at(a, 0, 1)), PRIM, ta); }
        }
        match op {
            Op::Add | Op::Sub => {
                // an address inside what a pointer points to
                if op == Op::Add && (s.referent(want).is_some() || want == 0 && (s.referent(ta).is_some() || s.referent(tb).is_some() || matches!(&**a, E::MulL(..)))) {
                    let x = self.address(e, want, true);
                    if x.addr.is_some() { return self.short_address(e, x); }
                }
                let (pa, pb) = (s.referent(ta).is_some() || matches!(&**a, E::Lp(_)), s.referent(tb).is_some() || matches!(&**b, E::Lp(_)));
                if pa && pb && op == Op::Sub {
                    let (x, y) = (self.at(a, 0, ADD), self.at(b, if ta != 0 { ta } else { 0 }, ADD + 1));
                    // (pointers to different things only as numbers)
                    if w == 2 && y.starts_with("LOOPHOLE[") && ta != tb { let n = |e: &X| format!("LOOPHOLE[{}, LONG CARDINAL]", self.expr(e, 0)); return v(format!("{} - {}", n(a), n(b)), ADD, 0); }
                    return v(format!("{x} - {y}"), ADD, if w == 1 { T_INT } else { 0 });
                }
                if pa || pb && op == Op::Add {
                    let (p, k) = if pa { (a, b) } else { (b, a) };
                    let kt = if w == 1 { self.as_int(k, false, ADD + 1).s } else { self.long(k, ADD + 1) };
                    return v(format!("{} {sign} {kt}", self.at(p, 0, ADD)), ADD, if pa { ta } else { tb });
                }
                // an offset from a base that is a constant
                if op == Op::Add && w == 2 && !s.is_num(want) {
                    for (k, n) in [(a, b), (b, a)] {
                        let (E::KK(k), Some(n)) = (&**k, if n.words() == 1 { Some(n) } else { is_uint(n) }) else { continue };
                        if *k < 0x10000 || *k & 0xFFFF != 0 || matches!(&**n, E::K(_)) { continue; }
                        let base = self.type_op("Base", "LONG BASE POINTER".into());
                        return v(format!("@LOOPHOLE[{}, {base}][LOOPHOLE[{}, {base} RELATIVE POINTER TO UNSPECIFIED]]", num32(*k), self.val(n, 0).s), ADD, 0);
                    }
                }
                if w == 1 && (s.is_char(ta) || s.is_char(tb)) {
                    let (l, r) = (self.at(a, if s.is_char(ta) { ta } else { T_CHAR }, ADD), if s.is_char(tb) { self.at(b, tb, ADD + 1) } else { self.as_int(b, matches!(&**b, E::K(_)), ADD + 1).s });
                    let l = if s.is_char(ta) { l } else { self.as_int(a, false, ADD).s };
                    return v(format!("{l} {sign} {r}"), ADD, if op == Op::Sub && s.is_char(tb) { T_INT } else { T_CHAR });
                }
            }
            // (what NOT of a value is in the code)
            Op::Xor if w == 1 && s.is_bool(ta) && matches!(&**b, E::K(1)) => return v(format!("NOT {}", self.at(a, T_BOOL, NOT)), NOT, T_BOOL),
            Op::And | Op::Or | Op::Xor => {
                let (n, b1, d) = match op { Op::And => ("AND", vec![0o262u8], 0o23u8), Op::Or => ("OR", vec![0o263], 0o24), _ => ("XOR", vec![0o370, 0o22], 0o25) };
                // x MOD 2^k
                if let (Op::And, 1, E::K(k)) = (op, w, &**b) { if (k & (k.wrapping_add(1))) == 0 && *k != 0 && *k != 0xFFFF && s.is_num(ta) && !s.is_signed(ta) { return v(format!("{} MOD {}", self.at(a, 0, MUL), num_text(*k + 1)), MUL, T_CARD); } }
                let _ = &b1;
                if w == 1 { let f = self.inline(&format!("BIT{n}"), "UNSPECIFIED, UNSPECIFIED", "UNSPECIFIED", &[&b1]); return v(format!("{f}[{}, {}]", self.loose(a, 1), self.loose(b, 1)), PRIM, T_UNSPEC); }
                let f = self.inline(&format!("DBIT{n}"), "LONG UNSPECIFIED, LONG UNSPECIFIED", "LONG UNSPECIFIED", &[&[0o370, d]]);
                return v(format!("{f}[{}, {}]", self.loose(a, 2), self.loose(b, 2)), PRIM, 0);
            }
            Op::Shift => {
                if let (1, E::K(k)) = (w, &**b) {
                    let k = *k as i16;
                    if num == Num::Unsigned {
                        let l = if s.is_num(ta) && (k > 0 || !s.is_signed(ta)) { self.at(a, 0, MUL) } else { self.as_int(a, false, MUL).s };
                        let t = if k > 0 && s.is_num(ta) && !s.is_unspec(ta) { ta } else { T_CARD };
                        if k > 0 && k < 15 { return v(format!("{l} * {}", num_text(1 << k)), MUL, t); }
                        if k < 0 && k > -15 { return v(format!("{l} / {}", num_text(1 << -k)), MUL, t); }
                    }

                }
                if let (2, E::K(k)) = (w, &**b) {
                    let k = *k as i16;
                    if s.is_num(ta) && !s.is_signed(ta) && k < 0 && k > -15 { return v(format!("{} / {}", self.long(a, MUL), num_text(1 << -k)), MUL, ta); }
                }
                if w == 1 { let f = self.inline("BITSHIFT", "value: UNSPECIFIED, count: INTEGER", "UNSPECIFIED", &[&[0o173]]); return v(format!("{f}[{}, {}]", self.loose(a, 1), self.as_int(b, true, ANY).s), PRIM, T_UNSPEC); }
                let f = self.inline("DBITSHIFT", "value: LONG UNSPECIFIED, count: INTEGER", "LONG UNSPECIFIED", &[&[0o370, 0o27]]);
                return v(format!("{f}[{}, {}]", self.loose(a, 2), self.as_int(b, true, ANY).s), PRIM, 0);
            }
            Op::Rotate => { let f = self.inline("BITROTATE", "value: UNSPECIFIED, count: INTEGER", "UNSPECIFIED", &[&[0o370, 0o26]]); return v(format!("{f}[{}, {}]", self.loose(a, 1), self.as_int(b, true, ANY).s), PRIM, T_UNSPEC); }
            _ => {}
        }
        // numbers
        if w == 2 {
            let signed = num == Num::Signed;
            let (x, y) = (self.long(a, prec), self.long(b, prec + 1));
            let t = [ta, tb].into_iter().find(|&t| t != 0 && s.is_num(t) && s.words(t) == 2).unwrap_or(0);
            let short = |e: &X| e.words() == 1 || matches!(&**e, E::Lint(_)) || is_uint(e).is_some() || matches!(&**e, E::KK(k) if *k < 0x10000);
            // (one word made long is good for both kinds of division)
            if matches!(op, Op::Div | Op::Mod) && num == Num::Unsigned && !(want != 0 && s.is_num(want) && !s.is_signed(want)) && !self.long_unsigned(a) && !self.long_unsigned(b) && !x.starts_with("LOOPHOLE[") {
                return v(format!("LOOPHOLE[{}, LONG CARDINAL] {sign} {y}", self.expr(a, 0)), prec, t);
            }
            // two short operands make a short sum
            let x = if short(a) && short(b) && !x.starts_with("LONG[") { format!("LONG[{x}]") } else { x };
            let mut r = v(format!("{x} {sign} {y}"), prec, t);
            let _ = signed;
            if t == 0 && s.is_num(want) { r.ty = want; }
            return r;
        }
        let want_num = |t: Ty| t != 0 && s.is_num(t) && s.words(t) == 1;
        let signed = match num { Num::Signed => true, Num::Unsigned => false, _ => want_num(ta) && s.is_signed(ta) || want_num(tb) && s.is_signed(tb) || !want_num(ta) && !want_num(tb) && s.is_num(want) && s.is_signed(want) };
        let mixed = matches!(op, Op::Add | Op::Sub | Op::Mul);
        let side = |e: &X, p: u8| -> V {
            if let E::K(k) = &**e { if let Some(n) = self.number(&[*k]) { return fit(n.s, PRIM, 0); } return fit(if signed { signed_dec(*k, true) } else { num_text(*k) }, if signed && (*k as i16) < 0 { UNARY } else { PRIM }, 0); }
            if mixed { let x = self.val(e, 0); if x.ty != 0 && (s.is_num(x.ty) || s.is_unspec(x.ty)) { return V { s: paren(&x, p), ..x }; } }
            self.as_int(e, signed, p)
        };
        // x + -1 is x - 1
        if let (Op::Add, E::K(k)) = (op, &**b) { if (*k as i16) < 0 && (*k as i16) > -1024 { return v(format!("{} - {}", side(a, ADD).s, -(*k as i16)), ADD, { let t = self.cx.ty(e); if s.is_unspec(t) { T_CARD } else { t } }); } }
        let t = self.cx.ty(e);
        let (l, r) = (side(a, prec), side(b, prec + 1));
        // (seen as a CARDINAL, it no longer goes anywhere)
        let t = if t != 0 && s.is_unspec(t) && [&l, &r].iter().any(|x| x.s.starts_with("LOOPHOLE[")) { 0 } else { t };
        v(format!("{} {sign} {}", l.s, r.s), prec, if t != 0 && s.is_num(t) { t } else if signed { T_INT } else { T_CARD })
    }

    fn real(&self, op: Op, a: &X, b: &X) -> V {
        let (sign, p) = match op { Op::Add => ("+", ADD), Op::Sub => ("-", ADD), Op::Mul => ("*", MUL), _ => ("/", MUL) };
        v(format!("{} {sign} {}", self.at(a, T_REAL, p), self.at(b, T_REAL, p + 1)), p, T_REAL)
    }

    /// `IF a >= 0 THEN a ELSE -a` is ABS[a].
    fn size_of(&self, c: &X, p: &X, q: &X) -> Option<V> {
        let E::Bin { op, num: Num::Signed | Num::AgainS, w, a, b } = &**c else { return None };
        if !matches!(&**b, E::K(0) | E::KK(0)) || a.acts() { return None; }
        let (yes, no) = match op { Op::Ge | Op::Gt => (p, q), Op::Lt | Op::Le => (q, p), _ => return None };
        if yes != a || !matches!(&**no, E::Neg(n) if n == a) { return None; }
        let x = if *w == 1 { self.as_int(a, true, 1).s } else { self.long(a, 1) };
        Some(v(format!("ABS[{x}]"), PRIM, if *w == 1 { T_INT } else { 0 }))
    }

    /// `IF a < b THEN a ELSE b` is MIN[a, b].
    fn least(&self, c: &X, p: &X, q: &X, want: Ty) -> Option<V> {
        let s = self.s;
        let E::Bin { op, num, w, a, b } = &**c else { return None };
        let num = &num.plain();
        let less = match op { Op::Lt | Op::Le => true, Op::Gt | Op::Ge => false, _ => return None };
        let same = if p == a && q == b { true } else if p == b && q == a { false } else { return None };
        if *num == Num::Any { return None; }
        let one = |e: &X| if *num == Num::Real { self.at(e, T_REAL, 1) } else if *w == 1 && !matches!(**e, E::K(_)) && s.is_unspec(self.val(e, 0).ty) {
            // (UNSPECIFIEDs have no order)
            format!("LOOPHOLE[{}, {}]", self.expr(e, 0), s.type_text(if *num == Num::Signed { T_INT } else { T_CARD }))
        } else if *w == 2 && matches!(&**e, E::Tmp { .. }) && self.val(e, 0).ty == 0 { format!("LOOPHOLE[{}, LONG CARDINAL]", self.expr(e, 0)) } else if *w == 1 { self.as_int(e, *num == Num::Signed, 1).s } else {
            // (the first operand says how long they are)
            let y = self.long(e, 1);
            if (e.words() == 1 || matches!(&**e, E::Lint(_)) || is_uint(e).is_some() || matches!(&**e, E::KK(k) if *k < 0x10000)) && !y.starts_with("LONG[") { format!("LONG[{y}]") } else { y }
        };
        let ty = if *num == Num::Real { T_REAL } else if *w == 1 { if *num == Num::Signed { T_INT } else { T_CARD } } else { 0 };
        let _ = want;
        // (of long numbers, the code has the second first)
        let (x, y) = if *w == 2 && *num != Num::Real { (b, a) } else { (a, b) };
        Some(v(format!("{}[{}, {}]", if less == same { "MIN" } else { "MAX" }, one(x), one(y)), PRIM, ty))
    }

    /// A two word number.
    fn long(&self, e: &X, p: u8) -> String {
        let s = self.s;
        if e.words() == 1 { return self.as_int(e, false, p).s; }
        if let E::Lint(a) = &**e { return self.as_int(a, true, p).s; }
        if let Some(a) = is_uint(e) { return self.card(a, p).s; }
        if let E::KK(k) = &**e { return self.number(&[*k as u16, (*k >> 16) as u16]).map_or_else(|| num32(*k), |n| n.s); }
        let x = self.val(e, 0);
        if x.ty == 0 && x.fits || x.ty != 0 && s.is_num(x.ty) { return paren(&x, p); }
        if x.ty == 0 && matches!(&**e, E::Bin { .. } | E::MulL(..) | E::Neg(_)) { return paren(&x, p); }
        format!("LOOPHOLE[{}, LONG CARDINAL]", x.s)
    }

    /// AND or OR of conditions, with two that are the ends of a range as one.
    fn both(&self, e: &E, and: bool) -> V {
        fn list<'a>(e: &'a E, and: bool, out: &mut Vec<&'a X>) {
            let (E::AndIf(a, b) | E::OrIf(a, b)) = e else { return };
            for k in [a, b] { match &**k { E::AndIf(..) if and => list(k, and, out), E::OrIf(..) if !and => list(k, and, out), _ => out.push(k) } }
        }
        let mut l = vec![];
        list(e, and, &mut l);
        let p = if and { AND } else { OR };
        if !and { if let Some((on, ks)) = super::tree::picks(&Rc::new(e.clone())) {
            let k = self.val(&E::Case { on: Some(on), arms: vec![(ks, x(E::K(1)))], other: x(E::K(0)), n: 1 }, T_BOOL);
            return fit(format!("({})", k.s), PRIM, T_BOOL);
        } }
        if let Some(k) = super::tree::decides(&Rc::new(e.clone())) { return fit(format!("({})", self.val(&k, T_BOOL).s), PRIM, T_BOOL); }
        let mut parts: Vec<V> = vec![];
        let mut i = 0;
        while i < l.len() {
            // some of them test one value on the stack
            if !and {
                let mut j = i;
                let mut on: Option<(X, Vec<X>)> = None;
                while let Some((v, ks)) = l.get(j).and_then(|c| super::tree::tests(c)) {
                    match &mut on { None => on = Some((v, ks)), Some((w, all)) if *w == v && super::tree::kept(l[j]) && !super::tree::outside(&x(E::OrIf(l[j - 1].clone(), l[j].clone()))) => all.extend(ks), _ => break }
                    j += 1;
                }
                if let (Some((on, ks)), true) = (on, j > i + 1) {
                    let k = self.val(&E::Case { on: Some(on), arms: vec![(ks, x(E::K(1)))], other: x(E::K(0)), n: 1 }, T_BOOL);
                    parts.push(fit(format!("({})", k.s), PRIM, T_BOOL));
                    i = j;
                    continue;
                }
            }
            let r = l.get(i + 1).and_then(|b| if and { self.range(l[i], b) } else {
                let x = self.range(&not(l[i]), &not(b))?;
                Some(fit(x.s.replacen(" IN [", " NOT IN [", 1).replacen(" IN (", " NOT IN (", 1), REL, T_BOOL))
            });
            i += if r.is_some() { 2 } else { 1 };
            let q = p + !parts.is_empty() as u8;
            parts.push(r.unwrap_or_else(|| { let t = self.at(l[i - 1], T_BOOL, q); fit(if t.starts_with("SIGNAL ") { format!("({t})") } else { t }, PRIM, T_BOOL) }));
        }
        if parts.len() == 1 { return parts.remove(0); }
        let t: Vec<String> = parts.iter().enumerate().map(|(k, v)| paren(v, p + (k > 0) as u8)).collect();
        fit(t.join(if and { " AND " } else { " OR " }), p, T_BOOL)
    }

    /// `x IN [a..b]`
    fn range(&self, p: &X, q: &X) -> Option<V> {
        let s = self.s;
        let (E::Bin { op: o1 @ (Op::Ge | Op::Gt), num, w: 1, a, b: lo }, E::Bin { op: o2, num: n2, w: 1, a: a2, b: hi }) = (&**p, &**q) else { return None };
        let (num, open) = (&num.plain(), if *o1 == Op::Gt { '(' } else { '[' });
        if a != a2 || *num != n2.plain() || a.acts() || !matches!(o2, Op::Le | Op::Lt) { return None; }
        // (it would keep the value for the second test)
        if !n2.again() && matches!(&**a, E::Loc { .. }) { return None; }
        let mut x = self.val(a, 0);
        if s.tag(x.ty) == tc::RECORD { x = self.as_int(a, false, ANY); }
        let t = x.ty;
        if t == 0 || s.is_unspec(t) || s.is_num(t) {
            let signed = *num == Num::Signed;
            let one = |e: &X| self.as_int(e, signed, ANY).s;
            return Some(fit(format!("{} IN {open}{}..{}{}", self.as_int(a, signed, REL + 1).s, one(lo), one(hi), if *o2 == Op::Le { "]" } else { ")" }), REL, T_BOOL));
        }
        Some(fit(format!("{} IN {open}{}..{}{}", paren(&x, REL + 1), self.expr(lo, t), self.expr(hi, t), if *o2 == Op::Le { "]" } else { ")" }), REL, T_BOOL))
    }

    /// Whether a two word number is only good as a LONG CARDINAL.
    fn long_unsigned(&self, e: &X) -> bool {
        match &**e {
            E::KK(k) => *k >= 1 << 31,
            E::Lint(_) => false,
            _ if is_uint(e).is_some() => false,
            E::Bin { op: Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b, .. } => self.long_unsigned(a) || self.long_unsigned(b),
            _ => { let t = self.cx.ty(e); t != 0 && self.s.is_num(t) && !self.s.is_any(t) && !self.s.is_signed(t) }
        }
    }

    /// Whether a two word number is signed, if its text says.
    fn long_sign(&self, e: &X) -> Option<bool> {
        match &**e {
            E::KK(_) => None,
            E::Lint(a) => if self.s.is_nat(self.cx.ty(a)) { None } else { Some(true) },
            _ if is_uint(e).is_some() => is_uint(e).filter(|a| !matches!(&***a, E::K(_)) && !self.s.is_nat(self.cx.ty(a))).map(|_| false),
            E::Bin { op: Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b, .. } => self.long_sign(a).or_else(|| self.long_sign(b)),
            E::Neg(_) => Some(true),
            _ => { let t = self.cx.ty(e); (t != 0 && self.s.is_num(t) && !self.s.is_any(t)).then(|| self.s.is_signed(t)) }
        }
    }

    /// `error = [handle[obsolete]]`, which looks at no more words of the record
    /// than that variant has.
    fn is_variant(&self, sign: &str, w: u32, a: &E, b: &E) -> Option<String> {
        let s = self.s;
        let k: Vec<u16> = match b { E::K(k) if w == 1 => vec![*k], E::KK(k) if w == 2 => vec![*k as u16, (*k >> 16) as u16], _ => return None };
        let E::Mem { p, off, n } = a else { return None };
        if *n != w { return None; }
        let union = |t: Ty| t != 0 && s.tag(t) == tc::RECORD && s.words(t) > w && s.fields(t).iter().any(|f| s.tag(f.ty) == tc::UNION);
        let (name, t) = if matches!(&**p, E::MsgPtr) {
            let m = self.msg.borrow().clone();
            let f = m.iter().find(|f| f.bit == *off as u32 * 16 && union(f.ty))?;
            (self.id(f.sei), f.ty)
        } else {
            if self.cx.place(a, 0).is_some_and(|q| s.words(q.ty) == w && !union(q.ty) && s.tag(q.ty) != tc::UNION) { return None; }
            (w + 1..=16).find_map(|n| {
                let pl = self.cx.place(&E::Mem { p: p.clone(), off: *off, n }, 0).filter(|q| s.words(q.ty) == n && union(q.ty))?;
                Some((self.place_text(&pl)?, pl.ty))
            })?
        };
        let v = self.with_variant(t, w, &|off, n| Some(x(cat_e(k.get(off as usize..(off + n) as usize)?.iter().map(|&k| x(E::K(k))).collect()))))?;
        Some(format!("{name} {sign} {v}"))
    }

    fn relation(&self, op: Op, num: Num, w: u32, a: &X, b: &X) -> V {
        let (s, num) = (self.s, num.plain());
        if let (E::Bin { op: Op::Sub, num: n, w: super::lift::CMP, a: p, b: q }, E::K(0)) = (&**a, &**b) { return self.relation(op, *n, 2, p, q); }
        let sign = match op { Op::Eq => "=", Op::Ne => "#", Op::Lt => "<", Op::Ge => ">=", Op::Gt => ">", _ => "<=" };
        if num == Num::Real { return fit(format!("{} {sign} {}", self.at(a, T_REAL, REL + 1), self.at(b, T_REAL, REL + 1)), REL, T_BOOL); }
        let (mut ta, tb) = (self.cx.ty(a), self.cx.ty(b));
        if let (Op::Eq | Op::Ne, E::K(k @ (0 | 1))) = (op, &**b) {
            if s.is_bool(ta) && *k == 1 { return fit(format!("{} {sign} TRUE", self.at(a, T_BOOL, REL + 1)), REL, T_BOOL); }
            if s.is_bool(ta) { return if (op == Op::Ne) == (*k == 0) { let x = self.val(a, T_BOOL); V { ty: T_BOOL, ..x } } else { fit(format!("NOT {}", self.at(a, T_BOOL, NOT)), NOT, T_BOOL) }; }
        }
        if w == 2 && (s.is_num(ta) || s.is_num(tb) || [ta, tb].iter().all(|&t| t == 0 || s.is_any(t))) {
            let ptr = |e: &X| matches!(&**e, E::Lp(_) | E::Str { .. } | E::PDesc(_) | E::Link(_) | E::SDesc(_));
            if !ptr(a) && !ptr(b) {
                let (mut x, mut y) = (self.long(a, REL + 1), self.long(b, REL + 1));
                if !matches!(op, Op::Eq | Op::Ne) && matches!(num, Num::Signed | Num::Unsigned) {
                    // which of the two orders it is, the types say
                    let g = num == Num::Signed;
                    let (p, q) = (self.long_sign(a), self.long_sign(b));
                    let t = if g { "LONG INTEGER" } else { "LONG CARDINAL" };
                    let seen = |x: &str| format!("LOOPHOLE[{}, {t}]", x);
                    if p == Some(!g) || p.is_none() && q != Some(g) && (g || ta == 0 || s.is_any(ta)) && !matches!(&**a, E::KK(_)) { x = seen(&self.expr(a, 0)); }
                    if q == Some(!g) { y = seen(&self.expr(b, 0)); }
                    // a constant with the sign bit is negative beside a signed number
                    if let (true, E::KK(k)) = (g, &**b) { if (*k as i32) < 0 { y = if *k == 1 << 31 { "FIRST[LONG INTEGER]".into() } else if *k as i32 == -32768 { "FIRST[INTEGER]".into() } else { (*k as i32).to_string() }; } }
                }
                return fit(format!("{x} {sign} {y}"), REL, T_BOOL);
            }
        }
        if let (Op::Lt | Op::Le | Op::Gt | Op::Ge, Some(p), Some(q)) = (op, s.ordered(ta), s.ordered(tb)) {
            if s.words(ta) == w && s.words(tb) == w && if p && q { num == Num::Signed } else { num == Num::Unsigned } && s.same(ta, tb) { return fit(format!("{} {sign} {}", self.at(a, 0, REL + 1), self.at(b, ta, REL + 1)), REL, T_BOOL); }
        }
        if matches!(op, Op::Eq | Op::Ne) {
            if let Some(t) = self.is_variant(sign, w, a, b) { return fit(t, REL, T_BOOL); }
            if ta == 0 { ta = tb; }
            let x = self.val(a, ta);
            if x.ty == 0 && x.addr.is_none() && !x.fits && w == 2 { return fit(format!("{} {sign} {}", self.long(a, REL + 1), self.long(b, REL + 1)), REL, T_BOOL); }
            let t = if x.ty != 0 { x.ty } else { ta };
            // numbers compare whatever their signs
            if let (true, false) = (s.is_num(t) && s.is_num(tb) && s.is_signed(t) != s.is_signed(tb), s.is_nat(t) || s.is_nat(tb)) { return fit(format!("{} {sign} {}", paren(&x, REL + 1), self.as_int(b, s.is_signed(t), REL + 1).s), REL, T_BOOL); }
            if let Some((r, _)) = x.addr {
                let y = self.val(b, 0);
                if y.ty != 0 && s.referent(y.ty).is_some() { return fit(if s.referent(y.ty).is_some_and(|q| s.same(q.0, r)) { format!("{} {sign} {}", x.s, paren(&y, REL + 1)) } else { format!("{} {sign} {}", self.loophole(x, y.ty).s, paren(&y, REL + 1)) }, REL, T_BOOL); }
            }
            if w == 1 && s.is_unspec(tb) && !s.is_num(t) && !s.is_unspec(t) && !matches!(&**b, E::K(_)) && !self.transient(t) { return fit(format!("{} {sign} LOOPHOLE[{}, {}]", paren(&x, REL + 1), self.val(b, 0).s, s.type_text(t)), REL, T_BOOL); }
            let zero = match &**b { E::Lp(k) | E::Lint(k) => matches!(&**k, E::K(0)), k => matches!(k, E::K(0) | E::KK(0)) };
            if (x.s.starts_with("BASE[") || x.addr.is_some()) && zero { return fit(format!("{} {sign} NIL", x.s), REL, T_BOOL); }
            // a record without a name for its type: its one field
            if t != 0 && s.st.se_is_cons(t) { if let ([f], true) = (&s.fields(t)[..], s.tag(t) == tc::RECORD && !matches!(&**b, E::Call(_))) { if !f.name.is_empty() && f.bits == w * 16 && matches!(&**a, E::Loc { .. } | E::Glo { .. } | E::Mem { .. }) { return fit(format!("{}.{} {sign} {}", paren(&x, PRIM), f.name, self.at(b, f.ty, REL + 1)), REL, T_BOOL); } } }
            // (one of variants has no constants)
            if let (true, E::K(_), tc::RECORD) = (w == 1, &**b, s.tag(t)) { if s.fields(t).iter().any(|f| s.tag(f.ty) == tc::UNION) { return fit(format!("{} {sign} {}", self.as_int(a, false, REL + 1).s, self.as_int(b, false, REL + 1).s), REL, T_BOOL); } }
            // (on the left nothing says what type a name or a constructor has)
            let left = if x.s.starts_with('[') && t != 0 { self.typed(a, t, REL + 1) }
                else if matches!(&**a, E::K(_)) && !matches!(&**b, E::K(_)) && !s.is_bool(tb) && tb != 0 && !s.st.se_is_cons(tb) && s.tag(s.range_root(tb)) == tc::ENUMERATED && x.s.bytes().all(|c| c.is_ascii_alphanumeric()) { format!("{}[{}]", s.type_text(tb), x.s) }
                else { paren(&x, REL + 1) };
            return fit(format!("{left} {sign} {}", self.typed(b, t, REL + 1)), REL, T_BOOL);
        }
        // x - lo <= n, unsigned
        if num == Num::Unsigned && w == 1 {
            let (neg, close) = match op { Op::Le => (false, ']'), Op::Lt => (false, ')'), Op::Gt => (true, ']'), _ => (true, ')') };
            let isin = |x: &X, lo: X, hi: X| -> V {
                let mut y = self.val(x, 0);
                if s.tag(y.ty) == tc::RECORD { y = self.as_int(x, false, ANY); }
                let t = y.ty;
                let (lo, hi) = if s.is_num(t) && !matches!(&*hi, E::K(_)) { let g = s.is_signed(t) && !s.is_nat(t); (self.as_int(&lo, g, ANY).s, self.as_int(&hi, g, ANY).s) } else { (self.expr(&lo, t), self.expr(&hi, t)) };
                let r = format!("{} IN [{lo}..{hi}{close}", paren(&y, REL + 1));
                if neg { fit(format!("NOT {r}"), NOT, T_BOOL) } else { fit(r, REL, T_BOOL) }
            };
            if let E::Bin { op: o, a: x0, b: lo, w: 1, .. } = &**a {
                if let E::K(l) = &**lo {
                    let l = match o { Op::Sub => Some(*l), Op::Add => Some(l.wrapping_neg()), _ => None };
                    if let Some(l) = l {
                        let hi = match &**b { E::K(n) => Some(x(E::K(n.wrapping_add(l)))), E::Bin { op: Op::Sub, a: h, b: l2, .. } if matches!(&**l2, E::K(q) if *q == l) => Some(h.clone()), _ => None };
                        if let Some(hi) = hi { return isin(x0, x(E::K(l)), hi); }
                    }
                } else if *o == Op::Sub { if let E::Bin { op: Op::Sub, a: h, b: l2, .. } = &**b { if l2 == lo { return isin(x0, lo.clone(), h.clone()); } } }
            }
            // (a range up to a constant compares with its last value)
            if ta != 0 && matches!(op, Op::Lt | Op::Ge) && matches!(&**b, E::K(1..)) && (s.is_unspec(ta) || s.is_num(ta) && s.is_signed(ta) || !s.is_num(ta) && matches!(s.tag(s.range_root(ta)), tc::BASIC | tc::ENUMERATED)) {
                return fit(format!("LOOPHOLE[{}, CARDINAL] {sign} {}", self.expr(a, 0), self.as_int(b, false, REL + 1).s), REL, T_BOOL);
            }
            if ta != 0 && (s.is_num(ta) && s.is_signed(ta)) { return isin(a, x(E::K(0)), b.clone()); }
            // two natural numbers compare as signed ones
            if ta != 0 && s.is_nat(ta) && match &**b { E::K(k) => *k < 0x8000, _ => tb != 0 && s.is_nat(tb) } { return isin(a, x(E::K(0)), b.clone()); }
            // characters, elements of enumerated types and UNSPECIFIEDs do too
            if ta != 0 && (s.is_unspec(ta) || !s.is_num(ta) && matches!(s.tag(s.range_root(ta)), tc::BASIC | tc::ENUMERATED)) { return isin(a, x(E::K(0)), b.clone()); }
            // a comparison would work out the longer side first
            if ta != 0 && s.is_num(ta) && at_hand(a) && !at_hand(b) { return isin(a, x(E::K(0)), b.clone()); }
        }
        if w == 1 && !s.is_num(ta) && ta != 0 && !s.is_unspec(ta) && matches!(s.tag(s.range_root(ta)), tc::BASIC | tc::ENUMERATED) {
            return fit(format!("{} {sign} {}", self.at(a, 0, REL + 1), self.at(b, ta, REL + 1)), REL, T_BOOL);
        }
        if w == 1 {
            let signed = num == Num::Signed;
            // constants take the other side's kind; a natural number has both
            let (x, y) = (self.as_int(a, signed, REL + 1), self.as_int(b, signed, REL + 1));
            // (UNSPECIFIEDs compare as signed numbers)
            let told = |e: &X, v: &V| if let E::K(k) = &**e { *k >= 0x8000 } else { v.ty != 0 && s.is_num(v.ty) && !s.is_unspec(v.ty) && !s.is_signed(v.ty) && !s.is_nat(v.ty) };
            if num == Num::Unsigned && s.is_unspec(x.ty) && !matches!(&**a, E::K(_)) && !told(a, &x) && !told(b, &y) { return fit(format!("LOOPHOLE[{}, CARDINAL] {sign} {}", self.expr(a, 0), y.s), REL, T_BOOL); }
            return fit(format!("{} {sign} {}", x.s, y.s), REL, T_BOOL);
        }
        let (mut x, y) = (self.long(a, REL + 1), self.long(b, REL + 1));
        let fixed = |e: &X| matches!(&**e, E::KK(_)) || is_uint(e).is_some_and(|a| matches!(&**a, E::K(_)));
        let free = |e: &X, t: Ty| fixed(e) || self.long_sign(e).is_none() && (t == 0 || s.is_any(t) || !s.is_num(t));
        if matches!(num, Num::Signed | Num::Unsigned) && !matches!(op, Op::Eq | Op::Ne) && !fixed(a) && free(a, ta) && free(b, tb) {
            let t = if num == Num::Signed { "LONG INTEGER" } else { "LONG CARDINAL" };
            if !x.starts_with("LOOPHOLE[") { x = format!("LOOPHOLE[{}, {t}]", self.expr(a, 0)); } else if num == Num::Signed { if let Some(p) = x.strip_suffix(", LONG CARDINAL]") { x = format!("{p}, {t}]"); } }
        }
        fit(format!("{x} {sign} {y}"), REL, T_BOOL)
    }

    /// `@place`, for an address.
    fn address(&self, e: &E, want: Ty, sum: bool) -> V {
        let mut x = self.address_of(e, want, sum);
        if let (true, Some(a)) = (self.global(e), &mut x.addr) { a.1 = true; }
        x
    }
    /// A short address of a global variable, where Mesa's `@` gives a long one.
    fn global(&self, e: &E) -> bool {
        self.cx.u.long_globals && match e { E::GA { long, .. } => !long, E::Bin { op: Op::Add, w: 1, a, b, .. } => self.global(a) || self.global(b), _ => false }
    }
    fn short_address(&self, e: &E, x: V) -> V {
        if !self.global(e) { return x; }
        let f = self.half(true);
        v(format!("{f}[{}]", x.s), PRIM, T_UNSPEC)
    }
    /// Words of a frame in a module without symbols, as a variable or a part of one.
    fn word(&self, lvl: Option<u32>, wd: u32) -> (String, u32, u32, bool) {
        let (pre, set) = match lvl {
            None => ("g".to_string(), self.globs.borrow()),
            Some(l) if l == self.depth.get() => (if self.cx.sym.is_some() { "w" } else { "v" }.into(), self.frame.borrow()),
            Some(l) => { let p = if l < self.depth.get() { "caught".to_string() } else { "outer".repeat((l - self.depth.get()) as usize) }; return (format!("{p}{wd}"), 0, 0, true) }
        };
        match set.iter().find(|w| w.0 <= wd && wd < w.0 + w.1) { Some(&(a, k, one)) => (format!("{pre}{a}"), wd - a, k, one), None => (format!("{pre}{wd}"), 0, 1, true) }
    }
    /// Whether a word of this frame has no name in the symbols, and one is made up.
    fn unnamed(&self, lvl: u32, wd: u32) -> bool { self.cx.sym.is_some() && lvl == self.depth.get() && self.frame.borrow().iter().any(|w| w.0 <= wd && wd < w.0 + w.1) }
    fn word_value(&self, lvl: Option<u32>, wd: u32, n: u32) -> V {
        let (name, at, k, one) = self.word(lvl, wd);
        if at == 0 && (k == n || k == 0) && (one || n > 2) { return v(name, PRIM, 0); }
        if n == 1 { return v(format!("{name}[{at}]"), PRIM, 0); }
        v(format!("LOOPHOLE[@{name}[{at}], POINTER TO {}]^", raw_type(n)), PRIM, 0)
    }
    fn word_address(&self, lvl: Option<u32>, wd: u32) -> V {
        let (name, at, k, one) = self.word(lvl, wd);
        if at == 0 && (one || k == 0) || at == 0 && k > 1 { v(format!("@{name}"), UNARY, 0) } else { v(format!("@{name}[{at}]"), UNARY, 0) }
    }

    fn address_of(&self, e: &E, want: Ty, sum: bool) -> V {
        if self.cx.sym.is_none() { match e { E::LA { lvl, wd, .. } => return self.word_address(Some(*lvl), *wd), E::GA { wd, .. } => return self.word_address(None, *wd), _ => {} } }
        let s = self.s;
        let p = Rc::new(e.clone());
        let long = matches!(e, E::GA { long: true, .. }) || e.words() == 2;
        let (r, _) = s.referent(want).unwrap_or((0, false));
        let known = r != 0 && !s.is_unspec(r) && s.words(r) > 0;
        let mut tries: Vec<(u32, Ty)> = vec![];
        if known { tries.push((s.words(r), r)); if s.is_string_body(r) { tries.push((2, r)); } }
        // the variable at the address
        if let E::LA { v: id, wd, .. } = e { if *id != 0 { let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(*id)); if a.wd == *wd && a.bd == 0 && !known { let t = s.st.id_type(*id); return V { s: format!("@{}", self.id(*id)), p: UNARY, ty: 0, addr: Some((t, false)), fits: false }; } } }
        if let E::GA { wd, .. } = e { if !known { if let Some(g) = self.cx.globals.iter().find(|g| g.bit == wd * 16) { return V { s: format!("@{}", self.id(g.sei)), p: UNARY, ty: 0, addr: Some((g.ty, long)), fits: false }; } } }
        // a relative pointer with its base
        if let E::Bin { op: Op::Add, a: b, b: r, .. } = e {
            let r = is_uint(r).unwrap_or(r);
            if s.is_rel(self.cx.ty(r)) && !matches!(&**r, E::K(_)) {
                if let Some((t, _)) = s.referent(s.range_root(s.st.rel_offset_type(s.range_root(self.cx.ty(r))))) {
                    return V { s: format!("@{}[{}]", paren(&self.base(b, r), PRIM), self.expr(r, 0)), p: UNARY, ty: 0, addr: Some((t, long)), fits: false };
                }
            }
        }
        for n in [1, 2, 3, 4, 5, 6, 7, 8] { tries.push((n, 0)); }
        for (n, t) in tries {
            let m = mem(p.clone(), 0, n);
            let Some(pl) = self.cx.place(&m, t) else { continue };
            if sum && pl.sel.is_empty() { continue; }
            if matches!(pl.sel.last(), Some(Sel::Base | Sel::Length)) { continue; }
            if matches!(pl.sel.last(), Some(Sel::Index(..))) && s.bits(pl.ty) < 16 { continue; }
            // (nor what is packed, even if it fills whole words)
            if let Some(Sel::Index(..)) = pl.sel.last() {
                let mut q = pl.clone();
                q.sel.pop();
                let u = self.step_type(&q).map_or(0, |t| s.under(t));
                if u != 0 && match s.st.cons_tag(u) { tc::ARRAY => s.st.arr_packed(u), tc::SEQUENCE => s.st.seq_packed(u), _ => false } { continue; }
            }
            let mut pl = pl;
            // the tag at the start of a variant record: the record
            if t == 0 && matches!(pl.sel.last(), Some(Sel::Field(_))) {
                let mut q = pl.clone();
                let Some(Sel::Field(f)) = q.sel.pop() else { continue };
                if !matches!(q.sel.last(), Some(Sel::Variant(_))) && !(q.sel.is_empty() && !matches!(q.root, Root::Var(_))) { if let Some(r) = self.step_type(&q) { if s.union_of(r).is_some_and(|u| s.id(s.st.union_tag_sei(u)) == f) { q.ty = r; pl = q; } } }
            }
            let Some(x) = self.place_text(&pl) else { continue };
            // (a tag's address is READONLY)
            if want != 0 && !s.read_only(want) { if let Some(Sel::Field(f)) = pl.sel.last() {
                let mut q = pl.clone();
                q.sel.pop();
                if let Some(un) = self.step_type(&q).and_then(|r| s.union_of(r)).filter(|&u| s.id(s.st.union_tag_sei(u)) == *f) {
                    if let Some(g) = self.step_type(&q).and_then(|r| s.fields(r).into_iter().find(|g| s.under(g.ty) == un && !g.name.is_empty())) { q.sel.push(Sel::Field(g.name)); q.ty = g.ty; if let (true, Some(x)) = (known == false, self.place_text(&q)) { return V { s: format!("@{x}"), p: UNARY, ty: 0, addr: Some((T_UNSPEC, long)), fits: true }; } }
                    return fit(format!("LOOPHOLE[@{x}, {}]", s.type_text(want)), PRIM, want);
                }
                if self.step_type(&q).and_then(|r| self.seq_tag(r)).is_some_and(|g| g == *f) { return fit(format!("LOOPHOLE[@{x}, {}]", s.type_text(want)), PRIM, want); }
            } }
            // (an element that is something else: its index would be checked)
            if let (Some(Sel::Index(..)), Some((r, true)), true) = (pl.sel.last(), s.referent(want), self.cx.u.bounds.get()) {
                if let E::Bin { op: Op::Add, a: b, b: k, .. } = &*p {
                    if let (E::K(k), false, 2) = (&**k, s.same(r, pl.ty) || s.is_unspec(r), b.words()) { return fit(format!("LOOPHOLE[{} + {k}, {}]", self.at(b, 0, ADD), s.type_text(want)), PRIM, want); }
                }
            }
            return V { s: format!("@{x}"), p: UNARY, ty: 0, addr: Some((pl.ty, long)), fits: false };
        }
        match e {
            E::LA { v: 0, wd, lvl } if self.unnamed(*lvl, *wd) => self.word_address(Some(*lvl), *wd),
            E::LA { v: 0, wd, lvl } => { self.bad(format!("the address of frame word {wd}")); v(format!("@w{lvl}{wd}"), UNARY, 0) }
            E::LA { v: id, wd, .. } => { let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(*id)); if wd - a.wd > s.st.id_info(*id).div_ceil(16) { self.bad(format!("the address of frame word {wd}")); } v(format!("@{} + {}", self.id(*id), wd - a.wd), ADD, 0) }
            E::GA { wd, .. } => { match self.cx.globals.iter().rev().find(|g| g.bit <= wd * 16) { Some(g) => v(format!("@{} + {}", self.id(g.sei), wd - g.bit / 16), ADD, 0), None => {
                // (a C program's words before its variables)
                if self.globs.borrow().is_empty() { let n = self.cx.globals.first().map_or(wd + 1, |g| g.bit / 16); self.globs.replace(vec![(0, n, n == 1)]); }
                self.word_address(None, *wd)
            } } }
            _ => v("", PRIM, 0),
        }
    }

    // ------------------------------------------------------ storage

    fn storage(&self, e: &E, want: Ty) -> V {
        let (inner, bits) = match e { E::Bits { e, pos, size } => (&**e, Some((*pos, *size))), e => (e, None) };
        if self.cx.sym.is_none() {
            match e {
                E::Loc { lvl, wd, n, .. } => return self.word_value(Some(*lvl), *wd, *n),
                E::Glo { wd, n } => return self.word_value(None, *wd, *n),
                E::Mem { p, off, n } if matches!(&**p, E::MsgPtr) => return v(if *n == 1 { format!("message[{off}]") } else { format!("LOOPHOLE[@message[{off}], POINTER TO {}]^", raw_type(*n)) }, PRIM, 0),
                _ => {}
            }
        }
        // a table at a fixed place, `PrincOps.ESCTrapTable[240B]`
        if let (E::Mem { p, off, n }, None) = (inner, bits) {
            let at = match &**p {
                E::K(t) if *off > 0 => Some((*t, *off as u32)),
                E::Bin { op: Op::Add, w: 1, a, b, .. } => match (&**a, &**b) { (E::K(t), E::K(i)) => Some((*t, *i as u32 + *off as u32)), _ => None },
                _ => None,
            };
            if let Some((t, i)) = at.filter(|a| a.1 % n == 0) {
                if let Some((c, of)) = self.s.table_at(t, *n) { return v(format!("{}[{}]", self.s.qualified(c), num((i / n) as u16)), PRIM, of); }
            }
        }
        if let E::Mem { p, off, n } = inner {
            if matches!(&**p, E::MsgPtr) && self.cx.sym.is_some() {
                let at = off * 16 + bits.map_or(0, |b| b.0);
                let nb = bits.map_or(n * 16, |b| b.1);
                let m = self.msg.borrow().clone();
                for f in m.iter() {
                    if f.bit <= at && at + nb <= f.bit + f.bits.max(16) {
                        if f.bit == at && nb == f.bits { return v(self.id(f.sei), PRIM, f.ty); }
                        if let Some((sel, ty)) = self.cx.inside(f.ty, (at - f.bit) as i64, nb, &[], want) { if let Some(t) = self.place_text(&Place { root: Root::Var(f.sei), sel, ty }) { return v(t, PRIM, ty); } }
                    }
                }
                if let ([f], 1) = (&m[..], *n) { if f.bits <= 16 { return v(self.id(f.sei), PRIM, f.ty); } }
                // words of an argument that its type has no name for
                if let Some(f) = m.iter().find(|f| bits.is_none() && f.bit % 16 == 0 && f.bits % 16 == 0 && f.bit <= at && at + nb <= f.bit + f.bits) {
                    let e = format!("LOOPHOLE[{}, {}]", self.id(f.sei), self.words_type(f.bits / 16));
                    let i = (at - f.bit) / 16;
                    if *n == 1 && f.bits > 32 { return v(format!("{e}[{i}]"), PRIM, T_UNSPEC); }
                    if f.bits <= 32 && *n == 1 { return v(format!("{}[{}]", self.half(i == 0), self.id(f.sei)), PRIM, T_UNSPEC); }
                }
                self.bad(format!("a signal's arguments: {off} {n} of {}", m.iter().map(|f| f.name.clone()).collect::<Vec<_>>().join(" ")));
                return v("message", PRIM, 0);
            }
        }
        if let E::Loc { lvl, wd, n, v: 0 } = inner {
            // a word no variable has
            if self.unnamed(*lvl, *wd) {
                let w = self.word_value(Some(*lvl), *wd, *n);
                return match bits { Some(b) => self.raw(inner, Some(b), want), None => w };
            }
            if bits.is_none() { self.bad(format!("frame word {wd} ({n}) of level {lvl}")); return v(format!("w{lvl}{wd}"), PRIM, 0); }
        }
        if let Some(p) = self.cx.place(e, want) { if let Some(t) = self.place_value(&p) { return v(t, PRIM, p.ty); } }
        self.raw(inner, bits, want)
    }
    /// Storage that has no name of its own, through a pointer to words.
    fn raw(&self, inner: &E, bits: Option<(u32, u32)>, want: Ty) -> V {
        let s = self.s;
        // two words of which only the parts have names
        // through a pointer to what is wanted
        let n = inner.words();
        // a half of a long number
        if (n, bits) == (1, None) {
            for low in [true, false] {
                let whole = match inner {
                    E::Loc { lvl, wd, v, .. } if low || *wd > 0 => E::Loc { lvl: *lvl, wd: wd - !low as u32, n: 2, v: *v },
                    E::Glo { wd, .. } if low || *wd > 0 => E::Glo { wd: wd - !low as u32, n: 2 },
                    E::Mem { p, off, .. } if low || *off > 0 => E::Mem { p: p.clone(), off: off - !low as u32, n: 2 },
                    _ => continue,
                };
                let Some(p) = self.cx.place(&whole, 0) else { continue };
                if s.words(p.ty) != 2 || s.tag(p.ty) != tc::LONG { continue; }
                if let Some(t) = self.place_value(&p) { return v(format!("{}[{t}]", self.half(low)), PRIM, T_UNSPEC); }
            }
        }
        let (target, tty) = match bits {
            Some((pos, size)) => {
                (self.bits_type(pos, size), T_CARD)
            }
            None if want != 0 && s.words(want) == n && !self.transient(want) => (s.type_text(want), want),
            None => (raw_type(n), if n == 1 { T_UNSPEC } else { 0 }),
        };
        let tail = if bits.is_some() { ".f" } else { "^" };
        match inner {
            E::Mem { p, off, .. } => {
                let l = p.words() == 2;
                let b = self.val(p, 0);
                // an offset, and then the base that is a constant
                let based = match &**p {
                    E::Bin { op: Op::Add, w: 2, a, b, .. } if a.words() == 1 && matches!(&**b, E::KK(k) if *k >= 0x10000 && *k & 0xFFFF == 0) => {
                        let base = self.type_op("Base", "LONG BASE POINTER".into());
                        let E::KK(k) = &**b else { unreachable!() };
                        Some(format!("LOOPHOLE[{}, {base}][LOOPHOLE[{}, {base} RELATIVE POINTER TO ", num32(*k), self.val(a, 0).s))
                    }
                    _ => None,
                };
                // a field that far into a record, so that the code is the same
                let small = !(bits.is_some() || tty == 0 || tty == T_UNSPEC || s.bits(tty) >= 16);
                if *off > 0 && off + n < 4096 {
                    let name: String = target.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()).map(|w| { let mut c = w.chars(); let h = c.next().unwrap(); let t: String = c.collect(); format!("{}{}", h.to_uppercase(), if t.chars().all(|c| c.is_uppercase()) { t.to_lowercase() } else { t }) }).collect();
                    let t = self.type_op(&format!("At{off}{name}"), if small { format!("MACHINE DEPENDENT RECORD [a(0): ARRAY [0..{off}) OF CARDINAL, f({off}:0..15): {target}]") } else { format!("RECORD [a: ARRAY [0..{off}) OF CARDINAL, f: {target}]") });
                    if let Some(p) = &based { return v(format!("{p}{t}]].f{}", if bits.is_some() { ".f" } else { "" }), PRIM, tty); }
                    return v(format!("LOOPHOLE[{}, {}POINTER TO {t}].f{}", b.s, if l { "LONG " } else { "" }, if bits.is_some() { ".f" } else { "" }), PRIM, tty);
                }
                if let (Some(p), 0) = (&based, *off) { return v(format!("{p}{target}]]{}", if bits.is_some() { ".f" } else { "" }), PRIM, tty); }
                let b = if *off == 0 { b.s } else if b.ty != 0 && s.referent(b.ty).is_some() { format!("{} + {off}", paren(&b, ADD)) } else { format!("LOOPHOLE[{}, {}CARDINAL] + {off}", b.s, if l { "LONG " } else { "" }) };
                v(format!("LOOPHOLE[{b}, {}POINTER TO {target}]{tail}", if l { "LONG " } else { "" }), PRIM, tty)
            }
            E::Loc { .. } | E::Glo { .. } => {
                let a = match inner { E::Loc { lvl, wd, v, .. } => self.address(&E::LA { lvl: *lvl, wd: *wd, v: *v }, 0, false), E::Glo { wd, .. } => self.address(&E::GA { wd: *wd, long: false }, 0, false), _ => unreachable!() };
                let l = self.cx.u.long_globals && matches!(inner, E::Glo { .. });
                v(format!("LOOPHOLE[{}, {}POINTER TO {target}]{tail}", a.s, if l { "LONG " } else { "" }), PRIM, tty)
            }
            E::Elem { .. } => { let (p, d) = field_of(inner); self.val(&Rc::new(E::Inst { code: vec![0o151], args: vec![p, d], n: 1 }), want) }
            E::Byte { p, i, off } => {
                let t = self.type_op("Bytes", "PACKED ARRAY CARDINAL OF [0..377B]".into());
                let l = p.words() == 2;
                let ix = match (&**i, off) { (E::K(k), o) => num(k.wrapping_add(*o as u16)), (_, 0) => self.as_int(i, false, ANY).s, (_, o) => format!("{} + {o}", self.as_int(i, false, ADD).s) };
                let q = self.val(p, 0);
                v(format!("LOOPHOLE[{}, {}POINTER TO {t}][{ix}]", q.s, if l { "LONG " } else { "" }), PRIM, T_CARD)
            }
            _ => {
                if bits.is_some() { return v(format!("LOOPHOLE[{}, {target}].f", self.val(inner, 0).s), PRIM, T_CARD); }
                self.bad("a value's part"); v("NULL", PRIM, 0)
            }
        }
    }

    /// The base of a relative pointer.
    fn base(&self, b: &X, r: &X) -> V {
        let bt = self.val(b, 0);
        if self.s.is_base(bt.ty) && !matches!(**b, E::Bin { .. }) || self.cx.ty(b) == 0 && bt.ty == 0 && !matches!(**b, E::Bin { .. }) { return bt; }
        let t = self.s.st.rel_base_type(self.s.range_root(self.cx.ty(r)));
        let t = if self.s.words(t) == b.words() { self.s.type_text(t) } else { format!("{}BASE POINTER", if b.words() == 2 { "LONG " } else { "" }) };
        v(format!("LOOPHOLE[{}, {t}]", bt.s), PRIM, 0)
    }
    /// A place as text; None when a step can't be written.
    fn place_text(&self, p: &Place) -> Option<String> { self.place_of(p, false) }
    /// A place whose value is wanted, and not its address.
    fn place_value(&self, p: &Place) -> Option<String> { self.place_of(p, true) }
    fn place_of(&self, p: &Place, value: bool) -> Option<String> {
        let s = self.s;
        let mut fresh = true; // the pointer itself, before `^` or `.`
        let mut ptr_long = None;
        let (mut t, mut ty) = match &p.root {
            Root::Var(id) => (self.id(*id), var_type(s, *id)),
            Root::Ptr(x) => {
                let q = self.val(x, 0);
                let (r, l) = s.referent(s.bare(q.ty)).or_else(|| s.referent(s.bare(self.cx.ty(x))))?;
                ptr_long = Some(l || x.words() == 2);
                (paren(&q, PRIM), r)
            }
            Root::Rel(b, r) => {
                let bt = self.base(b, r);
                let rt = self.cx.ty(r);
                let rr = s.referent(s.range_root(s.st.rel_offset_type(s.range_root(rt))))?;
                fresh = false;
                (format!("{}[{}]", paren(&bt, PRIM), self.expr(r, 0)), rr.0)
            }
            Root::Desc(d) => { let q = self.val(d, 0); let a = s.descriptor(q.ty)?; fresh = false; (paren(&q, PRIM), a.0) }
            Root::Val(x) => { let q = self.val(x, 0); if q.ty == 0 { return None; } fresh = false; (paren(&q, PRIM), q.ty) }
        };
        let is_ptr = matches!(p.root, Root::Ptr(_));
        if !is_ptr { fresh = false; }
        // (a literal takes no index)
        if t.starts_with('"') && matches!(p.sel.first(), Some(Sel::Field(_))) { t = format!("({t})"); }
        else if t.starts_with('"') { t = format!("LOOPHOLE[{t}, {}]", if ptr_long == Some(true) { "LONG STRING" } else { "STRING" }); }
        if is_ptr && p.sel.is_empty() { return Some(format!("{t}^")); }
        for (nth, sel) in p.sel.iter().enumerate() {
            match sel {
                Sel::Field(n) => {
                    let f = s.fields(ty).into_iter().find(|f| f.name == *n);
                    if let Some(f) = &f { s.share(f.sei); }
                    let nt = match f { Some(f) => f.ty, None => self.special(ty, n).unwrap_or(0) };
                    ty = nt;
                    if n.is_empty() { continue; }
                    t = format!("{t}.{n}");
                }
                Sel::Index(e, k) => {
                    let u = s.under(ty);
                    if u == 0 { return None; }
                    let (it, ct) = match s.st.cons_tag(u) {
                        tc::ARRAY => (s.st.arr_index_type(u), s.st.arr_component_type(u)),
                        tc::SEQUENCE => (s.st.id_type(s.st.seq_tag_sei(u)), s.st.seq_component_type(u)),
                        tc::RECORD if s.is_string_body(u) => (T_CARD, T_CHAR),
                        _ => return None,
                    };
                    let ix = match e {
                        None => self.konst(it, (*k as u16).wrapping_sub(s.origin(it))),
                        Some(e) if s.origin(it) != 0 || s.origin(self.cx.ty(e)) != 0 || self.cx.off(e) => {
                            let y = lin(Op::Add, Num::Any, 1, self.cx.un(e), x(E::K(*k as u16)));
                            let y = self.val(&y, 0);
                            // (a record with one number in it is that number)
                            let one = |t: Ty| s.tag(t) == tc::RECORD && matches!(&s.fields(t)[..], [f] if f.bits == 16 && s.is_num(f.ty));
                            if y.ty == 0 || s.is_num(it) && (s.is_num(y.ty) || one(y.ty)) || s.assignable(s.range_root(it), y.ty) { y.s } else { format!("LOOPHOLE[{}, {}]", y.s, s.type_text(s.range_root(it))) }
                        }
                        Some(e) if *k == 0 => self.index(e, it),
                        Some(e) => { if s.tag(s.range_root(it)) == tc::ENUMERATED {
                                match *k {
                                    1 | -1 if s.assignable(s.range_root(it), self.cx.ty(e)) && s.tag(s.range_root(self.cx.ty(e))) == tc::ENUMERATED => format!("{}[{}]", if *k > 0 { "SUCC" } else { "PRED" }, self.at(e, it, 1)),
                                    k => format!("LOOPHOLE[{} {} {}, {}]", self.as_int(e, false, ADD).s, if k > 0 { '+' } else { '-' }, k.abs(), s.type_text(it)),
                                }
                            } else { let b = if s.is_num(it) { self.as_num(e, ADD) } else { self.at(e, it, ADD) }; if *k > 0 { format!("{b} + {k}") } else { format!("{b} - {}", -k) } } }
                    };
                    t = format!("{t}[{ix}]");
                    ty = ct;
                }
                Sel::Variant(c) => {
                    let known = self.cx.variants.borrow().iter().rev().find(|v| v.0 == t && v.2 == *c && !v.1.is_empty()).map(|v| v.1.clone());
                    // (every field of an OVERLAID part is there without a test)
                    let bare = || {
                        let Some(Sel::Field(n)) = p.sel.get(nth + 1) else { return false };
                        let Some(un) = s.fields(ty).into_iter().rfind(|f| s.tag(f.ty) == tc::UNION).map(|f| s.under(f.ty)) else { return false };
                        let arms = s.ids(s.st.union_case_ctx(un));
                        s.st.union_overlaid(un) && arms.contains(c) && !n.is_empty() && { let k = s.st.union_case_ctx(un); in_arms(s, k, n) == 1 && s.abroad(*c, |t, i| in_arms(t, t.st.id_ctx(i), n)).unwrap_or(1) == 1 }
                    };
                    if let Some(n) = known { t = n; }
                    else if bare() { ty = *c; continue; }
                    else if s.st.id_info(*c) != 0 && s.under(ty) == s.under(*c) {}
                    else {
                        // seen as the variant through a pointer
                        let ct = s.type_text(*c);
                        // a variant of a record that has no name
                        let ct = match ct.find(" RECORD [") { Some(_) => { let (n, r) = ct.split_once(' ').unwrap_or(("", &ct)); format!("{n} {}", self.type_op(&format!("Overlay{c}"), r.to_string())) } None => ct };
                        // a relative pointer to the variant
                        if let (0, Root::Rel(b, r)) = (nth, &p.root) {
                            let rt = s.range_root(self.cx.ty(r));
                            if r.words() == 1 {
                                t = format!("{}[LOOPHOLE[{}, {} RELATIVE POINTER TO {ct}]]", paren(&self.base(b, r), PRIM), self.expr(r, 0), s.type_text(s.st.rel_base_type(rt)));
                                ty = *c;
                                continue;
                            }
                        }
                        // one word can be seen as the variant itself
                        if value && !fresh && (s.words(ty) == 1 || s.words(ty) == 2 && s.words(*c) == 2 && matches!(p.root, Root::Var(_))) && matches!(p.sel.get(nth + 1), Some(Sel::Field(_))) {
                            t = format!("LOOPHOLE[{t}, {ct}]");
                            ty = *c;
                            continue;
                        }
                        if !fresh && matches!(p.root, Root::Val(_)) && ptr_long.is_none() { return None; }
                        let global = |id: SEIndex| self.cx.u.long_globals && s.st.ctx_level(s.st.id_ctx(id)) == 1;
                        let long = ptr_long == Some(true) || match p.root { Root::Rel(..) | Root::Desc(_) => true, Root::Var(id) => global(id), _ => false };
                        t = format!("LOOPHOLE[{}{t}, {}POINTER TO {ct}]", if fresh { "" } else { "@" }, if long { "LONG " } else { "" });
                        ptr_long = Some(long);
                        fresh = true;
                        ty = *c;
                        continue;
                    }
                    ty = *c;
                }
                // (what a pointer goes to must be said here)
                Sel::Base => { t = format!("BASE[{t}{}]", if fresh { "^" } else { "" }); ty = 0; }
                Sel::Length => { t = format!("LENGTH[{t}{}]", if fresh { "^" } else { "" }); ty = T_CARD; }
            }
            fresh = false;
        }
        Some(if fresh && !p.sel.is_empty() { format!("{t}^") } else { t })
    }
    /// The tag of a variant part or a sequence, by name.
    fn special(&self, t: Ty, n: &str) -> Option<Ty> {
        let s = self.s;
        if let Some(u) = s.union_of(t) { let tag = s.st.union_tag_sei(u); if s.id(tag) == n { return Some(s.st.id_type(tag)); } }
        for f in s.fields(t) { if s.tag(f.ty) == tc::SEQUENCE { let tag = s.st.seq_tag_sei(s.under(f.ty)); if s.id(tag) == n { return Some(s.st.id_type(tag)); } } }
        None
    }
    fn as_num(&self, e: &E, p: u8) -> String { let x = self.val(e, 0); if x.ty != 0 && (self.s.is_num(x.ty) || self.s.is_unspec(x.ty)) { paren(&x, p) } else { self.as_int(e, false, p).s } }
    fn index(&self, e: &E, it: Ty) -> String {
        // (a word lengthened to be added to a long pointer)
        if let E::Cat(v) = e { if let [a, z] = &v[..] { if a.words() == 1 && matches!(**z, E::K(0)) { return self.index(a, it); } } }
        if let E::Lint(a) = e { if a.words() == 1 { return self.index(a, it); } }
        if self.s.is_num(it) { self.as_num(e, ANY) } else { self.expr(e, it) }
    }

    /// The destination of an assignment: text and type.
    /// A word seen as a record with a field `f` at some of its bits.
    fn bits_type(&self, pos: u32, size: u32) -> String {
        let mut f = vec![];
        if pos > 0 { f.push(format!("a(0:0..{}): {}", pos - 1, nbits(pos))); }
        f.push(format!("f(0:{pos}..{}): {}", pos + size - 1, nbits(size)));
        if pos + size < 16 { f.push(format!("z(0:{}..15): {}", pos + size, nbits(16 - pos - size))); }
        self.type_op(&format!("Bits{pos}To{}", pos + size - 1), format!("MACHINE DEPENDENT RECORD [{}]", f.join(", ")))
    }
    /// The name of the length of the sequence a record ends in.
    fn seq_tag(&self, t: Ty) -> Option<String> {
        let s = self.s;
        let q = s.fields(t).last().filter(|f| s.tag(f.ty) == tc::SEQUENCE).map(|f| s.under(f.ty))?;
        s.st.seq_controlled(q).then(|| s.id(s.st.seq_tag_sei(q)))
    }
    fn part_of(&self, t: &X, off: u32, target: &str) -> String {
        let E::Tmp { id, .. } = &**t else { unreachable!() };
        let a = format!("@{}", self.tmp(*id));
        let a = if off == 0 { a } else { format!("LOOPHOLE[{a}, CARDINAL] + {off}") };
        format!("LOOPHOLE[{a}, POINTER TO {target}")
    }
    pub fn dest(&self, d: &E) -> (String, Ty) {
        let (t, ty) = self.dest1(d);
        // a half of a long number
        for part in ["low", "high"] {
            if !t.contains("Half[") { break; }
            if let Some(q) = t.strip_prefix(&self.half(part == "low")).and_then(|q| q.strip_prefix('[')).and_then(|q| q.strip_suffix(']')) { return (format!("LOOPHOLE[{q}, {}].{part}", self.long_words()), ty); }
        }
        (t, ty)
    }
    /// Whether this is the tag of a variant record or the length of a sequence.
    fn is_tag(&self, d: &E) -> bool {
        let Some(mut p) = self.cx.place(d, 0) else { return false };
        if p.sel.is_empty() && self.s.mode(p.ty) == xm::PORT { return true; }
        let Some(Sel::Field(n)) = p.sel.pop() else { return false };
        if self.step_type(&p).is_some_and(|t| self.s.fields(t).iter().any(|f| f.name == n && self.s.st.id_immutable(f.sei))) { return true; }
        self.step_type(&p).is_some_and(|t| self.s.union_of(t).is_some_and(|u| self.s.id(self.s.st.union_tag_sei(u)) == n) || self.seq_tag(t).is_some_and(|g| g == n))
    }
    fn dest1(&self, d: &E) -> (String, Ty) {
        match d {
            E::Tmp { id, .. } => { let x = self.val(d, 0); (self.tmp(*id), x.ty) }
            // a part of a temporary, by its address
            E::Sub { e, off, n } if matches!(&**e, E::Tmp { .. }) => {
                if let Some(p) = self.cx.place(d, 0).filter(|_| !self.is_tag(d)) { if let Some(t) = self.place_text(&p) { return (t, p.ty); } }
                (self.part_of(e, *off, &format!("{}]^", raw_type(*n))), if *n == 1 { T_UNSPEC } else { 0 })
            }
            E::Bits { e, pos, size } if tmp_part(e).is_some() && (self.cx.place(d, 0).is_none() || self.is_tag(d)) => {
                let (t, off) = tmp_part(e).unwrap();
                (self.part_of(&t, off, &format!("{}].f", self.bits_type(*pos, *size))), T_CARD)
            }
            _ => {
                let x = self.storage(d, 0);
                // storage a READONLY pointer goes to
                {
                    let (inner, bits) = match d { E::Bits { e, pos, size } => (&**e, Some((*pos, *size))), e => (e, None) };
                    if let E::Mem { p, .. } = inner {
                        let ro = p.any(&mut |e| self.s.read_only(self.cx.ty(e)) && matches!(e, E::Loc { .. } | E::Glo { .. } | E::Tmp { .. } | E::Mem { .. }) || matches!(&**p, E::Link(_)) && self.s.read_only(self.cx.ty(p)));
                        if ro { let y = self.raw(inner, bits, 0); return (y.s, y.ty); }
                    }
                }
                // nor can the tag of a variant record
                if self.is_tag(d) {
                    let (inner, bits) = match d { E::Bits { e, pos, size } => (&**e, Some((*pos, *size))), e => (e, None) };
                    let y = self.raw(inner, bits, 0);
                    return (y.s, y.ty);
                }
                // nor a condition variable or a lock
                if x.ty != 0 && [T_CONDITION, T_LOCK].iter().any(|&t| self.s.under(t) == self.s.under(x.ty)) { let y = self.raw(d, None, 0); return (y.s, y.ty); }
                // nor a record with one of them in it
                if self.s.tag(x.ty) == tc::RECORD && !self.s.st.rec_assignable(self.s.under(x.ty)) && matches!(d, E::Mem { .. } | E::Loc { .. } | E::Glo { .. }) { let y = self.raw(d, None, 0); return (y.s, y.ty); }
                // a string's maximum can't be assigned to
                if let (true, E::Loc { n: 1, .. } | E::Glo { n: 1, .. }) = (x.s.ends_with(".maxlength"), d) { return (format!("LOOPHOLE[@{}, {}POINTER TO CARDINAL]^", x.s, if self.cx.u.long_globals && matches!(d, E::Glo { .. }) { "LONG " } else { "" }), T_CARD); }
                if let (true, E::Mem { p, off, n: 1 }) = (x.s.ends_with(".maxlength"), d) {
                    let q = self.val(p, 0);
                    return (format!("LOOPHOLE[{} + {off}, {}POINTER TO CARDINAL]^", paren(&q, ADD), if p.words() == 2 { "LONG " } else { "" }), T_CARD);
                }
                // BASE and LENGTH are assigned to in this form
                for (w, f) in [("BASE[", "BASE"), ("LENGTH[", "LENGTH")] { if let Some(t) = x.s.strip_prefix(w).and_then(|t| t.strip_suffix(']')) { return (format!("{t}.{f}"), x.ty); } }
                (x.s, x.ty)
            }
        }
    }

    // ------------------------------------------------------ constructors

    fn cat(&self, e: &E, parts: &[X], want: Ty) -> V {
        let s = self.s;
        // (a procedure whose words came together only after the lifting)
        if parts.len() == 2 { if let d @ E::PDesc(_) = &*super::lift::desc(self.cx.u, x(e.clone())) { return self.val(&x(d.clone()), want); } }
        if want != 0 { if let Some(n) = self.words(&x(e.clone())).and_then(|w| self.named(want, &w)) { return fit(n, PRIM, want); } }
        if let Some(a) = parts.first().filter(|_| is_uint(e).is_some()) {
            if s.is_num(want) && s.words(want) == 2 { let mut x = self.card(a, ANY); x.fits = true; return x; }
            if want == 0 || !matches!(s.tag(want), tc::RECORD | tc::ARRAY) {
                let x = fit(format!("LONG[{}]", self.as_int(a, false, ANY).s), PRIM, 0);
                return if want != 0 && s.under(want) != 0 && s.words(want) == 2 { self.loophole(x, want) } else { x };
            }
        }
        if let Some((at, long)) = s.descriptor(want) {
            let k = if long { 2 } else { 1 };
            let (b, n) = (sub_e(Rc::new(e.clone()), 0, k), sub_e(Rc::new(e.clone()), k, 1));
            let card = { let u = s.under(at); if u != 0 && s.st.cons_tag(u) == tc::ARRAY { s.st.cardinality(s.st.arr_index_type(u)) } else { 0 } };
            // the whole of an array variable
            if let E::K(c) = &n {
                let a = self.address(match &b { E::Lp(q) => q, b => b }, 0, false);
                if let Some((t, _)) = a.addr {
                    let u = s.under(t);
                    let all = u != 0 && s.st.cons_tag(u) == tc::ARRAY && s.st.cardinality(s.st.arr_index_type(u)) == *c as u32 && *c != 0;
                    if s.same(t, at) && card == *c as u32 && card != 0 || all && s.alike(t, at) { return fit(format!("DESCRIPTOR[{}]", &a.s[1..]), PRIM, want); }
                }
            }
            // (nothing goes through the address of an enumeration)
            let whole = |t: Ty| { let u = s.under(t); u != 0 && s.st.cons_tag(u) == tc::ENUMERATED };
            let bt = { let x = self.val(&b, 0); if x.ty == 0 && x.addr.is_none() || x.addr.as_ref().is_some_and(|a| whole(a.0)) { format!("LOOPHOLE[{}, {}POINTER]", x.s, if long { "LONG " } else { "" }) } else { x.s } };
            return fit(format!("DESCRIPTOR[{bt}, {}]", self.as_int(&n, false, ANY).s), PRIM, want);
        }
        if want != 0 && s.words(want) == e.words() && parts.iter().any(|p| matches!(&**p, E::Row { t: 0 | NO_TYPE, .. })) {
            let (mut at, mut st) = (0, vec![]);
            for p in parts { if let E::Row { t: 0 | NO_TYPE, st: q, .. } = &**p { st.extend(q.iter().map(|k| (at + k.0, k.1, k.2.clone()))); } else { st.push((at, p.words() * 16, p.clone())); } at += p.words() * 16; }
            if let Some(t) = self.split_constants(want, st).and_then(|st| self.fields_value(want, &st, 0)) { return fit(t, PRIM, want); }
        }
        if want != 0 && s.words(want) == e.words() {
            if let Some(t) = self.construct(want, &|off, n| Some(Rc::new(sub_e(Rc::new(e.clone()), off, n)))) { return fit(t, PRIM, want); }
        }
        // side by side on the stack is what a record is
        let n = e.words();
        if n > 2 && parts.iter().all(|p| matches!(&**p, E::K(_) | E::KK(_))) {
            let t = self.type_op(&format!("Words{n}"), format!("ARRAY [0..{n}) OF UNSPECIFIED"));
            let ks: Vec<String> = parts.iter().flat_map(|p| match &**p { E::K(k) => vec![*k], E::KK(k) => vec![*k as u16, (*k >> 16) as u16], _ => vec![] }).map(num_text).collect();
            return v(format!("{t}[{}]", ks.join(", ")), PRIM, 0);
        }
        let names: Vec<String> = parts.iter().map(|p| raw_type(p.words())).collect();
        if n > 12 && self.cx.sym.is_none() {
            let t = self.type_op(&format!("Record{}", parts.iter().map(|p| p.words().to_string()).collect::<Vec<_>>().join("")), format!("RECORD [{}]", names.join(", ")));
            return v(format!("{t}[{}]", parts.iter().map(|p| self.loose(p, p.words())).collect::<Vec<_>>().join(", ")), PRIM, 0);
        }
        let f = self.op(&format!("Pack{}", parts.iter().map(|p| p.words().to_string()).collect::<Vec<_>>().join("")), &names.join(", "), &raw_type(n), &[]);
        let args: Vec<String> = parts.iter().map(|p| { let x = self.val(p, 0); if p.words() == 1 && (x.ty == 0 || s.assignable(T_UNSPEC, x.ty)) { x.s } else { format!("LOOPHOLE[{}, {}]", x.s, raw_type(p.words())) } }).collect();
        if n > 12 { self.bad("a value of more than 12 words"); }
        v(format!("{f}[{}]", args.join(", ")), PRIM, if n == 1 { T_UNSPEC } else { 0 })
    }

    /// `[a, b]` for a record or array whose words `part` gives.
    fn construct(&self, t: Ty, part: &dyn Fn(u32, u32) -> Option<X>) -> Option<String> {
        let s = self.s;
        let u = s.under(t);
        if u == 0 { return None; }
        match s.st.cons_tag(u) {
            tc::RECORD if !s.is_string_body(t) => {
                // one variant: a record of the whole type
                if s.st.rec_linked(u) && s.st.rec_link_type(u) != t { return self.construct(s.st.rec_link_type(u), part); }
                let fs = s.fields(t);
                if fs.iter().any(|f| s.tag(f.ty) == tc::UNION) { return if s.enough(t) { self.with_variant(t, s.words(t), part) } else { None }; }
                if fs.is_empty() || !s.complete(t) { return None; }
                let mut out = vec![];
                for f in &fs {
                    if f.bit % 16 != 0 || f.bits % 16 != 0 {
                        // fields packed in a word of constants
                        let w = part(f.bit / 16, (f.bit % 16 + f.bits).div_ceil(16))?;
                        let E::K(k) = &*w else { return None };
                        out.push(self.const_bits(f.ty, &[*k], f.bit % 16, f.bits)?);
                        continue;
                    }
                    if matches!(s.tag(f.ty), tc::UNION | tc::SEQUENCE) { return None; }
                    out.push(match part(f.bit / 16, f.bits / 16) { Some(x) if matches!(&*x, E::K(_) | E::KK(_)) && [T_LOCK, T_CONDITION].iter().any(|&t| s.under(f.ty) == s.under(t)) => String::new(), Some(x) => self.given(&x, f.ty), None => String::new() });
                }
                if fs.iter().any(|f| f.name == "LOCK") && fs.iter().all(|f| !f.name.is_empty()) { return Some(format!("[{}]", fs.iter().zip(&out).filter(|x| !x.1.is_empty() || self.must_say(x.0)).map(|(f, o)| format!("{}: {o}", f.name)).collect::<Vec<_>>().join(", "))); }
                Some(format!("[{}]", out.join(", ").replace(", ,", ",,")))
            }
            tc::ARRAY => {
                let n = s.st.cardinality(s.st.arr_index_type(u));
                let c = s.st.arr_component_type(u);
                let eb = s.st.bits_per_element(c, s.st.arr_packed(u));
                if n == 0 || n > 256 || eb % 16 != 0 { return None; }
                let v: Option<Vec<String>> = (0..n).map(|i| part(i * eb / 16, eb / 16).map(|x| self.at(&x, c, 1))).collect();
                Some(format!("[{}]", v?.join(", ")))
            }
            _ => None,
        }
    }

    /// The same for a record with a variant part: its fields named, and the
    /// variant's after its tag.
    fn with_variant(&self, t: Ty, size: u32, part: &dyn Fn(u32, u32) -> Option<X>) -> Option<String> {
        let s = self.s;
        let mut st: Vec<(u32, u32, X)> = vec![];
        let get = |bit: u32, bits: u32| -> Option<X> {
            if bit % 16 == 0 && bits % 16 == 0 { return part(bit / 16, bits / 16); }
            if bit % 16 + bits > 16 { return None; }
            let E::K(k) = &*part(bit / 16, 1)? else { return None };
            Some(x(E::K((*k >> (16 - bit % 16 - bits)) & ((1u32 << bits) - 1) as u16)))
        };
        for f in s.fields(t) {
            if s.tag(f.ty) != tc::UNION { if f.bits > 0 { st.push((f.bit, f.bits, get(f.bit, f.bits)?)); } continue; }
            let un = s.under(f.ty);
            if !s.st.union_controlled(un) { return None; }
            let tag = s.st.union_tag_sei(un);
            let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
            let (tb, tn) = (a.wd * 16 + a.bd, s.st.id_info(tag));
            let k = get(tb, tn)?;
            let E::K(kv) = &*k else { return None };
            let c = s.case_for(un, *kv as u32)?;
            if !s.enough(c) && !s.only_tag(c, tb + tn) { return None; }
            st.push((tb, tn, k));
            for g in s.vars(s.st.rec_field_ctx(s.under(c))) { if g.bits > 0 && g.bit != tb { if matches!(s.tag(g.ty), tc::UNION | tc::SEQUENCE) { return None; } st.push((g.bit, g.bits, get(g.bit, g.bits)?)); } }
        }
        // bits that no field accounts for
        for w in 0..size {
            let mut seen = 0u16;
            for f in &st { for b in 0..16 { let at = w * 16 + b; if f.0 <= at && at < f.0 + f.1 { seen |= 0x8000 >> b; } } }
            if seen == 0xFFFF { continue; }
            match &*part(w, 1)? { E::K(k) if k & !seen == 0 => {} _ => return None }
        }
        self.fields_value(t, &st, 0)
    }

    /// `T ← [...]` of zone.NEW, from its stores.
    fn new_value(&self, t: Ty, sets: &[X]) -> Option<String> {
        let s = self.s;
        let mut st: Vec<(u32, u32, X)> = vec![]; // bit, bits, value
        for x in sets {
            let E::Set(d, val) = &**x else { return None };
            let (m, b) = match &**d { E::Bits { e, pos, size } => (e, Some((*pos, *size))), _ => (d, None) };
            let E::Mem { off, n, .. } = &**m else { return None };
            st.push(match b { Some((p, z)) => (off * 16 + p, z, val.clone()), None => (off * 16, n * 16, val.clone()) });
        }
        let nb = s.words(t) * 16;
        if let [(0, b, val)] = &st[..] { if *b == nb { return Some(self.expr(val, t)); } }
        if self.all_defaults(t, &st) { return Some(String::new()); }
        if self.left_out(t, &st) { return None; }
        self.fields_value(t, &st, 0).or_else(|| self.split_constants(t, st).and_then(|st| self.fields_value(t, &st, 0)))
    }
    /// A new object where its pointer's type doesn't tell what it is, as the
    /// record type that its first values fit.
    fn made(&self, z: &str, words: Option<u32>, sets: &[X], catch: &str) -> Option<V> {
        if sets.len() < 2 { return None; }
        let s = self.s;
        let mut found: Option<(Ty, String)> = None;
        for t in s.records(words?) {
            if found.as_ref().is_some_and(|f| s.under(f.0) == s.under(t)) || !s.enough(t) || !self.fits_new(t, sets) { continue; }
            let Some(v) = self.new_value(t, sets).filter(|v| !["LOOPHOLE[", ": NULL", ": ]", ": ,"].iter().any(|n| v.contains(n))) else { continue };
            match &found { Some(f) if f.1 != v => return None, Some(_) => {} None => found = Some((t, v)) }
        }
        let (t, v) = found?;
        let init = if v.is_empty() { v } else { format!(" ← {v}") };
        Some(V { s: format!("{z}.NEW[{}{init}{catch}]", s.type_text(t)), p: PRIM, ty: s.pointer_to(t, true), addr: None, fits: false })
    }
    /// Whether these values, stored one by one, can be said as one of type `t`.
    pub fn fits_value(&self, t: Ty, st: &[(u32, u32, X)], loose: bool) -> bool {
        if self.left_out(t, st) || self.all_defaults(t, st) { return false; }
        let was = self.trouble.take();
        let r = self.fields_value(t, st, 0).or_else(|| self.split_constants(t, st.to_vec()).and_then(|st| self.fields_value(t, &st, 0)));
        self.trouble.replace(was).is_empty() && r.is_some_and(|r| loose || ![": NULL", ": ]", ": ,"].iter().any(|n| r.contains(n)))
    }
    /// The same for what a new object of type `t` gets.
    pub fn fits_new(&self, t: Ty, sets: &[X]) -> bool {
        let was = self.trouble.take();
        let r = self.new_value(t, sets);
        self.trouble.replace(was).is_empty() && r.is_some()
    }
    /// Whether a field that must have a value has none among these.
    pub fn left_out(&self, t: Ty, st: &[(u32, u32, X)]) -> bool {
        self.s.tag(t) == tc::RECORD && self.s.fields(t).iter().any(|f| self.s.tag(f.ty) != tc::UNION && self.must(f) && !st.iter().any(|x| x.0 < f.bit + f.bits && f.bit < x.0 + x.1))
    }
    /// Whether these are just the values a record's type gives its fields.
    fn all_defaults(&self, t: Ty, st: &[(u32, u32, X)]) -> bool {
        let s = self.s;
        if s.tag(t) != tc::RECORD || !st.iter().all(|x| matches!(&*x.2, E::K(_) | E::KK(_) | E::Code { i: None, .. } | E::All(..))) { return false; }
        let has = |a: u32, b: u32| st.iter().any(|x| x.0 < b && a < x.0 + x.1);
        let mut n = 0;
        for f in s.fields(t) {
            let d = s.default_known(f.sei);
            if s.tag(f.ty) == tc::UNION { return false; }
            let set = has(f.bit, f.bit + f.bits);
            if [T_LOCK, T_CONDITION].iter().any(|&t| s.under(f.ty) == s.under(t)) { continue; }
            // (what the fields' types say isn't compared)
            if d.is_empty() || d.starts_with(" ← NULL") { if set && s.type_default_known(f.ty).is_empty() { return false; } continue; }
            if !set { return false; }
            n += 1;
            // the values that can be compared
            if let Some(x) = st.iter().find(|x| x.0 == f.bit && x.1 == f.bits) { let v = self.given(&x.2, f.ty); if !v.contains('[') && !d.contains('[') && !same_default(&v, &d) && v.chars().all(|c| c.is_ascii_digit()) == d[" ← ".len()..].chars().all(|c| c.is_ascii_digit()) { return false; } }
        }
        n > 3
    }
    /// Constants that fill several fields, as one for each.
    /// Whether one of these stores is of a sequence, or of a length in part of a word.
    pub fn in_sequence(&self, t: Ty, st: &[(u32, u32, X)]) -> bool { self.s.fields(t).last().is_some_and(|f| self.s.tag(f.ty) == tc::SEQUENCE && st.iter().any(|x| x.0 + x.1 > f.bit && (x.0 % 16 != 0 || x.1 != 16))) }
    pub fn split_constants(&self, t: Ty, st: Vec<(u32, u32, X)>) -> Option<Vec<(u32, u32, X)>> { self.split_parts(t, st, false) }
    /// The variant part of a record `t`, where these stores are all of it: its
    /// name and value.
    pub fn variant_part(&self, t: Ty, st: &[(u32, u32, X)]) -> Option<(String, String)> {
        let s = self.s;
        let f = s.fields(t).into_iter().rfind(|f| s.tag(f.ty) == tc::UNION && !f.name.is_empty())?;
        let st = self.split_parts(f.ty, st.to_vec(), true)?;
        if st.iter().any(|x| x.0 < f.bit) { return None; }
        let (text, n) = self.variant_value(f.ty, &st, 0, f.bit)??;
        (n == st.len()).then_some((f.name, text))
    }
    /// (`t` is the type of a variant part if `part`.)
    fn split_parts(&self, t: Ty, st: Vec<(u32, u32, X)>, part: bool) -> Option<Vec<(u32, u32, X)>> {
        let s = self.s;
        // the fields, down to those that some store has
        fn leaves(s: &Sym, t: Ty, one: Ty, base: u32, st: &[(u32, u32, X)], out: &mut Vec<(u32, u32)>) -> Option<()> {
            let bits = s.bits(t);
            if st.iter().any(|x| x.0 == base && (x.1 == bits || x.1 == s.words(t) * 16) && !matches!(&*x.2, E::K(_) | E::KK(_))) { out.push((base, bits)); return Some(()); }
            { let u = s.under(t); if s.tag(t) == tc::RECORD && s.st.rec_linked(u) && s.st.rec_link_type(u) != t { return leaves(s, s.st.rec_link_type(u), t, base, st, out); } }
            if base == 0 && s.is_string_body(t) && st.len() == 2 && st[1].0 == 16 { out.extend([(0, 16), (16, 16)]); return Some(()); }
            if s.tag(t) != tc::RECORD || s.is_string_body(t) || !s.enough(t) { out.push((base, bits)); return Some(()); }
            for f in s.fields(t) {
                if s.tag(f.ty) != tc::UNION { if s.tag(f.ty) == tc::RECORD && f.bits == s.bits(f.ty) { leaves(s, f.ty, 0, base + f.bit, st, out)?; } else { out.push((base + f.bit, f.bits)); } continue; }
                arm(s, f.ty, one, base, st, out)?;
            }
            Some(())
        }
        // those of the variant that the stores choose
        fn arm(s: &Sym, t: Ty, one: Ty, base: u32, st: &[(u32, u32, X)], out: &mut Vec<(u32, u32)>) -> Option<()> {
            let un = s.under(t);
            let (tb, c) = if s.st.union_controlled(un) {
                let tag = s.st.union_tag_sei(un);
                let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                let (tb, tn) = (base + a.wd * 16 + a.bd, s.st.id_info(tag));
                out.push((tb, tn));
                let k = st.iter().find_map(|x| part_of(x, tb, tn))?;
                (Some(tb), s.case_for(un, k as u32)?)
            } else { (None, s.case_of(un, one)?) };
            if !s.enough(c) && !tb.is_some_and(|tb| s.only_tag(c, tb + s.st.id_info(s.st.union_tag_sei(un)) - base)) { return None; }
            for g in s.vars(s.st.rec_field_ctx(s.under(c))) {
                if g.bits == 0 || Some(base + g.bit) == tb { continue; }
                match s.tag(g.ty) {
                    tc::RECORD if g.bits == s.bits(g.ty) => leaves(s, g.ty, 0, base + g.bit, st, out)?,
                    tc::UNION if st.iter().any(|x| x.0 + x.1 > base + g.bit) => arm(s, g.ty, 0, base, st, out)?,
                    tc::UNION => {}
                    tc::SEQUENCE => return None,
                    _ => out.push((base + g.bit, g.bits)),
                }
            }
            Some(())
        }
        // `n` bits at bit `at`, from a constant that has them
        fn part_of(x: &(u32, u32, X), at: u32, n: u32) -> Option<u16> {
            if at < x.0 || at + n > x.0 + x.1 || n > 16 { return None; }
            let w = match &*x.2 { E::K(k) if x.1 <= 16 => (*k as u32, x.1), E::KK(k) if x.1 == 32 => { let hi = (at - x.0) / 16; if (at - x.0) % 16 + n > 16 { return None; } let k = if hi == 0 { *k & 0xFFFF } else { *k >> 16 }; return Some(((k >> (16 - (at - x.0) % 16 - n)) & ((1u32 << n) - 1)) as u16); } _ => return None };
            Some(((w.0 >> (w.1 - (at - x.0) - n)) & ((1u32 << n) - 1)) as u16)
        }
        // values side by side go to a field each, unless one field has them all
        let split = |k: &(u32, u32, X)| -> Vec<(u32, u32, X)> { if let E::Cat(v) = &*k.2 { let mut at = k.0; v.iter().map(|e| { let r = (at, e.words() * 16, e.clone()); at += r.1; r }).collect() } else { vec![k.clone()] } };
        let mut fs = vec![];
        (if part { arm } else { leaves })(s, t, 0, 0, &st.iter().flat_map(split).collect::<Vec<_>>(), &mut fs)?;
        let st: Vec<(u32, u32, X)> = st.iter().flat_map(|k| if fs.contains(&(k.0, k.1)) { vec![k.clone()] } else { split(k) }).collect();
        let mut out = vec![];
        for x0 in &st {
            // a BOOLEAN over several fields: the ones before its own are 0
            if matches!(&*x0.2, E::Bin { op, .. } if op.is_rel()) || matches!(&*x0.2, E::Not(_) | E::AndIf(..) | E::OrIf(..)) {
                let mine: Vec<(u32, u32)> = fs.iter().filter(|f| f.0 >= x0.0 && f.0 + f.1 <= x0.0 + x0.1).copied().collect();
                if let [zeros @ .., (at, 1)] = &mine[..] { if at + 1 == x0.0 + x0.1 && mine.iter().map(|f| f.1).sum::<u32>() == x0.1 {
                    out.extend(zeros.iter().map(|f| (f.0, f.1, x(E::K(0)))));
                    out.push((*at, 1, x0.2.clone()));
                    continue;
                } }
            }
            if !matches!(&*x0.2, E::K(_) | E::KK(_)) || fs.contains(&(x0.0, x0.1)) { out.push(x0.clone()); continue; }
            let mut left = match &*x0.2 { E::K(k) => *k as u32, E::KK(k) => *k, _ => 0 };
            for &(b, n) in &fs {
                if b < x0.0 || b + n > x0.0 + x0.1 { continue; }
                if n == 32 { if let E::KK(k) = &*x0.2 { out.push((b, n, x(E::KK(*k)))); left = 0; } continue; }
                let k = part_of(x0, b, n)?;
                out.push((b, n, x(E::K(k))));
                let up = if x0.1 == 32 { ((b - x0.0) / 16) * 16 + 16 - (b - x0.0) % 16 - n } else { x0.1 - (b - x0.0) - n };
                left &= !((k as u32) << up);
            }
            if left != 0 { return None; }
        }
        out.sort_by_key(|x| x.0);
        Some(out)
    }
    /// The value of a field, which can have another width than its type.
    fn field_value(&self, t: Ty, st: &[(u32, u32, X)], lo: u32, bits: u32) -> Option<String> {
        if let [(b, n, val)] = st { if *b == lo && *n == bits { return Some(self.given(val, t)); } }
        self.fields_value(t, st, lo)
    }
    pub fn fields_value(&self, t: Ty, st: &[(u32, u32, X)], base: u32) -> Option<String> {
        let s = self.s;
        if let [(b, n, val)] = st { if *b == base && (*n == s.bits(t) || *n == s.words(t) * 16 || (s.bits(t)..=16).contains(n)) { return Some(self.given(val, t)); } }
        let u = s.under(t);
        if u != 0 && s.st.cons_tag(u) == tc::ARRAY {
            // elements closer than a word
            let c = s.st.arr_component_type(u);
            let eb = s.st.bits_per_element(c, s.st.arr_packed(u));
            if eb > 0 && eb < 16 {
                let n = s.st.cardinality(s.st.arr_index_type(u));
                if st.len() as u32 != n || !st.iter().enumerate().all(|(i, f)| f.0 == base + i as u32 * eb && f.1 == eb) { return None; }
                return Some(format!("[{}]", st.iter().map(|f| self.given(&f.2, c)).collect::<Vec<_>>().join(", ")));
            }
            return self.construct(t, &|off, n| {
                let (lo, hi) = (base + off * 16, base + (off + n) * 16);
                if let Some(w) = st.iter().find(|x| x.0 <= lo && hi <= x.0 + x.1) { return Some(Rc::new(sub_e(w.2.clone(), lo / 16 - w.0 / 16, n))); }
                // an element that is a record or an array of its own
                // (the end of one and the start of the next can be stored together)
                let mut part: Vec<(u32, u32, X)> = vec![];
                for x in st.iter().filter(|x| x.0 < hi && lo < x.0 + x.1) {
                    if x.0 >= lo && x.0 + x.1 <= hi { part.push((x.0 - lo, x.1, x.2.clone())); continue; }
                    if x.0 % 16 != 0 || x.1 % 16 != 0 || x.2.acts() { return None; }
                    let (from, to) = (x.0.max(lo), hi.min(x.0 + x.1));
                    part.push((from - lo, to - from, Rc::new(sub_e(x.2.clone(), (from - x.0) / 16, (to - from) / 16))));
                }
                let part = s.unpad(c, part);
                // (a record can have fields without a value, and a variant shorter than others)
                if part.iter().map(|x| x.1).sum::<u32>() != hi - lo && (part.is_empty() || s.tag(c) != tc::RECORD || !self.fits_value(c, &part, true)) { return None; }
                Some(Rc::new(E::Row { t: c, st: part, n }))
            });
        }
        // `s^ ← [length: 0, maxlength: n, text:]`
        if let ([(b0, 16, len), (b1, 16, max)], true) = (st, s.is_string_body(t)) { if *b0 == base && *b1 == base + 16 { return Some(format!("[length: {}, maxlength: {}, text:]", self.at(len, T_CARD, 1), self.at(max, T_CARD, 1))); } }
        if u == 0 || s.st.cons_tag(u) != tc::RECORD || s.is_string_body(t) || !s.enough(t) { return None; }
        // one variant: a record of the whole type, its tag among the values
        if s.st.rec_linked(u) && s.st.rec_link_type(u) != t {
            let was = self.one.replace(t);
            let v = self.fields_value(s.st.rec_link_type(u), st, base);
            self.one.set(was);
            return v;
        }
        let mut out: Vec<String> = vec![];
        let mut used = 0;
        for f in s.fields(t) {
            let lo = base + f.bit;
            let hi = lo + f.bits;
            if let tc::UNION = s.tag(f.ty) {
                let Some((val, n)) = self.variant_value(f.ty, st, base, lo)? else { continue };
                used += n;
                out.push(if f.name.is_empty() { val } else { format!("{}: {val}", f.name) });
                continue;
            }
            let part: Vec<(u32, u32, X)> = st.iter().filter(|x| x.0 >= lo && x.0 + x.1 <= hi).cloned().collect();
            if part.is_empty() {
                if [T_LOCK, T_CONDITION].iter().any(|&t| s.under(f.ty) == s.under(t)) || f.name.is_empty() { continue; }
                // (left out, a field gets its default)
                if self.has_default(&f) { if st.iter().any(|x| x.0 < hi && lo < x.0 + x.1) { continue; } if !s.field_voidable(&f) { return None; } }
                out.push(format!("{}: {}", f.name, if self.has_default(&f) { "NULL" } else { "" }));
                continue;
            }
            used += part.len();
            if [T_LOCK, T_CONDITION].iter().any(|&t| s.under(f.ty) == s.under(t)) && part.iter().all(|p| matches!(&*p.2, E::K(_) | E::KK(_))) { continue; }
            let val = self.field_value(f.ty, &part, lo, f.bits)?;
            if f.name.is_empty() { return None; }
            out.push(format!("{}: {val}", f.name));
        }
        // a store that covers several fields
        if used != st.len() {
            let words: Vec<(u32, u32, X)> = st.to_vec();
            return self.construct(t, &|off, n| words.iter().find(|x| x.0 <= base + off * 16 && base + (off + n) * 16 <= x.0 + x.1).map(|w| Rc::new(sub_e(w.2.clone(), off + base / 16 - w.0 / 16, n))));
        }
        Some(format!("[{}]", out.join(", ")))
    }

    /// The variant part of a record: which it is, then the variant's own
    /// fields.  And how many of the stores that takes.
    fn variant_value(&self, t: Ty, st: &[(u32, u32, X)], base: u32, lo: u32) -> Option<Option<(String, usize)>> {
        let s = self.s;
        let un = s.under(t);
        let here: Vec<(u32, u32, X)> = st.iter().filter(|x| x.0 >= lo).cloned().collect();
        if here.is_empty() { return Some(None); }
        // the tag's bit; with no tag the type tells the variant
        let (tb, c) = if s.st.union_controlled(un) {
            let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(s.st.union_tag_sei(un)));
            let tb = base + a.wd * 16 + a.bd;
            let tag = here.iter().find(|x| x.0 == tb && x.1 == s.st.id_info(s.st.union_tag_sei(un)))?;
            let E::K(k) = &*tag.2 else { return None };
            (Some(tb), s.case_for(un, *k as u32)?)
        } else { (None, s.case_of(un, self.one.get())?) };
        let r = s.under(c);
        let mut fv = vec![];
        let mut used = tb.is_some() as usize;
        for g in s.vars(s.st.rec_field_ctx(r)) {
            if s.tag(g.ty) == tc::UNION {
                let inner: Vec<_> = here.iter().filter(|x| Some(x.0) != tb).cloned().collect();
                match self.variant_value(g.ty, &inner, base, base + g.bit)? {
                    Some((v, n)) => { used += n; fv.push(if g.name.is_empty() { v } else { format!("{}: {v}", g.name) }); }
                    None => fv.push(format!("{}: ", g.name)),
                }
                continue;
            }
            let part: Vec<_> = here.iter().filter(|x| x.0 >= base + g.bit && x.0 + x.1 <= base + g.bit + g.bits && Some(x.0) != tb).cloned().collect();
            if part.is_empty() { if s.default_known(g.sei).is_empty() && s.type_default_known(g.ty).is_empty() && Some(base + g.bit) != tb { fv.push(format!("{}: ", g.name)); } continue; }
            used += part.len();
            // bits left over
            if g.name.is_empty() && part.iter().all(|p| matches!(&*p.2, E::K(0))) { continue; }
            fv.push(format!("{}: {}", g.name, self.field_value(g.ty, &part, base + g.bit, g.bits)?));
        }
        Some(Some((format!("{}[{}]", s.id(c), fv.join(", ")), used)))
    }

    // ------------------------------------------------------ calls

    /// Whether `x`, written `text`, is the default `d` of a parameter or a
    /// result, or the same constant.
    pub fn is_default(&self, x: &X, text: &str, sei: SEIndex, d: &str) -> bool {
        same_default(text, d) || self.words(x).is_some_and(|v| self.s.default_words(sei).is_some_and(|w| w == v))
    }
    /// The words of a constant.
    fn words(&self, x: &X) -> Option<Vec<u16>> {
        Some(match &**x {
            E::K(k) => vec![*k],
            E::KK(k) => vec![*k as u16, (*k >> 16) as u16],
            E::All(x, n) => { let w = self.words(x)?; w.iter().copied().cycle().take(w.len() * *n as usize).collect() }
            E::Cat(v) => { let v: Option<Vec<Vec<u16>>> = v.iter().map(|x| self.words(x)).collect(); v?.concat() }
            E::Code { wd, i: None, n } if !self.cx.u.hole(*wd, *n) => (0..*n).map(|k| super::lift::word(&self.cx.u.code, (wd + k) as usize)).collect::<Option<Vec<u16>>>()?,
            _ => return None,
        })
    }

    /// Without symbols the parts of what one call returns, passed on one after
    /// the other, are the call: written once for each it would be several.
    fn joined(&self, v: &[X]) -> Vec<X> {
        if self.cx.sym.is_some() { return v.to_vec(); }
        let mut out: Vec<X> = vec![];
        let mut i = 0;
        while i < v.len() {
            let (mut at, mut k) = (0, i);
            if let E::Sub { e: all, off: 0, .. } = &*v[i] {
                if all.any(&mut |e| matches!(e, E::Call(_))) {
                    while let Some(E::Sub { e, off, n }) = v.get(k).map(|a| &**a) { if e != all || *off != at { break; } at += n; k += 1; }
                    if at == all.words() { out.push(all.clone()); i = k; continue; }
                }
            }
            out.push(v[i].clone());
            i += 1;
        }
        out
    }

    fn args(&self, t: Ty, args: &[X]) -> String {
        let s = self.s;
        let args = &self.joined(args)[..];
        let fs = s.args(t, false).unwrap_or_default();
        let mut out: Vec<String> = vec![];
        // words that were taken one by one, as the parameters' values
        let ws: Vec<u32> = fs.iter().map(|f| s.words(f.ty)).collect();
        let again: Vec<X>;
        let args = if !fs.is_empty() && !ws.contains(&0) && args.iter().map(|a| a.words()).ne(ws.iter().copied()) && args.iter().map(|a| a.words()).sum::<u32>() == ws.iter().sum::<u32>() {
            let all = x(cat_e(args.to_vec()));
            let mut at = 0;
            again = ws.iter().map(|&w| { let e = x(sub_e(all.clone(), at, w)); at += w; match &*e { E::Cat(v) if matches!(&v[..], [d, z] if matches!((&**d, &**z), (E::PDesc(_), E::K(0)))) => v[0].clone(), _ => e } }).collect();
            &again[..]
        } else { args };
        for (i, a) in args.iter().enumerate() {
            // (what a C program gives needn't be what was declared)
            let want = fs.get(i).map_or(0, |f| f.ty);
            let want = if self.cx.u.is_c() && s.words(want) != a.words() { 0 } else { want };
            out.push(self.given(a, want));
        }
        // arguments that have their defaults
        while let Some(l) = out.last() {
            let Some(f) = fs.get(out.len() - 1) else { break };
            let d = s.default_known(f.sei);
            if fs.len() == args.len() && !d.is_empty() && self.is_default(&args[out.len() - 1], l, f.sei, &d) { out.pop(); } else { break; }
        }
        // names make short lists of constants readable
        if out.len() == fs.len() || !fs.is_empty() {
            let named = fs.iter().take(out.len()).all(|f| !f.name.is_empty());
            let consts = args.iter().take(out.len()).filter(|a| matches!(&***a, E::K(_) | E::KK(_))).count();
// with names those in the middle can go too
            let usual: Vec<bool> = out.iter().zip(&fs).zip(args).map(|((o, f), a)| { let d = s.default_known(f.sei); fs.len() == args.len() && !d.is_empty() && self.is_default(a, o, f.sei, &d) }).collect();
            if named && (out.len() > 2 && consts > 1 || usual.contains(&true)) { out = out.iter().zip(&fs).zip(&usual).filter(|x| !x.1).map(|((o, f), _)| format!("{}: {o}", f.name)).collect(); }
        }
        out.join(", ")
    }

    /// One way of an IF or SELECT expression, which may be an ERROR.
    fn way(&self, e: &X, t: Ty) -> String {
        if is_error(e) { self.val(e, 0).s } else { self.at(e, t, 1) }
    }
    /// Whether storage of this type can be left as it is.
    pub fn voidable(&self, t: Ty) -> bool {
        let s = self.s;
        s.voidable(t) && (s.tag(t) != tc::RECORD || s.fields(t).iter().all(|f| matches!(s.tag(f.ty), tc::UNION | tc::SEQUENCE) || s.field_voidable(f)))
    }
    /// A field that a constructor without it gives a value.
    fn has_default(&self, f: &Field) -> bool {
        let d = self.s.default_known(f.sei);
        let d = if d.is_empty() { self.s.type_default_known(f.ty) } else { d };
        !d.is_empty() && !d.starts_with(" ← NULL") && !d.starts_with(" ← TRASH")
    }
    /// A field that a constructor must have, if only without a value.
    fn must_say(&self, f: &Field) -> bool { !self.has_default(f) && ![T_LOCK, T_CONDITION].iter().any(|&t| self.s.under(f.ty) == self.s.under(t)) }
    /// A field without a value that can't be given as NULL.
    fn must(&self, f: &Field) -> bool { !self.s.field_voidable(f) && self.s.default_known(f.sei).is_empty() && self.s.type_default_known(f.ty).is_empty() && !f.name.is_empty() }
    fn call(&self, c: &Call, want: Ty) -> V {
        let s = self.s;
        let catch = c.catch.map(|k| self.catch_text(k)).unwrap_or_default();
        let ty = self.cx.result_ty(c);
        let close = |a: String| -> String { if catch.is_empty() { format!("[{a}]") } else if a.is_empty() { format!("[{}]", catch.trim_start()) } else { format!("[{a}{catch}]") } };
        match &c.to {
            Callee::Inline(k) => {
                let i = &self.cx.inlines[*k as usize];
                let mut a: Vec<String> = i.params.iter().zip(&c.args).map(|(p, a)| {
                    let zero = matches!(&**a, E::K(0) | E::KK(0)) || matches!(&**a, E::Lp(z) if matches!(**z, E::K(0)));
                    if zero && matches!(p.default.as_str(), " ← NIL" | " ← LONG[NIL]" | " ← 0") { return p.default[" ← ".len()..].to_string(); }
                    if p.ty != 0 { return self.given(a, p.ty); }
                    if p.num && p.words == 2 && !p.text.contains("UNSPECIFIED") { return self.long(a, ANY); }
                    let x = self.val(a, 0);
                    if x.ty != 0 && s.type_text(x.ty) == p.text || p.num && x.fits { x.s } else { format!("LOOPHOLE[{}]", x.s) }
                }).collect();
                while let (Some(l), Some(p)) = (a.last(), i.params.get(a.len().wrapping_sub(1))) { if same_default(l, &p.default) { a.pop(); } else { break; } }
                if i.private { s.shares.borrow_mut().insert(s.in_directory(&i.module)); }
                s.used.borrow_mut().insert(s.in_directory(&i.module));
                let t = format!("{}.{}{}", i.module, i.name, close(a.join(", ")));
                v(t, PRIM, ty)
            }
            Callee::Sys(k) => match *k {
                SYS_NEW => {
                    let z = self.at(&c.args[0], 0, PRIM);
                    let words = match &*c.args[1] { E::K(n) => Some(*n as u32), _ => None };
                    let (r, _) = s.referent(want).unwrap_or((0, true));
                    let sets = &c.args[2..];
                    // a string's body, with its length and maximum
                    let part = |at: u32| sets.iter().find_map(|x| if let E::Set(d, v) = &**x { if let E::Mem { off, n, .. } = &**d { if *off <= at && at < off + n { return Some(Rc::new(sub_e(v.clone(), at - off, 1))); } } None } else { None });
                    if r == 0 || s.is_unspec(r) || s.is_string_body(r) {
                        if let (Some(l), Some(m)) = (part(0), part(1)) {
                            let n = sets.iter().map(|x| if let E::Set(d, _) = &**x { d.words() } else { 9 }).sum::<u32>();
                            // (the maximum is stored for the size, and again by the value)
                            if matches!(n, 2 | 3) && matches!(&*l, E::K(0)) { let m = self.as_int(&m, false, ANY).s; let init = if n == 3 { format!(" ← [length: 0, maxlength: {m}, text:]") } else { String::new() }; return v(format!("{z}.NEW[StringBody[{m}]{init}{}]", catch), PRIM, if want != 0 { want } else { T_STRING }); }
                        }
                    }
                    if let ([set], true) = (sets, r == 0 || s.is_unspec(r)) {
                        if let E::Set(d, n) = &**set { if matches!(&**d, E::Mem { off: 0, n: 1, .. }) && super::opt::counted(&c.args[1], n) {
                            let t = self.type_op("CountedWords", "RECORD [SEQUENCE count: CARDINAL OF UNSPECIFIED]".into());
                            return v(format!("{z}.NEW[{t}[{}]{}]", self.as_int(n, false, ANY).s, catch), PRIM, 0);
                        } }
                    }
                    if r == 0 || s.is_unspec(r) || !matches!(s.tag(r), tc::RECORD | tc::ARRAY) { if let Some(x) = self.made(&z, words, sets, &catch) { return x; } }
                    // (a record that must have values, and has none)
                    let empty = sets.is_empty() && s.tag(r) == tc::RECORD && !s.st.rec_voidable(s.under(r));
                    if r != 0 && !s.is_unspec(r) && !empty {
                        let whole = s.words(r);
                        // a record that ends in a sequence
                        let seq = s.fields(r).last().filter(|f| s.tag(f.ty) == tc::SEQUENCE).cloned();
                        if let Some(f) = seq {
                            let q = s.under(f.ty);
                            let eb = s.st.bits_per_element(s.st.seq_component_type(q), s.st.seq_packed(q));
                            if let Some(n) = self.seq_length(&c.args[1], whole, eb) {
                                let tag = s.st.seq_tag_sei(q);
                                // the tag is stored for it
                                let ta = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                                // (and tells the count of a packed one, which its size does not)
                                let told = sets.iter().find_map(|x| match &**x { E::Set(d, k) if s.st.seq_controlled(q) && eb < 16 && matches!(&**d, E::Mem { off, n: 1, .. } if *off == ta.wd) => if let E::K(k) = &**k { Some(*k as u32) } else { None }, _ => None });
                                let n = match (told, &*c.args[1]) { (Some(k), E::K(size)) if whole + (k * eb).div_ceil(16) == *size as u32 => num(k as u16), _ => n };
                                let rest: Vec<X> = sets.iter().filter(|x| !matches!(&***x, E::Set(d, _) if matches!(&**d, E::Mem { off, n: 1, .. } if s.st.seq_controlled(q) && *off == ta.wd))).cloned().collect();
                                if rest.is_empty() && !self.voidable(r) { return v(format!("{z}.NEW[{}{catch}]", match words { Some(n) => raw_type(n), None => format!("{}[{}]", self.type_op("WordSequence", "RECORD [SEQUENCE COMPUTED CARDINAL OF UNSPECIFIED]".into()), self.as_int(&c.args[1], false, ANY).s) }), PRIM, 0); }
                                let usual = |x: &X| matches!(&**x, E::Set(d, k) if matches!(&**d, E::Mem { off, n, .. } if self.first_words(r, *off as u32, *n, k)));
                                let init = if rest.iter().all(usual) { String::new() } else { match self.new_value(r, &rest) { Some(t) if t.is_empty() => t, Some(t) => format!(" ← {t}"), None => { if let Some(x) = self.made(&z, words, sets, &catch) { return x; } self.bad("a sequence's first values"); String::new() } } };
                                return v(format!("{z}.NEW[{}[{n}]{init}{}]", s.type_text(r), catch), PRIM, want);
                            }
                        } else if words == Some(whole) {
                            let init = if sets.is_empty() { String::new() } else { match self.new_value(r, sets) { Some(t) if t.is_empty() => t, Some(t) => format!(" ← {t}"), None => { if let Some(x) = self.made(&z, words, sets, &catch) { return x; } self.bad("a new object's first values"); String::new() } } };
                            return v(format!("{z}.NEW[{}{init}{}]", s.type_text(r), catch), PRIM, want);
                        }
                    }
                    if self.cx.sym.is_none() && !sets.is_empty() {
                        let t: Option<Vec<String>> = sets.iter().map(|x| match &**x { E::Set(d, y) => match &**d { E::Mem { off, .. } => Some(format!("{off}: {}", self.expr(y, 0))), E::Bits { e, pos, size } if matches!(&**e, E::Mem { .. }) => { let E::Mem { off, .. } = &**e else { unreachable!() }; Some(format!("{off} -- bits {pos} to {} --: {}", pos + size - 1, self.expr(y, 0))) } _ => None }, _ => None }).collect();
                        if let Some(t) = t { return v(format!("{z}.NEW[{} ← [{}]{}]", words.map_or_else(|| format!("ARRAY [0..{}) OF UNSPECIFIED", self.expr(&c.args[1], 0)), raw_type), t.join(", "), catch), PRIM, 0); }
                    }
                    if let (Some(n @ 1..=8), Some(vs)) = (words, sets.iter().enumerate().map(|(i, x)| match &**x { E::Set(d, y) if matches!(&**d, E::Mem { off, n: 1, .. } if *off == i as u32) => Some(self.loose(y, 1)), _ => None }).collect::<Option<Vec<String>>>()) {
                        if n == vs.len() as u32 { return v(format!("{z}.NEW[{} ← [{}]{}]", raw_type(n.max(3)).replace("[0..3)", &format!("[0..{n})")), vs.join(", "), catch), PRIM, 0); }
                    }
                    if let Some(x) = self.made(&z, words, sets, &catch) { return x; }
                    if !sets.is_empty() { self.bad(format!("a new object of unknown type {} {words:?} {}", s.type_text(want), s.words(r))); }
                    match words {
                        Some(n) => v(format!("{z}.NEW[{}{}]", raw_type(n), catch), PRIM, 0),
                        None => { let t = self.type_op("WordSequence", "RECORD [SEQUENCE COMPUTED CARDINAL OF UNSPECIFIED]".into()); v(format!("{z}.NEW[{t}[{}]{}]", self.as_int(&c.args[1], false, ANY).s, catch), PRIM, 0) }
                    }
                }
                SYS_LATE => {
                    if s.referent(want).is_some() { return v(format!("@LOOPHOLE[{}, POINTER TO UNSPECIFIED]^", self.expr(&c.args[0], 0)), UNARY, 0); }
                    if want != 0 && !s.is_num(want) { return self.val(&c.args[0], want); }
                    let E::K(k) = &*c.args[0] else { return self.val(&c.args[0], want) };
                    if *k == 1 { v("CARDINAL.SIZE", PRIM, T_CARD) } else { v(format!("{} * CARDINAL.SIZE", num(*k)), MUL, T_CARD) }
                }
                SYS_NARROW => {
                    let e = self.expr(&c.args[0], 0);
                    let Some((r, t)) = self.cx.narrowed(c) else { if self.cx.sym.is_some() { self.bad("a NARROW of unknown type"); } return v(format!("NARROW[{e}{catch}]"), PRIM, 0) };
                    let text = if t != 0 { s.type_text(t) } else { format!("{}POINTER TO {}", if c.n == 2 { "LONG " } else { "" }, s.type_text(r)) };
                    v(format!("NARROW[{e}, {text}{catch}]"), PRIM, if t != 0 { t } else { self.cx.ty(&c.args[0]) })
                }
                SYS_FREE => {
                    let z = self.at(&c.args[0], 0, PRIM);
                    let p = self.expr(&c.args[1], 0);
                    let p = if p.starts_with('@') { p } else { format!("@{p}") };
                    // (what holds the pointer may be of any type)
                    let x = self.val(&c.args[1], 0);
                    let what = if let Some(a) = x.addr { a.0 } else if x.s.starts_with('@') { T_STRING } else { x.ty };
                    let p = match &*c.args[1] { E::K(_) => p, _ => match Some(what) { Some(t) if t == 0 || s.referent(t).is_none() && s.descriptor(t).is_none() && s.tag(t) != tc::TRANSFER && !p.starts_with("@BASE[") => format!("LOOPHOLE[{p}, {}POINTER TO LONG POINTER]", if c.args[1].words() == 2 { "LONG " } else { "" }), _ => p } };
                    // (BASE[x] is no variable to the parser, but x.BASE is)
                    let p = match p.strip_prefix("@BASE[").and_then(|q| q.strip_suffix(']')) { Some(q) => format!("@{q}.BASE"), None => p };
                    v(format!("{z}.FREE[{p}{}]", catch), PRIM, 0)
                }
                0o41 | 0o43 | 0o45 => {
                    let (d, a) = c.args.split_last().unwrap();
                    let t = self.cx.ty(d);
                    let word = match k { 0o41 => "SIGNAL", 0o43 => "ERROR", _ => "RETURN WITH ERROR" };
                    let a = self.args(t, a);
                    let tail = if a.is_empty() && catch.is_empty() { String::new() } else { close(a) };
                    let d = match &**d { E::KK(0x10000) => "UNWIND".to_string(), E::KK(0x20000) => "ABORTED".into(), _ => self.at(d, 0, PRIM) };
                    v(format!("{word} {d}{tail}"), OR, ty)
                }
                0o46 => v("ERROR", PRIM, 0),
                SYS_GONE => { let a: Vec<String> = c.args.iter().map(|a| self.loose(a, a.words())).collect(); v(format!("WithoutCode{}", close(a.join(", "))), PRIM, 0) }
                0o52 => { let (d, a) = c.args.split_last().unwrap(); let t = self.cx.ty(d); fit(format!("FORK {}{}", self.at(d, 0, PRIM), close(self.args(t, a))), UNARY, 0) }
                0o53 => { v(format!("JOIN {}", self.at(&c.args[0], 0, PRIM)), UNARY, 0) }
                0o54 => v(format!("NEW {}{}", {
                    // the module itself: its global frame
                    let me = match &*c.args[0] { E::Lp(e) => (**e).clone(), e => e.clone() };
                    let id = super::lift::bodies(s).first().map_or(0, |&b| s.st.bb_id(b));
                    if matches!(me, E::GA { wd: 0, .. }) && id != 0 { s.id(id) } else { self.at(&c.args[0], 0, PRIM) }
                }, if catch.is_empty() { String::new() } else { close(String::new()) }), UNARY, 0),
                0o56 => { let (d, a) = c.args.split_last().unwrap(); let t = self.cx.ty(d); let a = self.args(t, a); let p = self.at(d, 0, PRIM); v(format!("START {}{}", if self.s.mode(t) == xm::PROGRAM || p.starts_with("(@") || matches!(&**d, E::Link(n) if s.link_id(*n as usize).is_some_and(|i| s.st.id_ctx(i) == s.import_ctx())) || t == 0 && !self.s.referent(self.cx.ty(d)).is_some() { p } else { format!("LOOPHOLE[{p}, PROGRAM]") }, if a.is_empty() && catch.is_empty() { String::new() } else { close(a) }), UNARY, 0) }
                0o57 => { let (d, _) = c.args.split_last().unwrap(); v(format!("RESTART {}", self.at(d, 0, PRIM)), UNARY, 0) }
                k => {
                    let ws: Vec<String> = c.args.iter().map(|a| raw_type(a.words())).collect();
                    let f = self.op(&format!("zKFCBx{k:o}"), &ws.join(", "), &if c.n == 0 { String::new() } else { raw_type(c.n) }, &[&[0o360, k as u8]]);
                    let a: Vec<String> = c.args.iter().map(|a| self.loose(a, a.words())).collect();
                    v(format!("{f}{}", close(a.join(", "))), PRIM, 0)
                }
            },
            Callee::Value(p) if matches!(&**p, E::Call(j) if j.to == Callee::Sys(0o53)) => {
                let E::Call(j) = &**p else { unreachable!() };
                let t = if catch.is_empty() { String::new() } else { close(String::new()) };
                v(format!("JOIN {}{t}", self.at(&j.args[0], 0, PRIM)), UNARY, ty)
            }
            to => {
                let t = self.cx.callee_type(to);
                let f = match to {
                    Callee::Entry(e) => self.val(&E::PDesc(*e), 0).s,
                    Callee::Link(n) => self.val(&E::Link(*n), 0).s,
                    Callee::Own(id) => self.id(*id),
                    Callee::Value(p) => {
                        let q = self.val(p, 0);
                        if t == 0 || s.tag(t) != tc::TRANSFER || matches!(s.mode(t), xm::PROGRAM | xm::SIGNAL | xm::ERROR | xm::PROCESS) {
                            let given = self.joined(&c.args);
                            let a: Vec<String> = given.iter().map(|a| self.words_type(a.words())).collect();
                            let r = if c.n == 0 { String::new() } else { format!(" RETURNS [{}]", raw_type(c.n)) };
                            let args: Vec<String> = given.iter().map(|a| self.loose(a, a.words())).collect();
                            return v(format!("LOOPHOLE[{}, PROCEDURE [{}]{r}]{}", q.s, a.join(", "), close(args.join(", "))), PRIM, 0);
                        }
                        let q = paren(&q, PRIM);
                        match self.cx.alone(self.cx.ty(p)) { Some(f) => format!("{}.{}", q.strip_suffix('^').unwrap_or(&q), f.name), None => q }
                    }
                    _ => unreachable!(),
                };
                let args = self.args(t, &c.args);
                // `h.Get[a]`, where what `h` is comes from the interface of `Get`
                if let (Callee::Link(_), Some((m, name))) = (to, f.split_once('.')) {
                    if !name.contains(|c: char| !c.is_ascii_alphanumeric()) && c.args.first().is_some_and(|a| self.cluster(self.cx.ty(a)).is_some_and(|k| k == m)) && self.cx.asks(super::ways::Kind::Dotted, &x(E::Call(c.clone().into()))) {
                        let (first, rest) = first_item(&args);
                        let first = first.split_once(": ").filter(|k| k.0.chars().all(|c| c.is_ascii_alphanumeric())).map_or(first, |k| k.1);
                        if !first.is_empty() && !first.starts_with('@') {
                            let plain = first.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '^'));
                            return v(format!("{}.{name}{}", if plain { first.to_string() } else { format!("({first})") }, close(rest.to_string())), PRIM, ty);
                        }
                    }
                }
                v(format!("{f}{}", close(args)), PRIM, ty)
            }
        }
    }
    /// The interface whose procedures can be called as `x.P[]` for an `x` of
    /// type `t`: that of its record, or of what it points to.
    fn cluster(&self, mut t: Ty) -> Option<String> {
        let s = self.s;
        while let Some((r, _)) = s.referent(t) { t = r; }
        let u = s.under(t);
        if u == 0 { return None; }
        match s.st.cons_tag(u) {
            tc::RECORD if !s.st.rec_argument(u) => s.frame_module(s.st.rec_field_ctx(u)),
            tc::OPAQUE => s.frame_module(s.st.id_ctx(s.st.opq_id(u))),
            _ => None,
        }
    }

    /// The element count from the size a sequence's record is allocated with.
    fn seq_length(&self, e: &X, fixed: u32, eb: u32) -> Option<String> {
        let s = self.s;
        if eb % 16 != 0 {
            let per = 16 / eb;
            if let E::K(n) = &**e { return Some(num((*n as u32).checked_sub(fixed)?.checked_mul(per)? as u16)); }
            // (n + per-1) / per + fixed
            let mut x0 = e.clone();
            let mut k = 0i32;
            while let E::Bin { op: Op::Add, a, b, w: 1, .. } = &*x0.clone() { if let E::K(q) = &**b { k += *q as i16 as i32; x0 = a.clone(); } else if let E::K(q) = &**a { k += *q as i16 as i32; x0 = b.clone(); } else { break; } }
            if k != fixed as i32 { return None; }
            let up = match &*x0 {
                E::Bin { op: Op::Shift, a, b, .. } if matches!(&**b, E::K(q) if *q as i16 == -(per.trailing_zeros() as i16)) => a.clone(),
                E::Bin { op: Op::Div, a, b, .. } if matches!(&**b, E::K(q) if *q as u32 == per) => a.clone(),
                _ => return None,
            };
            if let E::Bin { op: Op::Add, a, b, .. } = &*up { if matches!(&**b, E::K(q) if *q as u32 == per - 1) { return Some(self.as_int(a, false, ANY).s); } }
            return None;
        }
        let ew = eb / 16;
        if let E::K(n) = &**e { let r = (*n as u32).checked_sub(fixed)?; return (r % ew == 0).then(|| num((r / ew) as u16)); }
        // a * n + k
        let (n, f, k) = linear(e)?;
        let d = k - fixed as i32;
        if f != ew as i32 || d % f != 0 { return None; }
        let d = d / f;
        let _ = s;
        Some(match d { 0 => self.as_int(&n, false, ANY).s, d if d > 0 => format!("{} + {d}", self.as_int(&n, false, ADD).s), d => format!("{} - {}", self.as_int(&n, false, ADD).s, -d) })
    }

    fn inst(&self, code: &[u8], args: &[X], n: u32, want: Ty) -> V {
        if code[0] == 0o370 && code.len() == 2 {
            let real = |i: usize| self.at(&args[i], T_REAL, 1);
            match code[1] {
                0o100 => return v(format!("{} + {}", self.at(&args[0], T_REAL, ADD), self.at(&args[1], T_REAL, ADD + 1)), ADD, T_REAL),
                0o101 => return v(format!("{} - {}", self.at(&args[0], T_REAL, ADD), self.at(&args[1], T_REAL, ADD + 1)), ADD, T_REAL),
                0o102 => return v(format!("{} * {}", self.at(&args[0], T_REAL, MUL), self.at(&args[1], T_REAL, MUL + 1)), MUL, T_REAL),
                0o103 => return v(format!("{} / {}", self.at(&args[0], T_REAL, MUL), self.at(&args[1], T_REAL, MUL + 1)), MUL, T_REAL),
                0o106 => { let x = self.long(&args[0], ANY); if self.s.is_real(want) { return fit(x, ANY, T_REAL); } let f = self.op("Float", "LONG INTEGER", "REAL", &[&[0o370, 0o106]]); return v(format!("{f}[{x}]"), PRIM, T_REAL); }
                0o105 => { let f = self.op("Fix", "REAL", "LONG INTEGER", &[&[0o370, 0o105]]); return fit(format!("{f}[{}]", real(0)), PRIM, 0); }
                _ => {}
            }
        }
        if let ([0o371, k @ 0o40..=0o43], [a]) = (code, args) {
            let E::LA { lvl, wd, v: id } = &**a else { self.bad("STATE of no variable"); return v("NULL", PRIM, 0) };
            // its type is one the instruction doesn't tell
            let p = self.state_place(*lvl, *wd, *id, if matches!(k, 0o40 | 0o43) { STATE_LEAST } else { 2 });
            return v(match k { 0o40 => format!("{p} ← STATE"), 0o41 => format!("TRANSFER WITH {p}"), 0o42 => format!("RETURN WITH {p}"), _ => format!("STATE ← {p}") }, ANY, 0);
        }
        if let ([0o244], [a]) = (code, args) {
            if matches!(&**a, E::Call(_)) { return v(format!("LOOPHOLE[{}, {}].low", self.val(a, 0).s, self.long_words()), PRIM, T_UNSPEC); }
            if let (E::Bin { op: Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, num, b, .. }, true) = (&**a, want == 0 || self.s.is_num(want) || self.s.is_unspec(want)) {
                if *num != Num::Real && !matches!(&**b, E::K(_) | E::KK(_)) {
                    let x = self.val(a, 0);
                    if x.fits || x.ty != 0 && self.s.is_num(x.ty) { return v(format!("CARDINAL[{}]", x.s), PRIM, T_CARD); }
                }
            }
            let f = self.op("LowWord", "LONG UNSPECIFIED", "UNSPECIFIED", &[code]);
            return v(format!("{f}[{}]", self.loose(a, 2)), PRIM, T_UNSPEC);
        }
        // (a constant of the code whose place shows only now)
        if let ([0o371, 0o33, k], [p], true) = (code, args, self.cx.sym.is_none()) { if let Some(e) = super::lift::code_at(p, *k as u32) { return self.val(&e, want); } }
        let i = inst_name(code);
        let types: Vec<String> = args.iter().map(|a| raw_type(a.words())).collect();
        let f = self.op(&i, &types.join(", "), &if n == 0 { String::new() } else { raw_type(n) }, &[code]);
        let a: Vec<String> = args.iter().map(|a| { let x = self.val(a, 0); if a.words() == 1 && (x.ty == 0 && x.addr.is_none() || x.ty != 0 && self.s.assignable(T_UNSPEC, x.ty)) { x.s } else { format!("LOOPHOLE[{}, {}]", x.s, raw_type(a.words())) } }).collect();
        v(format!("{f}[{}]", a.join(", ")), PRIM, if n == 1 { T_UNSPEC } else { 0 })
    }

    /// The variable or field at a word of the frame that is a state vector.
    fn state_place(&self, lvl: u32, wd: u32, id: SEIndex, least: u32) -> String {
        if id != 0 && lvl == 0 {
            let t = self.s.st.id_type(id);
            let at = crate::mesac::symops::BitAddress::from_unspec(self.s.st.id_value(id)).wd;
            if wd == at && self.s.words(t) <= STATE_MOST { return self.id(id); }
            // or a field of it
            let (mut t, mut at, mut sel) = (t, wd.wrapping_sub(at) * 16, vec![]);
            while let Some(f) = self.s.fields(t).into_iter().find(|f| f.bit <= at && at < f.bit + f.bits && f.bits >= least * 16) {
                if !f.name.is_empty() { sel.push(Sel::Field(f.name.clone())); }
                (t, at) = (f.ty, at - f.bit);
                if at == 0 && f.bits <= STATE_MOST * 16 {
                    if let Some(x) = self.place_text(&Place { root: Root::Var(id), sel, ty: t }) { return x; }
                    break;
                }
            }
        }
        if self.cx.sym.is_none() {
            let t = self.type_op("StateVector", "RECORD [ARRAY [0..14) OF UNSPECIFIED, UNSPECIFIED, UNSPECIFIED, UNSPECIFIED, UNSPECIFIED]".into());
            return format!("LOOPHOLE[{}, POINTER TO {t}]^", self.address(&E::LA { lvl, wd, v: 0 }, 0, false).s);
        }
        self.bad("STATE of an unknown variable");
        "NULL".into()
    }

    // ------------------------------------------------------ comparing

    /// The blocks of a procedure in the order its jumps reach them, with
    /// names for what they use: the same for two compilations of one program.
    pub fn flat(&self, p: &super::lift::Proc) -> String {
        let name = |n: &mut u32, e: &X| e.count(&mut |e| if let E::Tmp { id, .. } = e { if let Some(t) = self.cx.tmps.borrow_mut().get_mut(id) { if t.name.is_empty() { *n += 1; t.name = format!("%{n}"); } } });
        for t in self.cx.tmps.borrow_mut().values_mut() { t.name.clear(); }
        let pr = super::opt::preds(&p.b);
        let follow = |mut k: usize| { for _ in 0..p.b.len() { match p.b[k].t { T::Jump(t) if p.b[k].s.is_empty() => k = t, _ => break } } k };
        let mut order = vec![follow(0)];
        let mut out = String::new();
        let mut n = 0;
        let mut i = 0;
        while i < order.len() {
            let head = order[i];
            let mut k = head;
            out += &format!("{i}:\n");
            i += 1;
            let mut at = |t: usize| { let t = follow(t); match order.iter().position(|&q| q == t) { Some(p) => p, None => { order.push(t); order.len() - 1 } } };
            loop {
                let b = &p.b[k];
                for (_, s) in &b.s {
                    for e in s.exprs() { name(&mut n, e); }
                    match s { S::Set(d, _) => name(&mut n, d), S::Extract(v, _) => for d in v.iter().filter_map(|d| d.0.as_ref()) { name(&mut n, d); }, _ => {} }
                    for l in self.simple(s) { out += &l; out.push('\n'); }
                }
                for e in b.t.exprs() { name(&mut n, e); }
                match &b.t {
                    T::Jump(t) if pr[follow(*t)].len() == 1 && follow(*t) == *t && *t != head => { k = *t; continue; }
                    T::Jump(t) => out += &format!("go {}\n", at(*t)),
                    T::If(c, a, b) => {
                        let mut l = c;
                        while let E::AndIf(p, _) | E::OrIf(p, _) = &**l { l = p; }
                        let swap = matches!(&**l, E::Not(_) | E::Bin { op: Op::Ne | Op::Ge | Op::Gt, .. });
                        let (c, a, b) = if swap { (not(c), b, a) } else { (c.clone(), a, b) };
                        let (a, b) = (at(*a), at(*b));
                        out += &format!("if {} go {a} else {b}\n", self.expr(&c, T_BOOL));
                    }
                    T::Switch(e, v, d) => { let v: Vec<usize> = v.iter().map(|t| at(*t)).collect(); out += &format!("select {} {v:?} {}\n", self.expr(e, 0), at(*d)); }
                    T::Ret(v) => out += &format!("return {}\n", self.expr(&cat_e(v.clone()), 0)),
                    T::Resume(v) => out += &format!("resume {}\n", self.expr(&cat_e(v.clone()), 0)),
                    T::Never => {}
                    T::Reject => out += "reject\n",
                    T::Leave { lvl, .. } => out += &format!("leave {lvl}\n"),
                }
                break;
            }
        }
        // temporaries, also those of an earlier decompilation, in order
        let mut seen: Vec<&str> = vec![];
        let mut t = String::new();
        let mut rest = &out[..];
        let word = |c: char| c.is_ascii_alphanumeric();
        while let Some(c) = rest.chars().next() {
            let n = if word(c) { rest.find(|c| !word(c)).unwrap_or(rest.len()) } else { c.len_utf8() + if c == '%' { rest[1..].bytes().take_while(u8::is_ascii_digit).count() } else { 0 } };
            let (w, more) = rest.split_at(n);
            rest = more;
            if n > 1 && w.starts_with(['%', 't']) && w[1..].bytes().all(|c| c.is_ascii_digit()) {
                let k = seen.iter().position(|s| *s == w).unwrap_or_else(|| { seen.push(w); seen.len() - 1 });
                t += &format!("t{}", k + 1);
            } else { t += w; }
        }
        t
    }

    // ------------------------------------------------------ statements

    /// A relation without the value that it tests: `< 3`, `IN [1..n)`.
    fn after(&self, on: &X, k: &X) -> String {
        let k = super::tree::with_value(k, on);
        // (the SELECT keeps the value for the second test)
        let again = |q: &X| match &**q { E::Bin { op, num, w, a, b } => x(E::Bin { op: *op, num: match num { Num::Signed => Num::AgainS, Num::Unsigned => Num::AgainU, _ => Num::Again }, w: *w, a: a.clone(), b: b.clone() }), _ => q.clone() };
        let r = match &*k { E::AndIf(p, q) => self.range(p, &again(q)).map_or(String::new(), |v| v.s), _ => self.val(&k, T_BOOL).s };
        let head = self.val(on, 0).s;
        let plain = r.strip_prefix(&head).and_then(|r| r.strip_prefix(' '));
        plain.or_else(|| [T_INT, T_CARD].iter().find_map(|&t| r.strip_prefix(&self.as_number(&head, t)).and_then(|r| r.strip_prefix(' ')))).unwrap_or("").to_string()
    }
    fn as_number(&self, x: &str, t: Ty) -> String { format!("LOOPHOLE[{x}, {}]", self.s.type_text(t)) }
    /// The kind of number that the value of a SELECT has to be for its tests.
    fn numbered<T>(&self, on: &X, arms: &[(Vec<X>, T)]) -> Option<(String, Ty)> {
        let head = self.val(on, 0).s;
        let mut to = None;
        for k in arms.iter().flat_map(|a| &a.0) {
            let k = match &**k { E::Bin { op, .. } if op.is_rel() && *op != Op::Eq => super::tree::with_value(k, on), E::AndIf(..) => super::tree::with_value(k, on), _ => continue };
            let r = match &*k { E::AndIf(p, q) => self.range(p, q)?.s, _ => self.val(&k, T_BOOL).s };
            let t = [T_INT, T_CARD].into_iter().find(|&t| r.starts_with(&self.as_number(&head, t)))?;
            if *to.get_or_insert(t) != t { return None; }
        }
        to.map(|t| (self.as_number(&head, t), t))
    }
    /// The value of a SELECT and its type, which the tests say for a constant.
    fn head<'e>(&self, on: &X, ks: impl Iterator<Item = &'e X>) -> (String, Ty) {
        let y = self.val(on, 0);
        if !matches!(&**on, E::K(_)) { return (y.s, y.ty); }
        let t = ks.map(|k| self.cx.ty(if let E::Bin { op: Op::Eq, b, .. } = &**k { b } else { k })).find(|&t| t != 0).unwrap_or(0);
        if t == 0 { (y.s, y.ty) } else if self.s.tag(t) == tc::ENUMERATED { (format!("{}[{}]", self.s.type_text(t), self.expr(on, t)), t) } else { (self.typed(on, t, ANY), t) }
    }
    /// How many of the arms can stand in a SELECT on `on`.
    fn arms_fit<T>(&self, on: &X, arms: &[(Vec<X>, T)]) -> usize {
        let record = self.s.tag(self.cx.ty(on)) == tc::RECORD;
        let cast = self.numbered(on, arms);
        let fits = |k: &X| match &**k { E::Cat(_) => !record, E::Bin { op: Op::Eq, .. } => true, E::Bin { op, .. } if !op.is_rel() => true, E::Bin { .. } | E::AndIf(..) => !self.after(on, k).is_empty() && cast.is_some() == self.numbered(on, &[(vec![k.clone()], ())]).is_some(), _ => true };
        arms.iter().take_while(|a| a.0.iter().all(fits)).count()
    }

    /// A test of a SELECT whose value has type `t`.
    fn test(&self, on: Option<&X>, k: &X, t: Ty) -> String {
        match &**k {
            E::Bin { op: Op::Eq, b, .. } => self.typed(b, t, REL + 1),
            E::Bin { op, .. } if op.is_rel() => self.after(on.unwrap(), k),
            E::AndIf(..) => self.after(on.unwrap(), k),
            E::Cat(v) if v.len() == 2 => format!("IN [{}..{}]", self.typed(&v[0], t, 1), self.typed(&v[1], t, 1)), E::KK(z) if self.s.words(t) == 1 => format!("IN [{}..{}]", self.typed(&E::K(*z as u16), t, 1), self.typed(&E::K((*z >> 16) as u16), t, 1)), _ => self.typed(k, t, REL + 1) }
    }

    /// A block's statements and all its exits, with those of a block that is
    /// all there is in it.
    fn with_exits(&self, l: usize, b: &[A], h: &[A], ind: usize, last: bool) -> Vec<String> {
        let (mut b, mut hs) = (b, vec![(l, h)]);
        while let [A::Block(l, c, h)] = b {
            if hs.iter().any(|k| super::tree::count(h, &A::Goto(k.0)) > 0) { break; }
            hs.push((*l, h));
            b = c;
        }
        let mut v = self.block(b, ind, last);
        for (i, (l, h)) in hs.into_iter().rev().enumerate() {
            v.extend(if i == 0 { self.hang(format!("EXITS L{l} =>"), h, ind, last, ";") } else { self.hang(format!("L{l} =>"), h, ind + 1, last, ";") });
        }
        v
    }
    /// The statements of a procedure, whose braces serve for a block around them.
    pub fn body(&self, a: &[A], ind: usize) -> Vec<String> {
        match a {
            [A::Block(l, b, h)] => self.with_exits(*l, b, h, ind, true),
            _ => self.block(a, ind, true),
        }
    }
    /// Keep which lock the procedure made of it takes.
    fn lock_text(&self, l: &X) -> String { match &**l { E::Lp(q) => self.expr(q, 0), E::GA { .. } => self.expr(l, 0), _ => format!("@{}", self.expr(&mem(l.clone(), 0, 1), T_LOCK)) } }
    /// Whether the lock that is taken is what an ENTRY procedure takes here.
    pub fn is_lock(&self, a: &A) -> bool {
        let A::S(_, S::Lock(l)) = a else { return false };
        self.lock.borrow().as_ref().is_none_or(|x| self.lock_text(l) == format!("@{x}"))
    }
    fn lock_taken(&self, a: &A, name: &str) {
        let A::S(_, S::Lock(l)) = a else { return };
        let l = self.lock_text(l);
        self.locked_by.borrow_mut().push((name.to_string(), l));
    }
    pub fn block(&self, a: &[A], ind: usize, end: bool) -> Vec<String> {
        let mut out: Vec<String> = vec![];
        let n = a.len();
        let mut past = 0;
        for (i, k) in a.iter().enumerate() {
            if i < past { continue; }
            let last = end && i + 1 == n;
            if let A::Catch(..) = k { continue; }
            // an ENTRY procedure expanded here
            let entry = self.is_lock(k);
            if let Some(j) = super::tree::locked(a, i).filter(|_| entry) {
                let pad = "  ".repeat(ind);
                self.locked.set(self.locked.get() + 1);
                let name = format!("Locked{}", self.locked.get());
                out.push(format!("{pad}BEGIN"));
                out.push(format!("{pad}{name}: ENTRY PROCEDURE = INLINE {{"));
                out.extend(self.block(&a[i + 1..j], ind + 1, false));
                out.push(format!("{pad}  }};"));
                self.lock_taken(k, &name);
                out.push(format!("{pad}{name}[];"));
                out.push(format!("{pad}END;"));
                past = j + 1;
                continue;
            }
            // one with a RETURN of what it gives
            if let Some(b) = (entry && matches!(k, A::S(_, S::Lock(_)))).then(|| super::tree::returns_unlocked(&a[i + 1..])).flatten() {
                let pad = "  ".repeat(ind);
                self.locked.set(self.locked.get() + 1);
                let name = format!("Locked{}", self.locked.get());
                let results = self.results.borrow().clone();
                let types: Vec<String> = results.iter().map(|f| self.s.type_text(f.ty)).collect();
                self.results.replace(results.iter().map(|f| Field { name: String::new(), ..f.clone() }).collect());
                let own = self.own_results.take();
                out.push(format!("{pad}BEGIN"));
                out.push(format!("{pad}{name}: ENTRY PROCEDURE{} = INLINE {{", if types.is_empty() { String::new() } else { format!(" RETURNS [{}]", types.join(", ")) }));
                out.extend(self.block(&b, ind + 1, true));
                out.push(format!("{pad}  }};"));
                self.results.replace(results);
                self.own_results.replace(own);
                self.lock_taken(k, &name);
                out.push(format!("{pad}{}{name}[];", if types.is_empty() { "" } else { "RETURN " }));
                if types.is_empty() && !last { out.push(format!("{pad}RETURN;")); }
                out.push(format!("{pad}END;"));
                break;
            }
            out.extend(self.stmt(k, ind, last));
        }
        out
    }
    /// Statements as the body of THEN, an arm, and so on: on the line that
    /// `head` starts when short.
    fn hang(&self, head: String, a: &[A], ind: usize, end: bool, tail: &str) -> Vec<String> {
        let pad = "  ".repeat(ind);
        let b = self.block(a, ind + 1, end);
        let real = a.iter().filter(|k| !matches!(k, A::Catch(..))).count();
        if b.is_empty() { return vec![format!("{pad}{head} NULL{tail}")]; }
        if real == 1 && b.len() == 1 && !matches!(a.last(), Some(A::If(..)) if tail.is_empty() && false) {
            let one = b[0].trim().trim_end_matches(';').to_string();
            if one.chars().count() + head.chars().count() + pad.len() < 90 { return vec![format!("{pad}{head} {one}{tail}")]; }
        }
        if real == 1 && b.len() == 1 { return vec![format!("{pad}{head}"), format!("{}{tail}", b[0].trim_end_matches(';'))]; }
        let mut v = vec![format!("{pad}{head} {{")];
        v.extend(b);
        v.push(format!("{}  }}{tail}", pad));
        v
    }

    fn stmt(&self, a: &A, ind: usize, last: bool) -> Vec<String> {
        self.ind.set(ind);
        let pad = "  ".repeat(ind);
        let one = |s: String| vec![format!("{pad}{s};")];
        match a {
            A::Catch(..) => vec![],
            A::S(_, s) => self.simple(s).into_iter().map(|t| format!("{pad}{t};")).collect(),
            A::If(c, a, b) => {
                // a test of a variant record's tag
                if let E::Bin { op: Op::Eq, a: on, b: k, w: 1, .. } = &**c { if let E::K(_) = &**k { if let Some(v) = self.with(on, &[(vec![k.clone()], a.clone())], b, ind, last, false) { return v; } } }
                let n = self.cx.variants.borrow().len();
                self.told(c);
                let v = self.if_text(c, a, b, ind, last);
                self.cx.variants.borrow_mut().truncate(n);
                v
            }
            A::Loop(id, h, b) => {
                let save = self.inner.replace(*id);
                let mut fresh = String::new();
                let whole: &[A] = b;
                let head = match h {
                    Head::Ever => "DO".to_string(),
                    Head::While(c) => format!("WHILE {} DO", self.expr(c, T_BOOL)),
                    Head::Until(c) => format!("UNTIL {} DO", self.expr(c, T_BOOL)),
                    Head::For { v: x, a, b, closed, open, down, cond } => {
                        let mut through = matches!(&**x, E::K(_));
                        let (t, ty) = if through { (String::new(), T_CARD) } else { self.control(x, &mut fresh) };
                        // (a word of the frame is no control variable, and need be none if nothing uses it)
                        if t.ends_with(']') && !t.contains(": ") && !self.block(whole, ind + 1, false).iter().any(|l| l.contains(&t)) { through = true; }
                        let ty = if through { T_CARD } else { ty };
                        let c = match cond { Some(c) => format!(" UNTIL {}", self.expr(c, T_BOOL)), None => String::new() };
                        let (lo, hi) = if *down { (b, a) } else { (a, b) };
                        let end = |e: &X| { let t = self.cx.ty(e); if through && e.words() == 2 { return self.long(e, 1); } if !through && !self.s.is_nat(ty) && !matches!(&**e, E::Bin { a, .. } if self.s.is_unspec(self.cx.ty(a)) || !self.s.is_num(self.cx.ty(a))) && self.s.words(ty) == 1 && self.s.is_num(ty) && self.s.is_num(t) && self.s.words(t) == 1 && !self.s.is_signed(ty) && self.s.is_signed(t) && !matches!(&**e, E::K(_)) { self.as_int(e, false, ANY).s } else if !through && self.s.words(ty) == 1 && self.s.is_num(ty) && self.s.is_signed(ty) && matches!(&**e, E::Bin { .. }) && self.s.is_num(t) && !self.s.is_signed(t) { self.as_int(e, true, ANY).s } else { self.expr(e, ty) } };
                        let (l, mut r) = (end(lo), end(hi));
                        if let E::K(k @ 0..=255) = &**hi { if self.s.is_num(ty) && self.cx.asks(super::ways::Kind::Limit, &x_pair(x, hi)) { r = format!("ORD[{k:o}C]"); } }
                        format!("{}{}{}{l}..{r}{}{c} DO", if through { "THROUGH ".to_string() } else { format!("FOR {t} ") }, match (*down, through) { (true, false) => "DECREASING IN ", (false, false) => "IN ", (true, true) => "DECREASING ", _ => "" }, if *open { "(" } else { "[" }, if *closed { "]" } else { ")" })
                    }
                    Head::Seq { v: x, a, b, cond } => {
                        let (t, ty) = self.control(x, &mut fresh);
                        let (first, step) = (self.at(a, ty, 1), self.at(b, ty, 1));
                        // (nor can its next value leave the loop)
                        if t.contains(|c: char| matches!(c, '.' | '^' | '[') && !t.contains(": ")) || has_word(&step, "EXIT") || has_word(&step, "LOOP") {
                            // (it can only be a variable)
                            fn next(b: &[A]) -> bool { b.iter().any(|a| match a { A::Next(_) => true, A::If(_, a, b) | A::Block(_, a, b) => next(a) || next(b), A::Catch(_, a) | A::Enable(_, a) | A::Scope(_, a) => next(a), A::Select(_, v, o) => v.iter().any(|x| next(&x.1)) || next(o), _ => false }) }
                            // (what goes on with the next one takes the step itself)
                            fn step(b: &mut Vec<A>, k: &S) {
                                let mut i = 0;
                                while i < b.len() {
                                    match &mut b[i] {
                                        A::Next(_) => { b.insert(i, A::S(0, k.clone())); i += 1; }
                                        A::If(_, a, b) | A::Block(_, a, b) => { step(a, k); step(b, k); }
                                        A::Catch(_, a) | A::Enable(_, a) | A::Scope(_, a) => step(a, k),
                                        A::Select(_, arms, d) => { for (_, a) in arms { step(a, k); } step(d, k); }
                                        _ => {}
                                    }
                                    i += 1;
                                }
                            }
                            let mut body = whole.to_vec();
                            if next(whole) { step(&mut body, &S::Set(x.clone(), b.clone())); }
                            body.push(A::S(0, S::Set(x.clone(), b.clone())));
                            let mut v = self.stmt(&A::S(0, S::Set(x.clone(), a.clone())), ind, false);
                            v.extend(self.stmt(&A::Loop(*id, match cond { Some(c) => Head::While(match until(c) { (true, c) => not(&c), (false, c) => c }), None => Head::Ever }, body), ind, false));
                            self.inner.set(save);
                            return v;
                        }
                        let c = match cond { Some(c) => match until(c) { (true, c) => format!(" UNTIL {}", self.expr(&c, T_BOOL)), (false, c) => format!(" WHILE {}", self.expr(&c, T_BOOL)) }, None => String::new() };
                        format!("FOR {t} ← {first}, {step}{c} DO")
                    }
                };
                let body = self.block(b, ind + 1, false);
                self.inner.set(save);
                if body.is_empty() { return vec![format!("{pad}{head} ENDLOOP;")]; }
                let mut v = vec![format!("{pad}{head}")];
                v.extend(body);
                v.push(format!("{pad}  ENDLOOP;"));
                v
            }
            A::Block(l, b, h) => {
                let mut v = vec![format!("{pad}BEGIN")];
                v.extend(self.with_exits(*l, b, h, ind, last));
                v.push(format!("{pad}END;"));
                v
            }
            A::Goto(l) => one(format!("GO TO L{l}")),
            A::Exit(l) => { if self.inner.get() != *l { self.bad("EXIT of an outer loop"); } one("EXIT".into()) }
            A::Next(l) => { if self.inner.get() != *l { self.bad("LOOP of an outer loop"); } one("LOOP".into()) }
            A::Ret(pc, r) => {
                let rs = self.results.borrow().clone();
                let named = !rs.is_empty() && rs.iter().all(|f| !f.name.is_empty());
                let same = named && {
                    let mut at = 0;
                    let all = cat_e(r.clone());
                    let n = all.words();
                    let all = Rc::new(all);
                    rs.iter().all(|f| { let w = self.s.words(f.ty); let k = at; at += w; at <= n && matches!(sub_e(all.clone(), k, w), E::Loc { v, lvl: 0, n: m, .. } if (v == f.sei || self.own_results.borrow().contains(&v) && self.s.id(v) == f.name) && m == w) }) && at == n
                };
                if named && (r.is_empty() || same) && self.cx.asks(super::ways::Kind::Named, &x(E::KK(*pc as u32))) { return one(format!("RETURN[{}]", rs.iter().map(|f| f.name.clone()).collect::<Vec<_>>().join(", "))); }
                if r.is_empty() || same { return if last { vec![] } else { one("RETURN".into()) }; }
                if let ([e], true) = (&r[..], rs.len() > 1 && self.cx.sym.is_some()) {
                    let fs = self.results_of(e);
                    if fs.len() == rs.len() { let t = self.several(e, &fs); return one(if matches!(&**e, E::Call(_)) { format!("RETURN {t}") } else { format!("RETURN ({t})") }); }
                }
                let t: Vec<String> = if self.cx.sym.is_none() { self.joined(r).iter().map(|x| self.expr(x, 0)).collect() } else if rs.len() == r.len() { r.iter().zip(rs.iter()).map(|(x, f)| self.given(x, f.ty)).collect() } else {
                    let all = Rc::new(cat_e(r.clone()));
                    let mut at = 0;
                    if rs.iter().map(|f| self.s.words(f.ty)).sum::<u32>() != all.words() { self.bad("a RETURN's values"); }
                    rs.iter().map(|f| { let w = self.s.words(f.ty); at += w; self.given(&sub_e(all.clone(), at - w, w), f.ty) }).collect()
                };
                one(format!("RETURN[{}]", t.join(", ")))
            }
            A::Never => vec![],
            A::Reject => if last { vec![] } else { one("REJECT".into()) },
            A::Resume(v) => {
                let rs = self.results.borrow().clone();
                if !v.is_empty() && v.len() == rs.len() && v.iter().zip(&rs).all(|(v, f)| matches!(&**v, E::Tmp { id, .. } if self.cx.tmps.borrow().get(id).is_some_and(|t| !t.name.is_empty() && t.name == self.id(f.sei)))) { return one("RESUME".into()); }
                let all = Rc::new(cat_e(v.clone()));
                let mut at = 0;
                // several results may be together in one value
                let v: Vec<X> = if rs.len() != v.len() && !v.is_empty() && rs.iter().map(|f| self.s.words(f.ty)).sum::<u32>() == all.words() { rs.iter().map(|f| { let w = self.s.words(f.ty); at += w; Rc::new(sub_e(all.clone(), at - w, w)) }).collect() } else { v.clone() };
                let t: Vec<String> = v.iter().enumerate().map(|(i, x)| { let w = self.results.borrow().get(i).map_or(0, |f| f.ty); let t = self.at(x, w, 1); if w == 0 && t.starts_with("LONG[") { format!("LOOPHOLE[{t}]") } else { t } }).collect(); one(if t.is_empty() { "RESUME".into() } else { format!("RESUME[{}]", t.join(", ")) }) }
            A::Continue => one("CONTINUE".into()),
            A::Retry => one("RETRY".into()),
            A::Leave(pc, l) => { self.bad(format!("a jump to {pc:#x} {l} levels out")); one("ERROR".into()) }
            A::Select(on, arms, other) => {
                let k = self.arms_fit(on, arms);
                if k < arms.len() {
                    let k = if k > 1 { k } else { 0 };
                    if on.acts() { self.bad("a SELECT on a call, with an arm that doesn't fit it"); }
                    let rest = arms[k..].iter().rev().fold(other.clone(), |o, a| vec![A::If(super::tree::untest(on, &a.0), a.1.clone(), o)]);
                    return if k == 0 { self.block(&rest, ind, last) } else { self.stmt(&A::Select(on.clone(), arms[..k].to_vec(), rest), ind, last) };
                }
                if let Some(v) = self.with(on, arms, other, ind, last, true) { return v; }
                let mut x = self.val(on, 0);
                if let Some((c, t)) = self.numbered(on, arms) { (x.s, x.ty) = (c, t); }
                let mut t = x.ty;
                if t == 0 { t = arms.iter().flat_map(|a| &a.0).map(|k| self.cx.ty(k)).find(|&t| t != 0).unwrap_or(0); }
                let mut v = vec![format!("{pad}SELECT {} FROM", x.s)];
                for (ks, b) in arms {
                    let k: Vec<String> = ks.iter().map(|k| self.test(Some(on), k, t)).collect();
                    v.extend(self.hang(format!("{} =>", k.join(", ")), b, ind + 1, last, ";"));
                }
                v.extend(if other.is_empty() { vec![format!("{pad}  ENDCASE;")] } else { self.hang("ENDCASE =>".into(), other, ind + 1, last, ";") });
                v
            }
            A::Enable(k, b) => {
                let mut v = vec![format!("{pad}BEGIN ENABLE {};", self.enable_text(*k, ind))];
                v.extend(self.block(b, ind, false));
                v.push(format!("{pad}END;"));
                v
            }
            A::Scope(k, b) => {
                let fs = self.scopes.borrow()[*k].clone();
                let procs = self.scope_procs.borrow().get(k).cloned();
                // (procedures further in may use any of its variables)
                let all = procs.is_some();
                let procs = procs.unwrap_or_default();
                let fs: Vec<Field> = fs.into_iter().filter(|f| !self.loop_vars.borrow().contains(&f.sei) && (all || uses_var(b, f.sei) > 0)).collect();
                let own = self.scope_tmps.borrow().get(k).cloned().unwrap_or_default();
                let own: Vec<(String, String)> = own.into_iter().filter(|id| !self.loop_tmps.borrow().contains(id)).map(|id| (self.tmp(id), self.tmp_decl(id))).collect();
                if fs.is_empty() && procs.is_empty() && own.is_empty() { return self.block(b, ind, last); }
                // an ENABLE of all of it is outside the declarations
                let (first, b) = match &b[..] {
                    [A::Enable(k, e)] => {
                        let c = self.enable_text(*k, ind);
                        if self.names_any(&fs, &c) { (format!("{pad}BEGIN"), &b[..]) } else { (format!("{pad}BEGIN ENABLE {c};"), without_phrase(e)) }
                    }
                    _ => (format!("{pad}BEGIN"), &b[..]),
                };
                let mut v = vec![first];
                let (decls, rest) = self.with_inits(&fs, b);
                v.extend(decls.into_iter().map(|d| format!("{pad}{d};")));
                v.extend(self.s.group(own).into_iter().map(|d| format!("{pad}{d};")));
                for (at, text) in procs { let more = "  ".repeat(ind.saturating_sub(at)); v.extend(text.into_iter().map(|l| if l.is_empty() { l } else { more.clone() + &l.replace('\n', &format!("\n{more}")) })); }
                v.extend(self.block(&rest, ind, last));
                v.push(format!("{pad}END;"));
                v
            }
        }
    }

    /// Whether a temporary is declared elsewhere than at the procedure's top.
    pub fn placed_tmp(&self, id: u32) -> bool { self.loop_tmps.borrow().contains(&id) || self.scope_tmps.borrow().values().any(|v| v.contains(&id)) }

    /// Whether the text has the name of any of the variables.
    pub fn names_any(&self, fs: &[Field], text: &str) -> bool {
        let names: Vec<String> = fs.iter().map(|f| self.id(f.sei)).collect();
        text.split(|c: char| !c.is_alphanumeric()).any(|w| names.iter().any(|n| n == w))
    }

    pub fn enable_text(&self, k: u32, ind: usize) -> String {
        let t = self.phrase(k, ind + 1);
        if t.len() == 1 { t[0].trim_start().to_string() } else { format!("{{\n{};\n{}  }}", t.join(";\n"), "  ".repeat(ind)) }
    }

    /// The first assignments, as first values of the variables they set
    /// (in the order of declaration), and how many statements those are.
    pub fn first_values(&self, fs: &[Field], b: &[A]) -> (HashMap<SEIndex, String>, usize, HashSet<SEIndex>) {
        let s = self.s;
        let mut init: HashMap<SEIndex, String> = HashMap::new();
        let mut k = 0;
        let mut next = 0;
        // variables declared together, after the first
        let mut with = HashSet::new();
        while let Some(A::S(_, S::Set(d, x))) = b.get(k) {
            if let E::Set(..) = &**x {
                let mut all = vec![d];
                let mut x = x;
                while let E::Set(d, y) = &**x { all.push(d); x = y; }
                let at: Option<Vec<usize>> = all.iter().map(|d| {
                    let id = match &***d { E::Loc { lvl: 0, v, .. } if *v != 0 => *v, E::Glo { .. } => match self.cx.place(d, 0) { Some(Place { root: Root::Var(id), sel, .. }) if sel.is_empty() => id, _ => return None }, _ => return None };
                    fs.iter().position(|f| f.sei == id && d.words() == s.words(f.ty))
                }).collect();
                let Some(at) = at else { break };
                if at[0] < next || at.windows(2).any(|w| w[1] != w[0] + 1) || at.iter().any(|&i| s.type_text(fs[i].ty) != s.type_text(fs[at[0]].ty)) { break; }
                if x.any(&mut |e| match e { E::Loc { v, .. } | E::LA { v, .. } => fs[at[0]..].iter().any(|f| f.sei == *v), E::Tmp { .. } => true, _ => false }) { break; }
                let t = format!(" ← {}", self.given(x, fs[at[0]].ty));
                for &i in &at { init.insert(fs[i].sei, t.clone()); if i != at[0] { with.insert(fs[i].sei); } }
                next = at[at.len() - 1] + 1;
                k += 1;
                continue;
            }
            // variables declared together, words that are copied from one to the next
            if let Some((i, n)) = self.copied(fs, &b[k..]).filter(|c| c.0 >= next) {
                let t = format!(" ← {}", self.given(x, fs[i].ty));
                for j in i..i + n { init.insert(fs[j].sei, t.clone()); if j > i { with.insert(fs[j].sei); } }
                next = i + n;
                k += n;
                continue;
            }
            // an array or a record stored part by part
            if let Some((i, row, n)) = self.by_parts(fs, &b[k..]) {
                let t = self.trouble.borrow().len();
                let v = self.given(&row, fs[i].ty);
                let fits = self.trouble.borrow().len() == t;
                self.trouble.borrow_mut().truncate(t);
                if i >= next && fits {
                    init.insert(fs[i].sei, format!(" ← {v}"));
                    next = i + 1;
                    k += n;
                    continue;
                }
            }
            let whole = if let E::Mem { p, off: 0, n } = &**d { if let E::LA { lvl: 0, wd, v } = &**p { x_loc(*wd, *n, *v) } else { None } } else { None };
            let d = whole.as_ref().unwrap_or(d);
            if let Some(v) = var_of(d) { if let Some(i) = fs.iter().position(|f| f.sei == v) { if i + 1 >= next && self.by_type(d, x) && !(whole.is_none() && self.implied(fs[i].ty, x).is_some() && self.cx.asks(super::ways::Kind::Said, d)) { init.entry(v).or_default(); next = i + 1; k += 1; continue; } } }
            let id = match &**d { E::Loc { lvl: 0, v, .. } if *v != 0 => *v, E::Glo { .. } => match self.cx.place(d, 0) { Some(Place { root: Root::Var(id), sel, .. }) if sel.is_empty() => id, _ => break }, _ => break };
            let Some(i) = fs.iter().position(|f| f.sei == id) else { break };
            if i < next || d.words() != s.words(fs[i].ty) { break; }
            // it can only name what is declared before it
            if x.any(&mut |e| match e { E::Loc { v, .. } | E::LA { v, .. } => fs[i..].iter().any(|f| f.sei == *v), E::Tmp { .. } => true, _ => false }) { break; }
            if let Some(t) = self.implied(fs[i].ty, x) { let t = t && !self.cx.asks(super::ways::Kind::Said, d); init.insert(id, if t { String::new() } else if let Some(n) = room(x) { format!(" ← [{n}]") } else { format!(" ← {}", self.given(x, fs[i].ty)) }); }
            next = i + 1;
            k += 1;
            // the end of an array that a word's part closes
            while init.get(&id).is_some_and(|t| t.is_empty()) && matches!(&**x, E::All(a, _) if matches!(&**a, E::K(0))) {
                let Some(A::S(_, S::Set(q, z))) = b.get(k) else { break };
                let E::Bits { e, .. } = &**q else { break };
                let of = match &**e { E::Loc { lvl: 0, v, .. } => *v, E::Mem { p, .. } => if let E::LA { lvl: 0, v, .. } = &**p { *v } else { 0 }, _ => 0 };
                if of != id || !matches!(&**z, E::K(0)) { break; }
                k += 1;
            }
        }
        (init, k, with)
    }
    /// `b ← x; a ← b`, for `a, b: T ← x`: the first of the variables, and how many.
    fn copied(&self, fs: &[Field], b: &[A]) -> Option<(usize, usize)> {
        let var = |d: &X| match &**d { E::Loc { lvl: 0, v, n, .. } if *v != 0 && *n > 2 => fs.iter().position(|f| f.sei == *v && self.s.words(f.ty) == *n), _ => None };
        let A::S(_, S::Set(d, x)) = b.first()? else { return None };
        let last = var(d)?;
        let (mut i, mut n) = (last, 1);
        while let Some(A::S(_, S::Set(q, y))) = b.get(n) {
            if i == 0 || var(q) != Some(i - 1) || var(y) != Some(i) || self.s.type_text(fs[i].ty) != self.s.type_text(fs[i - 1].ty) { break; }
            i -= 1;
            n += 1;
        }
        if n < 2 || x.any(&mut |e| match e { E::Loc { v, .. } | E::LA { v, .. } => fs[i..].iter().any(|f| f.sei == *v), E::Tmp { .. } => true, _ => false }) { return None; }
        Some((i, n))
    }
    /// The variable that the first statements store part by part, in order,
    /// its value, and how many statements that takes.
    fn by_parts(&self, fs: &[Field], b: &[A]) -> Option<(usize, X, usize)> {
        let part = |a: &A| match a {
            A::S(_, S::Set(d, x)) => match &**d {
                E::Loc { lvl: 0, wd, n, v } if *v != 0 => Some((*wd, *n, *v, x.clone())),
                E::Mem { p, off, n } => if let E::LA { lvl: 0, wd, v } = &**p { if *v != 0 { Some((*wd + *off as u32, *n, *v, x.clone())) } else { None } } else { None },
                E::Glo { wd, n, .. } => match self.cx.place(d, 0) { Some(Place { root: Root::Var(id), .. }) => Some((*wd, *n, id, x.clone())), _ => None },
                _ => None,
            },
            _ => None,
        };
        let (base, _, id, _) = part(b.first()?)?;
        let i = fs.iter().position(|f| f.sei == id)?;
        let size = self.s.words(fs[i].ty);
        let (mut at, mut st) = (0, vec![]);
        while at < size {
            let (wd, n, v, x) = part(b.get(st.len())?)?;
            if v != id || wd != base + at || at + n > size { return None; }
            if x.any(&mut |e| match e { E::Loc { v, .. } | E::LA { v, .. } => fs[i..].iter().any(|f| f.sei == *v), E::Tmp { .. } => true, _ => false }) { return None; }
            // (one part copied from another)
            let global = matches!(b.first(), Some(A::S(_, S::Set(d, _))) if matches!(&**d, E::Glo { .. }));
            if global && x.any(&mut |e| matches!(e, E::Glo { wd, .. } | E::GA { wd, .. } if *wd >= base && *wd < base + size)) { return None; }
            st.push((at * 16, n * 16, x));
            at += n;
        }
        if st.len() < 2 { return None; }
        let k = st.len();
        Some((i, Rc::new(E::Row { t: fs[i].ty, st, n: size }), k))
    }
    /// Strings declared with their size, wherever the code sets them up.
    pub fn rooms(&self, fs: &[Field], b: &mut Vec<A>) -> HashMap<SEIndex, String> {
        fn go(fs: &[Field], b: &mut Vec<A>, turns: bool, m: &mut HashMap<SEIndex, String>) {
            b.retain_mut(|a| {
                match a {
                    A::S(_, S::Set(d, v)) => if let (E::Loc { lvl: 0, v: id, .. }, Some(n)) = (&**d, room(v)) {
                        if fs.iter().any(|f| f.sei == *id) && !m.contains_key(id) {
                            m.insert(*id, format!(" ← [{n}]"));
                            // the code empties it on every turn
                            if turns { (*d, *v) = (x(mem(d.clone(), 0, 1)), x(E::K(0))); return true; }
                            return false;
                        }
                    },
                    A::If(_, a, b) | A::Block(_, a, b) => { go(fs, a, turns, m); go(fs, b, turns, m); }
                    A::Loop(_, _, b) => go(fs, b, true, m),
                    A::Enable(_, b) | A::Scope(_, b) => go(fs, b, turns, m),
                    A::Select(_, arms, d) => { for a in arms { go(fs, &mut a.1, turns, m); } go(fs, d, turns, m); }
                    _ => {}
                }
                true
            });
        }
        let mut m = HashMap::new();
        go(fs, b, false, &mut m);
        m
    }
    /// Declarations of variables, with the first assignments that can go in them.
    pub fn with_inits(&self, fs: &[Field], b: &[A]) -> (Vec<String>, Vec<A>) {
        let s = self.s;
        let mut b = b.to_vec();
        let rooms = self.rooms(fs, &mut b);
        let (mut init, k, with) = self.first_values(fs, &b);
        init.extend(rooms);
        let mut out: Vec<String> = vec![];
        for f in fs { if let (true, Some(t)) = (s.st.id_immutable(f.sei) && !changed(&b[k..], f.sei), init.get_mut(&f.sei)) { if let Some(v) = t.strip_prefix(" ← ") { *t = format!(" = {v}"); } } }
        let list: Vec<(bool, (String, String))> = fs.iter().map(|f| (with.contains(&f.sei), (self.id(f.sei), format!("{}{}", s.type_text(f.ty), init.get(&f.sei).cloned().unwrap_or_else(|| if self.not_set(f.ty) { " ← NULL".into() } else { String::new() }))))).collect();
        let mut run: Vec<(String, String)> = vec![];
        for (with, x) in list {
            if with { if let Some((names, _)) = out.last_mut().and_then(|l| l.split_once(": ")) { let l = format!("{names}, {}: {}", x.0, x.1); out.pop(); out.push(l); continue; } }
            if x.1.contains(" ← ") || x.1.contains(" = ") { out.extend(s.group(std::mem::take(&mut run))); out.push(format!("{}: {}", x.0, x.1)); } else { run.push(x); } }
        out.extend(s.group(run));
        (out, b.split_off(k))
    }
    /// Whether a constant stored in these bits of a record is the defaults of
    /// the fields there, with zeros for what has none.
    fn filled(&self, t: Ty, off: u32, size: u32, v: &X) -> bool {
        let s = self.s;
        let k = match &**v { E::K(k) => *k as u64, E::KK(k) => ((*k & 0xffff) << 16 | *k >> 16) as u64, _ => return false };
        let u = s.under(t);
        if u == 0 || s.tag(t) != tc::RECORD || size > 32 { return false; }
        let end = off + size;
        // what each bit has to be
        let mut want = 0u64;
        let mut known = 0;
        let mut put = |bit: u32, bits: u32, k: u64| { if bits <= 32 && bit >= off && bit + bits <= end { want |= (k & ((1u64 << bits) - 1)) << (end - bit - bits); true } else { bit >= end || bit + bits <= off } };
        for f in s.fields(t) {
            if s.tag(f.ty) == tc::UNION { continue; }
            let d = s.default_known(f.sei);
            let d = if d.is_empty() { s.type_default_known(f.ty) } else { d };
            if d.is_empty() || d.starts_with(" ← NULL") || d.starts_with(" ← TRASH") { continue; }
            let value = match d.trim_start_matches(" ← ") { "FALSE" | "NIL" | "0" => 0, "TRUE" => 1, t if t.starts_with("LOOPHOLE[0,") => 0, _ => match s.default_const(f.sei) { Some(k) => k as u64, None => { if f.bit < end && off < f.bit + f.bits { return false; } continue } } };
            if !put(f.bit, f.bits, value) { return false; }
            if f.bit >= off && f.bit + f.bits <= end { known += f.bits; }
        }
        // the tag of `x: read Operation`
        if s.st.rec_linked(u) && s.st.rec_link_type(u) != t {
            if let Some(un) = s.union_of(s.st.rec_link_type(u)).filter(|&un| s.st.union_controlled(un)) {
                let tag = s.st.union_tag_sei(un);
                let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                let (bit, bits) = (a.wd * 16 + a.bd, s.st.id_info(tag));
                if bit >= off && bit + bits <= end { if !put(bit, bits, k >> (end - bit - bits)) { return false; } known += bits; }
            }
        }
        // (a whole word is stored only when all of it has a value)
        known > 0 && want == k && (known == size || size % 16 != 0)
    }
    /// Whether `v` is what these words of a record have by themselves.
    pub fn first_words(&self, t: Ty, at: u32, n: u32, v: &X) -> bool {
        let Some(w) = self.words(v) else { return false };
        let (at, all) = (at as usize, self.s.words(t) as usize);
        let (mut mask, mut val) = (vec![0u16; all], vec![0u16; all]);
        self.default_bits(t, 0, &mut mask, &mut val, 0);
        w.len() == n as usize && at + w.len() <= all && (0..w.len()).all(|i| mask[at + i] != 0 && val[at + i] == w[i])
    }
    /// The same for any bits of the variable; what is in no field is 0.
    fn first_bits(&self, t: Ty, off: u32, size: u32, v: &X) -> bool {
        let s = self.s;
        let all = s.words(t) as usize;
        if s.tag(t) != tc::RECORD || (off + size) as usize > all * 16 { return false; }
        let w = if size < 16 { let E::K(k) = &**v else { return false }; vec![*k] } else { let Some(w) = self.words(v) else { return false }; w };
        if size >= 16 && (off % 16 != 0 || w.len() * 16 != size as usize) || size < 16 && off % 16 + size > 16 { return false; }
        let (mut mask, mut val) = (vec![0u16; all], vec![0u16; all]);
        self.default_bits(t, 0, &mut mask, &mut val, 0);
        let mut held = vec![0u16; all];
        for f in s.fields(t) { for b in f.bit..f.bit + f.bits { if let Some(h) = held.get_mut(b as usize / 16) { *h |= 0x8000 >> (b % 16); } } }
        let mut some = false;
        let fits = (0..size).all(|i| {
            let (at, b) = ((off + i) as usize / 16, 0x8000u16 >> ((off + i) % 16));
            let is = if size < 16 { w[0] >> (size - 1 - i) & 1 != 0 } else { w[i as usize / 16] & 0x8000 >> (i % 16) != 0 };
            some |= mask[at] & b != 0;
            if mask[at] & b != 0 { (val[at] & b != 0) == is } else { held[at] & b == 0 && !is }
        });
        fits && (some || size < 16)
    }
    /// Whether `d ← v` is what declaring a record does by itself: a field, or
    /// all of them, getting the defaults.
    pub fn by_type(&self, d: &X, v: &X) -> bool {
        let s = self.s;
        let whole = |e: &X| match &**e { E::Loc { lvl: 0, wd, n, v } if *v != 0 => Some((*wd, *n, *v)), E::Mem { p, off, n } => match &**p { E::LA { lvl: 0, wd, v } if *v != 0 => Some((wd + *off as u32, *n, *v)), _ => None }, _ => None };
        let (word, bits) = if let E::Bits { e, pos, size } = &**d { (whole(e), Some((*pos, *size))) } else { (whole(d), None) };
        let Some((wd, n, id)) = &word else { return false };
        let at = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(*id)).wd;
        if *wd < at { return false; }
        let (mut off, mut ty) = ((*wd - at) * 16 + bits.map_or(0, |b| b.0), s.st.id_type(*id));
        if off == 0 && bits.is_none() && *n == s.words(ty) && self.empty(ty, v) { return true; }
        let size = bits.map_or(n * 16, |b| b.1);
        if self.filled(ty, off, size, v) { return true; }
        if bits.is_none() && self.first_words(ty, off / 16, size / 16, v) || self.first_bits(ty, off, size, v) { return true; }
        loop {
            let u = s.under(ty);
            if u == 0 || s.tag(ty) != tc::RECORD { return false; }
            // the tag of `x: read Operation`
            let unused = 16u32.saturating_sub(s.bits(ty).max(1));
            if s.st.rec_linked(u) && s.st.rec_link_type(u) != ty {
                if let (Some(un), E::K(_)) = (s.union_of(s.st.rec_link_type(u)).filter(|&un| s.st.union_controlled(un)), &**v) {
                    let tag = s.st.union_tag_sei(un);
                    let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                    // (in a record of less than a word, with the unused bits before it)
                    let end = a.wd * 16 + a.bd + s.st.id_info(tag) + unused;
                    if off + size == end && (off == a.wd * 16 + a.bd + unused || off == 0 && end == s.st.id_info(tag) + unused) { return true; }
                }
                // (one whose variants aren't among these symbols: what no field has)
                if s.union_of(s.st.rec_link_type(u)).is_none() && bits.is_some() && matches!(&**v, E::K(_)) && !s.fields(ty).iter().any(|f| f.bit + unused < off + size && off < f.bit + f.bits + unused) { return true; }
            }
            let fs = s.fields(ty);
            if off == 0 && size == s.words(ty) * 16 && !fs.is_empty() {
                let ds: Vec<String> = fs.iter().map(|f| s.default_known(f.sei)).collect();
                if ds.iter().all(|d| !d.is_empty()) {
                    let t = format!(" ← [{}]", ds.iter().map(|d| d.trim_start_matches(" ← ")).collect::<Vec<_>>().join(", "));
                    if same_default(&self.expr(v, ty), &t) { return true; }
                }
            }
            // several fields at once
            let many: Vec<&Field> = fs.iter().filter(|f| off <= f.bit && f.bit + f.bits <= off + size).collect();
            if many.len() > 1 && bits.is_none() && many.iter().map(|f| f.bits).sum::<u32>() == size && many.iter().all(|f| f.bit % 16 == 0 && f.bits % 16 == 0) {
                return many.iter().all(|f| {
                    let d = s.default_known(f.sei);
                    let v = x(sub_e(v.clone(), (f.bit - off) / 16, f.bits / 16));
                    !d.is_empty() && self.is_default(&v, &self.expr(&v, f.ty), f.sei, &d)
                });
            }
            let Some(f) = fs.iter().find(|f| f.bit <= off && off + size <= f.bit + f.bits) else { return false };
            if f.bit == off && f.bits == size { let d = s.default_known(f.sei); if !d.is_empty() { return self.is_default(v, &self.expr(v, f.ty), f.sei, &d); } }
            off -= f.bit;
            ty = f.ty;
        }
    }
    /// The words that a variable of type `t` begins with by itself, and which
    /// of their bits have a value.
    fn default_bits(&self, t: Ty, bit: u32, mask: &mut [u16], val: &mut [u16], depth: u32) {
        let s = self.s;
        if depth > 6 || s.tag(t) != tc::RECORD { return; }
        let mut put = |bit: u32, bits: u32, w: &[u16]| {
            if bits % 16 == 0 && bit % 16 == 0 { for (i, &k) in w.iter().enumerate() { let at = bit as usize / 16 + i; if at < mask.len() { mask[at] = 0xffff; val[at] = k; } } }
            else if bit % 16 + bits <= 16 && w.len() == 1 {
                let (at, sh, m) = (bit as usize / 16, 16 - bit % 16 - bits, ((1u32 << bits) - 1) as u16);
                if at < mask.len() { mask[at] |= m << sh; val[at] = val[at] & !(m << sh) | (w[0] & m) << sh; }
            }
            // (an array whose last word is not full)
            else if bit % 16 == 0 && w.len() == bits.div_ceil(16) as usize {
                for (i, &k) in w.iter().enumerate() {
                    let at = bit as usize / 16 + i;
                    let m = if i + 1 == w.len() { !(0xffffu32 >> (bits % 16)) as u16 } else { 0xffff };
                    if at < mask.len() { mask[at] |= m; val[at] = val[at] & !m | k & m; }
                }
            }
        };
        if !s.st.se_is_cons(t) { if let Some(w) = s.type_default_words(t) { return put(bit, s.words(t) * 16, &w); } }
        let mut inner = vec![];
        for f in s.fields(t) {
            if s.tag(f.ty) == tc::UNION { continue; }
            match s.default_words(f.sei).or_else(|| s.type_default_words(f.ty)) {
                Some(w) => put(bit + f.bit, f.bits, &w),
                None if s.tag(f.ty) == tc::TRANSFER => put(bit + f.bit, f.bits, &vec![0; s.words(f.ty) as usize]),
                None => inner.push(f),
            }
        }
        for f in inner { if f.bit % 16 == 0 { self.default_bits(f.ty, bit + f.bit, mask, val, depth + 1); } }
    }
    /// Whether a variable of this type, with no first value in the code, has to
    /// say so: its fields have defaults, or may have none.
    fn not_set(&self, t: Ty) -> bool {
        let s = self.s;
        // (NIL without it)
        if s.tag(t) == tc::TRANSFER { return s.voidable(t); }
        if s.tag(t) != tc::RECORD { return false; }
        s.st.rec_default(s.under(t)) && s.st.rec_voidable(s.under(t))
    }
    /// NIL for a procedure variable (or an array of them), which any gets.
    fn empty(&self, t: Ty, v: &X) -> bool {
        let s = self.s;
        // (a named type can have another default)
        if !s.st.se_is_cons(t) && !s.type_default_known(t).is_empty() { return false; }
        let zero = |v: &X| matches!(&**v, E::K(0) | E::KK(0));
        match s.tag(t) { tc::TRANSFER => zero(v), tc::ARRAY => s.tag(s.st.arr_component_type(s.under(t))) == tc::TRANSFER && matches!(&**v, E::All(k, _) if zero(k)), _ => false }
    }
    /// A first value: Some(true) when the type gives it by itself.
    fn implied(&self, t: Ty, x: &X) -> Option<bool> {
        let s = self.s;
        if room(x).is_some() { return Some(false); }
        let u = s.under(t);
        if self.empty(t, x) { return Some(true); }
        if (u == s.under(T_CONDITION) || u == s.under(T_LOCK)) && matches!(&**x, E::K(_) | E::KK(_)) { return Some(true); }
        if !s.st.se_is_cons(t) {
            let d = s.type_default_known(t);
            if !d.is_empty() && !d.contains('|') && same_default(&self.expr(x, t), &d) { return Some(true); }
        }
        Some(false)
    }

    fn control(&self, x: &X, _f: &mut String) -> (String, Ty) {
        match &**x {
            E::Loc { v: id, .. } if self.loop_vars.borrow().contains(id) => { let t = self.s.st.id_type(*id); (format!("{}: {}", self.id(*id), self.s.type_text(t)), t) }
            E::Tmp { id, .. } if self.loop_tmps.borrow().contains(id) => (format!("{}: CARDINAL", self.tmp(*id)), T_CARD),
            _ => self.dest(x),
        }
    }

    /// What a condition says of variant records' tags, for what depends on it.
    fn told(&self, c: &X) {
        match &**c {
            E::AndIf(a, b) => { self.told(a); self.told(b); }
            E::Bin { op: Op::Eq, a: on, b: k, w: 1, .. } => if let (E::K(k), Some((un, base))) = (&**k, self.tag_of(on)) {
                if let Some(c) = self.s.case_for(un, *k as u32) { self.cx.variants.borrow_mut().push((base, String::new(), c)); }
            },
            _ => {}
        }
    }
    /// The variant part of a record and the record's text, where an expression is a tag.
    fn tag_of(&self, on: &X) -> Option<(Ty, String)> {
        let s = self.s;
        let mut p = self.cx.place(on, 0)?;
        let Some(Sel::Field(tag)) = p.sel.pop() else { return None };
        let rec = self.step_type(&p)?;
        let un = s.union_of(rec)?;
        if s.id(s.st.union_tag_sei(un)) != tag { return None; }
        // worth it when an arm uses the variant
        let base = if p.sel.is_empty() { match &p.root { Root::Ptr(x) => self.at(x, 0, PRIM), _ => self.place_text(&p)? } } else { self.place_text(&p)? };
        Some((un, base))
    }
    fn if_text(&self, c: &X, a: &[A], b: &[A], ind: usize, last: bool) -> Vec<String> {
        let pad = "  ".repeat(ind);
        let c = self.expr(c, T_BOOL);
        if b.is_empty() { return self.hang(format!("IF {c} THEN"), a, ind, last, ";"); }
        // a dangling ELSE
        let open = matches!(a.last(), Some(A::If(..)));
        let mut v = if open { let mut v = vec![format!("{pad}IF {c} THEN {{")]; v.extend(self.block(a, ind + 1, last)); v.push(format!("{pad}  }}")); v } else { self.hang(format!("IF {c} THEN"), a, ind, last, "") };
        if let [A::If(..)] = &b[..] {
            let w = self.stmt(&b[0], ind, last);
            v.push(format!("{pad}ELSE {}", w[0].trim_start()));
            v.extend(w.into_iter().skip(1));
        } else { v.extend(self.hang("ELSE".into(), b, ind, last, ";")); }
        v
    }

    /// `WITH x SELECT FROM` for a SELECT on a variant record's tag.
    fn with(&self, on: &X, arms: &[(Vec<X>, Vec<A>)], other: &[A], ind: usize, last: bool, used: bool) -> Option<Vec<String>> {
        let s = self.s;
        let (un, base) = self.tag_of(on)?;
        let pad = "  ".repeat(ind);
        let mut v = vec![];
        let mut k = 0;
        // (a variable of that name that an arm uses would be hidden)
        let hides = |n: &str| arms.iter().any(|(_, b)| { let mut u = false; super::tree::each(b, &mut |e| u |= e.any(&mut |e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if *v != 0 && self.id(*v) == n))); u });
        let name = loop { let n = if k == 0 { "v".to_string() } else { format!("v{k}") }; if !self.cx.variants.borrow().iter().any(|x| x.1 == n) && !hides(&n) { break n; } k += 1; };
        let plain = self.trouble.borrow().len();
        let _ = plain;
        // (`WITH` it is even if no arm has a use for it: it names the record more often)
        let mut used = used && !self.cx.asks(super::ways::Kind::Tagged, on);
        for (ks, b) in arms {
            let cs: Option<Vec<SEIndex>> = ks.iter().map(|k| if let E::K(q) = &**k { s.case_for(un, *q as u32) } else { None }).collect();
            let cs = cs?;
            let n = self.cx.variants.borrow().len();
            if let [c] = cs[..] { self.cx.variants.borrow_mut().push((base.clone(), name.clone(), c)); }
            let h = self.hang(format!("{} =>", cs.iter().map(|&c| s.id(c)).collect::<Vec<_>>().join(", ")), b, ind + 1, last, ";");
            self.cx.variants.borrow_mut().truncate(n);
            used |= h.iter().any(|l| has_word(l, &name));
            v.extend(h);
        }
        if !used { return None; }
        v.insert(0, format!("{pad}WITH {name}: {base} SELECT FROM"));
        v.extend(if other.is_empty() { vec![format!("{pad}  ENDCASE;")] } else { self.hang("ENDCASE =>".into(), other, ind + 1, last, ";") });
        Some(v)
    }
    fn step_type(&self, p: &Place) -> Option<Ty> {
        let s = self.s;
        let mut t = match &p.root {
            Root::Var(id) => var_type(s, *id), Root::Ptr(x) => s.referent(s.bare(self.cx.ty(x)))?.0, Root::Val(x) => self.cx.ty(x), Root::Desc(x) => s.descriptor(self.cx.ty(x))?.0,
            Root::Rel(_, r) => s.referent(s.range_root(s.st.rel_offset_type(s.range_root(self.cx.ty(r)))))?.0,
        };
        for x in &p.sel {
            t = match x {
                Sel::Field(n) => s.fields(t).into_iter().find(|f| f.name == *n).map(|f| f.ty)?,
                Sel::Variant(c) => *c,
                Sel::Index(..) => { let u = s.under(t); match s.st.cons_tag(u) { tc::ARRAY => s.st.arr_component_type(u), tc::SEQUENCE => s.st.seq_component_type(u), _ => return None } }
                _ => return None,
            };
        }
        Some(t)
    }

    fn simple(&self, st: &S) -> Vec<String> {
        match st {
            S::Set(d, x) => {
                if matches!(&**d, E::Elem { .. }) && self.cx.place(d, 0).is_none() {
                    let (p, f) = field_of(d);
                    return self.simple(&S::Do(Rc::new(E::Inst { code: vec![0o164], args: vec![x.clone(), p, f], n: 0 })));
                }
                if let E::Row { t: rt @ 1..NO_TYPE, st, .. } = &**x {
                    if self.s.tag(*rt) == tc::UNION {
                        let y = self.val(d, 0);
                        let t = self.cx.place(d, 0).map_or(y.ty, |p| p.ty);
                        return match self.variant_part(t, st) { Some((f, v)) => vec![format!("{}.{f} ← {v}", y.s.strip_suffix('^').unwrap_or(&y.s))], None => { self.bad("a variant part"); vec![] } };
                    }
                }
                if let (E::Row { t: NO_TYPE, st, .. }, E::Mem { p, off, .. }) = (&**x, &**d) {
                    let (t, r) = self.widths(st);
                    let l = if p.words() == 2 { "LONG " } else { "" };
                    if *off == 0 { return vec![format!("LOOPHOLE[{}, {l}POINTER TO {t}]^ ← {r}", self.expr(p, 0))]; }
                    // (that far into a record, so that the code is the same)
                    let at = self.type_op(&format!("At{off}{t}"), format!("RECORD [a: ARRAY [0..{off}) OF CARDINAL, f: {t}]"));
                    return vec![format!("LOOPHOLE[{}, {l}POINTER TO {at}].f ← {r}", self.expr(p, 0))];
                }
                if let (E::Row { t: t @ 1..NO_TYPE, .. }, E::Mem { p, off: 0, .. }) = (&**x, &**d) {
                    let own = Rc::new(mem(p.clone(), 0, d.words()));
                    if !matches!(&**p, E::Bin { .. }) {}
                    // (what is there is of that type)
                    else if self.cx.place(&own, 0).is_some_and(|k| k.ty != 0 && self.s.same(k.ty, *t)) { if own != *d { return self.simple(&S::Set(own, x.clone())); } }
                    else {
                        let q = self.s.pointer_to(*t, p.words() == 2);
                        let q = if q != 0 { self.s.type_text(q) } else { format!("{}POINTER TO {}", if p.words() == 2 { "LONG " } else { "" }, self.s.type_text(*t)) };
                        return vec![format!("LOOPHOLE[{}, {q}]^ ← {}", self.val(p, 0).s, self.given(x, *t))];
                    }
                }
                // just the variant part
                if let (E::Row { t: rt @ 1..NO_TYPE, st, .. }, E::Loc { .. } | E::Glo { .. } | E::Mem { .. }) = (&**x, &**d) {
                    if let Some(f) = self.s.fields(*rt).into_iter().rfind(|f| self.s.tag(f.ty) == tc::UNION) {
                        if !f.name.is_empty() && !st.is_empty() && st.iter().all(|k| k.0 >= f.bit) && (f.bit > 0 || st.iter().map(|k| k.0).min() > Some(0)) && self.variant_part(*rt, st).is_some() { return self.simple(&S::Set(d.clone(), Rc::new(E::Row { t: f.ty, st: st.clone(), n: d.words() }))); }
                    }
                }
                // a record some of which stays as it was, and can't be left out
                if let (E::Row { t, st, .. }, E::Loc { .. } | E::Glo { .. } | E::Mem { .. }) = (&**x, &**d) {
                    if *t != 0 && *t != NO_TYPE && self.left_out(*t, st) && st.iter().all(|f| f.0 % 16 + f.1 <= 16 || f.0 % 16 == 0 && f.1 % 16 == 0) && !st.iter().any(|f| f.2.acts()) {
                        let pad = self.s.pad(*t);
                        return st.iter().flat_map(|(b, n, y)| {
                            let (b, n) = (&if *b == 0 { 0 } else { b + pad }, &if *b == 0 { n + pad } else { *n });
                            let w = Rc::new(sub_e(d.clone(), b / 16, n.div_ceil(16)));
                            self.simple(&S::Set(if n % 16 == 0 { w } else { Rc::new(E::Bits { e: w, pos: b % 16, size: *n }) }, y.clone()))
                        }).collect();
                    }
                }
                // (nothing of the value is given)
                if matches!(&**x, E::Row { st, .. } if st.is_empty()) { return vec![]; }
                let (mut t, mut ty) = self.dest(d);
                for f in ["BASE", "LENGTH"] { if let Some(q) = t.strip_prefix(f).and_then(|q| q.strip_prefix('[')).and_then(|q| q.strip_suffix(']')) { if q.chars().all(|c| c.is_alphanumeric() || c == '.') { t = format!("{q}.{f}"); } } }
                let n = d.words();
                // a value of another variant than what the pointer is said to be to
                if let E::Row { t: rt @ 1..NO_TYPE, .. } = &**x {
                    let whole = |t: Ty| { let u = self.s.under(t); if u != 0 && self.s.st.cons_tag(u) == tc::RECORD && self.s.st.rec_linked(u) { self.s.st.rec_link_type(u) } else { t } };
                    let rt = &whole(*rt);
                    if whole(ty) != ty && self.s.under(whole(ty)) == self.s.under(*rt) && t.ends_with('^') {
                        let y = self.val(x, 0).s;
                        let own = self.s.type_text(ty);
                        let own = own.split(' ').next().unwrap_or("");
                        if y.starts_with('[') && !y.contains(&format!("{own}[")) { return vec![format!("LOOPHOLE[{}, {}POINTER TO {}]^ ← {y}", t.trim_end_matches('^'), if matches!(&**d, E::Mem { p, .. } if p.words() == 2) { "LONG " } else { "" }, self.s.type_text(*rt))]; }
                    }
                }
                // a record with a variant part and a condition variable is not assigned
                // as a whole, nor are its words, as it has no one length
                if let (E::Row { t: rt @ 1..NO_TYPE, st, .. }, E::Mem { .. }) = (&**x, &**d) {
                    if self.s.tag(*rt) == tc::RECORD && !self.s.st.rec_assignable(self.s.under(*rt)) && self.s.fields(*rt).last().is_some_and(|f| self.s.tag(f.ty) == tc::UNION) && !st.iter().any(|f| f.2.acts()) {
                        let part = self.s.fields(*rt).into_iter().rfind(|f| self.s.tag(f.ty) == tc::UNION);
                        let from = part.as_ref().map_or(u32::MAX, |f| f.bit);
                        let mut out: Vec<String> = st.iter().filter(|f| f.0 < from).flat_map(|(b, n, y)| {
                            let w = Rc::new(sub_e(d.clone(), b / 16, n.div_ceil(16)));
                            if self.s.fields(*rt).iter().any(|f| f.bit <= *b && *b < f.bit + f.bits && [T_CONDITION, T_LOCK].iter().any(|&t| self.s.under(t) == self.s.under(f.ty))) { return vec![format!("{} ← {}", self.raw(&w, None, 0).s, self.expr(y, 0))]; }
                            self.simple(&S::Set(if n % 16 == 0 { w } else { Rc::new(E::Bits { e: w, pos: b % 16, size: *n }) }, y.clone()))
                        }).collect();
                        if let Some(f) = part { out.extend(self.simple(&S::Set(d.clone(), Rc::new(E::Row { t: f.ty, st: st.iter().filter(|f| f.0 >= from).cloned().collect(), n: d.words() })))); }
                        return out;
                    }
                }
                // raw words take the type of the value
                if ty == 0 || self.s.is_unspec(ty) && t.starts_with("LOOPHOLE[") { let w = self.cx.ty(x); if w != 0 && self.s.words(w) == n && !self.transient(w) && (matches!(&**d, E::Mem { .. }) || n > 2) && self.storage(d, 0).s == t { let y = self.storage(d, w); if y.ty != 0 { t = y.s; ty = y.ty; } } }
                // all the results of a call in one variable
                if n > 1 && matches!(&**x, E::Call(c) if self.call_results(c).len() > 1) && self.cx.sym.is_some() && (ty == 0 || self.s.words(ty) == n) {
                    return vec![format!("{t} ← LOOPHOLE[{}, {}]", self.val(x, 0).s, if ty == 0 { raw_type(n) } else { self.s.type_text(ty) })];
                }
                let ty = if ty != 0 && self.s.words(ty) != n && !(self.s.words(ty) == 1 && n == 1) { 0 } else { ty };
                if t.ends_with(".BASE") && matches!(&**x, E::K(0) | E::KK(0)) { return vec![format!("{t} ← NIL")]; }
                vec![format!("{t} ← {}", if ty == 0 { let y = if let E::Row { t: rt @ 1..NO_TYPE, .. } = &**x { format!("LOOPHOLE[{}, {}]", self.typed(x, *rt, ANY), raw_type(n)) } else { self.expr(x, ty) }; if self.foreign(x) || n > 1 && y.starts_with("Fields") { format!("LOOPHOLE[{y}, {}]", raw_type(n)) } else if n > 1 && (t.ends_with(&format!("{}]^", raw_type(n))) || t.ends_with("Unspecified].f")) && !y.starts_with(['[', '@']) && !y.starts_with("LOOPHOLE[") && { let w = self.cx.ty(x); let w = if w == 0 { self.val(x, 0).ty } else { w }; w != 0 && matches!(self.s.tag(w), tc::RECORD | tc::ARRAY | tc::TRANSFER | tc::ZONE | tc::OPAQUE) } { format!("LOOPHOLE[{y}, {}]", raw_type(n)) } else if t.ends_with("LONG UNSPECIFIED]^") && self.s.tag(self.cx.ty(x)) == tc::TRANSFER { format!("LOOPHOLE[{y}, LONG UNSPECIFIED]") } else if !t.ends_with(".BASE") { y } else if y == "LONG[0]" { "NIL".into() } else if y.contains("NEW[") || matches!(&**x, E::Bin { .. }) { format!("LOOPHOLE[{}]", y.replace("THEN LONG[0] ELSE", "THEN NIL ELSE")) } else { y } } else { self.given(x, ty) })]
            }
            S::Extract(ds, x) => {
                let fs = self.results_of(x);
                let mut out: Vec<String> = vec![];
                let mut used = 0;
                for f in &fs {
                    let d = ds.iter().find(|d| d.1 * 16 == f.bit && d.2 * 16 == f.bits);
                    out.push(match d { Some((Some(d), ..)) => { used += 1; self.dest(d).0 } Some((None, ..)) => { used += 1; String::new() } None => String::new() });
                }
                if self.cx.sym.is_none() {
                    // by the words the results take
                    out.clear();
                    let mut at = 0;
                    for (d, o, n) in ds { while at < *o { out.push(String::new()); at += 1; } out.push(d.as_ref().map_or(String::new(), |d| self.dest(d).0)); at += n; }
                } else if used != ds.len() { self.bad(format!("the results of a call: {:?} of {:?}", ds.iter().map(|d| (d.1, d.2)).collect::<Vec<_>>(), fs.iter().map(|f| (f.bit / 16, f.bits)).collect::<Vec<_>>())); }
                // one result as another type
                if let ([(Some(d), o, n)], true) = (&ds[..], fs.len() > 1) {
                    if let Some(f) = fs.iter().find(|f| f.bit == o * 16 && f.bits == n * 16) {
                        let (t, ty) = self.dest(d);
                        if ty != 0 && f.ty != 0 && !f.name.is_empty() && !self.s.assignable(ty, f.ty) { return vec![format!("{t} ← LOOPHOLE[{}.{}]", self.val(x, 0).s, f.name)]; }
                    }
                }
                while out.last().is_some_and(|s| s.is_empty()) { out.pop(); }
                let mut from = self.several(x, &fs);
                // results that go to variables of other types
                if matches!(&**x, E::Call(_)) && !fs.is_empty() && self.cx.sym.is_some() {
                    let to: Vec<Ty> = fs.iter().map(|f| ds.iter().find(|d| d.1 * 16 == f.bit && d.2 * 16 == f.bits).and_then(|d| d.0.as_ref()).map_or(0, |d| self.dest(d).1)).collect();
                    if fs.iter().zip(&to).any(|(f, &t)| t != 0 && f.ty != 0 && self.differ(t, f.ty)) && !fs.iter().zip(&to).any(|(f, &t)| self.transient(if t != 0 { t } else { f.ty })) {
                        let small = fs.iter().zip(&to).any(|(f, &t)| self.s.bits(if t != 0 { t } else { f.ty }) % 16 != 0);
                        let l: Vec<String> = fs.iter().zip(&to).enumerate().map(|(i, (f, &t))| format!("f{i}{}: {}", if small { format!("({}:0..{})", f.bit / 16, f.bits - 1) } else { String::new() }, self.s.type_text(if t != 0 { t } else { f.ty }))).collect();
                        // (a procedure's own type becomes the module's)
                        for (f, &t) in fs.iter().zip(&to) { let t = if t != 0 { t } else { f.ty }; if s_local(self.s, t) { self.type_op(&self.s.id(t), self.s.type_text(self.s.st.id_info(t))); } }
                        let text = format!("{}RECORD [{}]", if small { "MACHINE DEPENDENT " } else { "" }, l.join(", "));
                        let mut name = "Results".to_string();
                        while self.cx.ops.borrow().get(&name).is_some_and(|d| *d != format!("TYPE = {text}")) { name.push('x'); }
                        from = format!("LOOPHOLE[{from}, {}]", self.type_op(&name, text));
                    }
                }
                vec![format!("[{}] ← {from}", out.join(", "))]
            }
            S::Do(e) => match &**e {
                E::Call(c) => {
                    let x = self.val(e, 0).s;
                    // results that nobody takes
                    let has = c.n > 0 || !self.call_results(c).is_empty();
                    vec![if has && !matches!(c.to, Callee::Sys(k) if k != 0o41) { format!("[] ← {x}") } else { x }]
                }
                E::Set(d, x) => { let (t, ty) = self.dest(d); vec![format!("{t} ← {}", self.expr(x, ty))] }
                E::Inst { code, args, .. } if matches!((&code[..], &args[..]), ([0o244], [a]) if matches!(&**a, E::Call(_))) => self.simple(&S::Do(args[0].clone())),
                // (one that tells constants of the code by their address)
                E::Inst { .. } if self.cx.sym.is_none() && super::opt::copied(e).is_some() => { let (d, v) = super::opt::copied(e).unwrap(); self.simple(&S::Set(d, v)) }
                E::Inst { n, .. } => { let x = self.val(e, 0).s; vec![if *n > 0 { format!("[] ← {x}") } else { x }] }
                // only what has an effect
                e => { let mut out = vec![]; self.acts(e, &mut out); out }
            },
            S::Wait(c, k) => vec![format!("WAIT {}{}", self.cond_var(c), k.map(|k| format!("[{}]", self.catch_text(k).trim_start())).unwrap_or_default())],
            S::Notify(c, all) => vec![format!("{} {}", if *all { "BROADCAST" } else { "NOTIFY" }, self.cond_var(c))],
            // (as ProcessOperations has them, where no ENTRY procedure does it)
            S::Lock(l) => { let f = self.lock_op("Enter", "BOOLEAN", 0o361); vec![format!("UNTIL {f}[{}] DO NULL ENDLOOP", self.val(l, 0).s)] }
            S::Unlock(l) => { let f = self.lock_op("Exit", "", 0o362); vec![format!("{f}[{}]", self.val(l, 0).s)] }
        }
    }
    fn acts(&self, e: &E, out: &mut Vec<String>) {
        if matches!(e, E::Call(_) | E::Inst { .. } | E::Set(..)) { out.extend(self.simple(&S::Do(Rc::new(e.clone())))); return; }
        if matches!(e, E::Cond { .. } | E::Case { .. } | E::AndIf(..) | E::OrIf(..)) { if e.acts() { if self.cx.sym.is_some() { self.bad("a value that isn't used"); } else { out.push(format!("[] ← {}", self.expr(e, 0))); } } return; }
        e.map(&mut |k| { if k.acts() { self.acts(k, out); } k.clone() });
    }
    /// Types of which neither can be given to the other.
    fn differ(&self, to: Ty, from: Ty) -> bool {
        let s = self.s;
        if s.assignable(to, from) || s.words(to) != s.words(from) { return false; }
        match (s.referent(to), s.referent(from)) { (Some(p), Some(q)) => !s.is_unspec(p.0) && !s.is_unspec(q.0) && !s.same(p.0, q.0) && (s.enough(p.0) && s.enough(q.0) || s.tag(p.0) != s.tag(q.0)), (None, None) => { let (a, b) = (s.tag(s.range_root(to)), s.tag(s.range_root(from))); a != b || matches!(a, tc::OPAQUE | tc::ENUMERATED | tc::RECORD) } _ => true }
    }
    /// A value of a type that this module has no name for.
    fn foreign(&self, e: &X) -> bool { matches!(&**e, E::Call(c) if matches!(c.to, Callee::Inline(k) if self.cx.inlines[k as usize].results.first().is_some_and(|r| r.ty == 0 && !r.num))) }
    fn call_results(&self, c: &Call) -> Vec<Field> {
        if let Callee::Inline(k) = c.to {
            let i = &self.cx.inlines[k as usize];
            return if i.results.len() > 1 { i.fields() } else { vec![] };
        }
        let t = match &c.to {
            Callee::Sys(0o41) => c.args.last().map_or(0, |d| self.cx.ty(d)),
            Callee::Sys(_) => 0,
            Callee::Value(p) if matches!(&**p, E::Call(j) if j.to == Callee::Sys(0o53)) => { if let E::Call(j) = &**p { return self.process_results(self.cx.ty(&j.args[0])); } 0 }
            to => self.cx.callee_type(to),
        };
        self.s.args(t, true).unwrap_or_default()
    }
    /// The results of a call, or of the calls that a value is chosen from.
    fn results_of(&self, e: &X) -> Vec<Field> {
        match &**e {
            E::Call(c) => self.call_results(c),
            E::Cond { a, b, .. } => { let f = self.results_of(a); if f.is_empty() { self.results_of(b) } else { f } }
            E::Case { arms, other, .. } => arms.iter().map(|a| &a.1).chain([other]).map(|a| self.results_of(a)).find(|f| !f.is_empty()).unwrap_or_default(),
            // a record in memory
            E::Mem { .. } => self.cx.place(e, 0).filter(|p| self.s.tag(p.ty) == tc::RECORD && self.s.words(p.ty) == e.words()).map_or(vec![], |p| self.s.fields(p.ty)),
            _ => vec![],
        }
    }
    /// `[a: x, b: y] ← r`: the address of a record kept while its fields go to
    /// several places, the last of them first.
    pub fn unpacked(&self, v: &mut Vec<A>) {
        let uses = |v: &[A], id: u32| { let mut n = 0; super::tree::each(v, &mut |e| n += e.uses_tmp(id)); n };
        let mut i = 0;
        while i < v.len() {
            super::ways::each_list(&mut v[i], &mut |v| self.unpacked(v));
            i += 1;
            let A::S(_, S::Set(t, p)) = &v[i - 1] else { continue };
            let E::Tmp { id, .. } = &**t else { continue };
            if p.acts() { continue; }
            let mut parts: Vec<(Option<X>, u32, u32)> = vec![];
            for a in &v[i..] {
                let A::S(_, S::Set(d, e)) = a else { break };
                let E::Mem { p: q, off, n } = &**e else { break };
                if q != t || d.uses_tmp(*id) > 0 || parts.first().is_some_and(|p| *off + n > p.1) { break; }
                parts.insert(0, (Some(d.clone()), *off, *n));
            }
            let k = parts.len();
            if k < 2 || uses(&v[i..], *id) as usize != k { continue; }
            // the record that these are the fields of
            let first = parts[0].1;
            let last = &parts[k - 1];
            let Some((base, rec)) = (0..=first).rev().find_map(|base| {
                let small = last.1 + last.2 - base;
                (small..small + 16).find_map(|n| {
                    let m = x(E::Mem { p: p.clone(), off: base, n });
                    let fs = self.results_of(&m);
                    (fs.len() > 1 && parts.iter().all(|p| fs.iter().any(|f| f.bit == (p.1 - base) * 16 && f.bits == p.2 * 16 && !f.name.is_empty()))).then_some((base, m))
                })
            }) else { continue };
            for p in &mut parts { p.1 -= base; }
            let A::S(pc, _) = v[i + k - 1] else { unreachable!() };
            v[i - 1] = A::S(pc, S::Extract(parts, rec));
            v.drain(i..i + k);
        }
    }
    fn words_at(&self, wd: u32, n: u32) -> Option<Vec<u16>> { if self.cx.u.hole(wd, n) { return None; } (wd..wd + n).map(|w| super::lift::word(&self.cx.u.code, w as usize)).collect() }
    /// `IF c THEN f[] ELSE [a, b]`, where f has the results `fs`.
    fn several(&self, e: &X, fs: &[Field]) -> String {
        let arm = |a: &X| if matches!(&**a, E::Cond { .. }) { format!("({})", self.several(a, fs)) } else { self.several(a, fs) };
        match &**e {
            E::Cond { .. } => {
                if let Some(k) = super::tree::case(e) { return self.several(&x(k), fs); }
                let E::Cond { c, a, b, .. } = &**e else { unreachable!() };
                format!("IF {} THEN {} ELSE {}", self.expr(c, T_BOOL), arm(a), arm(b))
            }
            E::Case { on, arms, other, .. } => {
                let (head, kt) = match on { Some(x) => self.numbered(x, arms).unwrap_or_else(|| self.head(x, arms.iter().flat_map(|a| &a.0))), None => ("TRUE".into(), T_BOOL) };
                let mut o = format!("SELECT {head} FROM ");
                for (ks, a) in arms { o += &format!("{} => {}, ", ks.iter().map(|k| if on.is_none() { self.expr(k, T_BOOL) } else { self.test(on.as_ref(), k, kt) }).collect::<Vec<_>>().join(", "), arm(a)); }
                o + &format!("ENDCASE => {}", arm(other))
            }
            _ if e.acts() || matches!(&**e, E::Mem { .. }) => self.val(e, 0).s,
            E::Mem { p, off, n } if matches!(&**p, E::Str { .. }) => { let E::Str { wd, .. } = &**p else { unreachable!() }; self.several(&x(E::Code { wd: wd + off, i: None, n: *n }), fs) }
            E::Code { wd, i: None, n } if self.words_at(*wd, *n).is_some() => self.several(&x(cat_e(self.words_at(*wd, *n).unwrap().into_iter().map(|k| x(E::K(k))).collect())), fs),
            _ if !fs.is_empty() && fs.iter().all(|f| f.bit % 16 == 0 && self.s.words(f.ty) * 16 == f.bits) && fs.iter().map(|f| f.bits).sum::<u32>() == e.words() * 16 =>
                format!("[{}]", fs.iter().map(|f| self.given(&x(sub_e(e.clone(), f.bit / 16, f.bits / 16)), f.ty)).collect::<Vec<_>>().join(", ")),
            _ => self.val(e, 0).s,
        }
    }
    fn process_results(&self, t: Ty) -> Vec<Field> { self.s.args(t, true).unwrap_or_default() }

    /// The condition variable at an address.
    fn cond_var(&self, e: &X) -> String {
        let q = if let E::Lp(q) = &**e { q } else { e };
        let m = mem(q.clone(), 0, 2);
        if let Some(p) = self.cx.place(&m, T_CONDITION) { if let Some(t) = self.place_text(&p) { return t; } }
        let x = self.val(e, 0);
        if x.addr.is_none() && !self.s.referent(x.ty).is_some_and(|(r, _)| self.s.under(r) == self.s.under(T_CONDITION)) && self.cx.sym.is_some() { return format!("LOOPHOLE[{}, {}POINTER TO CONDITION]^", x.s, if e.words() == 2 { "LONG " } else { "" }); }
        format!("{}^", paren(&x, PRIM))
    }

    // ------------------------------------------------------ catch phrases

    fn catch_text(&self, k: u32) -> String {
        let ind = self.ind.get();
        let t = self.phrase(k, ind + 2);
        self.ind.set(ind);
        format!(" ! {}", t.join(";\n").trim_start())
    }

    /// The first or last field of a word of a signal's arguments `msg`, which
    /// the code gets by shifting or masking the word.
    fn message_bits(&self, e: &X, msg: &[Field]) -> X {
        let part = |a: &X, pos: u32, size: u32| {
            let E::Mem { p, off, n: 1 } = &**a else { return None };
            if !matches!(&**p, E::MsgPtr) { return None; }
            let at = off * 16 + pos;
            let f = msg.iter().find(|f| f.bit <= at && at + size <= f.bit + f.bits)?;
            let (sel, ty) = self.cx.inside(f.ty, (at - f.bit) as i64, size, &[], 0)?;
            (!sel.is_empty() && ty != 0).then(|| x(E::Bits { e: a.clone(), pos: pos as _, size: size as _ }))
        };
        if let E::Bin { op, w: 1, a, b, .. } = &**e {
            if let E::K(k) = &**b {
                let s = *k as i16;
                let y = match op {
                    Op::Shift if (-15..0).contains(&s) => part(a, 0, (16 + s) as u32),
                    Op::And if *k != 0 && *k != 0xFFFF && k & k.wrapping_add(1) == 0 => part(a, 16 - k.trailing_ones(), k.trailing_ones()),
                    _ => None,
                };
                if let Some(y) = y { return y; }
            }
        }
        x(e.map(&mut |k| self.message_bits(k, msg)))
    }

    /// `Signal => statement; ...`
    fn phrase(&self, k: u32, ind: usize) -> Vec<String> {
        // (the variables around it are a level further out there)
        self.depth.set(self.depth.get() + 1);
        let v = self.phrase_text(k, ind);
        self.depth.set(self.depth.get() - 1);
        v
    }
    fn phrase_text(&self, k: u32, ind: usize) -> Vec<String> {
        let Some(t) = self.catches.borrow().get(&k).cloned() else { self.bad(format!("catch phrase {k}")); return vec!["ANY => NULL".into()] };
        let save = (self.msg.take(), self.results.take());
        let mut out: Vec<String> = vec![];
        let mut arm = |ks: Option<&[X]>, b: &[A]| {
            let (mut names, mut msg, mut res) = (vec![], vec![], vec![]);
            match ks {
                None => names.push("ANY".to_string()),
                Some(ks) => for x in ks {
                    names.push(match &**x { E::KK(0x10000) => "UNWIND".into(), E::KK(0x20000) => "ABORTED".into(), _ => self.val(x, 0).s });
                    let t = self.cx.ty(x);
                    if msg.is_empty() { msg = self.s.args(t, false).unwrap_or_default(); res = self.s.args(t, true).unwrap_or_default(); }
                },
            }
            let b = &super::tree::map(b, &mut |e| self.message_bits(e, &msg))[..];
            // the signal's results are variables here, after its arguments
            let first = 4 + msg.iter().map(|f| self.s.words(f.ty)).sum::<u32>();
            let own: Vec<u32> = super::emit::tmps(b).keys().copied().filter(|id| {
                let Some(at) = self.cx.tmp_at.borrow().get(id).copied() else { return false };
                let mut ts = self.cx.tmps.borrow_mut();
                let Some(t) = ts.get_mut(id) else { return false };
                let Some(f) = res.iter().find(|f| first + f.bit / 16 == at && self.s.words(f.ty) == t.n) else { return false };
                let name = self.id(f.sei);
                if !name.starts_with(|c: char| c.is_ascii_alphabetic()) || f.name.is_empty() { return false; }
                (t.name, t.ty) = (name, f.ty);
                true
            }).collect();
            self.msg.replace(msg);
            self.results.replace(res);
            let head = format!("{} =>", names.join(", "));
            // its own temporaries
            let ts: Vec<(String, String)> = super::emit::tmps(&super::emit::outside(b)).keys().filter(|id| !self.placed_tmp(**id) && !own.contains(id)).map(|&id| (self.tmp(id), self.tmp_decl(id))).collect();
            // and procedures
            let mut inside = self.inside.borrow().get(&(k & 0xFFFF)).cloned().unwrap_or_default();
            // (variables that they use are declared with them)
            let shared = if inside.is_empty() { vec![] } else { self.shared.borrow().get(&(k & 0xFFFF)).cloned().unwrap_or_default() };
            let (decls, b) = self.with_inits(&shared, b);
            let b = &b[..];
            let text = if inside.is_empty() { vec![] } else { self.block(b, ind + 1, true) };
            inside.retain(|p| text.iter().any(|l| has_word(l, &p.0)));
            if !ts.is_empty() || !inside.is_empty() {
                let pad = "  ".repeat(ind + 1);
                let mut v = vec![format!("{}{head} {{", "  ".repeat(ind))];
                v.extend(decls.into_iter().map(|d| format!("{pad}{d};")));
                v.extend(self.s.group(ts).into_iter().map(|d| format!("{pad}{d};")));
                // (they were written for a place further out)
                v.extend(inside.into_iter().flat_map(|p| {
                    let at = p.1.first().map_or(0, |l| l.len() - l.trim_start().len());
                    let more = " ".repeat(pad.len().saturating_sub(at));
                    p.1.into_iter().map(move |l| if l.trim().is_empty() { l } else { l.split('\n').map(|l| format!("{more}{l}")).collect::<Vec<_>>().join("\n") })
                }));
                v.extend(self.block(b, ind + 1, true));
                v.push(format!("{pad}}}"));
                out.push(v.join("\n"));
                return;
            }
            out.push(self.hang(head, b, ind, true, "").join("\n"));
        };
        // the arms' variables are declared around all of them
        let mut t = &t[..];
        let mut around = vec![];
        while let [A::Scope(k, b)] = t { around.push(*k); t = b; }
        let within = |b: &[A]| around.iter().rev().fold(b.to_vec(), |b, k| vec![A::Scope(*k, b)]);
        let mut arm = |ks: Option<&[X]>, b: &[A]| arm(ks, &within(b));
        match t {
            [A::Select(on, arms, other)] if is_sig(on) => {
                for (ks, b) in arms { arm(Some(ks), b); }
                let (more, other) = by_signal(other).unwrap_or_else(|| (vec![], other.clone()));
                for (ks, b) in &more { arm(Some(ks), b); }
                if !matches!(&other[..], [] | [A::Reject]) { arm(None, &other); }
            }
            t if by_signal(t).is_some() => {
                let (arms, other) = by_signal(t).unwrap();
                for (ks, b) in &arms { arm(Some(ks), b); }
                if !matches!(&other[..], [] | [A::Reject]) { arm(None, &other); }
            }
            [A::Reject] | [] => arm(Some(&[x(E::KK(0x10000))]), &[]),
            t => arm(None, t),
        }
        // (its code only gives the monitor lock back)
        let said = out.iter().any(|t| t.trim_start().split(" =>").next().unwrap_or("").split(", ").any(|n| n == "UNWIND" || n == "ANY"));
        if self.unwinds.borrow().contains(&k) && !said { out.push(format!("{}UNWIND => NULL", "  ".repeat(ind))); }
        self.msg.replace(save.0);
        self.results.replace(save.1);
        out
    }
}

/// A catch phrase that tests for one signal after another: the statements
/// for each, and those for any other.
type Arms = Vec<(Vec<X>, Vec<A>)>;
fn by_signal(t: &[A]) -> Option<(Arms, Vec<A>)> {
    let [A::If(c, a, b), rest @ ..] = t else { return None };
    // `signal = s AND more`, and the same turned round
    let conj = |c: &X| -> Option<(Vec<X>, X)> { let mut l = vec![]; fn go(c: &X, l: &mut Vec<X>) { if let E::AndIf(a, b) = &**c { go(a, l); go(b, l); } else { l.push(c.clone()); } } go(c, &mut l); if l.len() < 2 { return None; } let ks = sig_test(&l[0])?; let m = l[1..].iter().cloned().reduce(|a, b| x(E::AndIf(a, b)))?; Some((ks, m)) };
    let more = |ks, m: X, a: &Vec<A>, b: &Vec<A>, swap: bool| -> Option<(Arms, Vec<A>)> {
        if !matches!(&b[..], [] | [A::Reject]) || !rest.is_empty() && falls(a) && falls(b) { return None; }
        let mut other = b.clone();
        if falls(b) { other.extend(rest.iter().cloned()); }
        if !matches!(&other[..], [] | [A::Reject]) { return None; }
        let mut v = vec![if swap { A::If(not(&m), b.clone(), a.clone()) } else { A::If(m, a.clone(), b.clone()) }];
        v.extend(rest.iter().cloned());
        Some((vec![(ks, v)], other))
    };
    if let Some((ks, m)) = conj(c) { return more(ks, m, a, b, false); }
    if let Some((ks, m)) = conj(&not(c)) { return more(ks, m, b, a, true); }
    // `IF signal = UNWIND OR signal # s THEN REJECT`
    if sig_test(c).is_none() && sig_test(&not(c)).is_none() {
        let v = match &**c {
            E::OrIf(p, q) if a.len() <= 1 => A::If(p.clone(), a.clone(), vec![A::If(q.clone(), a.clone(), b.clone())]),
            E::AndIf(p, q) if b.len() <= 1 => A::If(p.clone(), vec![A::If(q.clone(), a.clone(), b.clone())], b.clone()),
            _ => return None,
        };
        let v: Vec<A> = std::iter::once(v).chain(rest.iter().cloned()).collect();
        let A::If(p, ..) = &v[0] else { return None };
        return if sig_test(p).is_some() || sig_test(&not(p)).is_some() { by_signal(&v) } else { None };
    }
    let (ks, a, b) = match sig_test(c) { Some(k) => (k, a, b), None => (sig_test(&not(c))?, b, a) };
    let with = |v: &[A]| { let mut v = v.to_vec(); if falls(&v) { v.extend(rest.iter().cloned()); } v };
    // (what the arm for the signal ends with is what any other gets: REJECT)
    if !matches!(rest, [] | [A::Reject]) && falls(a) && falls(b) { return None; }
    let (a, b) = (with(a), with(b));
    let (mut arms, other) = by_signal(&b).unwrap_or((vec![], b));
    arms.insert(0, (ks, a));
    Some((arms, other))
}

/// `e` as factor * x + constant.
fn linear(e: &X) -> Option<(X, i32, i32)> {
    Some(match &**e {
        E::Bin { op: Op::Add, w: 1, a, b, .. } => match (&**a, &**b) {
            (_, E::K(k)) => { let (x, f, c) = linear(a)?; (x, f, c + *k as i16 as i32) }
            (E::K(k), _) => { let (x, f, c) = linear(b)?; (x, f, c + *k as i16 as i32) }
            _ => { let ((x, f, c), (y, g, d)) = (linear(a)?, linear(b)?); if x != y || x.acts() { return Some((e.clone(), 1, 0)); } (x, f + g, c + d) }
        },
        E::Bin { op: Op::Mul, w: 1, a, b, .. } if matches!(&**b, E::K(k) if *k < 1024) => { let E::K(k) = &**b else { return None }; let (x, f, c) = linear(a)?; (x, f * *k as i32, c * *k as i32) }
        E::Bin { op: Op::Shift, w: 1, a, b, .. } if matches!(&**b, E::K(k) if *k < 12) => { let E::K(k) = &**b else { return None }; let (x, f, c) = linear(a)?; (x, f << k, c << k) }
        E::K(_) => return None,
        _ => (e.clone(), 1, 0),
    })
}
fn tmp_part(e: &X) -> Option<(X, u32)> { match &**e { E::Tmp { .. } => Some((e.clone(), 0)), E::Sub { e, off, n: 1 } if matches!(&**e, E::Tmp { .. }) => Some((e.clone(), *off)), _ => None } }
/// How many fields named `n` the arms of a variant part have.
fn in_arms(s: &Sym, arms: crate::mesac::symtab::CTXIndex, n: &str) -> usize {
    s.ids(arms).into_iter().map(|a| s.under(a)).filter(|&r| r != 0 && s.st.cons_tag(r) == tc::RECORD).map(|r| {
        s.vars(s.st.rec_field_ctx(r)).iter().map(|f| if s.tag(f.ty) == tc::UNION { in_arms(s, s.st.union_case_ctx(s.under(f.ty)), n) } else { (f.name == n) as usize }).sum::<usize>()
    }).sum()
}
pub fn room(e: &X) -> Option<u32> { match &**e { E::Room(n) => Some(*n), E::Lp(p) => room(p), _ => None } }

pub const T_LOCK: Ty = 59;
pub const T_CONDITION: Ty = 64;

fn is_sig(e: &X) -> bool { matches!(&**e, E::Loc { wd: 1, n: 2, .. }) }
fn sig_test(c: &X) -> Option<Vec<X>> {
    match &**c {
        E::Bin { op: Op::Eq, a, b, w: 2, .. } if is_sig(a) => Some(vec![b.clone()]),
        E::OrIf(a, b) => { let mut v = sig_test(a)?; v.extend(sig_test(b)?); Some(v) }
        _ => None,
    }
}

/// The type of a variable; an imported one is what its link points to.
pub fn var_type(s: &Sym, id: SEIndex) -> Ty { let t = s.st.id_type(id); if s.st.id_link_space(id) { if let Some((r, _)) = s.referent(t) { return r; } } t }

/// A word with a zero above it.
/// Whether `text` is what the default ` ← x` gives.
pub fn same_default(text: &str, d: &str) -> bool {
    let Some(d) = d.strip_prefix(" ← ") else { return false };
    // `0 | NULL`: what else it may be
    let d = d.split(" | ").next().unwrap_or(d);
    if text == d { return true; }
    // the interface may qualify names in its own way
    let plain = |t: &str| { let mut o = String::new(); for w in t.split_inclusive(|c: char| !c.is_alphanumeric()) { if w.ends_with('.') && w.starts_with(|c: char| c.is_alphabetic()) { continue; } o += w; } o };
    plain(text) == plain(d)
}

fn x_pair(a: &X, b: &X) -> X { x(E::Cat(vec![a.clone(), b.clone()])) }

fn is_uint(e: &E) -> Option<&X> { match e { E::Cat(v) if v.len() == 2 && v[0].words() == 1 && matches!(&*v[1], E::K(0)) => Some(&v[0]), _ => None } }

/// UNTIL c, or WHILE when that reads better.
fn until(c: &X) -> (bool, X) { if matches!(&**c, E::Bin { op, .. } if *op != Op::Eq) || matches!(&**c, E::Not(_)) { (false, not(c)) } else { (true, c.clone()) } }

pub fn raw_type(n: u32) -> String { match n { 1 => "UNSPECIFIED".into(), 2 => "LONG UNSPECIFIED".into(), n => format!("ARRAY [0..{n}) OF UNSPECIFIED") } }
fn nbits(n: u32) -> String { format!("[0..{}]", (1u32 << n) - 1) }
/// A name for an instruction as a procedure: its mnemonic.
/// The size of state vectors, of any kind.
const STATE_LEAST: u32 = 15;
const STATE_MOST: u32 = 40;
fn inst_name(code: &[u8]) -> String {
    let i = crate::disasm::decode(code, 0);
    let mut n: String = i.name.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
    if n.is_empty() || !n.as_bytes()[0].is_ascii_alphabetic() { n = format!("Op{n}"); }
    for b in &i.operands { n += &format!("x{b:o}"); }
    format!("z{n}")
}
fn x_loc(wd: u32, n: u32, v: SEIndex) -> Option<X> { if v == 0 { None } else { Some(x(E::Loc { lvl: 0, wd, n, v })) } }
/// Whether the compiler has nothing to work out before it loads a value.
fn at_hand(e: &X) -> bool {
    match &**e {
        E::K(_) | E::KK(_) | E::Loc { .. } | E::Glo { .. } | E::Tmp { .. } | E::LA { .. } | E::GA { .. } => true,
        E::Bits { e, .. } | E::Lp(e) => at_hand(e),
        E::Mem { p, .. } => { let p = if let E::Lp(p) = &**p { p } else { p }; matches!(&**p, E::Loc { .. } | E::Glo { .. } | E::LA { .. } | E::GA { .. }) }
        _ => false,
    }
}
fn s_unspec(s: &Sym, t: Ty) -> bool { t != 0 && s.is_unspec(t) }
/// The variable of this frame that a destination is, or is in.
pub fn var_of(d: &X) -> Option<SEIndex> {
    match &**d { E::Loc { lvl: 0, v, .. } if *v != 0 => Some(*v), E::Bits { e, .. } => var_of(e), E::Mem { p, .. } => if let E::LA { lvl: 0, v: v @ 1.., .. } = &**p { Some(*v) } else { None }, _ => None }
}
fn num_text(k: u16) -> String { num(k) }

pub fn has_word(l: &str, w: &str) -> bool {
    let b = l.as_bytes();
    l.match_indices(w).any(|(i, _)| (i == 0 || !b[i - 1].is_ascii_alphanumeric()) && !b.get(i + w.len()).is_some_and(|c| c.is_ascii_alphanumeric()))
}

/// How often a variable is named in these statements.
pub fn uses_var(a: &[A], id: SEIndex) -> u32 {
    let mut n = 0;
    super::tree::each(a, &mut |e| e.count(&mut |e| if matches!(e, E::Loc { v, .. } | E::LA { v, .. } if *v == id) { n += 1; }));
    n
}
/// Whether the variable gets a value, or its address is taken.
fn changed(v: &[A], id: SEIndex) -> bool {
    let mut hit = false;
    fn var(d: &X, id: SEIndex) -> bool { match &**d { E::Loc { v, .. } => *v == id, E::Bits { e, .. } => var(e, id), _ => false } }
    super::tree::each(v, &mut |e| e.count(&mut |e| match e { E::LA { v, .. } if *v == id => hit = true, E::Set(d, _) if var(d, id) => hit = true, _ => {} }));
    fn sets(v: &[A], id: SEIndex) -> bool {
        v.iter().any(|a| match a {
            A::S(_, S::Set(d, _)) => var(d, id),
            A::S(_, S::Extract(ds, _)) => ds.iter().any(|d| d.0.as_ref().is_some_and(|d| var(d, id))),
            A::If(_, a, b) | A::Block(_, a, b) => sets(a, id) || sets(b, id),
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => sets(b, id),
            A::Select(_, arms, d) => arms.iter().any(|a| sets(&a.1, id)) || sets(d, id),
            _ => false,
        })
    }
    hit || sets(v, id)
}
pub fn uses_label(a: &[A], l: usize) -> usize { count(a, &A::Goto(l)) }
/// LONG of each value of an IF.
fn longer(e: &X) -> X {
    match &**e {
        E::Cond { c, a, b, .. } => x(E::Cond { c: c.clone(), a: longer(a), b: longer(b), n: 2 }),
        E::Lp(p) if matches!(&**p, E::Cond { .. }) => longer(p),
        _ if e.words() == 2 => e.clone(),
        _ => x(E::Lp(e.clone())),
    }
}

/// The first of these arguments, and the rest.
fn first_item(a: &str) -> (&str, &str) {
    let (mut depth, mut quoted, mut after) = (0, false, false);
    for (i, c) in a.char_indices() {
        if std::mem::take(&mut after) { continue; }
        match c {
            '"' => quoted = !quoted,
            _ if quoted => {}
            '\'' => after = true,
            '[' | '(' | '{' => depth += 1,
            ']' | ')' | '}' => depth -= 1,
            ',' if depth == 0 => return (&a[..i], a[i + 1..].trim_start()),
            _ => {}
        }
    }
    (a, "")
}

/// The statements of an ENABLE, after its catch phrase.
pub fn without_phrase(b: &[A]) -> &[A] { if let [A::Catch(..), r @ ..] = b { r } else { b } }

/// The operands of RLFS and WLFS for an element of a packed array: the pointer,
/// and which bits (word, first bit and how many less one).
fn field_of(e: &E) -> (X, X) {
    let E::Elem { p, i, by, at, size, wide } = e else { return (Rc::new(e.clone()), Rc::new(E::K(0))) };
    let bin = |op, w, a: X, k: u32| Rc::new(E::Bin { op, num: Num::Unsigned, w, a, b: Rc::new(E::K(k as u16)) });
    let per = 16 / by.clamp(&1, &16);
    let (p, i) = if *wide { (Rc::new(E::Bin { op: Op::Add, num: Num::Any, w: 2, a: p.clone(), b: bin(Op::Div, 1, i.clone(), per) }), bin(Op::And, 1, i.clone(), per - 1)) } else { (p.clone(), i.clone()) };
    let i = bin(Op::Mul, 1, i, by * 16);
    let k = at * 16 + size - 1;
    (p, if k == 0 { i } else { bin(Op::Add, 1, i, k) })
}

/// Whether a type is one that a procedure declares.
fn s_local(s: &Sym, t: Ty) -> bool {
    if t == 0 || s.st.se_is_cons(t) || s.id(t).is_empty() { return false; }
    let c = s.st.id_ctx(t);
    c != s.outer_ctx() && c != 0 && s.st.ctx_tag(c) == crate::mesac::symtab::ctx_tag::SIMPLE && s.st.ctx_level(c) > 0 && s.is_type_id(t)
}
