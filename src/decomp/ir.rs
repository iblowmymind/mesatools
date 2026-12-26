//! The decompiler's intermediate code: expressions over frame, global and
//! pointed-to words, and the statements and jumps of basic blocks.

use std::rc::Rc;

pub type X = Rc<E>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Op { Add, Sub, Mul, Div, Mod, And, Or, Xor, Shift, Rotate, Eq, Ne, Lt, Ge, Gt, Le }

/// How the operands of an operator are taken.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Num {
    Signed, Unsigned, Real, Any,
    /// For = and #: the value tested was already on the stack, from the test
    /// before: the next arm of a SELECT.
    Again,
    /// Signed and Unsigned ones like that.
    AgainS, AgainU,
}

impl Num {
    /// The value tested was on the stack already.
    pub fn again(self) -> bool { matches!(self, Num::Again | Num::AgainS | Num::AgainU) }
    pub fn plain(self) -> Num { match self { Num::Again => Num::Any, Num::AgainS => Num::Signed, Num::AgainU => Num::Unsigned, n => n } }
}

#[derive(Clone, PartialEq, Debug)]
pub enum E {
    /// A constant of one word, or of two.
    K(u16),
    KK(u32),
    /// `n` words at `wd` of the frame `lvl` levels out; `v` is the id of the
    /// variable there (0: a compiler temporary).
    Loc { lvl: u32, wd: u32, n: u32, v: u32 },
    Glo { wd: u32, n: u32 },
    /// `n` words at `off` from pointer `p`.
    Mem { p: X, off: u32, n: u32 },
    /// `n` words at word `wd` (plus `i`) of the code: constants.
    Code { wd: u32, i: Option<X>, n: u32 },
    CodeAddr(u32),
    /// The string literal at word `wd` of the code; `local`: copied to the
    /// frame ("..."L).
    Str { wd: u32, local: bool },
    /// `[n]`: room for a string of n characters in the frame.
    Room(u32),
    /// `ALL[x]`: a word `n` times.
    All(X, u32),
    /// The same of a value of several words.
    Fill(X, u32),
    /// A field of a word: `pos` is the bit it starts at.
    Bits { e: X, pos: u32, size: u32 },
    /// Byte `i` + `off` from `p`.
    Byte { p: X, i: X, off: u32 },
    /// `size` bits of an array packed closer than bytes: `i` times `by` bits,
    /// and `at` bits, from `p`; `wide`: the code divides `i` into a word and an
    /// element of it.
    Elem { p: X, i: X, by: u32, at: u32, size: u32, wide: bool },
    /// Addresses: of a frame word, of a global (a long pointer if `long`).
    LA { lvl: u32, wd: u32, v: u32 },
    GA { wd: u32, long: bool },
    /// LP: a pointer lengthened.  LINT: an integer lengthened.
    Lp(X),
    Lint(X),
    Link(u32),
    PDesc(u32),
    SDesc(u32),
    Neg(X),
    Not(X),
    /// What a value of a subrange stands for: such a value is stored less the
    /// low bound of its type.
    Sem(X),
    /// Operands of `w` words each.
    Bin { op: Op, num: Num, w: u32, a: X, b: X },
    /// The product of two words, as two words.
    MulL(X, X),
    /// A two word dividend by a one word divisor.
    LDiv { rem: bool, a: X, b: X },
    /// A record of `n` words from its fields: bit, bits and value of each.
    Row { t: u32, st: Vec<(u32, u32, X)>, n: u32 },
    /// Values side by side.
    Cat(Vec<X>),
    /// `n` words of `e` from word `off`.
    Sub { e: X, off: u32, n: u32 },
    Call(Rc<Call>),
    Tmp { id: u32, n: u32 },
    Cond { c: X, a: X, b: X, n: u32 },
    /// Short-circuit AND and OR.
    AndIf(X, X),
    OrIf(X, X),
    /// Any other instruction: its bytes, operands, and result words.
    Inst { code: Vec<u8>, args: Vec<X>, n: u32 },
    /// SELECT expression: arms (tests, value) and the default.
    Case { on: Option<X>, arms: Vec<(Vec<X>, X)>, other: X, n: u32 },
    /// An assignment used as a value.
    Set(X, X),
    /// Signal, results of FORK etc. are calls.
    MsgPtr,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Callee { Entry(u32), Link(u32), Value(X), Sys(u32), /** One of `Cx::inlines`. */ Inline(u32), /** An INLINE procedure of the module, by its id (own.rs). */ Own(u32) }

#[derive(Clone, PartialEq, Debug)]
pub struct Call {
    pub to: Callee,
    pub args: Vec<X>,
    pub n: u32,
    /// The catch phrase of the call.
    pub catch: Option<u32>,
    pub pc: u32,
}

#[derive(Clone, PartialEq, Debug)]
pub enum S {
    Set(X, X),
    /// Several results at once: `[a, , b] ← f[]` (destination, offset, words).
    Extract(Vec<(Option<X>, u32, u32)>, X),
    Do(X),
    Wait(X, Option<u32>),
    Notify(X, bool),
    Lock(X),
    Unlock(X),
}

#[derive(Clone, PartialEq, Debug)]
pub enum T {
    Jump(usize),
    If(X, usize, usize),
    /// Index, limit, targets, and where to go past the limit.
    Switch(X, Vec<usize>, usize),
    Ret(Vec<X>),
    /// A call that doesn't come back.
    Never,
    /// The ends of a catch phrase.
    Reject,
    Resume(Vec<X>),
    /// Go to `pc` in the frame `lvl` levels out.
    Leave { pc: usize, lvl: u32 },
}

#[derive(Clone, Debug)]
pub struct Block {
    pub pc: usize,
    /// The pc of its last instruction.
    pub end: usize,
    /// Whether that is a jump.
    pub jumps: bool,
    /// The last jump back to it, of a loop.
    pub back: usize,
    /// Statements, each with the pc it ends at.
    pub s: Vec<(usize, S)>,
    pub t: T,
    /// Where catch phrases of its calls can go.
    pub x: Vec<usize>,
    /// How the code has the test at its end.
    pub way: Way,
}

/// What follows a conditional jump: the statements of the IF, or a jump of
/// its own to somewhere else, `IF c THEN GO TO x`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum Way { #[default] Unknown, Falls, Leaves }

/// How often each temporary is used or set.
pub type Counts = std::collections::HashMap<u32, u32, std::hash::BuildHasherDefault<IdHash>>;
/// Temporaries are numbered one after the other: that spreads well enough.
#[derive(Default)]
pub struct IdHash(u64);
impl std::hash::Hasher for IdHash {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, b: &[u8]) { for &k in b { self.0 = (self.0 ^ k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15); } }
    fn write_u32(&mut self, n: u32) { self.0 = (n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15); }
}

thread_local! {
    /// Frame words that others can reach while the procedure at hand runs
    /// (None: any).
    static SHARED: std::cell::RefCell<Option<std::collections::BTreeSet<u32>>> = const { std::cell::RefCell::new(None) };
}
pub fn set_shared(v: Option<std::collections::BTreeSet<u32>>) { SHARED.with(|s| *s.borrow_mut() = v); }
pub fn all_shared() -> Option<std::collections::BTreeSet<u32>> { SHARED.with(|s| s.borrow().clone()) }
pub fn shared(wd: u32, n: u32) -> bool { SHARED.with(|s| s.borrow().as_ref().is_none_or(|t| t.range(wd..wd + n.max(1)).next().is_some())) }

/// An instruction that only computes.
pub fn pure_inst(code: &[u8]) -> bool { code.len() > 1 && code[0] == 0o370 && matches!(code[1], 0o22..=0o27 | 0o30 | 0o34 | 0o35 | 0o50 | 0o51 | 0o60..=0o63 | 0o100..=0o107 | 0o110 | 0o112..=0o117 | 0o120..=0o127 | 0o136 | 0o137) }

/// The type of a record of which only the fields' places are known.
pub const NO_TYPE: u32 = u32::MAX;

pub fn x(e: E) -> X { Rc::new(e) }

impl E {
    pub fn words(&self) -> u32 {
        match self {
            E::All(_, n) => *n,
            E::Fill(a, n) => a.words() * n,
            E::K(_) | E::Bits { .. } | E::Byte { .. } | E::Elem { .. } | E::LA { .. } | E::Sem(_) | E::Not(_) | E::AndIf(..) | E::OrIf(..) | E::MsgPtr => 1,
            E::CodeAddr(_) | E::Str { .. } | E::Room(_) => 1,
            E::KK(_) | E::Lp(_) | E::Lint(_) | E::Link(_) | E::PDesc(_) | E::SDesc(_) | E::MulL(..) => 2,
            E::GA { long, .. } => if *long { 2 } else { 1 },
            E::Loc { n, .. } | E::Glo { n, .. } | E::Mem { n, .. } | E::Code { n, .. } | E::Sub { n, .. } | E::Tmp { n, .. } | E::Cond { n, .. } | E::Inst { n, .. } | E::Case { n, .. } | E::Row { n, .. } => *n,
            E::Neg(a) => a.words(),
            E::Bin { op, w, .. } => match op { Op::Eq | Op::Ne | Op::Lt | Op::Ge | Op::Gt | Op::Le => 1, _ => *w },
            E::LDiv { .. } => 1,
            E::Cat(v) => v.iter().map(|e| e.words()).sum(),
            E::Call(c) => c.n,
            E::Set(_, v) => v.words(),
        }
    }
    pub fn is_bool(&self) -> bool {
        match self { E::Bin { op, .. } => op.is_rel(), E::Not(_) | E::AndIf(..) | E::OrIf(..) => true, _ => false }
    }
    /// The operands, in the order they are evaluated.
    pub fn kids(&self) -> Vec<&X> {
        match self {
            E::Mem { p, .. } => vec![p],
            E::Code { i: Some(i), .. } => vec![i],
            E::Bits { e, .. } | E::Sub { e, .. } => vec![e],
            E::Byte { p, i, .. } | E::Elem { p, i, .. } => vec![p, i],
            E::Lp(a) | E::Lint(a) | E::Neg(a) | E::Not(a) | E::Sem(a) | E::All(a, _) | E::Fill(a, _) => vec![a],
            E::Bin { a, b, .. } | E::MulL(a, b) | E::LDiv { a, b, .. } | E::AndIf(a, b) | E::OrIf(a, b) => vec![a, b],
            E::Cat(v) => v.iter().collect(),
            E::Row { st, .. } => st.iter().map(|f| &f.2).collect(),
            E::Call(c) => { let mut v: Vec<&X> = c.args.iter().collect(); if let Callee::Value(p) = &c.to { v.push(p); } v }
            E::Cond { c, a, b, .. } => vec![c, a, b],
            E::Inst { args, .. } => args.iter().collect(),
            E::Case { on, arms, other, .. } => { let mut v: Vec<&X> = on.iter().collect(); for (t, x) in arms { v.extend(t); v.push(x); } v.push(other); v }
            // the pointer of the destination, then the value
            E::Set(d, v) => { let mut k = d.kids(); k.push(v); k }
            _ => vec![],
        }
    }
    /// Rebuild with each operand mapped, in evaluation order.
    pub fn map(&self, f: &mut dyn FnMut(&X) -> X) -> E {
        match self {
            // (a variable that the code goes to by its long address: see `blt`)
            E::Mem { p, off, n } if matches!(&**p, E::Lp(a) if matches!(&**a, E::LA { .. })) => E::Mem { p: f(p), off: *off, n: *n },
            E::Mem { p, off, n } => mem(f(p), *off, *n),
            E::Code { wd, i: Some(i), n } => E::Code { wd: *wd, i: Some(f(i)), n: *n },
            E::Bits { e, pos, size } => E::Bits { e: f(e), pos: *pos, size: *size },
            E::Sub { e, off, n } => sub_e(f(e), *off, *n),
            E::Byte { p, i, off } => { let p = f(p); E::Byte { p, i: f(i), off: *off } }
            E::Elem { p, i, by, at, size, wide } => { let p = f(p); E::Elem { p, i: f(i), by: *by, at: *at, size: *size, wide: *wide } }
            E::Lp(a) => E::Lp(f(a)),
            E::Lint(a) => E::Lint(f(a)),
            E::Neg(a) => E::Neg(f(a)),
            E::Not(a) => E::Not(f(a)),
            E::Sem(a) => E::Sem(f(a)),
            E::All(a, n) => E::All(f(a), *n),
            E::Fill(a, n) => E::Fill(f(a), *n),
            E::Bin { op, num, w, a, b } => { let a = f(a); E::Bin { op: *op, num: *num, w: *w, a, b: f(b) } }
            E::MulL(a, b) => { let a = f(a); E::MulL(a, f(b)) }
            E::LDiv { rem, a, b } => { let a = f(a); E::LDiv { rem: *rem, a, b: f(b) } }
            E::AndIf(a, b) => { let a = f(a); E::AndIf(a, f(b)) }
            E::OrIf(a, b) => { let a = f(a); E::OrIf(a, f(b)) }
            E::Cat(v) => cat_e(v.iter().map(f).collect()),
            E::Row { t, st, n } => E::Row { t: *t, st: st.iter().map(|(a, b, v)| (*a, *b, f(v))).collect(), n: *n },
            E::Call(c) => {
                let args = c.args.iter().map(&mut *f).collect();
                let to = match &c.to { Callee::Value(p) => Callee::Value(f(p)), o => o.clone() };
                E::Call(Rc::new(Call { to, args, n: c.n, catch: c.catch, pc: c.pc }))
            }
            E::Cond { c, a, b, n } => { let c = f(c); let a = f(a); E::Cond { c, a, b: f(b), n: *n } }
            E::Inst { code, args, n } => E::Inst { code: code.clone(), args: args.iter().map(f).collect(), n: *n },
            E::Case { on, arms, other, n } => {
                let on = on.as_ref().map(&mut *f);
                let arms = arms.iter().map(|(t, x)| { let t = t.iter().map(&mut *f).collect(); (t, f(x)) }).collect();
                E::Case { on, arms, other: f(other), n: *n }
            }
            E::Set(d, v) => { let d = x(d.map(f)); E::Set(d, f(v)) }
            e => e.clone(),
        }
    }
    pub fn any(&self, f: &mut dyn FnMut(&E) -> bool) -> bool { f(self) || matches!(self, E::Set(d, _) if f(d)) || self.kids().iter().any(|k| k.any(f)) }
    /// Changes something, or can (a call, an assignment, an odd instruction).
    pub fn acts(&self) -> bool { self.any(&mut |e| matches!(e, E::Call(_) | E::Set(..)) || matches!(e, E::Inst { code, .. } if !pure_inst(code))) }
    /// Something is lost when it isn't evaluated; reading a register's or a
    /// frame's word (ROB) is no loss.
    pub fn needed(&self) -> bool { self.any(&mut |e| matches!(e, E::Call(_) | E::Set(..)) || matches!(e, E::Inst { code, .. } if !pure_inst(code) && !matches!(code[..], [0o371, 0o36, _]))) }
    /// Reads storage that a call or a store through a pointer can change.
    pub fn reads(&self) -> bool { self.any(&mut |e| match e { E::Loc { lvl, wd, n, .. } => *lvl > 0 || shared(*wd, *n), E::Glo { .. } | E::Mem { .. } | E::Byte { .. } | E::Elem { .. } => true, _ => false }) }
    pub fn uses_tmp(&self, id: u32) -> u32 { let mut n = 0; self.count(&mut |e| if matches!(e, E::Tmp { id: i, .. } if *i == id) { n += 1 }); n }
    pub fn count(&self, f: &mut dyn FnMut(&E)) { f(self); if let E::Set(d, _) = self { f(d); } for k in self.kids() { k.count(f); } }
}

impl Op {
    pub fn is_rel(self) -> bool { matches!(self, Op::Eq | Op::Ne | Op::Lt | Op::Ge | Op::Gt | Op::Le) }
    pub fn negate(self) -> Op { match self { Op::Eq => Op::Ne, Op::Ne => Op::Eq, Op::Lt => Op::Ge, Op::Ge => Op::Lt, Op::Gt => Op::Le, Op::Le => Op::Gt, o => o } }
}

pub fn not(c: &X) -> X {
    match &**c {
        E::Not(a) => a.clone(),
        E::Bin { op, num, w, a, b } if op.is_rel() => x(E::Bin { op: op.negate(), num: *num, w: *w, a: a.clone(), b: b.clone() }),
        E::AndIf(a, b) => x(E::OrIf(not(a), not(b))),
        E::OrIf(a, b) => x(E::AndIf(not(a), not(b))),
        _ => x(E::Not(c.clone())),
    }
}

pub fn is_error(e: &X) -> bool { matches!(&**e, E::Call(c) if matches!(c.to, Callee::Sys(0o42..=0o47))) }

pub fn map_tmp(e: &X, id: u32, to: &X) -> X {
    if let E::Tmp { id: i, .. } = &**e { if *i == id { return to.clone(); } }
    if e.uses_tmp(id) == 0 { return e.clone(); }
    x(e.map(&mut |k| map_tmp(k, id, to)))
}

/// Words at a pointer, as the variable they are when the pointer is an address.
pub fn mem(p: X, off: u32, n: u32) -> E {
    let q = if let E::Lp(q) = &*p { q } else { &p };
    match &**q {
        E::LA { lvl, wd, v } => return E::Loc { lvl: *lvl, wd: wd + off, n, v: *v },
        E::GA { wd, .. } => return E::Glo { wd: wd + off, n },
        E::Bin { op: Op::Add, a, b, .. } => if let E::K(k) = &**b {
            // p + k at a small offset is p at offset k
            if (*k as i16) > 0 || off == 0 && (*k as i16) >= 0 { return mem(if matches!(&*p, E::Lp(_)) { x(E::Lp(a.clone())) } else { a.clone() }, off + *k as u32, n); }
        },
        _ => {}
    }
    E::Mem { p, off, n }
}

pub fn sub_e(e: X, off: u32, n: u32) -> E {
    if off == 0 && n == e.words() { return (*e).clone(); }
    match &*e {
        E::MulL(a, b) if off == 0 && n == 1 => E::Bin { op: Op::Mul, num: Num::Any, w: 1, a: a.clone(), b: b.clone() },
        E::Fill(a, _) if n == a.words() && off % n == 0 => (**a).clone(),
        E::All(a, _) => if n == 1 { (**a).clone() } else { E::All(a.clone(), n) },
        E::KK(v) if n == 1 => E::K(if off == 0 { *v as u16 } else { (*v >> 16) as u16 }),
        E::Loc { lvl, wd, v, .. } => E::Loc { lvl: *lvl, wd: wd + off, n, v: *v },
        E::Glo { wd, .. } => E::Glo { wd: wd + off, n },
        E::Mem { p, off: o, .. } => E::Mem { p: p.clone(), off: o + off, n },
        E::Code { wd, i, .. } => E::Code { wd: wd + off, i: i.clone(), n },
        E::Sub { e, off: o, .. } => E::Sub { e: e.clone(), off: o + off, n },
        E::Cat(v) => {
            let mut at = 0;
            let mut out = vec![];
            for p in v {
                let w = p.words();
                let (lo, hi) = (off.max(at), (off + n).min(at + w));
                if lo < hi { out.push(x(sub_e(p.clone(), lo - at, hi - lo))); }
                at += w;
            }
            cat_e(out)
        }
        _ => E::Sub { e, off, n },
    }
}

/// Values side by side, joined where they are neighbours in storage.
pub fn cat_e(v: Vec<X>) -> E {
    let mut out: Vec<X> = Vec::new();
    for e in v {
        if let E::Cat(w) = &*e { for k in w { push_joined(&mut out, k.clone()); } continue; }
        push_joined(&mut out, e);
    }
    if out.len() == 1 { return (*out[0]).clone(); }
    if let [a, b] = &out[..] {
        if let (E::K(a), E::K(b)) = (&**a, &**b) { return E::KK((*b as u32) << 16 | *a as u32); }
    }
    E::Cat(out)
}

fn push_joined(out: &mut Vec<X>, e: X) {
    if let Some(l) = out.last() {
        let j = match (&**l, &*e) {
            (E::Loc { lvl, wd, n, v }, E::Loc { lvl: l2, wd: w2, n: n2, v: v2 }) if lvl == l2 && wd + n == *w2 && v == v2 => Some(E::Loc { lvl: *lvl, wd: *wd, n: n + n2, v: *v }),
            (E::Glo { wd, n }, E::Glo { wd: w2, n: n2 }) if wd + n == *w2 => Some(E::Glo { wd: *wd, n: n + n2 }),
            (E::Mem { p, off, n }, E::Mem { p: p2, off: o2, n: n2 }) if off + n == *o2 && p == p2 => Some(E::Mem { p: p.clone(), off: *off, n: n + n2 }),
            (E::Code { wd, i, n }, E::Code { wd: w2, i: i2, n: n2 }) if wd + n == *w2 && i == i2 => Some(E::Code { wd: *wd, i: i.clone(), n: n + n2 }),
            (E::Sub { e: a, off, n }, E::Sub { e: b, off: o2, n: n2 }) if off + n == *o2 && a == b => Some(sub_e(a.clone(), *off, n + n2)),
            _ => None,
        };
        if let Some(j) = j { out.pop(); out.push(x(j)); return; }
    }
    out.push(e);
}

pub fn bin(op: Op, num: Num, w: u32, a: X, b: X) -> X {
    match (op, &*a, &*b) {
        (Op::Add, E::K(p), E::K(q)) => return x(E::K(p.wrapping_add(*q))),
        // `x + 1 + 2` from the two places the compiler folds constants
        (Op::Add, _, E::K(0)) => return a,
        // the ways the compiler multiplies by small constants
        (Op::Add, _, E::Bin { op: Op::Mul, w: v, a: q, b: k, .. }) if w == *v && *q == a => if let E::K(k) = &**k {
            if matches!((w, k), (1, 4 | 6 | 9) | (2, 2 | 4)) { return bin(Op::Mul, Num::Any, w, a, x(E::K(k + 1))); }
        },
        (Op::Mul, E::Bin { op: Op::Mul, w: v, a: q, b: k, .. }, E::K(m)) if w == *v => if let E::K(k) = &**k {
            if matches!((w, k, m), (1, 2, 2 | 3) | (1, 3, 3) | (2, 2, 2 | 3) | (2, 4, 2)) { return x(E::Bin { op, num, w, a: q.clone(), b: x(E::K(k * m)) }); }
        },
        (Op::Shift, _, E::K(n @ 4..=15)) if w == 2 => return x(E::Bin { op: Op::Mul, num: Num::Any, w, a, b: x(E::K(1 << n)) }),
        _ => {}
    }
    x(E::Bin { op, num, w, a, b })
}

/// Constants in a sum gathered into one term at its end.
pub fn lin(op: Op, num: Num, w: u32, a: X, b: X) -> X {
    fn tail(e: &X) -> (X, u16) { if let E::Bin { op: Op::Add, w: 1, a, b, .. } = &**e { if let E::K(k) = &**b { return (a.clone(), *k); } } (e.clone(), 0) }
    let add = |a: X, k: u16| if k == 0 { a } else { x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a, b: x(E::K(k)) }) };
    if w == 1 {
        let ((p, i), (q, j)) = (tail(&a), tail(&b));
        match (op, &*q) {
            (Op::Add, E::K(k)) => return if let E::K(m) = &*p { x(E::K(m.wrapping_add(i).wrapping_add(*k).wrapping_add(j))) } else { add(p, i.wrapping_add(*k)) },
            (Op::Sub, E::K(k)) => return if let E::K(m) = &*p { x(E::K(m.wrapping_add(i).wrapping_sub(*k))) } else { add(p, i.wrapping_sub(*k)) },
            (Op::Add, _) if i != 0 || j != 0 => return add(x(E::Bin { op, num, w, a: p, b: q }), i.wrapping_add(j)),
            (Op::Sub, _) if i != 0 || j != 0 => return add(x(E::Bin { op, num, w, a: p, b: q }), i.wrapping_sub(j)),
            (Op::Mul, E::K(k)) if i != 0 => return add(x(E::Bin { op, num, w, a: p, b: q.clone() }), i.wrapping_mul(*k)),
            (Op::Shift, E::K(k)) if i != 0 && *k < 15 => return add(x(E::Bin { op, num, w, a: p, b: q.clone() }), i << k),
            (r, E::K(k)) if r.is_rel() && i != 0 => return x(E::Bin { op, num, w, a: p, b: x(E::K(k.wrapping_sub(i))) }),
            (r, _) if r.is_rel() && i == j && i != 0 => return x(E::Bin { op, num, w, a: p, b: q }),
            (r, _) if r.is_rel() && (i != 0 || j != 0) => { let d = i.wrapping_sub(j); return x(if (d as i16) >= 0 { E::Bin { op, num, w, a: add(p, d), b: q } } else { E::Bin { op, num, w, a: p, b: add(q, d.wrapping_neg()) } }); }
            _ => {}
        }
    }
    x(E::Bin { op, num, w, a, b })
}

/// The statement's expressions in evaluation order.
impl S {
    pub fn exprs(&self) -> Vec<&X> {
        match self {
            // the value first when the destination is simple, else pointer then value
            S::Set(d, v) => { let mut k = d.kids(); if d.acts() || matches!(&**v, E::Row { .. }) { k.push(v); } else { k.insert(0, v); } k }
            S::Extract(ds, v) => { let mut k = vec![v]; for d in ds.iter().filter_map(|d| d.0.as_ref()) { k.extend(d.kids()); } k }
            S::Do(e) | S::Wait(e, _) | S::Notify(e, _) | S::Lock(e) | S::Unlock(e) => vec![e],
        }
    }
    pub fn map(&self, f: &mut dyn FnMut(&X) -> X) -> S {
        match self {
            // (a record of a type of its own at an address: see `rows::some`)
            S::Set(d, v) if matches!((&**d, &**v), (E::Mem { p, .. }, E::Row { .. }) if matches!(&**p, E::Bin { .. })) => { let E::Mem { p, off, n } = &**d else { unreachable!() }; S::Set(x(E::Mem { p: f(p), off: *off, n: *n }), f(v)) }
            S::Set(d, v) => { let d = if matches!(&**d, E::Tmp { .. }) { d.clone() } else { x(d.map(f)) }; S::Set(d, f(v)) }
            S::Extract(ds, v) => { let v = f(v); S::Extract(ds.iter().map(|(d, o, n)| (d.as_ref().map(|d| if matches!(&**d, E::Tmp { .. }) { d.clone() } else { x(d.map(f)) }), *o, *n)).collect(), v) }
            S::Do(e) => S::Do(f(e)),
            S::Wait(e, c) => S::Wait(f(e), *c),
            S::Notify(e, b) => S::Notify(f(e), *b),
            S::Lock(e) => S::Lock(f(e)),
            S::Unlock(e) => S::Unlock(f(e)),
        }
    }
    pub fn uses(&self, id: u32) -> u32 { self.exprs().iter().map(|e| e.uses_tmp(id)).sum() }
}

/// `x - 2` with the keys 0, 1.. is x with the keys 2, 3..
pub fn from_low(e: &X) -> (X, u16) {
    match &**e {
        E::Bin { op: Op::Sub, w: 1, a, b, .. } => if let E::K(k) = **b { return (a.clone(), k); },
        E::Bin { op: Op::Add, w: 1, a, b, .. } => if let E::K(k) = **b { if k as i16 <= 8 { return (a.clone(), k.wrapping_neg()); } },
        _ => {}
    }
    (e.clone(), 0)
}

impl T {
    pub fn exprs(&self) -> Vec<&X> { match self { T::If(c, ..) | T::Switch(c, ..) => vec![c], T::Ret(v) | T::Resume(v) => v.iter().collect(), _ => vec![] } }
    pub fn map(&self, f: &mut dyn FnMut(&X) -> X) -> T {
        match self {
            T::If(c, a, b) => T::If(f(c), *a, *b),
            T::Switch(c, v, d) => T::Switch(f(c), v.clone(), *d),
            T::Ret(v) => T::Ret(v.iter().map(f).collect()),
            T::Resume(v) => T::Resume(v.iter().map(f).collect()),
            t => t.clone(),
        }
    }
    pub fn succs(&self) -> Vec<usize> { match self { T::Jump(a) => vec![*a], T::If(_, a, b) => vec![*a, *b], T::Switch(_, v, d) => { let mut v = v.clone(); v.push(*d); v } _ => vec![] } }
    pub fn retarget(&mut self, f: &mut dyn FnMut(usize) -> usize) {
        match self { T::Jump(a) => *a = f(*a), T::If(_, a, b) => { *a = f(*a); *b = f(*b); } T::Switch(_, v, d) => { for a in v.iter_mut() { *a = f(*a); } *d = f(*d); } _ => {} }
    }
}
