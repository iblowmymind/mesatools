//! Other ways to write a procedure.  Several source texts read much the same
//! and compile to different code, or to other places in the frame, and which
//! one it was the code alone doesn't say.  So what was decompiled is compiled
//! again, and a procedure that comes out different is written in other ways,
//! until one gives the original's instructions.

use super::check::{concerned, meaning, misplaced, side, source_bytes, Side};
use super::emit::{self, Output};
use super::input::Unit;
use super::ir::*;
use super::tree::{Head, A};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// How to write a procedure: each a kind of change, and the place where it is
/// made (from 1 in the order of the statements; 0 is everywhere).
pub type Way = Vec<(Kind, u16)>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// `a + 2 + b`, or `b + 2 + a`, for `a + b + 2`.
    Between,
    /// `a IN [0..b)` for `a < b`.
    Within,
    /// The EXITS of a block in the other order.
    Exits,
    /// `SELECT v FROM a => ; ENDCASE => e; RETURN` for `SELECT v FROM a => RETURN; ENDCASE; e`,
    /// where e doesn't end.
    Last,
    /// `p ← a; f[p]` for `f[a]`, of an INLINE procedure f that has a variable for p.
    Args,
    /// `2 * CARDINAL.SIZE` for `2`, an argument of an INLINE procedure, which keeps
    /// it in a variable then.
    Late,
    /// `VAL[x]` or only `x` for `LOOPHOLE[x, T]`, where ranges are checked.
    Ranged,
    /// RETURN in an arm at the procedure's end.
    Returns,
    /// `IF (v ← a) = b` for `v ← a; IF v = b`.
    Inside,
    /// `DO IF c THEN RETURN; a ENDLOOP` for `UNTIL c DO a ENDLOOP; RETURN`.
    Leaves,
    /// Another way out of a loop as its EXIT, with what it does after the loop.
    Outs,
    /// `f[b, (v ← a)]` for `v ← a; f[b, v]`, where v is anywhere in the next statement.
    Held,
    /// `v ← a; UNTIL c DO ...; v ← b` for `FOR v ← a, b UNTIL c`.
    NoSeq,
    /// `IF c THEN v ← a ELSE v ← b` for `v ← IF c THEN a ELSE b`.
    Statements,
    /// `b > a` for `a < b`.
    Turned,
    /// `b + a` for `a + b`.
    Swapped,
    /// `IF NOT c THEN b ELSE a`, also where one of them is what follows the IF.
    OtherArm,
    /// A result's first value is its type's, and not said.
    Given,
    /// `RETURN[IF c THEN a ELSE b]`, and `v ← IF c THEN a ELSE b`.
    Joined,
    /// `v ← a; IF v = b` for `IF (v ← a) = b`.
    Before,
    /// `v: T ← NIL` also where a T is NIL by itself.
    Said,
    /// `SELECT v FROM a => ...` for `IF v = a THEN ...`.
    Selects,
    /// The other way round.
    Tests,
    /// `[0..ORD[c]]`: a loop's limit that is a constant but no number.
    Limit,
    /// The length of a new sequence, which NEW stores.
    Length,
    /// `f[g[], h[]]` for `t ← h[]; f[g[], t]`.
    Temps,
    /// `t ← v; f[a, t]` for `f[a, v]`, where the code does so.
    Kept,
    /// `[a: v] ← f[]` for `v ← f[].a`.
    Extracts,
    /// `p ← z.NEW[T ← a]` for `p ← z.NEW[T]; p^ ← a`.
    Made,
    /// `IF NOT c THEN RETURN; a` for `IF c THEN a ELSE RETURN`, and the same of
    /// the only arm of a SELECT that goes on.
    Guard,
    /// `1000B + a` for `a + 1000B`, of long values.
    First,
    /// `IF c THEN {a; c} ELSE {b; c}` for `IF c THEN a ELSE b; c`.
    Tails,
    /// The same with all that follows.
    Rest,
    /// A record or an array stored part by part, as one value.
    Built,
    /// The same for a new object: `NEW[T ← [a, b]]`.
    Filled,
    /// `h.Get[a]` for `Interface.Get[h, a]`, which names Get twice.
    Dotted,
    /// `IF c THEN f[a] ELSE f[b]` for `f[IF c THEN a ELSE b]`.
    Parted,
    /// The other way round.
    United,
    /// Built, also where some of the fields get no value.
    Loose,
    /// `v ← SELECT x FROM a => p, ...` for `SELECT x FROM a => v ← p; ...`.
    Chosen,
    /// `RETURN[(r ← a)]` as `r ← a; RETURN`, and `RETURN[0]` as RETURN where r is 0 by itself.
    Stored,
    /// `IF p OR q THEN a ELSE b` as `IF p THEN a ELSE IF q THEN a ELSE b`, and AND likewise.
    Apart,
    /// The same with the condition's OR written as AND of the opposites and the arms exchanged.
    Across,
    /// The other way round.
    Shared,
    /// `x; UNTIL c DO a; x ENDLOOP` for `DO x; IF c THEN EXIT; a ENDLOOP` (copies.rs).
    Primed,
    /// `x; LOOP` or `x; RETURN` for a jump to where the loop or the procedure ends with x.
    Copied,
    /// Both.
    Both,
    /// `RETURN[r]` for a RETURN that gives the result r.
    Named,
    /// `ENABLE UNWIND => NULL` in an ENTRY procedure where nothing can unwind.
    Freed,
    /// `IF c THEN f[a] ELSE f[b]` for `f[IF c THEN a ELSE b]`.
    Spread,
    /// `IF c THEN {a; RETURN}; b` for `IF c THEN a ELSE b` at the procedure's
    /// end, and `IF NOT c THEN RETURN; a` for `IF c THEN a` there.
    Gone,
    /// `SELECT r.tag FROM` for a `WITH v: r SELECT FROM` whose arms don't use v.
    Tagged,
    /// `v ← f[a ! X => ...]` for an ENABLE of only that statement.
    Caught,
    /// `r ← a` for `RETURN[(r ← a)]`, and `r ← a; EXIT` in a loop, where RETURN[r] follows.
    Falling,
    /// Calls of the module's own INLINE procedures (own.rs).
    Own,
}
use Kind::*;
/// The order they are tried in.
const ALL: [Kind; 49] = [Late, Args, Caught, Ranged, Tagged, Exits, Last, Built, Filled, Loose, Chosen, Parted, United, Given, Stored, Falling, Length, Made, Temps, Kept, Extracts, Limit, Guard, Gone, First, Tails, Rest, Apart, Across, Shared, Inside, Held, Leaves, Outs, Before, Statements, Joined, Returns, NoSeq, Said, Named, Spread, Selects, Tests, Turned, Swapped, Between, Within, OtherArm];
const COPIES: [Kind; 3] = [Both, Primed, Copied];
/// Places tried one by one.
const PLACES: u16 = 10;

/// Those that change what is named how often, and may leave the code the same.
const PLAIN: [Kind; 21] = [Dotted, Said, Tagged, Freed, Spread, Named, Gone, Parted, United, Chosen, Tails, Rest, Apart, Across, Shared, Returns, Guard, Joined, Statements, Temps, Inside];
/// Those of them that are tried in every module.
const MOST: [Kind; 14] = [Dotted, Said, Tagged, Freed, Spread, Gone, Parted, United, Tails, Rest, Copied, Statements, Joined, Shared];
/// Procedures with other code that a module may have for all of that to be tried.
const LEFT: usize = 4;
/// How often that is tried where a module has more of them.
const TRIES: usize = 150;

/// A statement's pc, an INLINE procedure, a parameter, and its variable.
pub type Argument = (usize, u32, usize, X);

/// The places met in a procedure where a kind of change can be made.
pub struct Sites { at: u16, seen: u16 }
impl Sites {
    pub fn new(at: u16) -> Sites { Sites { at, seen: 0 } }
    pub fn seen(&self) -> u16 { self.seen }
    pub fn here(&mut self) -> bool { self.seen += 1; if self.at & BUT != 0 { self.seen > PLACES || self.at >> (self.seen - 1) & 1 == 0 } else { self.at == 0 || self.at == self.seen } } }
/// All places but those whose bits are set.
const BUT: u16 = 1 << 15;
/// The way whose places are to be counted, if that isn't the last.
pub const COUNT: u16 = 1 << 14;

/// Whether a way says so everywhere.
pub fn has(way: &Way, k: Kind) -> bool { way.contains(&(k, 0)) }

/// Change the statements of a procedure in the ways `way` says.  `seen` gets
/// how many places there were for the last.
pub fn apply(way: &Way, t: Vec<A>, results: &std::collections::BTreeSet<u32>, r: &super::render::Ren, kept: &[Argument], seen: &mut u16) -> Vec<A> {
    let (mut t, mut told) = (t, false);
    for &(k, at) in way {
        let mut s = Sites { at, seen: 0 };
        match k {
            Ranged | Kept | Returns | Tagged | Said | Named | Freed | Limit | Dotted | Primed | Copied | Both | Own => continue,
            Args => args(&mut t, kept, &mut s),
            Late => t = super::tree::map(&t, &mut |e| late(e, &mut s)),
            Last => last(&mut t, &mut s),
            Length => length(&mut t, &mut s),
            Extracts => extracts(&mut t, &mut s),
            Caught => caught(&mut t, &mut s),
            Falling => falling(&mut t, Some(&A::Ret(0, vec![])), None, results, &mut s),
            Tails => tails(&mut t, false, &mut s),
            Stored => { stored(&mut t, results, r, &mut s); unsaid(&mut t, results, r, &mut s); }
            Built => { built(&mut t, r, false, &mut s); built_there(&mut t, r, false, &mut s); }
            Loose => { built(&mut t, r, true, &mut s); built_there(&mut t, r, true, &mut s); }
            Chosen => chosen(&mut t, &mut s),
            Parted => parted(&mut t, &mut s),
            United => united(&mut t, &mut s),
            Filled => filled(&mut t, r, &mut s),
            Rest => tails(&mut t, true, &mut s),
            Apart => { split(&mut t, false, &mut s); parts(&mut t, true, &mut s); },
            Across => split(&mut t, true, &mut s),
            Shared => { shared(&mut t, &mut s); after(&mut t, &mut s); }
            Made => made(&mut t, &mut s),
            Guard => guard(&mut t, &mut s),
            Gone => gone(&mut t, None, &mut s),
            Temps => {
                let mut n = BTreeMap::new();
                super::tree::each(&t, &mut |e| e.count(&mut |e| if let E::Tmp { id, .. } = e { *n.entry(*id).or_insert(0) += 1; }));
                temps(&mut t, &n, &mut s)
            }
            Given => given(&mut t, results, &mut s),
            Joined => joined(&mut t, &mut s),
            Before => before(&mut t, &mut s),
            Selects => { selects(&mut t, &mut s); t = super::tree::map(&t, &mut |e| select_value(e, &mut s)); }
            Tests => tests(&mut t, &mut s),
            Statements => statements(&mut t, &mut s),
            Spread => spread(&mut t, &mut s),
            NoSeq => no_seq(&mut t, &mut s),
            Inside => inside(&mut t, &mut s),
            Held => held(&mut t, &mut s),
            Leaves => leaves(&mut t, &mut s),
            Outs => outs(&mut t, true, &mut s),
            OtherArm => other_arm(&mut t, &mut s),
            Turned | Swapped => t = super::tree::map(&t, &mut |e| turned(e, k == Swapped, &mut s)),
            Within => t = super::tree::map(&t, &mut |e| within(e, &mut s)),
            Between => t = super::tree::map(&t, &mut |e| between(e, &mut s)),
            Exits => exits(&mut t, &mut s),
            First => t = super::tree::map(&t, &mut |e| first(e, &mut s)),
        }
        if !told { *seen = s.seen; }
        told |= at & COUNT != 0;
    }
    t
}

/// The outermost procedure that each is in.
fn tops(u: &Unit) -> HashMap<u32, u32> {
    use super::lift;
    use crate::mesac::symtab::{body, BT_NULL};
    let Some(st) = u.syms.as_ref() else { return HashMap::new() };
    let s = super::sym::Sym::new(st);
    let mut m = HashMap::new();
    for b in lift::bodies(&s) {
        if st.bb_kind(b) != body::CALLABLE || st.bb_inline(b) || st.bb_nesting(b) == body::CATCH { continue; }
        let mut t = b;
        while st.bb_nesting(t) != body::OUTER && lift::outer(&s, t) != BT_NULL { t = lift::outer(&s, t); }
        m.insert(st.bb_entry_index(b), st.bb_entry_index(t));
    }
    m
}
/// How far the procedures inside each and it are together.
fn families(top: &HashMap<u32, u32>, now: &BTreeMap<u32, usize>) -> BTreeMap<u32, usize> {
    let mut m = BTreeMap::new();
    for (e, n) in now { let k = m.entry(top[e]).or_insert(0usize); *k = k.saturating_add(*n); }
    m
}

pub fn each_list(a: &mut A, f: &mut dyn FnMut(&mut Vec<A>)) {
    match a {
        A::If(_, a, b) | A::Block(_, a, b) => { f(a); f(b); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => f(b),
        A::Select(_, arms, d) => { for a in arms { f(&mut a.1); } f(d); }
        _ => {}
    }
}

/// `v ← IF c THEN a ELSE b` as `IF c THEN v ← a ELSE v ← b`.
fn statements(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        if let A::S(pc, S::Set(d, e)) = a {
            if let (E::Cond { c, a: p, b: q, .. }, E::Loc { .. } | E::Glo { .. } | E::Mem { .. } | E::Bits { .. }) = (&**e, &**d) { if !d.acts() && s.here() {
                let arm = |e: &X| vec![if is_error(e) { A::S(*pc, S::Do(e.clone())) } else { A::S(*pc, S::Set(d.clone(), e.clone())) }];
                *a = A::If(c.clone(), arm(p), arm(q));
            } }
            else if let (E::Case { on: Some(on), arms, other, .. }, E::Loc { .. } | E::Glo { .. } | E::Mem { .. } | E::Bits { .. }) = (&**e, &**d) { if !d.acts() && s.here() {
                let arm = |e: &X| vec![if is_error(e) { A::S(*pc, S::Do(e.clone())) } else { A::S(*pc, S::Set(d.clone(), e.clone())) }];
                *a = A::Select(on.clone(), arms.iter().map(|k| (k.0.clone(), arm(&k.1))).collect(), arm(other));
            } }
        }
        if let A::Ret(pc, r) = a {
            if let [e] = &r[..] {
                let pc = *pc;
                let arm = |e: &X| vec![if is_error(e) { A::S(pc, S::Do(e.clone())) } else { A::Ret(pc, vec![e.clone()]) }];
                match &**e {
                    E::Cond { c, a: p, b: q, .. } => if s.here() { *a = A::If(c.clone(), arm(p), arm(q)); }
                    E::Case { on: Some(on), arms, other, .. } => if s.here() { *a = A::Select(on.clone(), arms.iter().map(|k| (k.0.clone(), arm(&k.1))).collect(), arm(other)); }
                    _ => {}
                }
            }
        }
        each_list(a, &mut |v| statements(v, s));
    }
}

/// `f[IF c THEN a ELSE b]` as `IF c THEN f[a] ELSE f[b]`, and of a SELECT.
fn spread(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        let call: Option<&X> = match &*a { A::S(_, S::Do(e)) | A::S(_, S::Set(_, e)) => Some(e), A::Ret(_, r) => if let [e] = &r[..] { Some(e) } else { None }, _ => None };
        if let Some(E::Call(k)) = call.map(|e| &**e) {
            // (a pointer made long afterwards)
            let inner = |e: &X| -> (X, bool) { match &**e { E::Lp(q) => (q.clone(), true), _ => (e.clone(), false) } };
            let choice = |e: &X| matches!(&*inner(e).0, E::Cond { .. } | E::Case { on: Some(_), .. });
            if let Some(i) = k.args.iter().position(choice).filter(|_| k.catch.is_none() && s.here()) {
                let (of, long) = inner(&k.args[i]);
                let arm = |e: &X| vec![if is_error(e) { A::S(0, S::Do(e.clone())) } else {
                    let mut k = k.clone();
                    std::rc::Rc::make_mut(&mut k).args[i] = if long { x(E::Lp(e.clone())) } else { e.clone() };
                    let e = x(E::Call(k));
                    match &*a { A::S(pc, S::Set(d, _)) => A::S(*pc, S::Set(d.clone(), e)), A::S(pc, _) => A::S(*pc, S::Do(e)), A::Ret(pc, _) => A::Ret(*pc, vec![e]), _ => unreachable!() }
                }];
                *a = match &*of {
                    E::Cond { c, a: p, b: q, .. } => A::If(c.clone(), arm(p), arm(q)),
                    E::Case { on: Some(on), arms, other, .. } => A::Select(on.clone(), arms.iter().map(|k| (k.0.clone(), arm(&k.1))).collect(), arm(other)),
                    _ => unreachable!(),
                };
            }
        }
        each_list(a, &mut |v| spread(v, s));
    }
}

/// Where the first thing that `v` needs is one of two values: what tells
/// which, and `v` with either.
/// The condition of the first IF in an expression, and the expression for each
/// way; with an ERROR for a value only when `errors`.
pub fn either(v: &X, errors: bool) -> Option<(X, X, X)> {
    if let E::Cond { c, a, b, .. } = &**v { return (errors || !is_error(a) && !is_error(b)).then(|| (c.clone(), a.clone(), b.clone())); }
    if let E::Call(k) = &**v {
        if k.catch.is_some() { return None; }
        let (c, a, b) = either(k.args.first()?, false)?;
        let with = |y: X| { let mut k = (**k).clone(); k.args[0] = y; x(E::Call(k.into())) };
        return Some((c, with(a), with(b)));
    }
    let k = match &**v { E::Bin { a, .. } | E::Not(a) | E::Neg(a) | E::Lint(a) | E::Lp(a) | E::Sem(a) => a, _ => return None };
    let (c, a, b) = either(k, false)?;
    let with = |y: X| { let mut first = true; x(v.map(&mut |e| if std::mem::take(&mut first) { y.clone() } else { e.clone() })) };
    Some((c, with(a), with(b)))
}

/// `f[IF c THEN a ELSE b]` as `IF c THEN f[a] ELSE f[b]`.
fn parted(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| parted(v, s));
        let new = match &*a {
            A::S(pc, S::Do(e)) => either(e, false).map(|(c, p, q)| A::If(c, vec![A::S(*pc, S::Do(p))], vec![A::S(*pc, S::Do(q))])),
            A::S(pc, S::Set(d, e)) if matches!(&**d, E::Loc { .. } | E::Glo { .. }) && !matches!(&**e, E::Cond { .. }) => either(e, false).map(|(c, p, q)| A::If(c, vec![A::S(*pc, S::Set(d.clone(), p))], vec![A::S(*pc, S::Set(d.clone(), q))])),
            A::Ret(pc, r) if r.len() == 1 && !matches!(&*r[0], E::Cond { .. }) => either(&r[0], false).map(|(c, p, q)| A::If(c, vec![A::Ret(*pc, vec![p])], vec![A::Ret(*pc, vec![q])])),
            _ => None,
        };
        if let Some(n) = new.filter(|_| s.here()) { *a = n; }
    }
}

/// The other way round, also for the arms of a SELECT.
fn united(v: &mut Vec<A>, s: &mut Sites) {
    // the call that a statement is, and what is done with it
    let call = |b: &[A]| -> Option<(usize, Option<X>, Call)> {
        let [A::S(pc, k)] = b else { return None };
        let (d, e) = match k { S::Do(e) => (None, e), S::Set(d, e) => (Some(d.clone()), e), _ => return None };
        let E::Call(c) = &**e else { return None };
        c.catch.is_none().then(|| (*pc, d, (**c).clone()))
    };
    for a in v.iter_mut() {
        each_list(a, &mut |v| united(v, s));
        let arms: Vec<&Vec<A>> = match &*a { A::If(_, p, q) => vec![p, q], A::Select(_, arms, d) => arms.iter().map(|k| &k.1).chain([d]).collect(), _ => continue };
        // (an arm can be an ERROR)
        let wrong: Vec<Option<X>> = arms.iter().map(|b| match &b[..] { [A::S(_, S::Do(e))] if is_error(e) => Some(e.clone()), _ => None }).collect();
        let Some(calls) = arms.iter().zip(&wrong).filter(|k| k.1.is_none()).map(|k| call(k.0)).collect::<Option<Vec<_>>>() else { continue };
        if calls.len() < 2 { continue; }
        let (pc, d, one) = &calls[0];
        if calls.iter().any(|(_, e, k)| e != d || k.to != one.to || k.args.len() != one.args.len()) { continue; }
        // the argument that isn't the same in all
        let other: Vec<usize> = (0..one.args.len()).filter(|&i| calls.iter().any(|k| k.2.args[i] != one.args[i])).collect();
        let [i] = other[..] else { continue };
        let n = one.args[i].words();
        if calls.iter().any(|k| k.2.args[i].words() != n) || !s.here() { continue; }
        let mut told = calls.iter();
        let mut values: Vec<X> = wrong.iter().map(|w| w.clone().unwrap_or_else(|| told.next().unwrap().2.args[i].clone())).collect();
        let last = values.pop().unwrap();
        let value = match &*a {
            A::If(c, ..) => E::Cond { c: c.clone(), a: values[0].clone(), b: last, n },
            A::Select(on, arms, _) => E::Case { on: Some(on.clone()), arms: arms.iter().map(|k| k.0.clone()).zip(values).collect(), other: last, n },
            _ => unreachable!(),
        };
        let mut c = one.clone();
        c.args[i] = x(value);
        let c = x(E::Call(c.into()));
        *a = A::S(*pc, match d { Some(d) => S::Set(d.clone(), c), None => S::Do(c) });
    }
}

/// `SELECT x FROM a => v ← p; ...` as `v ← SELECT x FROM a => p, ...`.
fn chosen(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| chosen(v, s));
        let A::Select(on, arms, other) = &*a else { continue };
        let mut to: Option<(usize, X)> = None;
        let mut value = |b: &[A]| -> Option<X> {
            match b {
                [A::S(pc, S::Set(d, e))] if matches!(&**d, E::Loc { .. } | E::Glo { .. }) => match &to { Some(t) if t.1 != *d => None, Some(_) => Some(e.clone()), None => { to = Some((*pc, d.clone())); Some(e.clone()) } },
                [A::S(_, S::Do(e))] if is_error(e) => Some(e.clone()),
                _ => None,
            }
        };
        let k: Option<Vec<(Vec<X>, X)>> = arms.iter().map(|k| Some((k.0.clone(), value(&k.1)?))).collect();
        let (Some(k), Some(other)) = (k, value(other)) else { continue };
        let Some((pc, d)) = to else { continue };
        if !s.here() { continue; }
        let n = d.words();
        *a = A::S(pc, S::Set(d, x(E::Case { on: Some(on.clone()), arms: k, other, n })));
    }
}

/// Constants stored in results at the start.
fn given(v: &mut Vec<A>, results: &std::collections::BTreeSet<u32>, s: &mut Sites) {
    let mut open = true;
    v.retain(|a| {
        let first = matches!(a, A::S(_, S::Set(d, e)) if matches!(&**d, E::Loc { lvl: 0, v, .. } if results.contains(v)) && !e.acts() && !e.any(&mut |e| matches!(e, E::Loc { .. } | E::Glo { .. } | E::Mem { .. })));
        open &= matches!(a, A::S(_, S::Set(..)));
        !(open && first && s.here())
    });
}

/// What a store puts where in a variable: the variable, where it is in the
/// frame, the first bit and how many.
fn part<'a>(r: &super::render::Ren, a: &'a A) -> Option<(u32, u32, u32, u32, &'a X)> {
    let A::S(_, S::Set(d, x)) = a else { return None };
    let (e, bits) = match &**d { E::Bits { e, pos, size } => (e, Some((*pos, *size))), _ => (d, None) };
    let (v, wd, n) = words_of(r, e)?;
    let (pos, size) = bits.unwrap_or((0, n * 16));
    Some((v, wd, pos, size, x))
}
/// The variable these words are of, where in the frame, and how many.
fn words_of(r: &super::render::Ren, e: &X) -> Option<(u32, u32, u32)> {
    let global = |wd: u32, n: u32| r.cx.globals.iter().find(|g| g.bit / 16 <= wd && wd + n <= (g.bit + g.bits).div_ceil(16)).map(|g| (g.sei, wd, n));
    match &**e {
        E::Loc { lvl: 0, wd, n, v } if *v != 0 => Some((*v, *wd, *n)),
        E::Glo { wd, n } => global(*wd, *n),
        E::Mem { p, off, n } => match &**p { E::LA { lvl: 0, wd, v } if *v != 0 => Some((*v, *wd + *off, *n)), E::GA { wd, .. } => global(*wd + *off, *n), _ => None },
        _ => None,
    }
}
/// `b ← a` of the parts of an array where `b` begins an element after `a`:
/// the variable, where the two are in the frame, and how many words.
fn copies(r: &super::render::Ren, a: &A) -> Option<(u32, u32, u32, u32)> {
    let A::S(_, S::Set(d, x)) = a else { return None };
    let ((v, to, n), (w, from, m)) = (words_of(r, d)?, words_of(r, x)?);
    (v == w && n == m && from < to && to <= from + n && n % (to - from) == 0).then_some((v, from, to, n))
}

/// Stores with those of the words `from` to `to` said once more for the `m`
/// words after them.
fn repeated(st: &[(u32, u32, X)], from: u32, to: u32, m: u32) -> Option<Vec<(u32, u32, X)>> {
    let (lo, hi) = (from * 16, to * 16);
    let mut e: Vec<(u32, u32, X)> = vec![];
    let mut rest = vec![];
    for p in st {
        if p.0 >= lo && p.0 + p.1 <= hi { e.push((p.0 - lo, p.1, p.2.clone())); continue; }
        if p.0 + p.1 <= lo || p.0 >= hi { rest.push(p.clone()); continue; }
        if p.0 % 16 != 0 || p.1 % 16 != 0 { rest.clear(); break; }
        // one store has some of it
        let (a, b) = (p.0.max(lo), (p.0 + p.1).min(hi));
        for (a, b) in [(p.0, a), (a, b), (b, p.0 + p.1)] {
            if a >= b { continue; }
            let k = x(sub_e(p.2.clone(), (a - p.0) / 16, (b - a) / 16));
            if a >= lo && b <= hi { e.push((a - lo, b - a, k)); } else { rest.push((a, b - a, k)); }
        }
    }
    e.sort_by_key(|p| p.0);
    let (step, times) = (to - from, m / (to - from) + 1);
    let fill = match &e[..] {
        [] => return None,
        [(0, n, k)] if *n == 16 && step == 1 => E::All(k.clone(), times),
        [(0, n, k)] if *n == step * 16 => E::Fill(k.clone(), times),
        _ => E::Fill(x(E::Row { t: 0, st: e, n: step }), times),
    };
    rest.push((lo, step * times * 16, x(fill)));
    Some(rest)
}

/// What a store through a pointer that is no address of a variable puts
/// where: the pointer, the first bit and how many.
fn through(a: &A) -> Option<(X, u32, u32, &X)> {
    let A::S(_, S::Set(d, k)) = a else { return None };
    let (m, bits) = match &**d { E::Bits { e, pos, size } => (e, Some((*pos, *size))), _ => (d, None) };
    let (p, off, n) = spot(m)?;
    let (pos, size) = bits.unwrap_or((0, n * 16));
    Some((p, off * 16 + pos, size, k))
}
/// Words from a pointer: the pointer without what is added to it, the first and how many.
fn spot(m: &X) -> Option<(X, u32, u32)> {
    let E::Mem { p, off, n } = &**m else { return None };
    let (p, k) = match &**p { E::Bin { op: Op::Add, a, b, .. } => match &**b { E::K(k) => (a, *k as u32), E::KK(k) => (a, *k), _ => (p, 0) }, _ => (p, 0) };
    if p.acts() || matches!(&**p, E::LA { .. } | E::GA { .. } | E::MsgPtr) { return None; }
    Some((p.clone(), off + k, *n))
}
/// `p^[1..n) ← p^[0..n-1)`: where from, where to and how many words.
fn again(a: &A, p: &X) -> Option<(u32, u32, u32)> {
    let A::S(_, S::Set(d, k)) = a else { return None };
    let ((q, to, n), (o, from, m)) = (spot(d)?, spot(k)?);
    (q == *p && o == *p && n == m && from < to && to <= from + n && n % (to - from) == 0).then_some((from, to, n))
}

/// The same as `built` for what a pointer points to, or a part of it.
fn built_there(v: &mut Vec<A>, r: &super::render::Ren, loose: bool, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| built_there(v, r, loose, s));
        i += 1;
        // `t ← p; p.a ← x; t.b ← y`: the pointer is kept for the other stores
        let copy = match &v[i - 1] { A::S(_, S::Set(t, p)) if matches!(&**t, E::Tmp { .. }) && !p.acts() && v.len() > i => Some((t.clone(), p.clone())), _ => None };
        let from = i - 1 + copy.is_some() as usize;
        fn plain(e: &X, c: &(X, X)) -> X { if *e == c.0 { c.1.clone() } else { x(e.map(&mut |k| plain(k, c))) } }
        let same = |a: &A| -> A { match (a, &copy) { (A::S(pc, s), Some(c)) => A::S(*pc, s.map(&mut |e| plain(e, c))), _ => a.clone() } };
        let Some((p, ..)) = through(&same(&v[from])).map(|t| (t.0, 0)) else { continue };
        if copy.as_ref().is_some_and(|c| c.1 != p) { continue; }
        let Some((to, _)) = r.s.referent(r.cx.ty(&p)) else { continue };
        let mut runs: Vec<(usize, Vec<(u32, u32, X)>)> = vec![];
        let mut st: Vec<(u32, u32, X)> = vec![];
        for (n, a) in v[from..].iter().enumerate() {
            let a = &same(a);
            if let Some((from, to, m)) = again(a, &p) { let Some(k) = repeated(&st, from, to, m) else { break }; st = k; }
            else {
                let Some((q, at, size, k)) = through(a) else { break };
                if q != p || k.acts() || k.any(&mut |e| matches!(e, E::Mem { .. }) && spot(&x(e.clone())).is_some_and(|m| m.0 == p)) || st.iter().any(|o| o.0 < at + size && at < o.0 + o.1) { break; }
                st.push((at, size, k.clone()));
            }
            if n > 0 { runs.push((n + 1, st.clone())); }
        }
        let mut done = None;
        for (n, st) in runs.iter().rev().take(24) {
            let mut st = st.clone();
            st.sort_by_key(|p| p.0);
            let (lo, hi) = (st[0].0, st.iter().map(|p| p.0 + p.1).max().unwrap());
            done = smallest(r, to, lo, hi, &|t, base| r.fits_value(t, &st.iter().map(|p| (p.0 - base, p.1, p.2.clone())).collect::<Vec<_>>(), loose)).map(|(t, base)| (*n, t, base, st));
            if done.is_some() { break; }
        }
        let Some((n, t, base, st)) = done.filter(|_| s.here()) else { continue };
        let size = r.s.words(t);
        let st: Vec<(u32, u32, X)> = st.into_iter().map(|p| (p.0 - base, p.1, p.2)).collect();
        let A::S(pc, _) = &v[from + n - 1] else { unreachable!() };
        let k = match &st[..] { [(0, n, k)] if *n == size * 16 => k.clone(), _ => x(E::Row { t, st, n: size }) };
        v[from] = A::S(*pc, S::Set(x(mem(p, base / 16, size)), k));
        v.drain(from + 1..from + n);
        if let Some((t, _)) = &copy {
            let mut used = false;
            super::tree::each(&v[from + 1..], &mut |e| used |= e.any(&mut |e| *e == **t));
            if !used { v.remove(from - 1); }
        }
    }
}
/// The part of a `t`, or all of it, that has the bits `lo` to `hi` and that
/// `fits`: its type and first bit.
fn smallest(r: &super::render::Ren, t: u32, lo: u32, hi: u32, fits: &dyn Fn(u32, u32) -> bool) -> Option<(u32, u32)> {
    let (mut t, mut base) = (t, 0);
    for _ in 0..6 {
        if base % 16 == 0 && fits(t, base) { return Some((t, base)); }
        let u = r.s.under(t);
        if u != 0 && r.s.st.cons_tag(u) == crate::mesac::symtab::tc::ARRAY {
            let c = r.s.st.arr_component_type(u);
            let bits = r.s.st.bits_per_element(c, r.s.st.arr_packed(u));
            let k = (lo - base) / bits.max(1) * bits;
            if bits == 0 || hi > base + k + bits { return None; }
            base += k;
            t = c;
            continue;
        }
        if r.s.tag(t) != crate::mesac::symtab::tc::RECORD { return None; }
        let f = r.s.fields(t).into_iter().find(|f| base + f.bit <= lo && hi <= base + f.bit + f.bits)?;
        base += f.bit;
        t = f.ty;
    }
    None
}

fn built(v: &mut Vec<A>, r: &super::render::Ren, loose: bool, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| built(v, r, loose, s));
        let Some((id, w0, ..)) = part(r, &v[i]) else { i += 1; continue };
        let first = r.s.first_word(id);
        let local = matches!(&v[i], A::S(_, S::Set(d, _)) if !d.any(&mut |e| matches!(e, E::Glo { .. } | E::GA { .. })));
        if w0 < first { i += 1; continue; }
        let named = |x: &X| x.any(&mut |e| match e { E::Loc { v, .. } | E::LA { v, .. } => *v == id, E::Glo { wd, .. } | E::GA { wd, .. } if !local => words_of(r, &x_glo(*wd)).is_some_and(|k| k.0 == id), _ => false });
        // what the first statements store: each more than one before
        let mut runs: Vec<(usize, Vec<(u32, u32, X)>)> = vec![];
        let mut st: Vec<(u32, u32, X)> = vec![];
        for (n, a) in v[i..].iter().enumerate() {
            if let Some((k, from, to, m)) = copies(r, a) {
                // an element repeated
                if k != id || from < first { break; }
                let Some(k) = repeated(&st, from - first, to - first, m) else { break };
                st = k;
            } else {
                let Some((k, wd, pos, size, x)) = part(r, a) else { break };
                if k != id || wd < first || named(x) { break; }
                let at = (wd - first) * 16 + pos;
                if st.iter().any(|p| p.0 < at + size && at < p.0 + p.1) { break; }
                st.push((at, size, x.clone()));
            }
            if n > 0 { runs.push((n + 1, st.clone())); }
        }
        let mut done = None;
        for (n, st) in runs.iter().rev().take(24) {
            let (lo, hi) = (st.iter().map(|p| p.0).min().unwrap(), st.iter().map(|p| p.0 + p.1).max().unwrap());
            // of all of it, or of the smallest part that has them
            let of = |base: u32| { let mut q: Vec<(u32, u32, X)> = st.iter().map(|p| (p.0 - base, p.1, p.2.clone())).collect(); q.sort_by_key(|p| p.0); q };
            if let Some((t, base)) = smallest(r, r.s.st.id_type(id), lo, hi, &|t, base| r.fits_value(t, &of(base), loose)) { done = Some((*n, t, base / 16, of(base))); break; }
        }
        if let Some((n, t, off, q)) = done { if s.here() {
            let size = r.s.words(t);
            let A::S(pc, _) = &v[i + n - 1] else { unreachable!() };
            let pc = *pc;
            let whole = off == 0 && t == r.s.st.id_type(id);
            let d = match (local, whole) {
                (true, true) => E::Loc { lvl: 0, wd: first, n: size, v: id },
                (true, false) => E::Mem { p: x(E::LA { lvl: 0, wd: first, v: id }), off, n: size },
                _ => E::Glo { wd: first + off, n: size },
            };
            let k = match &q[..] { [(0, n, k)] if *n == size * 16 => k.clone(), _ => x(E::Row { t, st: q, n: size }) };
            v[i] = A::S(pc, S::Set(x(d), k));
            v.drain(i + 1..i + n);
        } }
        i += 1;
    }
}
fn x_glo(wd: u32) -> X { x(E::Glo { wd, n: 1 }) }

fn filled(v: &mut Vec<A>, r: &super::render::Ren, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| filled(v, r, s));
        // `z.NEW[StringBody[n] ← [length: 0, maxlength: n, text:]]`
        let string = match (&v[i], v.get(i + 1)) {
            (A::S(pc, S::Set(p, e)), Some(A::S(_, S::Set(d, k)))) => match (&**e, &**d) {
                (E::Call(c), E::Mem { p: q, off: 0, n: 2 }) if c.to == Callee::Sys(super::place::SYS_NEW) && c.args.len() == 2 && q == p => {
                    let part = |at: u32| match &**k {
                        E::Row { st, .. } => st.iter().find(|s| s.0 == at * 16 && s.1 == 16).map_or_else(|| x(E::K(0xFFFF)), |s| s.2.clone()),
                        _ => x(sub_e(k.clone(), at, 1)),
                    };
                    let m = part(1);
                    (matches!(&*part(0), E::K(0)) && super::opt::string_room(&c.args[1], &m)).then(|| {
                        let mut c = (**c).clone();
                        for (off, k) in [(0, part(0)), (1, m.clone()), (1, m)] { c.args.push(x(E::Set(x(E::Mem { p: x(E::MsgPtr), off, n: 1 }), k))); }
                        A::S(*pc, S::Set(p.clone(), x(E::Call(c.into()))))
                    })
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(a) = string.filter(|_| s.here()) { v[i] = a; v.remove(i + 1); i += 1; continue; }
        let new = match &v[i] {
            A::S(pc, S::Set(p, e)) => match &**e {
                E::Call(c) if c.to == Callee::Sys(super::place::SYS_NEW) && c.args.len() == 2 => {
                    // what the first statements after it store, each one more
                    let mut runs: Vec<Vec<(u32, u32, X)>> = vec![];
                    let mut st: Vec<(u32, u32, X)> = vec![];
                    for a in &v[i + 1..] {
                        if let Some((from, to, m)) = again(a, p) { let Some(k) = repeated(&st, from, to, m) else { break }; st = k; }
                        else {
                            let Some((q, at, size, k)) = through(a) else { break };
                            if q != *p || k.any(&mut |e| *e == **p) { break; }
                            // (what is stored again is no first value)
                            if st.iter().any(|s| s.0 < at + size && at < s.0 + s.1) { break; }
                            st.push((at, size, k.clone()));
                        }
                        runs.push(st.clone());
                    }
                    let sets = |st: &[(u32, u32, X)]| -> Vec<X> {
                        st.iter().map(|(at, size, k)| {
                            let m = |n| x(E::Mem { p: x(E::MsgPtr), off: at / 16, n });
                            x(E::Set(if size % 16 == 0 && at % 16 == 0 { m(size / 16) } else { x(E::Bits { e: m(1), pos: at % 16, size: *size }) }, k.clone()))
                        }).collect()
                    };
                    let t = r.s.referent(r.cx.ty(p)).map_or(0, |r| r.0);
                    (t != 0).then(|| (1..=runs.len()).rev().take(24).find(|&n| r.fits_new(t, &sets(&runs[n - 1])))).flatten().map(|n| {
                        let mut c = (**c).clone();
                        c.args.extend(sets(&runs[n - 1]));
                        (n, A::S(*pc, S::Set(p.clone(), x(E::Call(c.into())))))
                    })
                }
                _ => None,
            },
            _ => None,
        };
        if let Some((n, a)) = new.filter(|_| s.here()) { v[i] = a; v.drain(i + 1..i + 1 + n); }
        i += 1;
    }
}

/// `r ← a` for `RETURN[(r ← a)]` where what follows, `next`, is RETURN[r], or
/// `r ← a; EXIT` in the loop `out` that it follows.
fn falling(v: &mut Vec<A>, next: Option<&A>, out: Option<usize>, results: &std::collections::BTreeSet<u32>, s: &mut Sites) {
    for i in (0..v.len()).rev() {
        let last = i + 1 == v.len();
        let then = match &v[i + 1..] { [] => next.cloned(), [a @ A::Ret(..)] => Some(a.clone()), _ => None };
        // (an EXIT is good anywhere in its loop)
        let after = if out.is_some() { next } else { then.as_ref() };
        match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) if out.is_some() || then.is_some() => { falling(b, after, out, results, s); falling(a, after, out, results, s); }
            A::Select(_, arms, d) => { falling(d, after, out, results, s); for a in arms.iter_mut().rev() { falling(&mut a.1, after, out, results, s); } }
            A::Loop(h, _, b) if out.is_none() => { let h = *h; if then.is_some() { falling(b, then.as_ref(), Some(h), results, s); } }
            A::Enable(_, b) | A::Scope(_, b) => falling(b, after, out, results, s),
            A::Ret(pc, given) if last => {
                let (pc, [e], Some(A::Ret(_, to))) = (*pc, &given[..], after) else { continue };
                let E::Set(d, e) = &**e else { continue };
                let E::Loc { lvl: 0, v: id, .. } = &**d else { continue };
                let own = match &to[..] { [] => results.len() == 1 && results.contains(id), [q] => q == d, _ => false };
                if !own || !s.here() { continue; }
                let new = A::S(pc, S::Set(d.clone(), e.clone()));
                match out { Some(h) => { v[i] = A::Exit(h); v.insert(i, new); } None => v[i] = new }
            }
            _ => {}
        }
    }
}

/// A result set in a RETURN, before it.
fn stored(v: &mut Vec<A>, results: &std::collections::BTreeSet<u32>, r: &super::render::Ren, s: &mut Sites) {
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        each_list(&mut v[i], &mut |v| stored(v, results, r, s));
        let A::Ret(pc, given) = &v[i] else { continue };
        // `RETURN[a, b]` as `r ← a; q ← b; RETURN`
        if given.len() > 1 && given.len() == results.len() && results.iter().all(|&f| !r.s.id(f).is_empty()) {
            let own = |f: u32| x(E::Loc { lvl: 0, wd: crate::mesac::symops::BitAddress::from_unspec(r.s.st.id_value(f)).wd, n: r.s.words(r.s.st.id_type(f)), v: f });
            let to: Vec<X> = results.iter().map(|&f| own(f)).collect();
            // (none of them is wanted after it is set)
            if given.iter().enumerate().any(|(k, e)| to[..k].iter().any(|d| e.any(&mut |e| *e == **d))) { continue; }
            if s.here() {
                let pc = *pc;
                let new: Vec<A> = to.iter().zip(given).filter(|(d, e)| d != e).map(|(d, e)| A::S(pc, S::Set(d.clone(), e.clone()))).collect();
                v.splice(i..i + 1, new.into_iter().chain([A::Ret(pc, vec![])]));
            }
            continue;
        }
        let (pc, [e]) = (*pc, &given[..]) else { continue };
        let E::Set(d, e) = &**e else { continue };
        if !matches!(&**d, E::Loc { lvl: 0, v, .. } if results.contains(v)) || results.len() != 1 { continue; }
        let new = A::S(pc, S::Set(d.clone(), e.clone()));
        if s.here() { v[i] = A::Ret(pc, vec![]); v.insert(i, new); }
    }
}

/// `RETURN[0]` as RETURN, where that is the result's first value, and the same
/// in `RETURN[IF c THEN a ELSE 0]`.
fn unsaid(v: &mut Vec<A>, results: &std::collections::BTreeSet<u32>, r: &super::render::Ren, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| unsaid(v, results, r, s));
        let A::Ret(pc, given) = a else { continue };
        if given.is_empty() || given.len() != results.len() { continue; }
        let own = |e: &X, f: u32| {
            let d = r.s.default_known(f);
            !d.is_empty() && matches!(&**e, E::K(_) | E::KK(_)) && r.is_default(e, &r.expr(e, r.s.st.id_type(f)), f, &d)
        };
        if let ([e], Some(&f)) = (&given[..], results.first()) {
            // (what never comes back needs no RETURN)
            fn arms(e: &X, pc: usize, own: &dyn Fn(&X) -> bool) -> (Vec<A>, bool) {
                if let E::Cond { c, a, b, .. } = &**e {
                    let (p, q) = (arms(a, pc, own), arms(b, pc, own));
                    let any = p.1 || q.1;
                    let mut v = vec![A::If(c.clone(), p.0, vec![])];
                    v.extend(q.0);
                    return (v, any);
                }
                if is_error(e) { return (vec![A::S(pc, S::Do(e.clone())), A::Never], false); }
                if own(e) { (vec![A::Ret(pc, vec![])], true) } else { (vec![A::Ret(pc, vec![e.clone()])], false) }
            }
            if matches!(&**e, E::Cond { .. }) {
                let (new, any) = arms(e, *pc, &|e| own(e, f));
                if any && s.here() { *a = A::Block(usize::MAX, new, vec![]); }
                continue;
            }
        }
        if given.iter().zip(results).all(|(e, &f)| own(e, f)) && s.here() { given.clear(); }
    }
    let mut i = 0;
    while i < v.len() {
        if let A::Block(usize::MAX, b, _) = &mut v[i] { let b = std::mem::take(b); v.splice(i..=i, b); } else { i += 1; }
    }
}

/// `v ← f[].a` as `[a: v] ← f[]`.
fn extracts(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        if let A::S(_, S::Set(d, e)) = a {
            if let (E::Sub { e: f, off, n }, E::Loc { .. } | E::Glo { .. }) = (&**e, &**d) {
                if matches!(&**f, E::Call(_)) && s.here() {
                    let new = S::Extract(vec![(Some(d.clone()), *off, *n)], f.clone());
                    let A::S(_, old) = a else { unreachable!() };
                    *old = new;
                }
            }
        }
        each_list(a, &mut |v| extracts(v, s));
    }
}

/// `p ← z.NEW[T]; p^ ← a` as `p ← z.NEW[T ← a]`.
fn made(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| made(v, s));
        let new = match (&v[i], v.get(i + 1)) {
            (A::S(pc, S::Set(p, e)), Some(A::S(_, S::Set(d, k)))) => match (&**e, &**d) {
                (E::Call(c), E::Mem { p: q, off: 0, n }) if c.to == Callee::Sys(super::place::SYS_NEW) && c.args.len() == 2 && q == p && !k.any(&mut |e| *e == **p) => {
                    let mut c = (**c).clone();
                    c.args.push(x(E::Set(x(E::Mem { p: x(E::MsgPtr), off: 0, n: *n }), k.clone())));
                    Some(A::S(*pc, S::Set(p.clone(), x(E::Call(c.into())))))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(a) = new.filter(|_| s.here()) { v[i] = a; v.remove(i + 1); }
        i += 1;
    }
}

/// `IF c THEN a ELSE RETURN` as `IF NOT c THEN RETURN; a`.
fn guard(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        if let A::If(c, a, b) = &mut v[i] {
            if !a.is_empty() && !b.is_empty() {
                let (p, q) = (super::tree::falls(a), super::tree::falls(b));
                if (!p || !q) && s.here() {
                    let rest = if !p { std::mem::take(b) } else { *c = not(c); std::mem::replace(a, std::mem::take(b)) };
                    v.splice(i + 1..i + 1, rest);
                }
            }
        }
        // `SELECT v FROM a => NULL; ENDCASE => ERROR; b`, where only one arm goes on
        if let A::Select(_, arms, d) = &mut v[i] {
            let mut on: Vec<&mut Vec<A>> = arms.iter_mut().map(|a| &mut a.1).chain([d]).filter(|b| super::tree::falls(b) || matches!(b.last(), Some(A::Ret(..)))).collect();
            if let [b] = &mut on[..] { if !b.is_empty() && s.here() { let rest = std::mem::take(*b); v.splice(i + 1..i + 1, rest); } }
        }
        each_list(&mut v[i], &mut |v| guard(v, s));
        i += 1;
    }
}

/// An IF that is the last there is: RETURN in the first arm, or before the only one.
fn gone(v: &mut Vec<A>, end: Option<&A>, s: &mut Sites) {
    let own = if matches!(v.last(), Some(A::Ret(..))) { v.pop() } else { None };
    let end = own.as_ref().or(end);
    match v.last_mut() {
        Some(A::If(c, a, b)) => {
            if a.is_empty() || !super::tree::falls(a) || !s.here() { gone(b, end, s); if !a.is_empty() { gone(a, end, s); } } else {
                let ret = end.cloned().unwrap_or(A::Ret(0, vec![]));
                let mut rest = if b.is_empty() { *c = not(c); std::mem::replace(a, vec![ret]) } else { a.push(ret); std::mem::take(b) };
                gone(&mut rest, end, s);
                v.extend(rest);
            }
        }
        Some(A::Enable(_, b) | A::Scope(_, b)) => gone(b, end, s),
        _ => {}
    }
    v.extend(own);
}

/// The statement after an IF or a SELECT, in each of the arms that go on to
/// it; or all that follow.
fn tails(v: &mut Vec<A>, rest: bool, s: &mut Sites) {
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        let more = v.len() - i - 1;
        if matches!(v[i], A::If(..) | A::Select(..)) && if rest { more > 1 && size(&v[i + 1..]) < 12 } else { matches!(v.get(i + 1), Some(A::S(..) | A::Ret(..))) } && s.here() {
            let next: Vec<A> = v.drain(i + 1..if rest { v.len() } else { i + 2 }).collect();
            each_list(&mut v[i], &mut |b| if super::tree::falls(b) { b.extend(next.iter().cloned()); });
            // (with no IF NOT where both have something)
            if let A::If(c, a, b) = &mut v[i] { if matches!(&**c, E::Not(_) | E::Bin { op: Op::Ne, .. }) { *c = not(c); std::mem::swap(a, b); } }
        }
        each_list(&mut v[i], &mut |v| tails(v, rest, s));
    }
}
fn size(v: &[A]) -> usize { v.iter().map(|a| { let mut n = 1; each_list(&mut a.clone(), &mut |b| n += size(b)); n }).sum() }

/// An IF on two conditions as two IFs, with the arm that both reach twice.
fn split(v: &mut Vec<A>, across: bool, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| split(v, across, s));
        let A::If(c, p, q) = &*a else { continue };
        let c = match &**c {
            E::Not(k) => match &**k { E::OrIf(c, d) => x(E::AndIf(not(c), not(d))), E::AndIf(c, d) => x(E::OrIf(not(c), not(d))), _ => continue },
            _ => c.clone(),
        };
        let (p, q) = (p.clone(), q.clone());
        let new = match &*c {
            E::OrIf(c, d) if size(&p) < 12 => {
                if !s.here() { continue; }
                if across { A::If(not(c), vec![A::If(not(d), q, p.clone())], p) } else { A::If(c.clone(), p.clone(), vec![A::If(d.clone(), p, q)]) }
            }
            E::AndIf(c, d) if !q.is_empty() && size(&q) < 12 => {
                if !s.here() { continue; }
                if across { A::If(not(c), q.clone(), vec![A::If(not(d), q, p)]) } else { A::If(c.clone(), vec![A::If(d.clone(), p, q.clone())], q) }
            }
            _ => continue,
        };
        *a = new;
    }
}

/// A statement that all arms end with, after them.
fn shared(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        each_list(&mut v[i], &mut |v| shared(v, s));
        // `IF p THEN RETURN[a]; IF q THEN RETURN[a]` as `IF p OR q THEN RETURN[a]`
        if let (A::If(c, a, n), Some(A::If(d, b, m))) = (&v[i], v.get(i + 1)) {
            let alike = |a: &A, b: &A| match (a, b) { (A::S(_, p), A::S(_, q)) => p == q, (A::Ret(_, p), A::Ret(_, q)) => p == q, (a, b) => a == b };
            if n.is_empty() && m.is_empty() && !super::tree::falls(a) && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| alike(a, b)) && s.here() {
                v[i] = A::If(x(E::OrIf(c.clone(), d.clone())), a.clone(), vec![]);
                v.remove(i + 1);
                continue;
            }
        }
        if !matches!(v[i], A::If(..) | A::Select(..)) { continue; }
        // (wherever its code is)
        let same = |a: &A, b: &A| match (a, b) { (A::S(_, p), A::S(_, q)) => p == q, _ => false };
        let mut last: Option<A> = None;
        let mut all = true;
        each_list(&mut v[i], &mut |b| if super::tree::falls(b) { match (b.last(), &last) { (Some(a), None) if matches!(a, A::S(..)) => last = Some(a.clone()), (Some(a), Some(l)) if same(a, l) => {} _ => all = false } });
        let Some(a) = last.filter(|_| all) else { continue };
        if !s.here() { continue; }
        each_list(&mut v[i], &mut |b| if super::tree::falls(b) { b.pop(); });
        v.insert(i + 1, a);
    }
}

/// The RETURN of an arm after the SELECT or IF, where the other arms have
/// their own: its code is behind theirs.
fn after(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() { each_list(a, &mut |v| after(v, s)); }
    if super::tree::falls(v) { return; }
    let Some(a @ (A::If(..) | A::Select(..))) = v.last_mut() else { return };
    let mut ends = vec![];
    each_list(a, &mut |b| ends.push(b.len() > 1 && matches!(b.last(), Some(A::Ret(..)))));
    let Some(k) = (0..ends.len()).rev().skip(1).find(|&k| ends[k]) else { return };
    if !s.here() { return; }
    let (mut n, mut last) = (0, None);
    each_list(a, &mut |b| { if n == k { last = b.pop(); } n += 1; });
    v.extend(last);
}

/// `a + 1000B` as `1000B + a`.
fn first(e: &X, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| first(k, s)));
    let E::Bin { op: Op::Add, num, w: 2, a, b } = &*e else { return e };
    if !matches!(&**b, E::KK(_)) || !s.here() { return e; }
    x(E::Bin { op: Op::Add, num: *num, w: 2, a: b.clone(), b: a.clone() })
}

/// `v ← f[a ! X => ...]` for an ENABLE of only that statement.
fn caught(v: &mut Vec<A>, s: &mut Sites) {
    for i in (0..v.len()).rev() {
        for b in super::tree::inside_mut(&mut v[i]) { caught(b, s); }
        let A::Enable(k, b) = &v[i] else { continue };
        let [A::Catch(_, c), a @ (A::S(..) | A::Ret(..) | A::If(..))] = &b[..] else { continue };
        let (mut to, mut n) = (vec![a.clone()], 0);
        if !super::tree::by_calls(&mut to, *k, (0, usize::MAX), c, &mut n) || n != 1 || !matches!(to[..], [A::Catch(..), _]) || !s.here() { continue; }
        v.splice(i..=i, to);
    }
}

/// `a IN [0..b)` for `a < b`, whose code works out a first.
fn within(e: &X, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| within(k, s)));
    let E::Bin { op, num, w: 1, a, b } = &*e else { return e };
    if num.plain() != Num::Unsigned || !matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge) { return e; }
    let part = |op, a: &X, b: &X| x(E::Bin { op, num: Num::Unsigned, w: 1, a: a.clone(), b: b.clone() });
    let zero = x(E::K(0));
    let range = |op: Op, a: &X, b: &X| match op {
        Op::Lt | Op::Le => x(E::AndIf(part(Op::Ge, a, &zero), part(op, a, b))),
        _ => x(E::OrIf(part(Op::Lt, a, &zero), part(op, a, b))),
    };
    let fits = |a: &X| !a.acts() && !matches!(&**a, E::K(_));
    if fits(a) && s.here() { return range(*op, a, b); }
    if fits(b) && s.here() { return range(match op { Op::Lt => Op::Gt, Op::Le => Op::Ge, Op::Gt => Op::Lt, _ => Op::Le }, b, a); }
    e
}

fn between(e: &X, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| between(k, s)));
    let fixed = |e: &X| matches!(&**e, E::K(_) | E::KK(_));
    let sum = |a: &X, b: &X, num: Num, w: u32| x(E::Bin { op: Op::Add, num, w, a: a.clone(), b: b.clone() });
    let E::Bin { op: Op::Add, num, w, a, b: k } = &*e else { return e };
    let E::Bin { op: Op::Add, a, b, .. } = &**a else { return e };
    if !fixed(k) || fixed(a) || fixed(b) || a.words() != b.words() { return e; }
    let (one, two) = (s.here(), s.here());
    if one { sum(&sum(a, k, *num, *w), b, *num, *w) } else if two { sum(&sum(b, k, *num, *w), a, *num, *w) } else { e }
}

/// `{{a EXITS p => b} EXITS q => c}` with q inside.
fn exits(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| exits(v, s));
        let A::Block(q, b, c) = a else { continue };
        if let [A::Block(p, _, d)] = &mut b[..] {
            if s.here() { std::mem::swap(q, p); std::mem::swap(c, d); }
            continue;
        }
        // `{{{a EXITS p => NULL}; b} EXITS q => c}`, where a doesn't come to its end
        let Some((i, p)) = (0..b.len().saturating_sub(1)).find_map(|i| last_exit(&mut b[i], false).map(|p| (i, p))) else { continue };
        let to = |v: &[A], l: usize| super::tree::count(v, &A::Goto(l)) > 0;
        if to(&b[i + 1..], *q) || to(c, p) || !s.here() { continue; }
        let rest = b.split_off(i + 1);
        last_exit(&mut b[i], true);
        if let Some(A::Block(usize::MAX, ..)) = b.last() { if let Some(A::Block(_, c, _)) = b.pop() { b.extend(c); } }
        *a = A::Block(p, vec![A::Block(*q, std::mem::take(b), std::mem::take(c))], rest);
    }
}
/// The label at the end of a statement that only leads to what follows it, if
/// that is the only way there.  With `take` its block is left out.
fn last_exit(a: &mut A, take: bool) -> Option<usize> {
    match a {
        A::Block(p, b, c) if c.is_empty() && !super::tree::falls(b) => {
            let p = *p;
            if take { let b = std::mem::take(b); *a = if b.len() == 1 { b.into_iter().next().unwrap() } else { A::Block(usize::MAX, b, vec![]) }; }
            Some(p)
        }
        A::Enable(_, b) | A::Scope(_, b) => {
            let k = last_exit(b.last_mut()?, take)?;
            if take { if let Some(A::Block(usize::MAX, ..)) = b.last() { if let Some(A::Block(_, c, _)) = b.pop() { b.extend(c); } } }
            Some(k)
        }
        _ => None,
    }
}

/// `p ← z.NEW[T[3]]; p.length ← 3`: only the first.
fn length(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| length(v, s));
        if let (Some(A::S(_, S::Set(p, e))), A::S(_, S::Set(d, k))) = (i.checked_sub(1).map(|j| &v[j]), &v[i]) {
            if matches!(&**e, E::Call(c) if c.to == Callee::Sys(super::place::SYS_NEW)) && matches!(&**d, E::Mem { p: q, n: 1, .. } if q == p) && !k.acts() && s.here() { v.remove(i); continue; }
        }
        i += 1;
    }
}

/// `t ← h[]; f[g[], t]` as `f[g[], h[]]`, where `t` has no name; `n` is how often
/// each is mentioned.
fn temps(v: &mut Vec<A>, n: &BTreeMap<u32, u32>, s: &mut Sites) {
    fn uses(a: &A, id: u32) -> u32 { let mut n = 0; super::tree::each(std::slice::from_ref(a), &mut |e| e.count(&mut |e| if matches!(e, E::Tmp { id: i, .. } if *i == id) { n += 1; })); n }
    fn put(e: &X, id: u32, y: &X) -> X { if matches!(&**e, E::Tmp { id: i, .. } if *i == id) { return y.clone(); } x(e.map(&mut |k| put(k, id, y))) }
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        each_list(&mut v[i], &mut |v| temps(v, n, s));
        if i + 1 == v.len() { continue; }
        let A::S(_, S::Set(t, y)) = &v[i] else { continue };
        let E::Tmp { id, n: words } = &**t else { continue };
        if y.words() != *words { continue; }
        let (id, y) = (*id, y.clone());
        let mut next = v[i + 1].clone();
        if n.get(&id) != Some(&2) {
            // the value that a SELECT is about
            let all = uses(&next, id);
            fn cased(e: &X, id: u32) -> X {
                if let (E::Cond { .. }, true) = (&**e, e.uses_tmp(id) > 1) { if let Some(k) = super::tree::case(e) { return x(k); } }
                // `t = 1 OR t = 2`
                if let (E::OrIf(..), true) = (&**e, e.uses_tmp(id) > 1) {
                    if let Some((on, ks)) = super::tree::picks(e) { return x(E::Case { on: Some(on), arms: vec![(ks, x(E::K(1)))], other: x(E::K(0)), n: 1 }); }
                }
                x(e.map(&mut |k| cased(k, id)))
            }
            next = match &next {
                A::S(pc, s) => A::S(*pc, s.map(&mut |e| cased(e, id))),
                A::Ret(pc, r) => A::Ret(*pc, r.iter().map(|e| cased(e, id)).collect()),
                A::If(c, a, b) => A::If(cased(c, id), a.clone(), b.clone()),
                _ => continue,
            };
            if n.get(&id).copied() != Some(all + 1) { continue; }
            if uses(&next, id) != 1 {
                // (what is read twice is on the stack still: `f[h.x, h.x.a]`)
                if y.acts() || !matches!(&*y, E::Mem { .. } | E::Glo { .. }) { continue; }
                next = v[i + 1].clone();
            }
        }
        let new = match &next {
            A::S(pc, S::Set(d, e)) => A::S(*pc, S::Set(put(d, id, &y), put(e, id, &y))),
            A::S(pc, s) => A::S(*pc, s.map(&mut |e| put(e, id, &y))),
            A::Ret(pc, r) => A::Ret(*pc, r.iter().map(|e| put(e, id, &y)).collect()),
            A::If(c, a, b) => A::If(put(c, id, &y), a.clone(), b.clone()),
            A::Select(c, arms, d) => A::Select(put(c, id, &y), arms.clone(), d.clone()),
            _ => continue,
        };
        if new == v[i + 1] || !s.here() { continue; }
        v[i + 1] = new;
        v.remove(i);
    }
}

/// An INLINE's argument stored first in its own variable.
fn args(v: &mut Vec<A>, given: &[Argument], s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| args(v, given, s));
        let at = match &v[i] { A::S(pc, _) | A::Ret(pc, _) => Some(*pc), A::If(..) | A::Select(..) => None, _ => { i += 1; continue } };
        for (pc, k, j, d) in given.iter().rev() {
            if at.is_some_and(|a| a != *pc) { continue; }
            let mut hit = None;
            let new = {
                let mut f = |e: &X| take(e, *k, *j, d, &mut hit);
                match &v[i] {
                    A::S(pc, s) => A::S(*pc, s.map(&mut f)),
                    A::Ret(pc, r) => A::Ret(*pc, r.iter().map(f).collect()),
                    A::If(c, a, b) => A::If(f(c), a.clone(), b.clone()),
                    A::Select(c, arms, o) => A::Select(f(c), arms.clone(), o.clone()),
                    a => a.clone(),
                }
            };
            let Some(y) = hit else { continue };
            if !s.here() { continue; }
            v[i] = new;
            v.insert(i, A::S(*pc, S::Set(d.clone(), y)));
            i += 1;
        }
        i += 1;
    }
}
/// Constant arguments of INLINE procedures, as something that is constant only later.
fn late(e: &X, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| late(k, s)));
    let E::Call(c) = &*e else { return e };
    if !matches!(c.to, Callee::Inline(_)) || !c.args.iter().any(|a| matches!(&**a, E::K(_))) { return e; }
    let mut c = (**c).clone();
    for a in c.args.iter_mut() {
        if !matches!(&**a, E::K(1..)) || !s.here() { continue; }
        *a = x(E::Call(std::rc::Rc::new(super::ir::Call { to: Callee::Sys(super::place::SYS_LATE), args: vec![a.clone()], n: 1, catch: None, pc: c.pc })));
    }
    x(E::Call(std::rc::Rc::new(c)))
}
/// `e` with `d` for the argument `j` of the first call of INLINE procedure `k`,
/// which `hit` gets.
fn take(e: &X, k: u32, j: usize, d: &X, hit: &mut Option<X>) -> X {
    if hit.is_some() { return e.clone(); }
    if let E::Call(c) = &**e {
        if c.to == Callee::Inline(k) && c.args.get(j).is_some_and(|a| a != d && a.words() == d.words()) {
            let mut c = (**c).clone();
            *hit = Some(std::mem::replace(&mut c.args[j], d.clone()));
            return x(E::Call(std::rc::Rc::new(c)));
        }
    }
    x(e.map(&mut |q| take(q, k, j, d, hit)))
}

/// `IF c THEN RETURN[a]; RETURN[b]` as `RETURN[IF c THEN a ELSE b]`.
fn joined(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        each_list(&mut v[i], &mut |v| joined(v, s));
        let A::If(c, a, b) = &v[i] else { continue };
        let ret = |v: &[A]| match v { [A::Ret(pc, r)] if r.len() == 1 => Some((*pc, r[0].clone())), _ => None };
        let set = |v: &[A]| match v { [A::S(pc, S::Set(d, e))] if matches!(&**d, E::Loc { .. } | E::Glo { .. }) => Some((*pc, d.clone(), e.clone())), _ => None };
        let next = b.is_empty() && i + 1 < v.len();
        let new = if let (Some(p), Some(q)) = (ret(a), if next { ret(&v[i + 1..i + 2]) } else { ret(b) }) {
            if p.1.words() != q.1.words() { continue; }
            A::Ret(q.0, vec![super::opt::cond(c, p.1, q.1)])
        } else if let (Some(p), Some(q)) = (set(a), set(b)) {
            if p.1 != q.1 || p.2.words() != q.2.words() { continue; }
            A::S(q.0, S::Set(p.1, super::opt::cond(c, p.2, q.2)))
        } else { continue };
        if !s.here() { continue; }
        if next && matches!(new, A::Ret(..)) { v.remove(i + 1); }
        v[i] = new;
    }
}

/// `IF (v ← a) = b` as `v ← a; IF v = b`.
fn before(v: &mut Vec<A>, s: &mut Sites) {
    // the assignment that is made first, and what is left without it
    fn first(e: &X) -> Option<(X, X, X)> {
        if let E::Set(d, y) = &**e {
            if let Some((d1, y1, y)) = first(y) { return Some((d1, y1, x(E::Set(d.clone(), y)))); }
            return matches!(&**d, E::Loc { v: 1.., .. } | E::Glo { .. }).then(|| (d.clone(), y.clone(), d.clone()));
        }
        let k = match &**e { E::Bin { a, .. } => a, E::Cond { c, .. } => c, E::AndIf(a, _) | E::OrIf(a, _) | E::Not(a) | E::Neg(a) | E::Lint(a) | E::Lp(a) | E::Sem(a) => a, E::Sub { e, .. } | E::Bits { e, .. } => e, E::Mem { p, .. } => p, _ => return None };
        let (d, y, new) = first(k)?;
        let mut one = true;
        Some((d, y, x(e.map(&mut |k| if std::mem::take(&mut one) { new.clone() } else { k.clone() }))))
    }
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| before(v, s));
        let pc = super::tree::span(&v[i]).0;
        let new = match &v[i] {
            A::If(c, a, b) => first(c).map(|(d, y, c)| (d, y, A::If(c, a.clone(), b.clone()))),
            A::Select(c, arms, o) => first(c).map(|(d, y, c)| (d, y, A::Select(c, arms.clone(), o.clone()))),
            A::S(pc, S::Set(q, e)) if matches!(&**q, E::Loc { .. } | E::Glo { .. }) => first(e).map(|(d, y, e)| (d, y, A::S(*pc, S::Set(q.clone(), e)))),
            A::Ret(pc, r) if r.len() == 1 => first(&r[0]).map(|(d, y, e)| (d, y, A::Ret(*pc, vec![e]))),
            _ => None,
        };
        if let Some((d, y, a)) = new.filter(|_| s.here()) { v[i] = a; v.insert(i, A::S(pc, S::Set(d, y))); i += 1; }
        i += 1;
    }
}

/// `IF v = 1 THEN a ELSE IF v = 2 THEN b` as a SELECT.
fn selects(v: &mut Vec<A>, s: &mut Sites) {
    // whether these statements begin with a test of `on`
    let same = |a: Option<&A>, on: &X| match a { Some(A::If(c, ..)) => picked(c).is_some_and(|p| p.0 == *on), Some(A::Select(o, ..)) => o == on, _ => false };
    let mut i = 0;
    while i < v.len() {
        let on = if let A::If(c, ..) = &v[i] { picked(c).map(|p| p.0) } else { None };
        if let Some(on) = on {
            // `IF v = a THEN RETURN[p]; IF v = b ...`
            if matches!(&v[i], A::If(_, p, q) if q.is_empty() && !super::tree::falls(p)) && same(v.get(i + 1), &on) {
                let rest = v.split_off(i + 1);
                if let A::If(_, _, q) = &mut v[i] { *q = rest; }
            }
            // `... ELSE RETURN[IF v = b THEN p ELSE q]`
            if let A::If(_, _, q) = &mut v[i] {
                let new = match &q[..] {
                    [A::Ret(pc, r)] => match &r[..] { [e] => match &**e { E::Cond { c, a, b, .. } if picked(c).is_some_and(|p| p.0 == on) => {
                        let ret = |e: &X| if is_error(e) { vec![A::S(*pc, S::Do(e.clone())), A::Never] } else { vec![A::Ret(*pc, vec![e.clone()])] };
                        Some(A::If(c.clone(), ret(a), ret(b)))
                    } _ => None }, _ => None },
                    _ => None,
                };
                if let Some(n) = new { *q = vec![n]; }
            }
        }
        i += 1;
    }
    for a in v.iter_mut() {
        each_list(a, &mut |v| selects(v, s));
        let A::If(c, p, q) = a else { continue };
        let Some((on, ks)) = picked(c) else { continue };
        if !s.here() { continue; }
        let (mut arms, mut other) = (vec![(ks, std::mem::take(p))], std::mem::take(q));
        if let [A::Select(o, more, d)] = &mut other[..] { if *o == on { arms.append(more); other = std::mem::take(d); } }
        *a = A::Select(on, arms, other);
    }
}

/// The value a condition tests, and how, also where that is of two words.
fn picked(c: &X) -> Option<(X, Vec<X>)> {
    super::tree::tests(c).or_else(|| match &**c {
        E::Bin { op: Op::Eq, w: 2, a, b, .. } if !a.acts() && !b.acts() => Some((a.clone(), vec![b.clone()])),
        E::Bin { op, w: 2, a, b, .. } if op.is_rel() && *op != Op::Ne && !a.acts() && !b.acts() => Some((a.clone(), vec![super::tree::with_value(c, &x(E::K(0)))])),
        _ => None,
    })
}
/// The same for `IF v = a THEN p ELSE q`, a value.
fn select_value(e: &X, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| select_value(k, s)));
    let E::Cond { c, a, b, n } = &*e else { return e };
    let Some((on, ks)) = picked(c) else { return e };
    if !s.here() { return e; }
    let mut arms = vec![(ks, a.clone())];
    let other = match &**b { E::Case { on: Some(o), arms: more, other, .. } if *o == on => { arms.extend(more.iter().cloned()); other } _ => b };
    x(E::Case { on: Some(on), arms, other: other.clone(), n: *n })
}

/// A RETURN in the only arm of a SELECT that comes to one, after the SELECT,
/// and what followed the SELECT in the ENDCASE.
fn last(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() { each_list(a, &mut |v| last(v, s)); }
    use super::tree::falls;
    for i in 0..v.len() {
        let A::Select(_, arms, other) = &v[i] else { continue };
        let returns: Vec<usize> = arms.iter().enumerate().filter(|(_, a)| matches!(a.1.last(), Some(A::Ret(..)))).map(|(k, _)| k).collect();
        let [k] = returns[..] else { continue };
        if !arms.iter().enumerate().all(|(j, a)| j == k || !falls(&a.1)) { continue; }
        if !(other.is_empty() && i + 1 < v.len() && !falls(v) || !other.is_empty() && !falls(other) && i + 1 == v.len()) || matches!(v.last(), Some(A::Ret(..))) || matches!(other.last(), Some(A::Ret(..))) || !s.here() { continue; }
        let after = v.split_off(i + 1);
        let A::Select(_, arms, other) = &mut v[i] else { unreachable!() };
        other.extend(after);
        let r = arms[k].1.pop().unwrap();
        v.push(r);
        return;
    }
}

/// A SELECT as IFs.
fn tests(v: &mut Vec<A>, s: &mut Sites) {
    for a in v.iter_mut() {
        each_list(a, &mut |v| tests(v, s));
        let A::Select(on, arms, other) = a else { continue };
        if on.acts() || arms.is_empty() || !s.here() { continue; }
        let r = std::mem::take(arms).into_iter().rev().fold(std::mem::take(other), |o, (ks, b)| vec![A::If(super::tree::untest(on, &ks), b, o)]);
        *a = r.into_iter().next().unwrap();
    }
}

/// `FOR v ← a, b UNTIL c DO` as `v ← a; UNTIL c DO ...; v ← b ENDLOOP`.
fn no_seq(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| no_seq(v, s));
        if let A::Loop(id, Head::Seq { v: d, a, b, cond }, body) = &v[i] {
            if super::tree::count(body, &A::Next(*id)) == 0 && matches!(&**d, E::Loc { v: 1.., .. } | E::Glo { .. }) && s.here() {
                let mut body = body.clone();
                let pc = super::tree::span(&v[i]).1;
                body.push(A::S(pc, S::Set(d.clone(), b.clone())));
                let head = match cond { Some(c) => super::tree::until(c.clone()), None => Head::Ever };
                // (`FOR v ← v, b` has nothing to begin with)
                let first = (a != d).then(|| A::S(super::tree::span(&v[i]).0, S::Set(d.clone(), a.clone())));
                v[i] = A::Loop(*id, head, body);
                if let Some(f) = first { v.insert(i, f); i += 1; }
            }
        }
        i += 1;
    }
}

/// The call `f` with its first argument's first operand `d` set to `e` on the way.
fn first_arg(f: &X, d: &X, e: &X) -> Option<X> {
    let E::Call(c) = &**f else { return None };
    let mut c = (**c).clone();
    c.args[..].first()?;
    c.args[0] = super::opt::set_first(&c.args[0], d, e)?;
    Some(x(E::Call(c.into())))
}

/// `v ← a; IF v = b` as `IF (v ← a) = b`.
fn inside(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| inside(v, s));
        if i + 1 < v.len() {
            if let A::S(_, S::Set(d, e)) = &v[i] {
                if (matches!(&**d, E::Loc { v: 1.., .. } | E::Glo { .. }) || matches!(&**d, E::Mem { .. } | E::Bits { .. } | E::Byte { .. } | E::Elem { .. }) && !d.acts()) && !matches!(&**e, E::Row { .. } | E::Cond { .. } | E::Case { .. }) {
                    let new = match &v[i + 1] {
                        A::If(c, a, b) => super::opt::set_first(c, d, e).map(|c| A::If(c, a.clone(), b.clone())),
                        A::Select(c, arms, o) => super::opt::set_first(c, d, e).map(|c| A::Select(c, arms.clone(), o.clone())),
                        A::S(pc, S::Set(q, x)) if matches!(&**q, E::Loc { .. } | E::Glo { .. }) => super::opt::set_first(x, d, e).or_else(|| first_arg(x, d, e)).map(|x| A::S(*pc, S::Set(q.clone(), x))),
                        // `(p ← f[]).a ← x`
                        A::S(pc, S::Set(q, k)) if matches!(&**q, E::Mem { p, .. } if p == d) && !k.any(&mut |k| k == &**d) => { let E::Mem { off, n, .. } = &**q else { unreachable!() }; Some(A::S(*pc, S::Set(x(E::Mem { p: x(E::Set(d.clone(), e.clone())), off: *off, n: *n }), k.clone()))) }
                        A::S(pc, S::Do(f)) if matches!(&**f, E::Call(_)) => first_arg(f, d, e).map(|f| A::S(*pc, S::Do(f))),
                        A::Ret(pc, r) if r.len() == 1 => super::opt::set_first(&r[0], d, e).map(|x| A::Ret(*pc, vec![x])),
                        _ => None,
                    };
                    if let Some(n) = new.filter(|_| s.here()) { v[i + 1] = n; v.remove(i); continue; }
                }
            }
        }
        i += 1;
    }
}

/// A loop's test as its first statement, with what follows the loop in it.
fn leaves(v: &mut Vec<A>, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        each_list(&mut v[i], &mut |v| leaves(v, s));
        i += 1;
        let ends = matches!(v[i..], [A::Ret(..) | A::Never] | [A::S(..), A::Ret(..) | A::Never]);
        let A::Loop(id, head, body) = &v[i - 1] else { continue };
        let (c, head) = match head {
            Head::Until(c) => (c.clone(), Head::Ever),
            Head::While(c) => (not(c), Head::Ever),
            Head::Seq { v, a, b, cond: Some(c) } => (c.clone(), Head::Seq { v: v.clone(), a: a.clone(), b: b.clone(), cond: None }),
            Head::For { v, a, b, closed, open, down, cond: Some(c) } => (c.clone(), Head::For { v: v.clone(), a: a.clone(), b: b.clone(), closed: *closed, open: *open, down: *down, cond: None }),
            _ => continue,
        };
        if !s.here() { continue; }
        let id = *id;
        let whole = ends && !matches!(head, Head::For { .. }) && super::tree::count(body, &A::Exit(id)) == 0;
        let body = body.clone();
        let out = if whole { v.split_off(i) } else { vec![A::Exit(id)] };
        v[i - 1] = A::Loop(id, head, [vec![A::If(c, out, vec![])], body].concat());
    }
}

/// `UNTIL c DO ...; IF d THEN RETURN[a]; ENDLOOP; RETURN[b]` as `DO IF c THEN
/// RETURN[b]; ...; IF d THEN EXIT; ENDLOOP; RETURN[a]`, or with no EXIT at all.
/// `end` says that the procedure ends after these.
fn outs(v: &mut Vec<A>, end: bool, s: &mut Sites) {
    // the statements that end with a RETURN, for the `n`th an EXIT
    fn take(v: &mut Vec<A>, id: usize, n: &mut usize) -> Option<Vec<A>> {
        for a in v.iter_mut() {
            if matches!(a, A::Loop(..) | A::Catch(..)) { continue; }
            let mut r = None;
            each_list(a, &mut |b| if r.is_none() {
                if matches!(b.last(), Some(A::Ret(..))) && !b.iter().any(|a| super::tree::has(a, &|a| *a == A::Exit(id))) {
                    if *n == 0 { r = Some(std::mem::replace(b, vec![A::Exit(id)])); return; }
                    *n -= 1;
                }
                r = take(b, id, n);
            });
            if r.is_some() { return r; }
        }
        None
    }
    fn put(v: &mut Vec<A>, w: &A, to: &[A]) {
        let mut i = 0;
        while i < v.len() {
            if v[i] == *w { v.splice(i..i + 1, to.iter().cloned()); i += to.len(); continue; }
            each_list(&mut v[i], &mut |v| put(v, w, to));
            i += 1;
        }
    }
    for i in 0..v.len() {
        let last = i + 1 == v.len();
        each_list(&mut v[i], &mut |b| outs(b, end && last, s));
        let A::Loop(id, head, body) = &v[i] else { continue };
        let id = *id;
        let mut rest = v[i + 1..].to_vec();
        if super::tree::falls(&rest) { if !end { continue; } rest.push(A::Ret(0, vec![])); }
        if size(&rest) > 8 { continue; }
        let (c, head) = match head {
            Head::Ever => (None, Head::Ever),
            Head::Until(c) => (Some(c.clone()), Head::Ever),
            Head::While(c) => (Some(not(c)), Head::Ever),
            Head::Seq { v, a, b, cond } => (cond.clone(), Head::Seq { v: v.clone(), a: a.clone(), b: b.clone(), cond: None }),
            _ => continue,
        };
        let exit = A::Exit(id);
        let mut new = body.clone();
        if c.is_some() as usize + super::tree::count(&new, &exit) > 2 { continue; }
        put(&mut new, &exit, &rest);
        if let Some(c) = c { new.insert(0, A::If(c, rest.clone(), vec![])); }
        let mut one = None;
        for n in 0.. {
            let mut b = new.clone();
            let mut head = head.clone();
            let after = if n == 0 { vec![] } else { match take(&mut b, id, &mut (n - 1)) { Some(r) => r, None => break } };
            // (that is as it was)
            if n > 0 && after.iter().zip(&rest).all(|(a, b)| match (a, b) { (A::Ret(_, p), A::Ret(_, q)) => p == q, (A::S(_, p), A::S(_, q)) => p == q, _ => false }) && after.len() == rest.len() { continue; }
            if !s.here() || one.is_some() { continue; }
            if let (Some(A::If(c, a, o)), true) = (b.first(), super::tree::count(&b, &exit) == 1) { if a[..] == [exit.clone()] && o.is_empty() {
                match &mut head { Head::Ever => head = super::tree::until(c.clone()), Head::Seq { cond, .. } => *cond = Some(c.clone()), _ => {} }
                b.remove(0);
            } }
            one = Some((A::Loop(id, head, b), after));
        }
        if let Some((a, after)) = one {
            v.truncate(i);
            v.push(a);
            v.extend(after);
            if end && matches!(v.last(), Some(A::Ret(_, r)) if r.is_empty()) { v.pop(); }
            return;
        }
    }
}

/// `IF c AND d THEN {a}; RETURN` as `IF NOT c THEN RETURN; IF d THEN {a}; RETURN`.
fn parts(v: &mut Vec<A>, end: bool, s: &mut Sites) {
    let mut i = 0;
    while i < v.len() {
        let last = i + 1 == v.len();
        each_list(&mut v[i], &mut |b| parts(b, end && last, s));
        let away = match &v[i + 1..] { [a @ A::Ret(..)] => Some(a.clone()), [] if end => Some(A::Ret(0, vec![])), _ => None };
        if let (A::If(c, p, q), Some(r)) = (&v[i], away) {
            let two = match &**c { E::AndIf(c, d) => Some((not(c), d.clone())), E::Not(k) => match &**k { E::OrIf(c, d) => Some((c.clone(), not(d))), _ => None }, _ => None };
            if let (Some((c, d)), true) = (two, q.is_empty()) { if s.here() {
                let p = p.clone();
                v.splice(i..i + 1, [A::If(c, vec![r], vec![]), A::If(d, p, vec![])]);
                i += 1;
            } }
        }
        i += 1;
    }
}

/// `v ← a; f[b, v]` as `f[b, (v ← a)]`.
fn held(v: &mut Vec<A>, s: &mut Sites) {
    // the only mention of v, if it is always evaluated
    fn put(e: &X, d: &X, y: &X, hit: &mut Option<bool>) -> X {
        if e == d { *hit = Some(true); return x(E::Set(d.clone(), y.clone())); }
        let first = matches!(&**e, E::AndIf(..) | E::OrIf(..) | E::Cond { .. });
        if matches!(&**e, E::Case { .. }) { return e.clone(); }
        let mut n = 0;
        let new = x(e.map(&mut |k| { n += 1; if hit.is_some() || first && n > 1 { k.clone() } else { put(k, d, y, hit) } }));
        // (a call before it may read what is stored, or change it)
        if hit.is_none() && !matches!(&**d, E::Loc { lvl: 0, .. }) && matches!(&**e, E::Call(_) | E::Set(..) | E::Inst { .. }) { *hit = Some(false); }
        new
    }
    let (mut i, mut done) = (0, 0);
    while i < v.len() {
        if i >= done { each_list(&mut v[i], &mut |v| held(v, s)); done = i + 1; }
        i += 1;
        if i >= v.len() { break; }
        let A::S(_, S::Set(d, y)) = &v[i - 1] else { continue };
        let id = match &**d { E::Loc { v: id @ 1.., .. } => *id, E::Glo { .. } | E::Mem { .. } if !d.acts() => 0, _ => continue };
        if y.acts() || matches!(&**y, E::Row { .. } | E::Cond { .. } | E::Case { .. } | E::Cat(_) | E::All(..) | E::Fill(..)) { continue; }
        let mine = |e: &X| { let mut n = 0; e.count(&mut |e| if if id == 0 { *e == **d } else { matches!(e, E::Loc { v, .. } | E::LA { v, .. } if *v == id) } { n += 1; }); n };
        let mut hit = None;
        let f = &mut |e: &X| if hit.is_some() { e.clone() } else { put(e, d, y, &mut hit) };
        // (what is stored through a pointer comes before the pointer)
        let (new, n) = match &v[i] {
            A::S(pc, S::Set(q, e)) if q != d => {
                let e2 = f(e);
                let q2 = if let E::Mem { p, off, n } = &**q { x(E::Mem { p: f(p), off: *off, n: *n }) } else { q.clone() };
                (A::S(*pc, S::Set(q2, e2)), mine(q) + mine(e))
            }
            A::S(pc, S::Do(e)) => (A::S(*pc, S::Do(f(e))), mine(e)),
            A::Ret(pc, r) => (A::Ret(*pc, r.iter().map(&mut *f).collect()), r.iter().map(mine).sum()),
            A::If(c, a, b) => (A::If(f(c), a.clone(), b.clone()), mine(c)),
            A::Select(c, arms, o) => (A::Select(f(c), arms.clone(), o.clone()), mine(c)),
            _ => continue,
        };
        if hit != Some(true) || n != 1 || !s.here() { continue; }
        v[i] = new;
        i -= 1;
        v.remove(i);
        // (and what is set before that)
        done = i + 1;
        i = i.saturating_sub(1);
    }
}

/// `IF c THEN a ELSE b` as `IF NOT c THEN b ELSE a`.
fn other_arm(v: &mut Vec<A>, s: &mut Sites) {
    // `IF c THEN {a; RETURN}; b` with b first, where b doesn't go on either
    for i in 0..v.len() {
        let on = super::tree::falls(v);
        let more = v.len() - i - 1;
        let A::If(c, p, q) = &mut v[i] else { continue };
        if on || more == 0 || !q.is_empty() || p.is_empty() || super::tree::falls(p) || !s.here() { continue; }
        *c = not(c);
        let a = std::mem::take(p);
        let rest = v.splice(i + 1.., a).collect();
        if let A::If(_, p, _) = &mut v[i] { *p = rest; }
        break;
    }
    for a in v.iter_mut() {
        if let A::If(c, p, q) = a { if !q.is_empty() && s.here() { *c = not(c); std::mem::swap(p, q); } }
        each_list(a, &mut |v| other_arm(v, s));
    }
}

fn turned(e: &X, sums: bool, s: &mut Sites) -> X {
    let e = x(e.map(&mut |k| turned(k, sums, s)));
    let E::Bin { op, num, w, a, b } = &*e else { return e };
    let fixed = |e: &X| matches!(&**e, E::K(_) | E::KK(_));
    if fixed(a) || fixed(b) || (*op == Op::Add) != sums { return e; }
    let to = match op { Op::Lt => Op::Gt, Op::Gt => Op::Lt, Op::Le => Op::Ge, Op::Ge => Op::Le, Op::Eq | Op::Ne | Op::Add => *op, _ => return e };
    if !s.here() { return e; }
    x(E::Bin { op: to, num: *num, w: *w, a: b.clone(), b: a.clone() })
}

/// How far two listings are apart: lines to take out and put in, at most `max`.
pub fn apart(a: &[String], b: &[String], max: usize) -> usize {
    let mut n: HashMap<&str, u32> = HashMap::new();
    let num = |l: &'_ [String]| -> Vec<u32> { l.iter().map(|_| 0).collect::<Vec<u32>>() };
    let (mut p, mut q) = (num(a), num(b));
    for (i, s) in a.iter().enumerate() { let k = n.len() as u32; p[i] = *n.entry(s).or_insert(k); }
    for (i, s) in b.iter().enumerate() { let k = n.len() as u32; q[i] = *n.entry(s).or_insert(k); }
    let (n, m) = (p.len() as i64, q.len() as i64);
    let max = max.min((n + m) as usize) as i64;
    let mut v = vec![0i64; (2 * max + 3) as usize];
    for d in 0..=max {
        let mut k = -d;
        while k <= d {
            let at = (k + max + 1) as usize;
            let mut i = if k == -d || k != d && v[at - 1] < v[at + 1] { v[at + 1] } else { v[at - 1] + 1 };
            while i < n && i - k < m && i - k >= 0 && p[i as usize] == q[(i - k) as usize] { i += 1; }
            v[at] = i;
            if i >= n && i - k >= m { return d as usize; }
            k += 2;
        }
    }
    max as usize + 1
}

/// Where each procedure stands: how far its code is from the original's.
fn far(theirs: &Side, ours: &Side) -> BTreeMap<u32, usize> {
    let mut r = BTreeMap::new();
    for (p, &at) in &theirs.procs {
        let (Some(&us), Some(&e)) = (ours.procs.get(p), theirs.names.get(p)) else { continue };
        // (string literals in the global frame have no names)
        let known = |v: Vec<String>| -> Vec<String> { v.into_iter().map(|l| match l.find(" ?") { Some(k) => l[..k + 2].to_string(), None => l }).collect() };
        let (a, b) = (known(meaning(theirs, at, false)), known(meaning(ours, us, false)));
        r.insert(e, if a == b { 0 } else { apart(&a, &b, 400).max(1) });
    }
    r
}

/// The module of a BCD of its own, compiled again and written so that it
/// compiles to the same code as far as can be; and how many of its procedures
/// do, of how many.  Or why it can't be compiled.
pub fn checked(u: &Unit, bcd: &[u8]) -> Result<(Output, usize, usize), String> {
    let n = crate::harness::needs(bcd).map_err(|e| format!("{e:#}"))?;
    let there = |f: &str| u.search.iter().any(|d| std::fs::read_dir(d).is_ok_and(|mut l| l.any(|e| e.is_ok_and(|e| e.file_name().to_string_lossy().eq_ignore_ascii_case(f)))));
    let missing: Vec<&str> = n.files.iter().map(|f| f.0.as_str()).filter(|f| !there(f)).collect();
    if !missing.is_empty() { return Err(format!("no {} (give their directories with -I)", missing.join(", "))); }
    let opts = crate::mesac::Options {
        switches: n.switches.clone(), search: u.search.clone(), source_name: n.source.0.clone(),
        object_name: n.object_name.clone(), source_version: n.source.1, object_version: n.object, compiler: n.compiler, ..Default::default()
    };
    let compile = |t: Vec<u8>| super::check::object(super::check::within(t, opts.clone(), 20));
    // (what the compiler says of a way that is wrong is of no use)
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let o = module(u, bcd, &compile);
    let again = compile(source_bytes(&o.text));
    std::panic::set_hook(hook);
    let Some(theirs) = side(bcd) else { return Err("it has no symbols".into()) };
    let Some(ours) = again.ok().and_then(|b| side(&b)) else { return Err("the source as decompiled has errors".into()) };
    let far = far(&theirs, &ours);
    Ok((o, far.values().filter(|&&d| d == 0).count(), theirs.procs.len()))
}

/// The procedures that the errors of a compilation are in, with the first of
/// each; those around them where they have been left out.
fn faults(text: &[u8], log: &str, theirs: &Side, left: &HashMap<u32, String>) -> BTreeMap<u32, String> {
    let mut r = BTreeMap::new();
    for l in log.lines() {
        let l = l.trim_end().trim_end_matches(':');
        let Some((what, at)) = l.strip_suffix(']').and_then(|l| l.rsplit_once('[')) else { continue };
        let Ok(at) = at.parse::<usize>() else { continue };
        if at >= text.len() || !(what.contains(", at ") || what.ends_with("Error ")) { continue; }
        if what.contains("warning:") { continue; }
        let what = what.rsplit_once(", at ").map_or(what, |k| k.0).trim_start_matches(|c: char| !c.is_ascii()).trim();
        // the innermost heading that the place is under
        let at = text[at..].iter().position(|&c| c == b'\r').map_or(text.len(), |k| at + k);
        let before = String::from_utf8_lossy(&text[..at]);
        let mut ind = usize::MAX;
        let mut e = 0;
        for l in before.rsplit('\r') {
            let t = l.trim_start();
            let k = l.len() - t.len();
            if t.is_empty() || k >= ind { continue; }
            let head = t.split_once(": ").filter(|h| h.0.chars().all(|c| c.is_ascii_alphanumeric()) && h.1.contains("= {"));
            if let Some((n, _)) = head { if let Some(&k) = theirs.names.get(n) { e = k; if !left.contains_key(&k) { break; } } }
            ind = k;
        }
        r.entry(e).or_insert_with(|| format!("it doesn't compile: {}", what.replace("--", "- -")));
    }
    r
}

/// Find what the module's own INLINE procedures do: of what their expansions
/// can be read as, that with which the callers come out as they should.
fn own_inlines(u: &Unit, with: &dyn Fn(&HashMap<u32, Way>) -> Output, look: &dyn Fn(&Output) -> Option<BTreeMap<u32, usize>>, ways: &mut HashMap<u32, Way>, now: &mut BTreeMap<u32, usize>, best: &mut Output) {
    let log = std::env::var_os("DECOMP_WAYS").is_some();
    // (one can call another)
    for _ in 0..4 {
        { let mut own = u.own.borrow_mut(); own.found.clear(); own.collect = true; }
        with(ways);
        let found = { let mut own = u.own.borrow_mut(); own.collect = false; std::mem::take(&mut own.found) };
        let mut found: Vec<(u32, Vec<(super::own::Text, BTreeSet<u32>)>)> = found.into_iter().filter(|f| !u.own.borrow().defs.contains_key(&f.0)).map(|(id, v)| {
            let mut v: Vec<_> = v.into_iter().collect();
            v.sort_by_key(|(t, e)| (std::cmp::Reverse(e.len()), std::cmp::Reverse(t.len())));
            (id, v)
        }).collect();
        found.sort_by_key(|f| std::cmp::Reverse(f.1[0].1.len()));
        let mut more = false;
        for (id, texts) in found {
            let mut won: Option<((usize, usize), super::own::Text, HashMap<u32, Way>, BTreeMap<u32, usize>, Output)> = None;
            for (text, callers) in texts.into_iter().take(READINGS) {
                if log { eprintln!("INLINE? {} {id} {callers:?}\n{}", u.name, text.join("\n")); }
                u.own.borrow_mut().defs.insert(id, text.clone());
                let mut callers: Vec<u32> = callers.into_iter().filter(|e| now.get(e).is_some_and(|n| *n < usize::MAX)).collect();
                // (without those that it is no good for)
                for _ in 0..3 {
                    if callers.is_empty() { break; }
                    let mut trial = ways.clone();
                    for e in &callers { let w = trial.entry(*e).or_default(); if !has(w, Own) { w.insert(0, (Own, 0)); } }
                    let o = with(&trial);
                    let Some(n) = look(&o) else { if log { eprintln!("INLINE! {} {id} doesn't compile", u.name); } break };
                    let far = |m: &BTreeMap<u32, usize>, e: &u32| m.get(e).copied().unwrap_or(usize::MAX);
                    let all = callers.len();
                    callers.retain(|e| far(&n, e) <= now[e]);
                    if callers.len() < all { continue; }
                    if now.iter().any(|(e, d)| far(&n, e) > *d) { break; }
                    let gain = now.iter().map(|(e, d)| if *d < usize::MAX { d - far(&n, e) } else { 0 }).sum::<usize>();
                    if log { eprintln!("INLINE {} {id} {callers:?} {gain}", u.name); }
                    if won.as_ref().is_none_or(|w| (gain, all) > w.0) { won = Some(((gain, all), text.clone(), trial, n, o)); }
                    break;
                }
            }
            match won {
                Some((_, text, w, n, o)) => { u.own.borrow_mut().defs.insert(id, text); (*ways, *now, *best) = (w, n, o); more = true; }
                None => { u.own.borrow_mut().defs.remove(&id); }
            }
        }
        if !more { break; }
    }
}
/// How many readings of an INLINE procedure are tried.
const READINGS: usize = 6;

/// The module written so that as many procedures as can be compile to what
/// they were.  `compile` gives the object of a source text.
pub fn module(u: &Unit, original: &[u8], compile: &dyn Fn(Vec<u8>) -> Result<Vec<u8>, String>) -> Output {
    let mut first = emit::module(u);
    if u.syms.is_none() { return first; }
    let Some(theirs) = side(original) else { return first };
    // the procedures with errors are set aside, for the others' sake
    for _ in 0..12 {
        let text = source_bytes(&first.text);
        let Err(log) = compile(text.clone()) else { break };
        let bad = faults(&text, &log, &theirs, &u.left.borrow());
        let more = bad.iter().any(|(e, _)| !u.left.borrow().contains_key(e));
        if std::env::var_os("DECOMP_WAYS").is_some() { eprintln!("FAULTS {} {bad:?}{}", u.name, if more { String::new() } else { format!(" no others {:?}", log.lines().rev().take(6).collect::<Vec<_>>()) }); }
        if bad.is_empty() {
            // the compiler fails without a word: with which of them?
            let Some((e, o)) = theirs.names.values().filter(|e| !u.left.borrow().contains_key(e)).find_map(|&e| {
                u.left.borrow_mut().insert(e, "the compiler fails on it".into());
                let o = emit::module(u);
                if compile(source_bytes(&o.text)).is_ok() { return Some((e, o)); }
                u.left.borrow_mut().remove(&e);
                None
            }) else { u.left.borrow_mut().clear(); return emit::module(u) };
            if std::env::var_os("DECOMP_WAYS").is_some() { eprintln!("FAILS {} {e}", u.name); }
            first = o;
            break;
        }
        // (what is declared in one goes with it when that didn't help)
        let bare = !more && bad.keys().fold(false, |a, e| u.bare.borrow_mut().insert(*e) || a);
        if !more && !bare { u.left.borrow_mut().clear(); return emit::module(u); }
        for (e, why) in bad { u.left.borrow_mut().entry(e).or_insert(why); }
        first = emit::module(u);
    }
    // (what could not be written is as far as can be)
    let look = |o: &Output| compile(source_bytes(&o.text)).ok().and_then(|b| side(&b)).map(|s| {
        let mut r = far(&theirs, &s);
        for (p, _) in &o.failed { if let Some(e) = theirs.names.get(p) { if r.contains_key(e) { r.insert(*e, usize::MAX); } } }
        r
    });
    let with = |w: &HashMap<u32, Way>| { *u.ways.borrow_mut() = w.clone(); u.places.borrow_mut().clear(); emit::module(u) };
    let Some(mut now) = look(&first) else { u.left.borrow_mut().clear(); return emit::module(u) };
    let mut best = first;
    let mut ways: HashMap<u32, Way> = HashMap::new();
    // some other way may have no errors
    let left: Vec<(u32, String)> = u.left.borrow().iter().map(|k| (*k.0, k.1.clone())).collect();
    for (e, why) in left {
        u.left.borrow_mut().remove(&e);
        let mut found = false;
        for kind in ALL {
            let mut trial = ways.clone();
            trial.insert(e, vec![(kind, 0)]);
            let o = with(&trial);
            if u.places.borrow().get(&e).is_none_or(|&n| n == 0) { continue; }
            let Some(n) = look(&o) else { continue };
            if std::env::var_os("DECOMP_WAYS").is_some() { eprintln!("COMPILES {} {e} {kind:?}", u.name); }
            (now, best, ways, found) = (n, o, trial, true);
            break;
        }
        if !found { u.left.borrow_mut().insert(e, why); }
    }
    own_inlines(u, &with, &look, &mut ways, &mut now, &mut best);
    // where variables are depends on what procedures inside say, too
    let top: HashMap<u32, u32> = tops(u);
    let count = |e: &u32| u.places.borrow().get(e).copied().unwrap_or(0);
    let search = |kinds: &[Kind], only: Option<&BTreeSet<u32>>, ways: &mut HashMap<u32, Way>, now: &mut BTreeMap<u32, usize>, best: &mut Output| {
        for &kind in kinds {
            // how many places each procedure has for it
            let mut places: HashMap<u32, u16> = HashMap::new();
            for at in 0..=PLACES {
                // (one value is better to read than its parts)
                let better = at == 0 && matches!(kind, Built | Filled);
                let far = families(&top, now);
                let todo: Vec<u32> = now.iter().filter(|k| only.is_none_or(|o| o.contains(k.0)) && (*k.1 > 0 || better || far.get(&top[k.0]).is_some_and(|n| *n > 0)) && *k.1 < usize::MAX && (at == 0 || places.get(k.0).is_some_and(|&n| n > 1 && n >= at)) && !ways.get(k.0).is_some_and(|w| w.contains(&(kind, 0)))).map(|k| *k.0).collect();
                if todo.is_empty() { break; }
                // those that no longer compile are looked for by halves
                let mut parts = vec![(todo, 0)];
                while let Some((part, depth)) = parts.pop() {
                    let mut trial = ways.clone();
                    for e in &part { trial.entry(*e).or_default().push((kind, at)); }
                    let o = with(&trial);
                    if at == 0 { for e in &part { places.insert(*e, count(e)); } }
                    if o.text == best.text { continue; }
                    let Some(new) = look(&o) else {
                        if part.len() > 1 && depth < 3 { let (a, b) = part.split_at(part.len() / 2); parts.push((a.to_vec(), depth + 1)); parts.push((b.to_vec(), depth + 1)); }
                        continue;
                    };
                    let after = families(&top, &new);
                    let good: Vec<u32> = part.iter().copied().filter(|e| { let n = new.get(e).copied().unwrap_or(usize::MAX); n < now[e] || n == now[e] && after.get(&top[e]) < far.get(&top[e]) && places.get(e).is_some_and(|&n| n > 0) || better && n == now[e] && places.get(e).is_some_and(|&n| n > 0) }).collect();
                    if good.is_empty() { continue; }
                    if std::env::var_os("DECOMP_WAYS").is_some() { for e in &good { eprintln!("WAY {} {e} {kind:?} {at} {} {}", u.name, now[e], new[e]); } }
                    let was = ways.clone();
                    for e in &good { ways.entry(*e).or_default().push((kind, at)); }
                    if good.len() == part.len() { *best = o; *now = new; continue; }
                    let o = with(ways);
                    match look(&o) { Some(n) => { *now = n; *best = o; } None => *ways = was }
                }
            }
        }
    };
    search(&ALL, None, &mut ways, &mut now, &mut best);
    // (one change can be what another needs)
    let mut was: BTreeMap<u32, usize> = BTreeMap::new();
    let (first_now, first_ways) = (now.clone(), ways.clone());
    for _ in 0..3 {
        let some: BTreeSet<u32> = now.iter().filter(|(e, n)| **n > 0 && **n < usize::MAX && ways.contains_key(e) && was.get(e) != Some(n)).map(|n| *n.0).collect();
        if some.is_empty() { break; }
        was = now.clone();
        search(&ALL, Some(&some), &mut ways, &mut now, &mut best);
    }
    // (what helped only a little says more than it is worth)
    let mut little: Vec<u32> = now.iter().filter(|(e, n)| **n > 0 && first_now.get(e).is_some_and(|w| **n < *w && **n * 2 > *w)).map(|n| *n.0).collect();
    if !little.is_empty() {
        // (but not where all that is left is where the variables are)
        if let Some(s) = compile(source_bytes(&best.text)).ok().and_then(|b| side(&b)) {
            let same: BTreeSet<u32> = theirs.procs.iter().filter_map(|(p, &at)| Some((*theirs.names.get(p)?, meaning(&theirs, at, true) == meaning(&s, *s.procs.get(p)?, true)))).filter(|k| k.1).map(|k| k.0).collect();
            little.retain(|e| !same.contains(e));
        }
    }
    if !little.is_empty() {
        let mut trial = ways.clone();
        for e in &little { match first_ways.get(e) { Some(w) => { trial.insert(*e, w.clone()); } None => { trial.remove(e); } } }
        let o = with(&trial);
        if let Some(n) = look(&o) { (now, best, ways) = (n, o, trial); }
    }
    // from the start again, with copies of what several paths share first
    let mut before: HashMap<u32, Way> = HashMap::new();
    let again: BTreeSet<u32> = now.iter().filter(|n| *n.1 > 0 && *n.1 < usize::MAX).map(|n| *n.0).collect();
    if !again.is_empty() {
        let mut other = ways.clone();
        for e in &again {
            let own: Way = other.remove(e).into_iter().flatten().filter(|w| w.0 == Own).collect();
            if !own.is_empty() { other.insert(*e, own); }
        }
        let o = with(&other);
        if let Some(mut then) = look(&o) {
            let mut o = o;
            search(&COPIES, Some(&again), &mut other, &mut then, &mut o);
            let some: BTreeSet<u32> = again.iter().copied().filter(|e| other.contains_key(e)).collect();
            if !some.is_empty() {
                search(&ALL, Some(&some), &mut other, &mut then, &mut o);
                let mut trial = ways.clone();
                let good: Vec<u32> = some.into_iter().filter(|e| then[e] < now[e]).collect();
                for e in &good { before.insert(*e, ways.get(e).cloned().unwrap_or_default()); trial.insert(*e, other[e].clone()); }
                if std::env::var_os("DECOMP_WAYS").is_some() { for e in &good { eprintln!("AGAIN {} {e} {} {} {:?}", u.name, now[e], then[e], other[e]); } }
                if !good.is_empty() { let o = with(&trial); if let Some(n) = look(&o) { (now, best, ways) = (n, o, trial); } }
            }
        }
    }
    // and now where they didn't help before
    search(&COPIES, None, &mut ways, &mut now, &mut best);
    // what is said twice in all places may be needed in only some of them
    for kind in [Both, Copied, Primed, Tails, Rest, Parted, Statements, Swapped, Turned, OtherArm, Inside, Held, Leaves, Selects, Across, Apart, Built, Filled, Loose, Named] {
        // (of two that are as good the one that says less)
        let less = !matches!(kind, Both | Copied | Primed | Tails | Rest | Parted | Statements);
        let mut done: BTreeSet<u32> = BTreeSet::new();
        for k in 0..PLACES {
            let mut trial = ways.clone();
            let mut part = vec![];
            for (e, w) in trial.iter_mut() {
                if done.contains(e) || !now.get(e).is_some_and(|n| *n < usize::MAX && (*n > 0 || !less)) { continue; }
                if let Some(x) = w.iter_mut().find(|x| x.0 == kind && (x.1 == 0 || x.1 & BUT != 0)) { x.1 |= BUT | COUNT | 1 << k; part.push(*e); }
            }
            if part.is_empty() { break; }
            let o = with(&trial);
            part.retain(|e| if count(e) <= k { done.insert(*e); false } else { true });
            for (_, w) in trial.iter_mut() { for x in w { x.1 &= !COUNT; } }
            if part.is_empty() { break; }
            let Some(new) = look(&o) else { continue };
            if std::env::var_os("DECOMP_WAYS").is_some() { for e in &part { eprintln!("TRY {} {e} {kind:?} {k} {} {:?}", u.name, now[e], new.get(e)); } }
            part.retain(|e| new.get(e).is_some_and(|n| *n < now[e] || !less && *n == now[e]));
            if part.is_empty() { continue; }
            let mut next = ways.clone();
            for e in &part { next.insert(*e, trial[e].clone()); }
            let o = with(&next);
            if let Some(n) = look(&o) {
                if n.iter().any(|(e, d)| now.get(e).is_some_and(|w| d > w)) { continue; }
                if std::env::var_os("DECOMP_WAYS").is_some() { for e in &part { eprintln!("BUT {} {e} {kind:?} {k} {} {}", u.name, now[e], n[e]); } }
                (now, best, ways) = (n, o, next);
            }
        }
    }
    // how often each link and global is named says where it is: the arms of
    // an IF share the same code whether they say it once or twice
    let look = |o: &Output| compile(source_bytes(&o.text)).ok().and_then(|b| side(&b)).map(|s| {
        let mut d = far(&theirs, &s);
        for (p, _) in &o.failed { if let Some(e) = theirs.names.get(p) { if d.contains_key(e) { d.insert(*e, usize::MAX); } } }
        (misplaced(&theirs, &s), d)
    });
    let few = now.values().filter(|d| **d > 0).count() <= LEFT;
    let tries = std::cell::Cell::new(if few { usize::MAX } else { TRIES });
    { if let Some((mut off, _)) = look(&best) {
        let fine = |o: Output, trial: HashMap<u32, Way>, off: &mut usize, best: &mut Output, ways: &mut HashMap<u32, Way>, now: &mut BTreeMap<u32, usize>, what: String| -> bool {
            if o.text == best.text { return false; }
            tries.set(tries.get().saturating_sub(1));
            let Some((m, d)) = look(&o) else { return false };
            if m >= *off || now.iter().any(|(e, was)| *was < usize::MAX && d.get(e).is_none_or(|d| d > was && (*was == 0 || *d == usize::MAX))) { return false; }
            if std::env::var_os("DECOMP_WAYS").is_some() { eprintln!("PLACED {} {what} {off} {m}", u.name); }
            (*off, *best, *ways) = (m, o, trial);
            for (e, d) in d { if now.get(&e).is_some_and(|n| *n < usize::MAX) { now.insert(e, d); } }
            true
        };
        for kind in if few { &PLAIN[..] } else { &MOST[..] }.iter().copied() {
            if off == 0 || tries.get() == 0 { break; }
            let mut trial = ways.clone();
            for e in now.keys() { trial.entry(*e).or_default().push((kind, 0)); }
            let o = with(&trial);
            let mut places: Vec<(u32, u16)> = now.iter().filter(|k| *k.1 < usize::MAX).map(|k| (*k.0, count(k.0))).filter(|k| k.1 > 0).collect();
            // those that say most of what is in the wrong place come first
            if let Some(n) = compile(source_bytes(&best.text)).ok().and_then(|b| side(&b)).map(|s| concerned(&theirs, &s)) {
                places.sort_by_key(|p| std::cmp::Reverse(n.get(&p.0).copied().unwrap_or(0)));
            }
            // in all of them if they are many, or else in one after the other
            if places.len() > 8 && fine(o, trial, &mut off, &mut best, &mut ways, &mut now, format!("all {kind:?}")) { continue; }
            for (e, n) in places {
                for at in 0..=n.min(PLACES) {
                    if at == 1 && n == 1 || off == 0 || tries.get() == 0 { break; }
                    let mut trial = ways.clone();
                    trial.entry(e).or_default().push((kind, at));
                    let o = with(&trial);
                    if fine(o, trial, &mut off, &mut best, &mut ways, &mut now, format!("{e} {kind:?} {at}")) && at == 0 { break; }
                }
            }
        }
        // closer by itself can be further for the others
        for (e, w) in before {
            if off == 0 || now.get(&e) == Some(&0) { continue; }
            let mut trial = ways.clone();
            trial.insert(e, w);
            let o = with(&trial);
            let d = now.insert(e, usize::MAX - 1);
            if fine(o, trial, &mut off, &mut best, &mut ways, &mut now, format!("{e} as before")) { continue; }
            if let Some(d) = d { now.insert(e, d); }
        }
        // some of what was done before may not be needed
        let mut tries = TRIES;
        for e in ways.keys().copied().collect::<Vec<_>>() {
            let mut i = ways[&e].len();
            while i > 0 && off > 0 && tries > 0 {
                i -= 1;
                tries -= 1;
                let mut trial = ways.clone();
                let (kind, _) = trial.get_mut(&e).unwrap().remove(i);
                let o = with(&trial);
                fine(o, trial, &mut off, &mut best, &mut ways, &mut now, format!("{e} without {kind:?}"));
            }
        }
    } }
    if std::env::var_os("DECOMP_WAYS").is_some() {
        if let Some(s) = compile(source_bytes(&best.text)).ok().and_then(|b| side(&b)) {
            let off = super::check::MENTIONS.with(|m| super::check::miscounted(&theirs, &s, &m.borrow()));
            let (n, w, off) = off.unwrap_or((999, 999, vec![]));
            eprintln!("MENTIONS {} {n} misplaced {w} left {} {off:?}", u.name, now.values().filter(|n| **n > 0).count());
            eprintln!("FIRST {} {}\n  {:?}\n  {:?}", u.name, theirs.first == s.first, theirs.first, s.first);
            for (p, &at) in &theirs.procs {
                let (Some(&us), Some(d)) = (s.procs.get(p), theirs.names.get(p).and_then(|e| now.get(e))) else { continue };
                if *d == 0 || *d > 12 { continue; }
                let (a, b) = (meaning(&theirs, at, false), meaning(&s, us, false));
                let k = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
                let e = a[k..].iter().rev().zip(b[k..].iter().rev()).take_while(|(x, y)| x == y).count();
                eprintln!("LEFT {d} {} {p} | {} || {}", u.name, a[k..a.len() - e].join("; "), b[k..b.len() - e].join("; "));
            }
        }
    }
    best
}
