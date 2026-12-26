//! Blocks and jumps to nested statements.
//!
//! Every block goes where its immediate dominator puts it.  A block that
//! several ways reach becomes the exit of a labelled block around the code
//! before it; most of these labels then disappear, as the ends of IFs,
//! loops and SELECTs.

use super::ir::*;
use super::lift::rpo;
use super::opt::preds;
use super::place::Cx;
use super::sym::Sym;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, PartialEq, Debug)]
pub enum Head {
    /// DO, WHILE c, UNTIL c
    Ever,
    While(X),
    Until(X),
    /// `FOR v IN [a..b)` (closed: `]`, open: `(`), counting down if `down`.
    For { v: X, a: X, b: X, closed: bool, open: bool, down: bool, cond: Option<X> },
    /// `FOR v ← a, b UNTIL c`
    Seq { v: X, a: X, b: X, cond: Option<X> },
}

#[derive(Clone, PartialEq, Debug)]
pub enum A {
    S(usize, S),
    If(X, Vec<A>, Vec<A>),
    Loop(usize, Head, Vec<A>),
    /// A block with an exit: label, body, what the label does.
    Block(usize, Vec<A>, Vec<A>),
    Goto(usize),
    Exit(usize),
    Next(usize),
    Ret(usize, Vec<X>),
    Never,
    Reject,
    Resume(Vec<X>),
    Leave(usize, u32),
    /// The catch phrase of the statement after it.
    Catch(u32, Vec<A>),
    Continue,
    Retry,
    Select(X, Vec<(Vec<X>, Vec<A>)>, Vec<A>),
    /// ENABLE catch phrase n over statements.
    Enable(u32, Vec<A>),
    /// Declarations over statements: `.0` indexes the scope's blocks.
    Scope(usize, Vec<A>),
}

struct Ctx<'a> {
    extra: &'a Extra,
    b: &'a [Block],
    follow: Vec<Vec<usize>>,
    label: Vec<bool>,
    header: Vec<bool>,
    /// Code that is after its loop, wherever it stands.
    after: Vec<bool>,
    pos: Vec<usize>,
    /// What the tests of `IF c THEN <jump away>` compare first.
    early: std::cell::RefCell<Vec<X>>,
    /// The conditions of its IFs and SELECTs, each with the pc of its jump.
    tests: Tests,
}

/// What the blocks don't show: catch phrases and ENABLEs.
#[derive(Default)]
pub struct Extra {
    /// Statements of catch phrases, with jumps to blocks as GO TOs.
    pub catches: BTreeMap<u32, Vec<A>>,
    /// Catch index, and the pcs it covers; inner ones last.
    pub enables: Vec<(u32, usize, usize)>,
    /// The variables that are the procedure's results.
    pub results: BTreeSet<crate::mesac::symtab::SEIndex>,
    /// Statements that could not be told apart by an ENABLE's range.
    pub spill: std::cell::Cell<bool>,
    /// The module has no symbols: its text only has to say what the code does.
    pub bare: bool,
    /// How to write it (ways.rs).
    pub way: super::ways::Way,
}

pub fn build(b: &[Block], extra: &Extra) -> Vec<A> { build_with(b, extra, b, 40) }

/// The blocks with one more of an entry of a loop that has several.  Or with
/// `whole`, one more of all that can come from there before the loop starts
/// again at the entry that is left.
fn split(b: &[Block], order: &[usize], dom: &dyn Fn(usize, usize) -> bool, whole: bool) -> Option<Vec<Block>> {
    // the blocks that go around without the jumps back to a loop's one start
    let on = |k: usize| b[k].t.succs().into_iter().filter(move |&t| !dom(t, k));
    let from = |k: usize| { let mut set = BTreeSet::new(); let mut st: Vec<usize> = on(k).collect(); while let Some(q) = st.pop() { if set.insert(q) { st.extend(on(q)); } } set };
    let pos = |k: usize| order.iter().position(|&q| q == k);
    let &k = order.iter().find(|&&k| on(k).any(|t| pos(t) <= pos(k)) && from(k).contains(&k))?;
    let around: BTreeSet<usize> = from(k).into_iter().filter(|&q| from(q).contains(&k)).collect();
    let entries: BTreeSet<usize> = order.iter().filter(|q| !around.contains(q)).flat_map(|&q| on(q)).filter(|t| around.contains(t)).collect();
    if entries.len() < 2 { return None; }
    if whole {
        let less = |h: usize| {
            let mut set = BTreeSet::new();
            let mut st: Vec<usize> = entries.iter().copied().filter(|&e| e != h).collect();
            while let Some(q) = st.pop() { if set.insert(q) { st.extend(b[q].t.succs().into_iter().filter(|t| *t != h && around.contains(t))); } }
            set
        };
        let more = entries.iter().map(|&h| less(h)).min_by_key(|m| m.len())?;
        let mut to = b.to_vec();
        let copy: BTreeMap<usize, usize> = more.iter().enumerate().map(|(i, &q)| (q, b.len() + i)).collect();
        for &q in &more { to.push(b[q].clone()); }
        for q in order.iter().copied().filter(|q| !around.contains(q)).chain(b.len()..to.len()) { to[q].t.retarget(&mut |t| copy.get(&t).copied().unwrap_or(t)); }
        return Some(to);
    }
    let left = |e: usize| { let mut s = entries.clone(); s.remove(&e); s.extend(on(e).filter(|t| around.contains(t))); s.len() };
    let &e = entries.iter().min_by_key(|&&e| (left(e), b[e].s.len(), e))?;
    let mut to = b.to_vec();
    let n = to.len();
    to.push(b[e].clone());
    for &q in order { if !around.contains(&q) { to[q].t.retarget(&mut |t| if t == e { n } else { t }); } }
    Some(to)
}

/// `copies` is how many blocks may still be written twice, one by one; loops
/// that go through each other can need no end of that, and `first`, the blocks
/// without any copy, then gets whole parts of them.
fn build_with(b: &[Block], extra: &Extra, first: &[Block], copies: u32) -> Vec<A> {
    const WHOLE: u32 = u32::MAX;
    let n = b.len();
    let succ: Vec<Vec<usize>> = b.iter().map(|k| { let mut v = k.t.succs(); v.extend(&k.x); v }).collect();
    let order = rpo(&succ, &[0]);
    let mut pos = vec![usize::MAX; n];
    for (i, &k) in order.iter().enumerate() { pos[k] = i; }
    let pr = preds(b);
    // immediate dominators
    let mut idom = vec![usize::MAX; n];
    idom[0] = 0;
    loop {
        let mut ch = false;
        for &k in &order[1..] {
            let mut d = usize::MAX;
            for &q in &pr[k] {
                if idom[q] == usize::MAX { continue; }
                d = if d == usize::MAX { q } else { let (mut x, mut y) = (d, q); while x != y { while pos[x] > pos[y] { x = idom[x]; } while pos[y] > pos[x] { y = idom[y]; } } x };
            }
            if d != idom[k] { idom[k] = d; ch = true; }
        }
        if !ch { break; }
    }
    // loops: the blocks that reach a jump back
    let dom = |a: usize, mut c: usize| { loop { if a == c { return true; } if c == 0 || c == usize::MAX { return false; } c = idom[c]; } };
    // (one entered in more than one place, where the compiler has made one of
    // like ends: an entry is written twice)
    if let Some(b) = split(b, &order, &dom, copies == WHOLE) {
        return if copies == 0 { build_with(first, extra, first, WHOLE) } else { build_with(&b, extra, first, if copies == WHOLE { WHOLE } else { copies - 1 }) };
    }
    let mut loops: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &k in &order {
        for &t in &succ[k] {
            if pos[t] <= pos[k] && dom(t, k) {
                let set = loops.entry(t).or_insert_with(|| BTreeSet::from([t]));
                let mut st = vec![k];
                while let Some(q) = st.pop() { if set.insert(q) { st.extend(pr[q].iter().copied()); } }
            }
        }
    }
    let mut header = vec![false; n];
    for &h in loops.keys() { header[h] = true; }
    let exc: BTreeSet<usize> = b.iter().flat_map(|k| k.x.iter().copied()).collect();
    let mut label = vec![false; n];
    let mut follow = vec![vec![]; n];
    let mut after = vec![false; n];
    for &k in &order[1..] {
        let forward = pr[k].iter().filter(|&&q| pos[q] < pos[k]).count();
        let mut at = idom[k];
        if at == usize::MAX { continue; }
        label[k] = forward > 1 || exc.contains(&k);
        // code after a loop belongs outside it
        let mut out = None;
        // (what stands in the code among that of the loop is of the loop,
        // unless something after the loop goes there too)
        for (&h, set) in &loops { if (set.contains(&at) || stands_in(b, h, at) && !dom(at, h)) && !set.contains(&k) && (!stands_in(b, h, k) || pr[k].iter().any(|&q| !set.contains(&q) && !stands_in(b, h, q))) && out.map_or(true, |o: usize| loops[&o].len() < set.len()) { out = Some(h); } }
        if let Some(h) = out {
            // a lone RETURN can stay where it is
            let short = b[k].t.succs().is_empty() && forward == 1 && !(b[at].jumps && !b[at].s.is_empty() && !b[k].s.is_empty() && stands_in(b, h, at)) && b[k].s.len() <= 1 && !label[k]
                && !extra.enables.iter().any(|&(_, lo, hi)| (lo..hi).contains(&b[at].end) && b[k].s.first().map_or(b[k].pc, |s| s.0) >= hi);
            if !(short && later_exit(b, &loops[&h], k)) { label[k] = true; at = h; after[k] = true; }
        }
        if label[k] { follow[at].push(k); }
    }
    for f in follow.iter_mut() { f.sort_by_key(|&k| pos[k]); }
    let c = Ctx { extra, b, follow, label, header, after, pos, early: Default::default(), tests: Default::default() };
    let mut v = c.node(0);
    same_exits(&mut v);
    // what a catch phrase goes to from code that was written twice: once more,
    // around everything
    for _ in 0..8 {
        let Some(l) = unplaced(&v, &mut vec![]).filter(|&l| l < n) else { break };
        let there = c.node(l);
        // (it is of a loop that it goes on with)
        let of = loops.keys().copied().find(|&h| count(&there, &A::Next(h)) > 0);
        if !of.is_some_and(|h| in_whole(&mut v, h, l, &there)) { v = vec![A::Block(l, v, there)]; }
    }
    let rets = Ends { rets: b.iter().filter(|b| matches!(b.t, T::Ret(_))).map(|b| (b.pc, b.end)).collect(), tests: &c.tests };
    // where catch phrases still to be put in go, and from what pcs on
    let aims = |label: usize, a: &A| extra.enables.iter().any(|&(k, lo, hi)| {
        // (from within the loop it is a LOOP)
        if c.header[label] && (b[label].pc..=b[label].back).contains(&lo) { return false; }
        let (p, q) = reach(a, &rets);
        let mut call = false;
        each(std::slice::from_ref(a), &mut |e| call |= e.any(&mut |e| matches!(e, E::Call(c) if (lo..hi).contains(&(c.pc as usize)))));
        (call || p != usize::MAX && p < hi && q >= lo) && extra.catches.get(&k).is_some_and(|b| count(b, &A::Goto(label)) > 0)
    });
    // a jump away after a test is that test's, wherever an ENABLE ends
    if !extra.enables.is_empty() { rejoin(&mut v, &c.tests); }
    let mut single = vec![];
    for &(k, lo, hi) in extra.enables.iter().rev() {
        let within = |a: &A| { let (p, q) = reach(a, &rets); p != usize::MAX && lo <= p && q < hi };
        let part = |a: &A| { let (p, q) = reach(a, &rets); p != usize::MAX && p < hi && q >= lo };
        flatten(&mut v, &|a| part(a) && !within(a), &aims, &c.tests);
        sink(&mut v, &part, &within);
        let body = extra.catches.get(&k).cloned().unwrap_or_default();
        let mut wide = false;
        // the way out of a block has to be in it
        let to: Vec<usize> = c.label.iter().enumerate().filter(|l| *l.1 && count(&body, &A::Goto(l.0)) > 0).map(|l| l.0).collect();
        let inside = |a: &A| within(a) && !matches!(a, A::Block(k, b, _) if to.contains(k) && b.iter().any(|a| has(a, &within)));
        // the phrase of a call to an INLINE procedure is one for all that it says
        let (mut at, mut inline) = (BTreeSet::new(), false);
        each(&v, &mut |e| { e.any(&mut |e| { if let E::Call(c) = e { if (lo..hi).contains(&(c.pc as usize)) { at.insert(c.pc); inline = matches!(c.to, Callee::Inline(_)) && c.catch.is_none(); } } false }); });
        // (but not where the loop that it is in is all in the ENABLE)
        let looped = loops.iter().any(|(&h, set)| lo <= b[h].pc && b[h].back < hi && set.iter().any(|&q| at.first().is_some_and(|&pc| b[q].pc <= pc as usize && pc as usize <= b[q].end)));
        if at.len() == 1 && inline && !looped {
            let (mut to, mut n) = (v.clone(), 0);
            let ok = by_calls(&mut to, k, (lo, hi), &body, &mut n);
            if ok && n == 1 { v = to; single.push(k); continue; }
        }
        // `DO ENABLE X => LOOP; ...`
        let heads: Vec<usize> = c.header.iter().enumerate().filter(|h| *h.1 && count(&body, &A::Goto(h.0)) > 0).map(|h| h.0).collect();
        if let [h] = heads[..] {
            let (mut done, mut on) = (false, body.clone());
            swap(&mut on, &A::Goto(h), &A::Next(h), true);
            in_loop(&mut v, h, &mut |b| done |= enclose(b, &inside, &|_| false, false, &|_| false, &mut |b| A::Enable(k, vec![A::Catch(k, on.clone())].into_iter().chain(b).collect())));
            if done { continue; }
        }
        let was = v.clone();
        // `DO BEGIN ENABLE ...; END ENDLOOP`: the jump back is not in it
        let back = |h: usize| c.header.get(h) == Some(&true) && b[h].back >= hi;
        let head = |a: &A| matches!(a, A::If(..)) && reach(a, &rets).0 == usize::MAX && loops.keys().filter(|&&h| back(h)).map(|&h| b[h].pc).min().is_some_and(|pc| lo <= pc && pc < hi);
        let any = enclose(&mut v, &inside, &head, false, &|a| { let mut a = a; while let A::Block(_, b, _) | A::Scope(_, b) = a { if let [k] = &b[..] { a = k; } else { break; } } matches!(a, A::Loop(h, ..) if back(*h)) }, &mut |b| { if b.iter().any(|a| part(a) && !within(a) && calls(a, lo, hi)) { wide = true; }
            // (nor can the block that the phrase leaves be in it)
            let mut b = b;
            let mut around = vec![];
            while matches!(b.last(), Some(A::Block(l, ..)) if to.contains(l)) {
                if let Some(A::Block(l, more, x)) = b.pop() { b.extend(more); around.push((l, x)); }
            }
            // (also when that is in an inner ENABLE, which its end has no need of)
            fn inner(v: &mut Vec<A>, to: &dyn Fn(usize) -> bool) -> Option<(usize, Vec<A>)> {
                let Some(A::Enable(_, b)) = v.last_mut() else { return None };
                let quiet = |x: &[A]| { let mut y = true; each(x, &mut |e| y &= !e.any(&mut |e| matches!(e, E::Call(_)))); y };
                if matches!(b.last(), Some(A::Block(l, _, x)) if to(*l) && quiet(x)) {
                    let Some(A::Block(l, more, x)) = b.pop() else { unreachable!() };
                    b.extend(more);
                    return Some((l, x));
                }
                inner(b, to)
            }
            while let Some(x) = inner(&mut b, &|l| to.contains(&l)) { around.push(x); }
            let e = A::Enable(k, vec![A::Catch(k, body.clone())].into_iter().chain(b).collect());
            around.into_iter().rev().fold(e, |e, (l, x)| A::Block(l, vec![e], x))
        });
        // (a phrase with calls that nothing here has)
        if !any {
            let mut left = false;
            each(&v, &mut |e| left |= e.any(&mut |e| matches!(e, E::Call(c) if (lo..hi).contains(&(c.pc as usize)))));
            if left { wide = true; }
        }
        if wide {
            // the phrase goes to each part, or each call, that it is for
            v = was.clone();
            let mut n = 0;
            let done = by_parts(&mut v, k, (lo, hi), &body, &mut n);
            if !done && extra.bare { v = was; around(&mut v, k, (lo, hi), &body); }
            if !done || n > 8 && !extra.bare { extra.spill.set(true); }
            single.push(k);
        }
    }
    turns(&mut v, &mut vec![], &c.header);
    let mut fresh = Seen { label: n, spans: loops.iter().map(|(&h, set)| (h, (set.iter().map(|&k| b[k].pc).min().unwrap(), set.iter().map(|&k| b[k].pc).max().unwrap()))).collect() };
    for _ in 0..40 {
        let was = v.clone();
        v = tidy(v, &mut fresh);
        if v == was { break; }
    }
    exits(&mut v, &mut fresh.label);
    let past = |k: u32, pc: usize| extra.enables.iter().filter(|e| e.0 == k).all(|e| rets.rets.get(&pc).is_some_and(|&end| end > e.2));
    outside_enable(&mut v, &past, &extra.results, &mut fresh.label);
    long_loops(&mut v, Some(&A::Ret(0, vec![])));
    guards(&mut v, Some(&A::Ret(0, vec![])));
    firsts(&mut v);
    let mut n = BTreeMap::new();
    each(&v, &mut |e| tmps_in(e, &mut n));
    for b in extra.catches.values() { each(b, &mut |e| tmps_in(e, &mut n)); }
    stored_first(&mut v, &n);
    limits(&mut v, &n);
    outer_loops(&mut v, None, &mut BTreeMap::new(), &mut fresh.label);
    between(&mut v, &b.iter().flat_map(|b| b.s.iter().map(|s| s.0)).collect());
    early(&mut v, None, &c.early.borrow(), &extra.results, &mut fresh.label);
    if !super::ways::has(&extra.way, super::ways::Kind::Returns) { ends(&mut v, true, &extra.results, &past); }
    heads(&mut v, b);
    in_order(&mut v);
    far_exits(&mut v);
    // one phrase is written the same everywhere
    for k in single {
        let mut first: Option<Vec<A>> = None;
        phrases(&v, k, &mut |b| match &first { None => first = Some(b.to_vec()), Some(f) => if f != b && !extra.bare { extra.spill.set(true); } });
    }
    v
}
/// A label that a GO TO names and no block around it has.
pub fn unplaced(v: &[A], within: &mut Vec<usize>) -> Option<usize> {
    v.iter().find_map(|a| match a {
        A::Goto(l) => Some(*l).filter(|l| !within.contains(l)),
        A::Block(l, b, e) => {
            within.push(*l);
            let r = unplaced(b, within);
            within.pop();
            r.or_else(|| unplaced(e, within))
        }
        // (a phrase in a loop goes on with it so)
        A::Loop(l, _, b) => { within.push(*l); let r = unplaced(b, within); within.pop(); r }
        A::If(_, a, b) => unplaced(a, within).or_else(|| unplaced(b, within)),
        A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => unplaced(b, within),
        A::Select(_, arms, d) => arms.iter().find_map(|a| unplaced(&a.1, within)).or_else(|| unplaced(d, within)),
        _ => None,
    })
}
/// `BEGIN ... EXITS a => BEGIN GO TO b; EXITS b => ... END END`: one block,
/// since catch phrases in it can go to `b` too.
fn same_exits(v: &mut Vec<A>) {
    for a in v.iter_mut() {
        if let A::Block(l, b, e) = a {
            while let [A::Block(k, inner, _)] = &e[..] {
                if !matches!(&inner[..], [A::Goto(g)] if g == k) { break; }
                let k = *k;
                swap(b, &A::Goto(*l), &A::Goto(k), true);
                *l = k;
                let Some(A::Block(_, _, after)) = e.pop() else { break };
                *e = after;
            }
        }
        match a {
            A::If(_, a, b) | A::Block(_, a, b) => { same_exits(a); same_exits(b); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => same_exits(b),
            A::Select(_, arms, d) => { for a in arms { same_exits(&mut a.1); } same_exits(d); }
            _ => {}
        }
    }
}
/// A block's EXITS that lie in the code behind what follows the block: the
/// block has all of that in it.
fn far_exits(v: &mut Vec<A>) {
    for a in v.iter_mut() { match a {
        A::If(_, a, b) | A::Block(_, a, b) => { far_exits(a); far_exits(b); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => far_exits(b),
        A::Select(_, arms, d) => { for a in arms { far_exits(&mut a.1); } far_exits(d); }
        _ => {}
    } }
    // the exit of a block that one of the ways through `a` ends with
    fn take(a: &mut A, pc: usize) -> Option<(usize, Vec<A>)> {
        match a {
            A::Block(l, b, e) if !e.is_empty() && !falls(e) && extent(e).is_some_and(|x| x.0 > pc) => {
                let r = (*l, std::mem::take(e));
                *a = A::Block(usize::MAX, std::mem::take(b), vec![]);
                Some(r)
            }
            A::If(_, a, b) => [a, b].into_iter().find_map(|v| of(v, pc)),
            A::Select(_, arms, d) => arms.iter_mut().map(|a| &mut a.1).chain([d]).find_map(|v| of(v, pc)),
            _ => None,
        }
    }
    fn of(v: &mut Vec<A>, pc: usize) -> Option<(usize, Vec<A>)> {
        let r = take(v.last_mut()?, pc)?;
        if let Some(A::Block(usize::MAX, b, _)) = v.last_mut() { let b = std::mem::take(b); v.pop(); v.extend(b); }
        Some(r)
    }
    for i in (0..v.len().saturating_sub(1)).rev() {
        let Some((_, end)) = extent(&v[i + 1..]) else { continue };
        if !falls(std::slice::from_ref(&v[i])) { continue; }
        let Some((l, e)) = take(&mut v[i], end) else { continue };
        let mut b = v.split_off(i);
        if let A::Block(usize::MAX, a, _) = &mut b[0] { let a = std::mem::take(a); b.splice(0..1, a); }
        v.push(A::Block(l, b, e));
    }
}
/// The part after THEN is the one that comes first in the code.
fn in_order(v: &mut [A]) {
    for a in v { match a {
        A::If(c, a, b) => {
            in_order(a);
            in_order(b);
            if !a.is_empty() && !b.is_empty() && before(b, a) && !kept(c) && !signal(c) && picks(c).is_none() && picks(&not(c)).is_none() { *c = not(c); std::mem::swap(a, b); }
        }
        A::Block(_, a, b) => { in_order(a); in_order(b); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => in_order(b),
        A::Select(_, v, d) => { for a in v { in_order(&mut a.1); } in_order(d); }
        _ => {}
    } }
}
fn phrases(v: &[A], k: u32, f: &mut dyn FnMut(&[A])) {
    for a in v { match a {
        A::Catch(q, b) => { if *q == k { f(b); } phrases(b, k, f); }
        A::If(_, a, b) | A::Block(_, a, b) => { phrases(a, k, f); phrases(b, k, f); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => phrases(b, k, f),
        A::Select(_, v, d) => { for a in v { phrases(&a.1, k, f); } phrases(d, k, f); }
        _ => {}
    } }
}

/// Catch phrase `k` around all that has the calls at the pcs of its ENABLE,
/// also where other calls are between them.
fn around(v: &mut Vec<A>, k: u32, at: (usize, usize), body: &[A]) {
    let hit = |a: &A| { let mut y = false; each(std::slice::from_ref(a), &mut |e| y |= e.any(&mut |e| matches!(e, E::Call(c) if (at.0..at.1).contains(&(c.pc as usize))))); y };
    let hits: Vec<usize> = (0..v.len()).filter(|&i| hit(&v[i])).collect();
    let (Some(&lo), Some(&hi)) = (hits.first(), hits.last()) else { return };
    // (it leaves a block, or goes on with a loop, from the inside)
    let out = |a: &A| matches!(a, A::Block(l, ..) | A::Loop(l, ..) if count(body, &A::Goto(*l)) > 0);
    if lo == hi && has(&v[lo], &out) {
        match &mut v[lo] {
            A::Block(_, b, e) if b.iter().any(hit) && !e.iter().any(hit) => return around(b, k, at, body),
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) if b.iter().any(hit) => return around(b, k, at, body),
            _ => {}
        }
    }
    let lo = (0..lo).rev().take_while(|&i| matches!(v[i], A::Catch(..))).last().unwrap_or(lo);
    let part: Vec<A> = v.drain(lo..=hi).collect();
    v.insert(lo, A::Enable(k, vec![A::Catch(k, body.to_vec())].into_iter().chain(part).collect()));
}

/// Several ENABLEs of the same catch phrase, around the statements of which
/// all calls are at its pcs, and the phrase in calls that share a statement
/// with others.
fn by_parts(v: &mut Vec<A>, k: u32, at: (usize, usize), body: &[A], n: &mut usize) -> bool {
    let sides = |a: &A| {
        let (mut i, mut o) = (0, 0);
        each(std::slice::from_ref(a), &mut |e| e.count(&mut |e| if let E::Call(c) = e { if c.pc != 0 { if (at.0..at.1).contains(&(c.pc as usize)) { i += 1; } else { o += 1; } } }));
        (i, o)
    };
    // the way out of a block that the phrase takes has to be around it, and a
    // loop that it goes on with
    let own_exit = |a: &A| has(a, &|a| matches!(a, A::Block(k, ..) | A::Loop(k, ..) if count(body, &A::Goto(*k)) > 0));
    // (a statement goes with its own catch phrases)
    let mut units: Vec<Vec<A>> = vec![];
    let mut open = false;
    for a in std::mem::take(v) { let c = matches!(a, A::Catch(..)); if open { units.last_mut().unwrap().push(a); } else { units.push(vec![a]); } open = c; }
    let mut out: Vec<A> = vec![];
    let mut run: Vec<A> = vec![];
    let mut idle: Vec<A> = vec![];
    fn close(run: &mut Vec<A>, out: &mut Vec<A>, k: u32, body: &[A], n: &mut usize) {
        if run.is_empty() { return; }
        *n += 1;
        out.push(A::Enable(k, vec![A::Catch(k, body.to_vec())].into_iter().chain(run.drain(..)).collect()));
    }
    for mut u in units {
        let s = sides(u.last().unwrap());
        match s {
            (0, 0) => { if run.is_empty() { out.extend(u); } else { idle.extend(u); } }
            (_, 0) if !own_exit(u.last().unwrap()) => { run.append(&mut idle); run.extend(u); }
            _ => {
                close(&mut run, &mut out, k, body, n);
                out.append(&mut idle);
                if s.0 > 0 {
                    let mut a = u.pop().unwrap();
                    let ok = match &mut a {
                        A::Block(_, a, b) => by_parts(a, k, at, body, n) && by_parts(b, k, at, body, n),
                        A::Loop(_, Head::Ever, b) | A::Enable(_, b) | A::Scope(_, b) => by_parts(b, k, at, body, n),
                        A::If(c, a, b) if sides(&A::Resume(vec![c.clone()])).0 == 0 => by_parts(a, k, at, body, n) && by_parts(b, k, at, body, n),
                        A::Select(e, arms, d) if sides(&A::Resume(std::iter::once(e.clone()).chain(arms.iter().flat_map(|a| a.0.clone())).collect())).0 == 0 => arms.iter_mut().all(|a| by_parts(&mut a.1, k, at, body, n)) && by_parts(d, k, at, body, n),
                        _ => { u.push(a); if !by_calls(&mut u, k, at, body, n) { return false; } out.extend(u); continue; }
                    };
                    if !ok { return false; }
                    u.push(a);
                }
                out.extend(u);
            }
        }
    }
    close(&mut run, &mut out, k, body, n);
    out.append(&mut idle);
    *v = out;
    true
}

/// Catch phrase `k` in each call at the pcs of its ENABLE, for one that can't
/// be put around statements.  False if a call has one already, or is where
/// none can be.
pub fn by_calls(v: &mut Vec<A>, k: u32, at: (usize, usize), body: &[A], n: &mut usize) -> bool {
    let mine = |e: &E| matches!(e, E::Call(c) if (at.0..at.1).contains(&(c.pc as usize)));
    let mut out = vec![];
    for a in std::mem::take(v) {
        let (mut here, mut ok) = (0, true);
        fn mark(e: &X, mine: &dyn Fn(&E) -> bool, k: u32, here: &mut usize, ok: &mut bool) -> X {
            let y = x(e.map(&mut |e| mark(e, mine, k, here, ok)));
            if !mine(e) { return y; }
            let E::Call(c) = &*y else { return y };
            if c.catch.is_some() { *ok = false; }
            *here += 1;
            x(E::Call(Rc::new(Call { catch: Some(k), ..(**c).clone() })))
        }
        let mut f = |e: &X| mark(e, &mine, k, &mut here, &mut ok);
        let a = match a {
            A::S(pc, s) => A::S(pc, s.map(&mut f)),
            A::Ret(pc, r) => A::Ret(pc, r.iter().map(&mut f).collect()),
            A::If(c, mut a, mut b) => { let c = f(&c); if !by_calls(&mut a, k, at, body, n) || !by_calls(&mut b, k, at, body, n) { return false; } A::If(c, a, b) }
            A::Block(l, mut a, mut b) => { if !by_calls(&mut a, k, at, body, n) || !by_calls(&mut b, k, at, body, n) { return false; } A::Block(l, a, b) }
            A::Loop(l, h, mut b) => {
                let mut any = false;
                if let [A::Loop(_, _, _)] = &map(&[A::Loop(l, h.clone(), vec![])], &mut |e| { any |= e.any(&mut |e| mine(e)); e.clone() })[..] { if any { return false; } }
                if !by_calls(&mut b, k, at, body, n) { return false; }
                A::Loop(l, h, b)
            }
            A::Select(e, arms, mut d) => {
                let e = f(&e);
                let mut to = vec![];
                for (t, mut b) in arms { if t.iter().any(|t| t.any(&mut |e| mine(e))) || !by_calls(&mut b, k, at, body, n) { return false; } to.push((t, b)); }
                if !by_calls(&mut d, k, at, body, n) { return false; }
                A::Select(e, to, d)
            }
            A::Enable(q, mut b) => { if !by_calls(&mut b, k, at, body, n) { return false; } A::Enable(q, b) }
            A::Scope(q, mut b) => { if !by_calls(&mut b, k, at, body, n) { return false; } A::Scope(q, b) }
            a => a,
        };
        if !ok { return false; }
        *n += here;
        for _ in 0..here { out.push(A::Catch(k, body.to_vec())); }
        out.push(a);
    }
    *v = out;
    true
}

/// Loop `h` gets the block `l` around what it repeats.
fn in_whole(v: &mut [A], h: usize, l: usize, there: &[A]) -> bool {
    v.iter_mut().any(|a| match a {
        A::Loop(k, _, b) if *k == h => { *b = vec![A::Block(l, std::mem::take(b), there.to_vec())]; true }
        a => inside_mut(a).into_iter().any(|b| in_whole(b, h, l, there)),
    })
}
/// LOOP is for the innermost loop: the next turn of a loop around that is a
/// jump to the end of its body.
fn outer_loops(v: &mut Vec<A>, inner: Option<usize>, to: &mut BTreeMap<usize, usize>, label: &mut usize) {
    for a in v {
        match a {
            A::Next(l) if inner != Some(*l) => {
                let k = *to.entry(*l).or_insert_with(|| { *label += 1; *label });
                *a = A::Goto(k);
            }
            A::If(_, a, b) | A::Block(_, a, b) => { outer_loops(a, inner, to, label); outer_loops(b, inner, to, label); }
            A::Loop(l, _, b) => {
                outer_loops(b, Some(*l), to, label);
                if let Some(k) = to.remove(l) { *b = vec![A::Block(k, std::mem::take(b), vec![])]; }
            }
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => outer_loops(b, inner, to, label),
            A::Select(_, arms, d) => { for k in arms { outer_loops(&mut k.1, inner, to, label); } outer_loops(d, inner, to, label); }
            _ => {}
        }
    }
}
fn tmps_in(e: &X, n: &mut BTreeMap<u32, u32>) { e.count(&mut |e| if let E::Tmp { id, .. } = e { *n.entry(*id).or_default() += 1; }); }

/// `t ← f[]; FOR i DECREASING IN [a..t]`, where the first value is fetched
/// after the limit.
fn firsts(v: &mut Vec<A>) {
    let mut i = 0;
    while i < v.len() {
        for b in inside_mut(&mut v[i]) { firsts(b); }
        if i > 0 {
            if let (A::S(_, S::Set(t, x)), A::Loop(_, Head::For { a, b, down: true, .. }, _)) = (&v[i - 1], &v[i]) {
                if let E::Tmp { id, .. } = &**t { if a == t && !b.acts() && uses(&v[i..], *id) == 1 {
                    let x = x.clone();
                    if let A::Loop(_, Head::For { a, .. }, _) = &mut v[i] { *a = x; }
                    v.remove(i - 1);
                    continue;
                } }
            }
        }
        i += 1;
    }
}
/// `IF (p.a ← x) = 0` for `t ← x; p.a ← t; IF t = 0`.
fn stored_first(v: &mut Vec<A>, n: &BTreeMap<u32, u32>) {
    let mut i = 0;
    while i < v.len() {
        for b in inside_mut(&mut v[i]) { stored_first(b, n); }
        if let [A::S(_, S::Set(t, y)), A::S(_, S::Set(d, k)), next, ..] = &v[i..] {
            if let (E::Tmp { id, .. }, E::Mem { .. } | E::Bits { .. }) = (&**t, &**d) {
                if k == t && n.get(id) == Some(&3) && !d.acts() && !matches!(&**y, E::Row { .. } | E::Cat(_) | E::Call(_)) {
                    let first = |e: &X| super::opt::set_first(e, t, y).and_then(|e| with_set(&e, t, d, y));
                    let new = match next {
                        A::If(c, a, b) => first(c).map(|c| A::If(c, a.clone(), b.clone())),
                        A::Select(c, arms, o) => first(c).map(|c| A::Select(c, arms.clone(), o.clone())),
                        A::S(pc, S::Set(q, e)) if matches!(&**q, E::Loc { .. } | E::Glo { .. }) => first(e).map(|e| A::S(*pc, S::Set(q.clone(), e))),
                        A::Ret(pc, r) if r.len() == 1 => first(&r[0]).map(|e| A::Ret(*pc, vec![e])),
                        _ => None,
                    };
                    if let Some(a) = new { v.splice(i..i + 3, [a]); continue; }
                }
            }
        }
        i += 1;
    }
}
/// `d ← y` for the `t ← y` in `e`.
fn with_set(e: &X, t: &X, d: &X, y: &X) -> Option<X> {
    let (from, to) = (E::Set(t.clone(), y.clone()), x(E::Set(d.clone(), y.clone())));
    fn put(e: &X, from: &E, to: &X) -> X { if **e == *from { to.clone() } else { x(e.map(&mut |k| put(k, from, to))) } }
    Some(put(e, &from, &to))
}
/// The lists of statements in a statement.
pub fn inside_mut(a: &mut A) -> Vec<&mut Vec<A>> {
    match a {
        A::If(_, a, b) | A::Block(_, a, b) => vec![a, b],
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => vec![b],
        A::Select(_, arms, d) => arms.iter_mut().map(|a| &mut a.1).chain(std::iter::once(d)).collect(),
        _ => vec![],
    }
}
/// FOR loops over long numbers. Their control variable has its value before
/// the first test: `i ← a; IF i > b THEN skip; DO ...; IF i >= b THEN EXIT;
/// i ← i + 1 ENDLOOP`, and the like for other ranges.
fn long_loops(v: &mut Vec<A>, after: Option<&A>) {
    let same = |a: &A, b: Option<&A>| match (a, b) { (A::Ret(_, p), Some(A::Ret(_, q))) => p == q, (a, Some(b)) => a == b, _ => false };
    // the range that a loop over `v` has, once `v` is set, and its first test if it has one
    let range = |v: &X, init: &X, l: &A| -> Option<(A, Option<(Op, X)>)> {
        let A::Loop(id, head, body) = l else { return None };
        let limit = |b: &X, body: &[A]| !b.acts() && !b.any(&mut |e| *e == **v) && !matches!(&**b, E::Loc { .. } if sets(body, b)) && !matches!(&**b, E::Tmp { .. } if sets(body, b));
        let made = |mut body: Vec<A>, b: &X, closed: bool, open: bool, down: bool| {
            if sets(&body, v) || count(&body, &A::Next(*id)) > 0 && !matches!(head, Head::While(_) | Head::Until(_)) { return None; }
            let cond = until_first(&mut body, *id);
            Some(A::Loop(*id, Head::For { v: v.clone(), a: init.clone(), b: b.clone(), closed, open, down, cond }, body))
        };
        let test = match head { Head::While(c) => Some(c.clone()), Head::Until(c) => Some(not(c)), _ => None };
        if let Some(c) = test {
            let E::Bin { op, a, b, .. } = &*c else { return None };
            // (a..b): `WHILE (i ← i + 1) < b`
            if let E::Set(d, n) = &**a {
                let (s, down) = step(n)?;
                if d != v || s != *v || *op != (if down { Op::Gt } else { Op::Lt }) || !limit(b, body) || count(body, &A::Next(*id)) > 0 { return None; }
                return Some((made(body.clone(), b, false, true, down)?, Some((if down { Op::Gt } else { Op::Lt }, b.clone()))));
            }
            // (a..b], and from the end down [a..b): `WHILE i < b DO i ← i + 1; ...`
            let (Some(A::S(_, S::Set(d, n))), true) = (body.first(), a == v) else { return None };
            let (s, down) = step(n)?;
            if d != v || s != *v || *op != (if down { Op::Gt } else { Op::Lt }) || !matches!(&**b, E::Tmp { .. } | E::KK(_)) || !limit(b, body) { return None; }
            return Some((made(body[1..].to_vec(), b, !down, !down, down)?, None));
        }
        if let (Head::Ever, [A::S(_, S::Set(d, n)), A::If(c, x, e), rest @ ..]) = (head, &body[..]) { if let E::Bin { op, a, b, .. } = &**c {
            if let Some((s, down)) = step(n) { if d == v && a == v && s == *v && is_exit(x, *id) && e.is_empty() && *op == (if down { Op::Le } else { Op::Ge }) && limit(b, body) && !sets(rest, v) {
                let l = A::Loop(*id, Head::For { v: v.clone(), a: init.clone(), b: b.clone(), closed: false, open: true, down, cond: None }, rest.to_vec());
                return Some((l, Some((if down { Op::Gt } else { Op::Lt }, b.clone()))));
            } }
        } }
        let (Head::Ever, [mid @ .., A::If(c, x, e), A::S(_, S::Set(d, n))]) = (head, &body[..]) else { return None };
        let (s, down) = step(n)?;
        let E::Bin { op, a, b, .. } = &**c else { return None };
        if !is_exit(x, *id) || !e.is_empty() || d != v || s != *v || a != v || *op != (if down { Op::Le } else { Op::Ge }) || !limit(b, body) { return None; }
        Some((made(mid.to_vec(), b, true, false, down)?, Some((if down { Op::Ge } else { Op::Le }, b.clone()))))
    };
    let mut i = 0;
    while i < v.len() {
        let next = if i + 1 < v.len() { None } else { after };
        let set = match &v[i] { A::S(_, S::Set(d, a)) if matches!(&**d, E::Loc { lvl: 0, n: 2, v: 1.., .. }) && !a.any(&mut |e| *e == **d) => Some((d.clone(), a.clone())), _ => None };
        if let Some((d, a)) = set {
            // (a constant that is in a temporary for the loop)
            let held = |l: &X, b: &X| i > 0 && matches!(&v[i - 1], A::S(_, S::Set(t, c)) if t == l && matches!(&**t, E::Tmp { .. }) && (c == b || matches!((konst(c), konst(b)), (Some(p), Some(q)) if p == q)));
            let turn = |c: &X, t: &Option<(Op, X)>| matches!((&**c, t), (E::Bin { op, a, b, .. }, Some((o, l))) if op == o && *a == d && (b == l || held(l, b)));
            let found = match v.get(i + 1) {
                Some(l @ A::Loop(..)) => range(&d, &a, l).filter(|r| r.1.is_none()).map(|r| (vec![r.0], 2)),
                Some(A::If(c, x, e)) if e.is_empty() && x.len() == 1 && matches!(x[0], A::Loop(..)) => range(&d, &a, &x[0]).filter(|r| turn(c, &r.1)).map(|r| (vec![r.0], 2)),
                Some(A::If(c, x, e)) if x.len() == 1 && !e.is_empty() && same(&x[0], e.get(1)) => range(&d, &a, &e[0]).filter(|r| turn(&not(c), &r.1)).map(|r| (std::iter::once(r.0).chain(e[1..].iter().cloned()).collect(), 2)),
                Some(A::If(c, x, e)) if x.len() == 1 && e.is_empty() => {
                    let to = v.get(i + 3).or(if i + 3 == v.len() { after } else { None });
                    if same(&x[0], to) { v.get(i + 2).and_then(|l| range(&d, &a, l)).filter(|r| turn(&not(c), &r.1)).map(|r| (vec![r.0], 3)) } else { None }
                }
                _ => None,
            };
            if let Some((new, n)) = found { v.splice(i..i + n, new); continue; }
        }
        match &mut v[i] {
            A::If(_, a, b) => { long_loops(a, next); long_loops(b, next); }
            A::Block(l, a, b) => { let w = A::Goto(*l); if b.is_empty() { long_loops(a, Some(&w)); } else { long_loops(a, next); long_loops(b, next); } }
            A::Loop(id, _, b) => { let w = A::Next(*id); long_loops(b, Some(&w)); }
            A::Enable(_, b) | A::Scope(_, b) => long_loops(b, next),
            A::Catch(_, b) => long_loops(b, None),
            A::Select(_, arms, d) => { for a in arms { long_loops(&mut a.1, next); } long_loops(d, next); }
            _ => {}
        }
        i += 1;
    }
}

/// `IF a <= b THEN FOR i IN [a..b]`: the test is the FOR's own.  `after` is
/// what coming out of the end of the statements does.
fn guards(v: &mut Vec<A>, after: Option<&A>) {
    let same = |a: &A, b: Option<&A>| match (a, b) { (A::Ret(_, p), Some(A::Ret(_, q))) => p == q, (a, Some(b)) => a == b, _ => false };
    let mut i = 0;
    while i < v.len() {
        let next = if i + 1 < v.len() { None } else { after };
        // whether a condition says the loop has a turn
        let own = |c: &X, l: &A| {
            let A::Loop(_, Head::For { a, b, closed, open, down, .. }, _) = l else { return false };
            let (lo, hi) = if *down { (b, a) } else { (a, b) };
            if *open { return !*closed && (matches!(&**c, E::Bin { op: Op::Lt, a, b, w: 1, .. } if a == lo && b == hi) || matches!(&**c, E::Bin { op: Op::Gt, a, b, w: 1, .. } if a == hi && b == lo)); }
            *closed && (matches!(&**c, E::Bin { op: Op::Le, a, b, w: 1, .. } if a == lo && b == hi) || matches!(&**c, E::Bin { op: Op::Ge, a, b, w: 1, .. } if a == hi && b == lo))
        };
        let open = matches!(&v[i], A::If(c, a, b) if b.is_empty() && a.len() == 1 && own(c, &a[0]));
        if open { if let A::If(_, a, _) = v.remove(i) { v.splice(i..i, a); } continue; }
        // `IF a > b THEN GO TO L ELSE {FOR i IN [a..b]; GO TO L}`
        let both = matches!(&v[i], A::If(c, a, b) if a.len() == 1 && !b.is_empty() && own(&not(c), &b[0]) && same(&a[0], b.get(1)));
        if both { if let A::If(_, _, b) = v.remove(i) { v.splice(i..i, b); } continue; }
        if i + 1 < v.len() {
            if let A::If(c, a, b) = &v[i] {
                let to = v.get(i + 2).or(if i + 2 == v.len() { after } else { None });
                if b.is_empty() && a.len() == 1 && own(&not(c), &v[i + 1]) && same(&a[0], to) { v.remove(i); continue; }
            }
        }
        match &mut v[i] {
            A::If(_, a, b) => { guards(a, next); guards(b, next); }
            A::Block(l, a, b) => { let w = A::Goto(*l); if b.is_empty() { guards(a, Some(&w)); } else { guards(a, next); guards(b, next); } }
            A::Loop(id, _, b) => { let w = A::Next(*id); guards(b, Some(&w)); }
            A::Enable(_, b) | A::Scope(_, b) => guards(b, next),
            A::Catch(_, b) => guards(b, None),
            A::Select(_, arms, d) => { for a in arms { guards(&mut a.1, next); } guards(d, next); }
            _ => {}
        }
        i += 1;
    }
}

/// `IF c THEN {a; b; RETURN}; ERROR` where the code has the ERROR between `a`
/// and `b`: `IF c THEN a ELSE ERROR; b; RETURN`.
fn between(v: &mut Vec<A>, all: &BTreeSet<usize>) {
    // where the code of `v` parts around that of `r`
    let parts = |v: &[A], r: &[A]| -> Option<usize> {
        if falls(v) || falls(r) || !r.iter().any(|a| matches!(a, A::S(..))) { return None; }
        let (lo, hi) = extent(&r.iter().filter(|a| matches!(a, A::S(..))).cloned().collect::<Vec<_>>())?;
        let own = |a: &A| if matches!(a, A::Ret(..)) { None } else { extent(std::slice::from_ref(a)) };
        let k = v.iter().position(|a| own(a).is_some_and(|s| s.0 > hi))?;
        let k = k - v[..k].iter().rev().take_while(|a| matches!(a, A::Catch(..))).count();
        (k > 0 && falls(&v[..k]) && v[..k].iter().all(|a| own(a).is_none_or(|s| s.1 < lo)) && v[k..].iter().all(|a| own(a).is_none_or(|s| s.0 > hi))).then_some(k)
            // (with nothing else there)
            .filter(|&k| { let (p, q) = (extent(&v[..k]).map_or(lo, |s| s.1), v[k..].iter().filter_map(own).map(|s| s.0).min().unwrap()); p < lo && all.range(p + 1..lo).next().is_none() && all.range(hi + 1..q).next().is_none() })
    };
    let mut i = 0;
    while i < v.len() {
        let rest = &v[i + 1..];
        let new = match &v[i] {
            A::If(c, a, b) if !b.is_empty() && rest.is_empty() => parts(a, b).map(|k| (c.clone(), a[..k].to_vec(), b.clone(), a[k..].to_vec())),
            A::If(c, a, b) if b.is_empty() => parts(a, rest).map(|k| (c.clone(), a[..k].to_vec(), rest.to_vec(), a[k..].to_vec())).or_else(|| parts(rest, a).map(|k| (not(c), rest[..k].to_vec(), a.clone(), rest[k..].to_vec()))),
            _ => None,
        };
        if let Some((c, a, b, rest)) = new { v.truncate(i); v.push(A::If(c, a, b)); v.extend(rest); }
        match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) => { between(a, all); between(b, all); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => between(b, all),
            A::Select(_, arms, d) => { for a in arms { between(&mut a.1, all); } between(d, all); }
            _ => {}
        }
        i += 1;
    }
}

/// What a condition looks at first; the same expression in its negation.
fn compared(c: &X) -> X {
    match &**c {
        E::Not(a) | E::AndIf(a, _) | E::OrIf(a, _) => compared(a),
        E::Bin { op, a, .. } if op.is_rel() => a.clone(),
        _ => c.clone(),
    }
}
/// `IF c THEN {...}; RETURN` where the code has a jump of its own for `IF NOT c`:
/// `IF NOT c THEN RETURN; ...; RETURN`.  So too for LOOP and EXIT, and with
/// GO TO where something else follows.
fn early(v: &mut Vec<A>, after: Option<&A>, tests: &[X], results: &BTreeSet<crate::mesac::symtab::SEIndex>, label: &mut usize) {
    let mut i = 0;
    while i < v.len() {
        let next = if i + 1 < v.len() { Some(v[i + 1].clone()) } else { after.cloned() };
        let away = next.as_ref().filter(|a| matches!(a, A::Ret(_, r) if r.iter().all(|e| matches!(&**e, E::Loc { lvl: 0, v, .. } if results.contains(v)))) || matches!(a, A::Next(_) | A::Exit(_)));
        if let A::If(c, a, b) = &v[i] {
            if b.is_empty() && !a.is_empty() && !matches!(a[..], [A::Ret(..) | A::Next(_) | A::Exit(_) | A::Goto(_)]) && { let k = compared(c); tests.iter().any(|t| std::rc::Rc::ptr_eq(t, &k)) } {
                let (c, a) = (not(c), a.clone());
                if let Some(to) = away {
                    v.splice(i..i + 1, std::iter::once(A::If(c, vec![to.clone()], vec![])).chain(a));
                    i += 1;
                    continue;
                }
                *label += 1;
                let rest = v.split_off(i + 1);
                let body = std::iter::once(A::If(c, vec![A::Goto(*label)], vec![])).chain(a).collect::<Vec<_>>();
                let out = falls(&body[1..]);
                v[i] = A::Block(*label, body, if out { vec![] } else { rest.clone() });
                if out { v.extend(rest); }
            }
        }
        let next = next.as_ref();
        match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) => { early(a, next, tests, results, label); early(b, next, tests, results, label); }
            A::Loop(id, _, b) => { let w = A::Next(*id); early(b, Some(&w), tests, results, label); }
            A::Enable(_, b) | A::Scope(_, b) => early(b, next, tests, results, label),
            A::Catch(_, b) => early(b, None, tests, results, label),
            A::Select(_, arms, d) => { for a in arms { early(&mut a.1, next, tests, results, label); } early(d, next, tests, results, label); }
            _ => {}
        }
        i += 1;
    }
}

/// `BEGIN {a; GO TO end; EXITS l => NULL}; b; EXITS end => NULL END`:
/// `BEGIN a; EXITS l => b END`.
fn exits(v: &mut Vec<A>, label: &mut usize) {
    let mut i = 0;
    while i < v.len() {
        if let A::Block(m, b, x) = &mut v[i] {
            let end = A::Goto(*m);
            if x.is_empty() && under(b, &end, label) && count(b, &end) == 0 {
                let b = std::mem::take(b);
                v.splice(i..=i, b);
                continue;
            }
        }
        super::ways::each_list(&mut v[i], &mut |v| exits(v, label));
        i += 1;
    }
}
/// The same for `v`, which goes on to where `end` goes.
fn under(v: &mut Vec<A>, end: &A, label: &mut usize) -> bool {
    let at = v.iter().position(|a| match a {
        A::Block(_, b, x) => x.is_empty() && !falls(b) && tail_goes(b, end),
        A::Enable(_, b) => tail_goes(b, end) && if falls(&b[1..]) { matches!(b.last(), Some(A::Block(_, b, x)) if x.is_empty() && !falls(b)) } else { matches!(b.first(), Some(A::Catch(_, c)) if count(c, &A::Continue) > 0) },
        _ => false,
    });
    let Some(i) = at.filter(|&i| i + 1 < v.len() && v[i + 1] != *end) else { return false };
    let mut rest = v.split_off(i + 1);
    untail(&mut rest, end);
    under(&mut rest, end, label);
    let (l, mut b) = match v.pop().unwrap() {
        A::Block(l, b, _) => (l, b),
        // (what goes to the end of the ENABLE goes to after it)
        A::Enable(k, mut b) if falls(&b[1..]) => {
            let Some(A::Block(l, more, _)) = b.pop() else { unreachable!() };
            b.extend(more);
            if let Some(A::Catch(_, c)) = b.first_mut() { turn(c, &A::Continue, &A::Goto(l)); }
            (l, vec![A::Enable(k, b)])
        }
        A::Enable(k, mut b) => {
            *label += 1;
            if let Some(A::Catch(_, c)) = b.first_mut() { turn(c, &A::Continue, &A::Goto(*label)); }
            (*label, vec![A::Enable(k, b)])
        }
        _ => unreachable!(),
    };
    if !under(&mut b, end, label) { untail(&mut b, end); }
    unnest(&mut b);
    v.push(A::Block(l, b, rest));
    true
}
/// Whether a way through these ends with `end`.
fn tail_goes(v: &[A], end: &A) -> bool {
    match v.last() {
        Some(a) if a == end => true,
        Some(A::If(_, a, b) | A::Block(_, a, b)) => tail_goes(a, end) || tail_goes(b, end),
        Some(A::Enable(_, b) | A::Scope(_, b)) => tail_goes(b, end),
        Some(A::Select(_, arms, d)) => arms.iter().any(|a| tail_goes(&a.1, end)) || tail_goes(d, end),
        _ => false,
    }
}
/// `IF c THEN GO TO l ELSE b` at the end: `IF c THEN GO TO l; b`.
fn unnest(v: &mut Vec<A>) {
    match v.last_mut() {
        Some(A::If(_, a, b)) if !b.is_empty() && matches!(a[..], [A::Goto(_)]) => { let b = std::mem::take(b); v.extend(b); unnest(v); }
        Some(A::If(_, a, b) | A::Block(_, a, b)) => { unnest(a); unnest(b); }
        Some(A::Enable(_, b) | A::Scope(_, b)) => unnest(b),
        _ => {}
    }
}
fn untail(v: &mut Vec<A>, end: &A) {
    if v.last() == Some(end) { v.pop(); return; }
    match v.last_mut() {
        Some(A::If(_, a, b) | A::Block(_, a, b)) => { untail(a, end); untail(b, end); }
        Some(A::Enable(_, b) | A::Scope(_, b)) => untail(b, end),
        Some(A::Select(_, arms, d)) => { for a in arms { untail(&mut a.1, end); } untail(d, end); }
        _ => {}
    }
}

/// A RETURN that ends an ENABLE and that its range doesn't cover goes after it.
fn outside_enable(v: &mut Vec<A>, past: &dyn Fn(u32, usize) -> bool, results: &BTreeSet<crate::mesac::symtab::SEIndex>, label: &mut usize) {
    let mut i = 0;
    while i < v.len() {
        super::ways::each_list(&mut v[i], &mut |v| outside_enable(v, past, results, label));
        if let A::Enable(k, b) = &mut v[i] {
            if b.len() > 2 && matches!(b.last(), Some(A::Ret(pc, r)) if r.iter().all(|e| matches!(&**e, E::Loc { lvl: 0, v, .. } if results.contains(v))) && past(*k, *pc)) {
                let go_on = matches!(b.first(), Some(A::Catch(_, c)) if count(c, &A::Continue) > 0);
                if go_on && i + 1 == v.len() { i += 1; continue; }
                let A::Enable(_, b) = &mut v[i] else { unreachable!() };
                let r = b.pop().unwrap();
                if go_on {
                    // CONTINUE goes to what follows, which is an exit then
                    *label += 1;
                    if let Some(A::Catch(_, c)) = b.first_mut() { turn(c, &A::Continue, &A::Goto(*label)); }
                    let rest = v.split_off(i + 1);
                    let e = v.pop().unwrap();
                    v.push(A::Block(*label, vec![e, r], rest));
                    return;
                }
                v.insert(i + 1, r);
                i += 1;
            }
        }
        i += 1;
    }
}

/// Without the RETURNs `on` says at the end of an ENABLE that a procedure
/// ends with, whose jump is not in its range.
fn trim(v: &mut Vec<A>, on: &dyn Fn(&A) -> bool) {
    if v.len() > 1 && v.last().is_some_and(on) { v.pop(); return; }
    if let Some(A::If(_, a, b)) = v.last_mut() { trim(a, on); trim(b, on); }
}

/// `IF c THEN {a; RETURN}; b` at a procedure's end: `IF c THEN a ELSE b`.
fn ends(v: &mut Vec<A>, end: bool, results: &BTreeSet<crate::mesac::symtab::SEIndex>, past: &dyn Fn(u32, usize) -> bool) {
    let bare = |a: &A| matches!(a, A::Ret(_, r) if r.iter().all(|e| matches!(&**e, E::Loc { lvl: 0, v, .. } if results.contains(v))));
    if end && matches!(&v[..], [.., A::Enable(..), r] if bare(r)) { v.pop(); }
    let mut i = 0;
    while i < v.len() {
        let last = end && (i + 1 == v.len() || i + 2 == v.len() && bare(&v[i + 1]));
        if end && i + 1 < v.len() && (falls(v) || v.last().is_some_and(bare)) {
            let rest = v[i + 1..].to_vec();
            let more = rest.len() > 1 || !bare(&rest[0]);
            if let A::If(_, a, b) = &mut v[i] {
                if b.is_empty() && a.len() > 1 && a.last().is_some_and(bare) { a.pop(); if more { *b = rest; v.truncate(i + 1); } }
            }
        }
        let last = last || i + 1 == v.len();
        match &mut v[i] {
            A::If(_, a, b) => { ends(a, last && end, results, past); ends(b, last && end, results, past); }
            A::Enable(k, b) if last && end => { let k = *k; trim(b, &|a| matches!(a, A::Ret(pc, _) if bare(a) && past(k, *pc))); }
            A::Block(_, b, h) if last && end && h.is_empty() => if let Some(A::Enable(k, b)) = b.last_mut() { let k = *k; trim(b, &|a| matches!(a, A::Ret(pc, _) if bare(a) && past(k, *pc))); },
            A::Scope(_, b) => ends(b, last && end, results, past),
            A::Block(_, b, h) if last && end && !h.is_empty() => {
                if b.len() > 1 && b.last().is_some_and(bare) { b.pop(); }
                if let Some(A::Enable(k, b)) = b.last_mut() { let k = *k; trim(b, &|a| matches!(a, A::Ret(pc, _) if bare(a) && past(k, *pc))); }
                ends(h, true, results, past);
            }
            A::Select(_, arms, d) => { for a in arms { ends(&mut a.1, last && end, results, past); } ends(d, last && end, results, past); }
            _ => {}
        }
        i += 1;
    }
}

/// `t ← n; FOR i IN [0..t)`: the limit goes in its place, and a control
/// variable that nothing looks at goes away.  `n` has the uses of each temporary.
fn limits(v: &mut Vec<A>, n: &BTreeMap<u32, u32>) {
    let mut i = 0;
    while i < v.len() {
        // the loop can start a block
        fn first(a: &mut A) -> Option<&mut Head> { match a { A::Block(_, b, _) => first(b.first_mut()?), A::Loop(_, h, _) => Some(h), _ => None } }
        let head = if let [.., A::S(_, S::Set(t, e)), l] = &mut v[..=i] { first(l).map(|h| (t, e, h)) } else { None };
        if let Some((t, e, Head::For { a, b, .. })) = head {
            if let E::Tmp { id, .. } = &**t { if b == t && n.get(id) == Some(&2) && !a.acts() { *b = e.clone(); v.remove(i - 1); i -= 1; } else if a == t && n.get(id) == Some(&2) && matches!(&**b, E::K(_)) { *a = e.clone(); v.remove(i - 1); i -= 1; } }
        }
        match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) => { limits(a, n); limits(b, n); }
            A::Loop(_, h, b) => {
                if let Head::For { v, .. } = h { if matches!(&**v, E::Tmp { id, .. } if n.get(id) == Some(&1)) { *v = x(E::K(0)); } }
                limits(b, n);
            }
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => limits(b, n),
            A::Select(_, arms, d) => { for a in arms { limits(&mut a.1, n); } limits(d, n); }
            _ => {}
        }
        i += 1;
    }
}

/// A catch phrase that goes on with the next turn of a loop around it.
fn turns(v: &mut [A], around: &mut Vec<usize>, header: &[bool]) {
    for a in v { match a {
        A::Catch(_, b) => for h in around.iter() { swap(b, &A::Goto(*h), &A::Next(*h), true); },
        A::Loop(id, _, b) => { around.push(*id); turns(b, around, header); around.pop(); }
        A::If(_, a, b) | A::Block(_, a, b) => { turns(a, around, header); turns(b, around, header); }
        A::Enable(_, b) | A::Scope(_, b) => turns(b, around, header),
        A::Select(_, arms, d) => { for a in arms { turns(&mut a.1, around, header); } turns(d, around, header); }
        _ => {}
    } }
}
/// Do something to the body of loop `h`.
fn in_loop(v: &mut Vec<A>, h: usize, f: &mut dyn FnMut(&mut Vec<A>)) -> bool {
    for a in v { match a {
        A::Loop(id, _, b) if *id == h => { f(b); return true; }
        A::If(_, a, b) | A::Block(_, a, b) => if in_loop(a, h, f) || in_loop(b, h, f) { return true; },
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => if in_loop(b, h, f) { return true; },
        A::Select(_, arms, d) => { if arms.iter_mut().any(|a| in_loop(&mut a.1, h, f)) || in_loop(d, h, f) { return true; } }
        _ => {}
    } }
    false
}
/// Whether the loop has another way out than `k`.
fn later_exit(b: &[Block], set: &BTreeSet<usize>, k: usize) -> bool { set.iter().any(|&q| b[q].t.succs().iter().any(|t| !set.contains(t) && *t != k)) }

/// Whether block k is in the code between the start of loop h and its end.
fn stands_in(b: &[Block], h: usize, k: usize) -> bool { b[h].pc < b[k].pc && b[k].pc <= b[k].end && b[k].end < b[h].back }

impl Ctx<'_> {
    fn node(&self, k: usize) -> Vec<A> {
        // the exits of a loop go around it
        let (inner, outer): (Vec<usize>, Vec<usize>) = if self.header[k] { let l = self.in_loop(k); self.follow[k].iter().partition(|&&t| l.contains(&t) || stands_in(self.b, k, t) && !self.after[t]) } else { (self.follow[k].clone(), vec![]) };
        let mut v = self.code(k);
        for f in inner { v = vec![A::Block(f, v, self.node(f))]; }
        if self.header[k] {
            v = vec![A::Loop(k, Head::Ever, v)];
            for f in outer { v = vec![A::Block(f, v, self.node(f))]; }
        }
        v
    }
    fn in_loop(&self, h: usize) -> BTreeSet<usize> {
        let pr = preds(self.b);
        let mut set = BTreeSet::from([h]);
        let mut st: Vec<usize> = pr[h].iter().copied().filter(|&q| self.pos[q] >= self.pos[h]).collect();
        while let Some(q) = st.pop() { if set.insert(q) { st.extend(pr[q].iter().copied()); } }
        set
    }
    fn code(&self, k: usize) -> Vec<A> {
        let b = &self.b[k];
        let mut v: Vec<A> = vec![];
        for (pc, s) in &b.s {
            for e in s.exprs() { self.catch(e, &mut v); }
            if let S::Wait(_, Some(k)) = s { v.push(A::Catch(*k, self.extra.catches.get(k).cloned().unwrap_or_default())); }
            each_way(A::S(*pc, s.clone()), &mut v);
        }
        for e in b.t.exprs() { self.catch(e, &mut v); }
        match &b.t {
            T::Jump(t) => v.extend(self.go(k, *t)),
            T::If(c, a, d) if b.way != Way::Unknown && !self.header[k] && self.goes(k, *a) != self.goes(k, *d) && self.apart(k, *a, *d) && !kept(c) && !signal(c) && picks(c).is_none() && picks(&not(c)).is_none() => {
                let (c, away, on) = if self.goes(k, *a) { (c.clone(), *a, *d) } else { (not(c), *d, *a) };
                if b.way == Way::Leaves { self.early.borrow_mut().push(compared(&c)); v.push(A::If(self.test(k, c), self.go(k, away), vec![])); v.extend(self.go(k, on)); } else { v.push(A::If(self.test(k, not(&c)), self.go(k, on), vec![])); v.extend(self.go(k, away)); }
            }
            // the part after THEN comes first in the code
            T::If(c, a, d) if self.b[*d].pc < self.b[*a].pc && ![a, d].iter().any(|&&t| self.label[t] || self.header[t] && self.pos[t] <= self.pos[k]) => v.push(A::If(self.test(k, not(c)), self.go(k, *d), self.go(k, *a))),
            T::If(c, a, d) => v.push(A::If(self.test(k, c.clone()), self.go(k, *a), self.go(k, *d))),
            T::Switch(e, ts, d) => {
                let (e, low) = from_low(e);
                self.test(k, e.clone());
                let mut arms: Vec<(usize, Vec<X>)> = vec![];
                // (the table goes from the least value named to the greatest: an
                // end of it that goes where ENDCASE does has an arm all the same)
                // (and enough others that a table is worth it)
                let named = |i: usize| ts[i] != *d || i == 0 || i + 1 == ts.len();
                let mut short = ((ts.len() + 5) / 3 + 1).saturating_sub((0..ts.len()).filter(|&i| named(i)).count());
                // (what they do not go on to is what follows the SELECT, if
                // the others leave)
                if !(self.label[*d] || self.header[*d]) && (ts[0] == *d || ts[ts.len() - 1] == *d || short > 0) {
                    let empty: Vec<usize> = (0..ts.len()).filter(|&i| ts[i] == *d && (named(i) || short > 0 && { short -= 1; true })).collect();
                    let mut arms: Vec<(usize, Vec<X>)> = vec![];
                    for (i, &t) in ts.iter().enumerate() { if t != *d || empty.contains(&i) { let kx = x(E::K(low.wrapping_add(i as u16))); match arms.iter_mut().find(|a| a.0 == t) { Some(a) => a.1.push(kx), None => arms.push((t, vec![kx])) } } }
                    let arms: Vec<(Vec<X>, Vec<A>)> = arms.into_iter().map(|(t, ks)| (ks, if t == *d { vec![] } else { self.go(k, t) })).collect();
                    let rest = self.go(k, *d);
                    if arms.iter().all(|a| a.1.is_empty() || !falls(&a.1) && !matches!(a.1.last(), Some(g @ A::Goto(_)) if count(&rest, g) > 0)) {
                        v.push(A::Select(e.clone(), arms, vec![]));
                        v.extend(rest);
                        return v;
                    }
                    short = 0;
                }
                for (i, &t) in ts.iter().enumerate() {
                    if t == *d { if !(self.label[*d] || self.header[*d] && self.pos[*d] <= self.pos[k]) { continue; } if !named(i) { if short == 0 { continue; } short -= 1; } }
                    let kx = x(E::K(low.wrapping_add(i as u16))); match arms.iter_mut().find(|a| a.0 == t) { Some(a) => a.1.push(kx), None => arms.push((t, vec![kx])) }
                }
                // the arms stand in the code as they do in the source
                // (one that only leaves has no code of its own there)
                let (away, mut own): (Vec<_>, Vec<_>) = arms.into_iter().partition(|a| self.label[a.0] || self.b[a.0].s.is_empty() && matches!(self.b[a.0].t, T::Ret(_) | T::Jump(_)));
                own.sort_by_key(|a| self.b[a.0].pc);
                let first = |a: &(usize, Vec<X>)| if let E::K(k) = &*a.1[0] { *k } else { 0 };
                for a in away { let i = own.iter().position(|o| first(o) > first(&a)).unwrap_or(own.len()); own.insert(i, a); }
                let arms = own;
                v.push(A::Select(e.clone(), arms.into_iter().map(|(t, ks)| (ks, self.go(k, t))).collect(), self.go(k, *d)));
            }
            T::Ret(r) => each_way(A::Ret(b.pc, r.clone()), &mut v),
            T::Never => v.push(A::Never),
            T::Reject => v.push(A::Reject),
            T::Resume(r) => v.push(A::Resume(r.clone())),
            T::Leave { pc, lvl } => v.push(A::Leave(*pc, *lvl)),
        }
        v
    }
    /// Condition `c` of what block k ends with.
    fn test(&self, k: usize, c: X) -> X { self.tests.borrow_mut().push((c.clone(), self.b[k].end)); c }
    /// Whether the way that isn't a jump away comes first in the code, and is
    /// not a loop whose test this is.
    fn apart(&self, k: usize, a: usize, d: usize) -> bool {
        let (away, on) = if self.goes(k, a) { (a, d) } else { (d, a) };
        let b = self.b;
        let into = self.header[on] || matches!(b[on].t, T::Jump(t) if self.header[t] && self.pos[t] > self.pos[on]);
        // (nor another test of the same value)
        let more = matches!(&b[on].t, T::If(c, ..) | T::Switch(c, ..) if b[on].s.is_empty() && (kept(c) || c.any(&mut |e| matches!(e, E::Bin { num: Num::Again, .. }))));
        !into && !more && (b[k].way == Way::Leaves || b[on].pc < b[away].pc || b[away].pc < b[k].pc)
    }
    /// Whether going to `t` is a jump away: out of a block, on in the loop.
    fn goes(&self, from: usize, t: usize) -> bool {
        if self.header[t] && self.pos[t] <= self.pos[from] { return true; }
        // (the compiler makes one of several RETURNs of the same value, and
        // tests that go to it no longer tell)
        match &self.b[t].t { T::Ret(v) if self.b[t].s.len() < 3 => v.iter().all(|e| matches!(&**e, E::Loc { lvl: 0, v, .. } if self.extra.results.contains(v))) && self.label[t] || v.is_empty() && self.b[t].s.is_empty(), _ => self.label[t] }
    }
    fn catch(&self, e: &X, v: &mut Vec<A>) {
        e.count(&mut |e| if let E::Call(c) = e { if let Some(k) = c.catch { v.push(A::Catch(k, self.extra.catches.get(&k).cloned().unwrap_or_default())); } });
    }
    fn go(&self, from: usize, t: usize) -> Vec<A> {
        if self.header[t] && self.pos[t] <= self.pos[from] { return vec![A::Next(t)]; }
        if self.label[t] { return vec![A::Goto(t)]; }
        self.node(t)
    }
}

// ---------------------------------------------------------- tidying

/// Whether a test is of which signal a catch phrase has.
/// A statement with an IF in it that tests what an earlier test left on the
/// stack: the end that the compiler has made one of several arms of a SELECT.
fn each_way(a: A, v: &mut Vec<A>) {
    fn find(e: &X) -> Option<X> {
        match &**e {
            E::Cond { c, a, b, .. } if kept(c) && a.words() > 0 && b.words() > 0 => Some(e.clone()),
            E::Cond { .. } | E::Case { .. } | E::AndIf(..) | E::OrIf(..) => None,
            _ => e.kids().into_iter().find_map(find),
        }
    }
    fn put(e: &X, old: &X, new: &X) -> X { if Rc::ptr_eq(e, old) { new.clone() } else { x(e.map(&mut |e| put(e, old, new))) } }
    let es: Vec<X> = match &a { A::S(_, s) => s.exprs().into_iter().cloned().collect(), A::Ret(_, r) => r.clone(), _ => vec![] };
    let plain = !es.iter().any(|e| e.any(&mut |e| matches!(e, E::Call(c) if c.catch.is_some())));
    let Some(k) = es.iter().find_map(find).filter(|_| plain) else { v.push(a); return };
    let E::Cond { c, a: yes, b: no, .. } = &*k else { unreachable!() };
    let with = |new: &X| { let mut o = vec![]; each_way(match &a { A::S(pc, s) => A::S(*pc, s.map(&mut |e| put(e, &k, new))), A::Ret(pc, r) => A::Ret(*pc, r.iter().map(|e| put(e, &k, new)).collect()), _ => unreachable!() }, &mut o); o };
    v.push(A::If(c.clone(), with(yes), with(no)));
}

fn signal(c: &X) -> bool { c.any(&mut |e| matches!(e, E::Loc { lvl: 0, wd: 1, n: 2, v: 0 })) }

/// Whether control can come out of the end of these statements.
pub fn falls(v: &[A]) -> bool {
    match v.last() {
        None => true,
        Some(A::Goto(_) | A::Exit(_) | A::Next(_) | A::Ret(..) | A::Never | A::Reject | A::Resume(_) | A::Leave(..) | A::Continue | A::Retry) => false,
        Some(A::If(_, a, b)) => falls(a) || falls(b),
        Some(A::Select(_, arms, d)) => arms.iter().any(|a| falls(&a.1)) || falls(d),
        Some(A::Block(l, b, h)) => falls(b) || falls(h) && count(b, &A::Goto(*l)) > 0,
        Some(A::Loop(id, h, b)) => !matches!(h, Head::Ever) || count(b, &A::Exit(*id)) > 0,
        Some(A::Enable(_, b)) => falls(b) || matches!(b.first(), Some(A::Catch(_, c)) if count(c, &A::Continue) > 0),
        Some(A::Scope(_, b)) => falls(b),
        Some(A::S(_, S::Do(e))) => !matches!(&**e, E::Call(c) if matches!(c.to, Callee::Sys(0o42..=0o47))),
        Some(A::S(..) | A::Catch(..)) => true,
    }
}

pub fn count(v: &[A], w: &A) -> usize {
    v.iter().map(|a| if a == w { 1 } else { match a {
        A::If(_, a, b) | A::Block(_, a, b) => count(a, w) + count(b, w),
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => count(b, w),
        A::Select(_, arms, d) => arms.iter().map(|a| count(&a.1, w)).sum::<usize>() + count(d, w),
        _ => 0,
    } }).sum()
}

/// Replace `w` by `to` where it ends the statements.
fn tail(v: &mut Vec<A>, w: &A, to: &[A]) {
    if v.last() == Some(w) { v.pop(); if to.is_empty() { tail(v, w, to); } else { v.extend_from_slice(to); } return; }
    // `IF c THEN {...; GO TO w}; rest`
    if let Some(i) = v.iter().position(|a| matches!(a, A::If(_, a, b) if b.is_empty() && a.last() == Some(w))) {
        if i + 1 < v.len() {
            let mut rest = v.split_off(i + 1);
            tail(&mut rest, w, to);
            let Some(A::If(_, a, b)) = v.last_mut() else { unreachable!() };
            a.pop();
            a.extend_from_slice(to);
            *b = rest;
            return;
        }
    }
    match v.last_mut() {
        Some(A::If(_, a, b)) => { tail(a, w, to); tail(b, w, to); }
        Some(A::Block(_, a, b)) => { tail(a, w, to); tail(b, w, to); }
        Some(A::Select(_, arms, d)) => { for a in arms { tail(&mut a.1, w, to); } tail(d, w, to); }
        Some(A::Enable(_, b) | A::Scope(_, b)) => tail(b, w, to),
        // the way out of a loop is EXIT
        Some(A::Loop(id, _, b)) if to.is_empty() => { let ex = A::Exit(*id); swap(b, w, &ex, false); }
        _ => {}
    }
}

/// GO TOs to after the last statement, in its catch phrases, are CONTINUEs.
fn conts(v: &mut Vec<A>, w: &A) {
    if v.last() == Some(w) && v.len() > 1 { let g = v.pop().unwrap(); conts(v, w); v.push(g); return; }
    match v.last_mut() {
        Some(A::S(..)) => { let n = v.len(); let k = v[..n - 1].iter().rev().take_while(|a| matches!(a, A::Catch(..))).count(); for a in &mut v[n - 1 - k..n - 1] { if let A::Catch(_, b) = a { goes_on(b, w); } } }
        Some(A::If(_, a, b) | A::Block(_, a, b)) => { conts(a, w); conts(b, w); }
        Some(A::Select(_, arms, d)) => { for a in arms { conts(&mut a.1, w); } conts(d, w); }
        Some(A::Enable(_, b)) => { conts(b, w); if let Some(A::Catch(_, c)) = b.first_mut() { goes_on(c, w); } }
        Some(A::Scope(_, b)) => conts(b, w),
        _ => {}
    }
}
/// The GO TOs in a catch phrase, but not in others inside it, as CONTINUEs.
fn goes_on(v: &mut [A], w: &A) { turn(v, w, &A::Continue); }
fn turn(v: &mut [A], w: &A, to: &A) {
    for a in v {
        if a == w { *a = to.clone(); continue; }
        match a {
            A::If(_, a, b) | A::Block(_, a, b) => { turn(a, w, to); turn(b, w, to); }
            A::Loop(_, _, b) | A::Scope(_, b) => turn(b, w, to),
            A::Select(_, arms, d) => { for a in arms { turn(&mut a.1, w, to); } turn(d, w, to); }
            _ => {}
        }
    }
}
/// Whether a catch phrase in these goes to `w`.
fn thrown(v: &[A], w: &A) -> bool {
    v.iter().any(|a| match a {
        A::Catch(_, b) => count(b, w) > 0,
        A::If(_, a, b) | A::Block(_, a, b) => thrown(a, w) || thrown(b, w),
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => thrown(b, w),
        A::Select(_, arms, d) => arms.iter().any(|a| thrown(&a.1, w)) || thrown(d, w),
        _ => false,
    })
}
/// A RETURN whose values can be written more than once.
fn plain(a: &A) -> bool { matches!(a, A::Ret(_, v) if v.iter().all(|e| matches!(&**e, E::K(_) | E::KK(_) | E::Loc { .. } | E::Tmp { .. } | E::Glo { .. }))) }

/// The first and last places in the code of these statements.
fn extent(v: &[A]) -> Option<(usize, usize)> {
    v.iter().map(span).filter(|s| s.0 != usize::MAX).reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)))
}
fn before(a: &[A], b: &[A]) -> bool { matches!((extent(a), extent(b)), (Some(a), Some(b)) if a.0 < b.0) }
/// Whether `h` lies in the code between the parts of `body`.
fn among(h: &[A], body: &[A]) -> bool { matches!((extent(h), extent(body)), (Some(h), Some(b)) if b.0 <= h.0 && h.0 < b.1) }
/// Put `h` where the one `w` is, unless that is in a loop whose EXITs `h` can't have.
fn splice(v: &mut Vec<A>, w: &A, h: &[A], inner: bool) -> bool {
    if let Some(i) = v.iter().position(|a| a == w) {
        if inner && leaves(h) { return false; }
        v.splice(i..=i, h.iter().cloned());
        return true;
    }
    v.iter_mut().any(|a| match a {
        A::If(_, a, b) | A::Block(_, a, b) => splice(a, w, h, inner) || splice(b, w, h, inner),
        A::Loop(_, _, b) => splice(b, w, h, true),
        A::Scope(_, b) => splice(b, w, h, inner),
        A::Select(_, arms, d) => arms.iter_mut().any(|a| splice(&mut a.1, w, h, inner)) || splice(d, w, h, inner),
        _ => false,
    })
}
/// EXITs and LOOPs of loops around these statements.
fn leaves(v: &[A]) -> bool {
    fn go(v: &[A], within: &mut Vec<usize>) -> bool {
        v.iter().any(|a| match a {
            A::Exit(k) | A::Next(k) => !within.contains(k),
            A::Loop(k, _, b) => { within.push(*k); let r = go(b, within); within.pop(); r }
            A::If(_, a, b) | A::Block(_, a, b) => go(a, within) || go(b, within),
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => go(b, within),
            A::Select(_, arms, d) => arms.iter().any(|a| go(&a.1, within)) || go(d, within),
            _ => false,
        })
    }
    go(v, &mut vec![])
}

/// How often each label outside is gone to (not from inner loops).
fn gotos(v: &[A], m: &mut BTreeMap<usize, usize>, top: bool) {
    let _ = top;
    for a in v { match a {
        A::Goto(l) => *m.entry(*l).or_insert(0) += 1,
        A::If(_, a, b) => { gotos(a, m, false); gotos(b, m, false); }
        A::Block(l, a, b) => { let old = m.get(l).copied(); gotos(a, m, false); match old { Some(o) => { m.insert(*l, o); } None => { m.remove(l); } } gotos(b, m, false); }
        A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => gotos(b, m, false),
        A::Select(_, arms, d) => { for a in arms { gotos(&a.1, m, false); } gotos(d, m, false); }
        _ => {}
    } }
}
fn calls(a: &A, lo: usize, hi: usize) -> bool {
    let mut n = false;
    let one = std::slice::from_ref(a);
    each(one, &mut |e| n |= e.any(&mut |e| matches!(e, E::Call(c) if !(c.pc == 0 && matches!(c.to, Callee::Inline(_))) && ((c.pc as usize) < lo || c.pc as usize >= hi))));
    n
}

/// Replace `w` by `to`, but not inside inner loops.
fn swap(v: &mut [A], w: &A, to: &A, deep: bool) {
    for a in v {
        if a == w { *a = to.clone(); continue; }
        match a {
            A::If(_, a, b) | A::Block(_, a, b) => { swap(a, w, to, deep); swap(b, w, to, deep); }
            A::Loop(_, _, b) if deep => swap(b, w, to, deep),
            A::Select(_, arms, d) => { for a in arms { swap(&mut a.1, w, to, deep); } swap(d, w, to, deep); }
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => swap(b, w, to, deep),
            _ => {}
        }
    }
}

/// GO TO `to` in place of every RETURN; whether there were any.
pub fn no_returns(v: &mut [A], to: usize) -> bool {
    let mut any = false;
    for a in v {
        match a {
            A::Ret(..) => { *a = A::Goto(to); any = true; }
            A::If(_, a, b) | A::Block(_, a, b) => { any |= no_returns(a, to); any |= no_returns(b, to); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => any |= no_returns(b, to),
            A::Select(_, arms, d) => { for a in arms { any |= no_returns(&mut a.1, to); } any |= no_returns(d, to); }
            _ => {}
        }
    }
    any
}

fn short(v: &[A]) -> bool { v.len() == 1 && matches!(v[0], A::Goto(_) | A::Exit(_) | A::Next(_) | A::Ret(..) | A::Never | A::Reject) }

/// Jumps, which are where the test is.
fn brief(v: &[A]) -> bool { short(v) && !matches!(&v[0], A::Ret(_, r) if !r.is_empty()) }
fn size(v: &[A]) -> usize { v.iter().map(|a| 1 + match a { A::If(_, a, b) | A::Block(_, a, b) => size(a) + size(b), A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => size(b), A::Select(_, arms, d) => arms.iter().map(|a| size(&a.1)).sum::<usize>() + size(d), _ => 0 }).sum() }

/// The next free label, and the pcs of each loop's code.
struct Seen { label: usize, spans: BTreeMap<usize, (usize, usize)> }
impl Seen {
    /// Whether the code of `h` is among that of the loop.
    fn has(&self, id: usize, h: &[A]) -> bool { matches!((extent(h), self.spans.get(&id)), (Some(h), Some(l)) if l.0 <= h.0 && h.0 <= l.1) }
    /// Whether all of `h` is among the code of the loop; a RETURN at its end may be shared.
    fn holds(&self, id: usize, h: &[A]) -> bool {
        let h: Vec<A> = h.iter().filter(|a| !matches!(a, A::Ret(..))).cloned().collect();
        matches!((extent(&h), self.spans.get(&id)), (Some(h), Some(l)) if l.0 <= h.0 && h.1 <= l.1)
    }
    /// Whether a loop around the jump `w` has `h` in its code.
    fn encloses(&self, v: &[A], w: &A, h: &[A]) -> bool {
        v.iter().any(|a| match a {
            A::Loop(id, _, b) => count(b, w) > 0 && self.has(*id, h) || self.encloses(b, w, h),
            A::If(_, a, b) | A::Block(_, a, b) => self.encloses(a, w, h) || self.encloses(b, w, h),
            A::Enable(_, b) | A::Scope(_, b) => self.encloses(b, w, h),
            A::Select(_, arms, d) => arms.iter().any(|a| self.encloses(&a.1, w, h)) || self.encloses(d, w, h),
            _ => false,
        })
    }
}

fn tidy(v: Vec<A>, fresh: &mut Seen) -> Vec<A> {
    let mut out: Vec<A> = vec![];
    let mut v = chain(v);
    // `{... GO TO L ... EXITS L => NULL}; RETURN[x]`
    for i in 1..v.len() {
        if !plain(&v[i]) { continue; }
        let r = v[i].clone();
        if let A::Block(l, b, h) = &mut v[i - 1] { let w = A::Goto(*l); if h.is_empty() && count(b, &w) <= 3 && !thrown(b, &w) { swap(b, &w, &r, true); } }
    }
    // `DO ...; IF c THEN {...; RETURN}; ... ENDLOOP`: what the code has inside the loop
    for i in 0..v.len().saturating_sub(1) {
        let (l, rest) = v.split_at_mut(i + 1);
        if let (A::Block(k, b, h), [r]) = (&mut l[i], &rest[..]) {
            let w = A::Goto(*k);
            if plain(r) && !h.is_empty() && falls(h) && count(b, &w) == 1 && !thrown(b, &w) && fresh.encloses(b, &w, h) { h.push(r.clone()); }
        }
        let A::Loop(id, head, body) = &mut l[i] else { continue };
        let ex = A::Exit(*id);
        if falls(rest) || rest.len() == 1 && plain(&rest[0]) || !fresh.holds(*id, rest) || leaves(rest) || thrown(body, &ex) { continue; }
        let n = count(body, &ex);
        let c = match head { Head::Ever if n == 1 => { if splice(body, &ex, rest, false) { v.truncate(i + 1); break; } continue; } Head::While(c) => not(c), Head::Until(c) | Head::Seq { cond: Some(c), .. } => c.clone(), _ => continue };
        if n > 0 { continue; }
        match head { Head::Seq { cond, .. } => *cond = None, h => *h = Head::Ever }
        body.insert(0, A::If(c, rest.to_vec(), vec![]));
        v.truncate(i + 1);
        break;
    }
    // `DO IF c THEN {... EXIT ...} ELSE {...; RETURN}; ENDLOOP; ...; RETURN`,
    // where the code has the last part in the loop
    for i in 0..v.len().saturating_sub(1) {
        let (l, rest) = v.split_at_mut(i + 1);
        let A::Loop(id, Head::Ever, body) = &mut l[i] else { continue };
        let ex = A::Exit(*id);
        if falls(rest) || count(body, &ex) != 1 || thrown(body, &ex) { continue; }
        let [A::If(_, a, b)] = &mut body[..] else { continue };
        let (a, b) = if falls(a) { (a, b) } else { (b, a) };
        if b.is_empty() || falls(b) || count(a, &ex) != 1 || !before(rest, b) { continue; }
        if splice(a, &ex, rest, false) { v.truncate(i + 1); break; }
    }
    for a in v {
        if !out.is_empty() && !falls(&out) { break; }
        match a {
            A::Block(l, mut body, h) => {
                // the first value of a FOR goes with it
                // (a variable's too, when the loop steps it)
                fn stepped(v: &[A], t: &X) -> bool {
                    let on = |c: &X| matches!(&**c, E::Bin { a, .. } if a == t);
                    match v.first() {
                        Some(A::Loop(_, h, b)) if matches!(&**t, E::Loc { lvl: 0, n: 1, v: 1.., .. }) => match h { Head::Ever => matches!(b.first(), Some(A::If(c, ..)) if on(c)), Head::While(c) | Head::Until(c) => on(c), _ => false },
                        Some(A::Loop(_, Head::Ever, _)) => matches!(&**t, E::Tmp { .. }),
                        Some(A::Block(_, b, _)) => stepped(b, t),
                        _ => false,
                    }
                }
                if matches!(out.last(), Some(A::S(_, S::Set(t, _))) if stepped(&body, t)) { body.insert(0, out.pop().unwrap()); }
                let mut body = tidy(body, fresh);
                let h = tidy(h, fresh);
                let w = A::Goto(l);
                // what comes first needs no label
                let mut k = body.iter().take_while(|a| matches!(a, A::S(..))).count();
                // but the first value of a FOR stays with it
                if k > 0 && matches!(body[k - 1], A::S(_, S::Set(ref t, _)) if body.get(k).is_some_and(|a| stepped(std::slice::from_ref(a), t))) { k -= 1; }
                out.extend(body.drain(..k));
                let total = count(&body, &w);
                if total == 0 { out.extend(body); continue; }
                // `IF x THEN {...; RETURN}` in a loop, taken out of it above
                if count(&body, &w) == 1 && !falls(&h) && !thrown(&body, &w) && (among(&h, &body) || fresh.encloses(&body, &w, &h)) && splice(&mut body, &w, &h, false) { out.extend(body); continue; }
                // `{...; EXIT}` in a loop
                if let (Some(A::Loop(id, _, lb)), 1, true) = (body.last_mut(), total, falls(&h) && !h.is_empty() && !leaves(&h)) {
                    let ex = [&h[..], &[A::Exit(*id)]].concat();
                    let inside = fresh.has(*id, &h);
                    if count(lb, &w) == 1 && !thrown(lb, &w) && inside && splice(lb, &w, &ex, false) { out.extend(body); continue; }
                }
                // what comes out of the end of the body goes past the exit
                let through = falls(&body) && !h.is_empty();
                // a catch phrase that goes on after its statement
                // (where all that get there do: else each is a GO TO)
                if !through {
                    let mut b2 = body.clone();
                    conts(&mut b2, &w);
                    if falls(&body) || count(&b2, &w) == 0 { body = b2; }
                }
                let total = count(&body, &w);
                if total == 0 { let on = falls(&body); out.extend(body); if on { out.extend(h); } continue; }
                // there is no RETURN in a catch phrase
                let caught = matches!(h[..], [A::Ret(..)]) && thrown(&body, &w);
                if h.len() == 1 && short(&h) && !caught && !falls(&body) && (total == 1 || !matches!(h[0], A::Ret(..) | A::Never) || total <= 6 && plain(&h[0])) || total == 1 && false {
                    swap(&mut body, &w, &h[0], true);
                    out.extend(body);
                    continue;
                }
                // `DO IF c THEN {...} ELSE GO TO L; ENDLOOP` with other ways out:
                // the test's is the loop's own, and the others go around the exit part
                if let ([A::Loop(id, Head::Ever, lb)], true) = (&mut body[..], through) {
                    let id = *id;
                    let test = matches!(lb.first(), Some(A::If(_, a, b)) if *a == [w.clone()] && b.is_empty() || lb.len() == 1 && (*b == [w.clone()] || *a == [w.clone()]));
                    if test && count(lb, &w) == 1 && count(lb, &A::Exit(id)) > 0 {
                        fresh.label += 1;
                        let m = fresh.label;
                        swap(lb, &A::Exit(id), &A::Goto(m), true);
                        swap(lb, &w, &A::Exit(id), false);
                        body.extend(h);
                        out.push(A::Block(m, body, vec![]));
                        continue;
                    }
                }
                // out of a loop is EXIT
                if let [A::Loop(id, head, lb)] = &mut body[..] {
                    if count(lb, &A::Exit(*id)) == 0 && matches!(head, Head::Ever) {
                        let ex = A::Exit(*id);
                        swap(lb, &w, &ex, false);
                    }
                }
                if through { out.push(A::Block(l, body, h)); continue; }
                let mut b2 = body.clone();
                tail(&mut b2, &w, &[]);
                let left = count(&b2, &w);
                if left == 0 { out.extend(b2); out.extend(h); continue; }
                if left == total && !falls(&body) { out.push(A::Block(l, body, h)); continue; }
                if h.len() == 1 && !caught && matches!(&h[0], A::Ret(_, v) if v.is_empty()) { swap(&mut body, &w, &h[0], true); out.extend(body); if falls(&out) { out.extend(h); } continue; }
                // part of the ways fall into it: `EXITS L => NULL`, then the code
                if h.is_empty() { out.push(A::Block(l, b2, vec![])); continue; }
                out.push(A::Block(l, b2, vec![]));
                out.extend(h);
            }
            A::If(c, a, b) => {
                let (a, b) = (tidy(a, fresh), tidy(b, fresh));
                if a.is_empty() && b.is_empty() { if c.acts() { out.push(A::If(c, a, b)); } continue; }
                if a.is_empty() { out.push(A::If(not(&c), b, vec![])); continue; }
                // one more arm for the SELECT before it
                if let Some(A::Select(v, arms, d)) = out.last_mut() {
                    if d.is_empty() && arms.iter().all(|a| !falls(&a.1)) {
                        let mut more = None;
                        for (c, a, b) in [(c.clone(), &a, &b), (not(&c), &b, &a)] { if let (true, Some((w, ks))) = (kept(&c), tests(&c)) { if w == *v { more = Some((ks, a.clone(), b.clone())); break; } } }
                        if let Some((ks, a, b)) = more { arms.push((ks, a)); *d = b; continue; }
                    }
                }
                // a chain of tests for equality
                if !b.is_empty() && matches!(&*c, E::Bin { op: Op::Ne, .. }) && tests(&not(&c)).is_some() && b.len() == 1 && !matches!(a[0], A::If(..) | A::Select(..)) && false { out.push(A::If(not(&c), b, a)); continue; }
                if a == b && !c.acts() { out.extend(a); continue; }
                if let Some(s) = select(&c, &a, &b).or_else(|| select(&not(&c), &b, &a)) { out.push(s); continue; }
                if let Some(s) = opened(&b).and_then(|b| select(&c, &a, &b)).or_else(|| opened(&a).and_then(|a| select(&not(&c), &b, &a))) { out.push(s); continue; }
                if let Some(s) = select_in(&c, &a, &b).or_else(|| select_in(&not(&c), &b, &a)) { out.extend(s); continue; }
                // several tests of one value on the stack
                if let Some((v, ks)) = picks(&c) {
                    if falls(&a) || b.is_empty() || short(&b) { out.push(A::Select(v, vec![(ks, a)], b)); } else { out.push(A::Select(v, vec![(ks, a)], vec![])); out.extend(b); }
                    continue;
                }
                if let Some((v, ks)) = picks(&not(&c)) { out.push(A::Select(v, vec![(ks, b)], a)); continue; }
                // `c OR x = 1 OR x = 2` whose last tests are a SELECT's
                if b.is_empty() && a.len() == 1 && (plain(&a[0]) || matches!(a[0], A::Exit(_) | A::Goto(_) | A::Next(_))) {
                    fn list(c: &X, l: &mut Vec<X>) { if let E::OrIf(p, q) = &**c { list(p, l); list(q, l); } else { l.push(c.clone()); } }
                    let mut l = vec![];
                    list(&c, &mut l);
                    let n = l.iter().rev().take_while(|c| kept(c)).count();
                    if n > 0 && l.len() > n + 1 {
                        let or = |l: &[X]| l.iter().cloned().reduce(|p, q| x(E::OrIf(p, q))).unwrap();
                        let (p, q) = l.split_at(l.len() - n - 1);
                        if let Some((v, ks)) = tests(&or(q)) {
                            out.push(A::If(or(p), a.clone(), vec![]));
                            out.push(A::Select(v, vec![(ks, a)], vec![]));
                            continue;
                        }
                    }
                }
                // `x # 1 AND x = 2 AND c`: a SELECT with nothing to do for 1
                if b.is_empty() {
                    fn list(c: &X, l: &mut Vec<X>) { if let E::AndIf(p, q) = &**c { list(p, l); list(q, l); } else { l.push(c.clone()); } }
                    let mut l = vec![];
                    list(&c, &mut l);
                    let k = l.iter().skip(1).position(kept).filter(|&k| k == 0 || l[1..=k].iter().all(kept));
                    if let (Some(_), Some((v, none)), Some((w, ks))) = (k, tests(&not(&l[0])), l.get(1).and_then(tests)) { if v == w {
                        let rest = l[2..].iter().cloned().reduce(|p, q| x(E::AndIf(p, q)));
                        let a = match rest { Some(c) => vec![A::If(c, a, vec![])], None => a };
                        out.push(A::Select(v, vec![(none, vec![]), (ks, a)], vec![]));
                        continue;
                    } }
                }
                // `IF c THEN {...; EXIT}; rest`
                let jump = |v: &[A]| v.iter().any(|a| matches!(a, A::Goto(_)));
                if !b.is_empty() && matches!(a[..], [A::Goto(_)]) && falls(&b) { out.push(A::If(c, a, vec![])); out.extend(b); continue; }
                if jump(&a) || jump(&b) { out.push(A::If(c, a, b)); continue; }
                // what the code has first and leaves goes first
                if !a.is_empty() && !falls(&b) && b.len() > 0 && falls(&a) && before(&b, &a) { out.push(A::If(not(&c), b, vec![])); out.extend(a); continue; }
                // a RETURN that serves several arms stands with the last
                let twin = |v: &[A], w: &[A]| v.len() == 1 && plain(&v[0]) && count(w, &v[0]) > 0;
                if !b.is_empty() && twin(&a, &b) { out.push(A::If(c, a, vec![])); out.extend(b); continue; }
                if !a.is_empty() && !b.is_empty() && !brief(&a) && !brief(&b) && (!falls(&a) || !falls(&b)) && extent(&a).is_some() && extent(&b).is_some() {
                    let (c, a, b) = if before(&b, &a) { (not(&c), b, a) } else { (c, a, b) };
                    if falls(&a) { out.push(A::If(c, a, b)); } else { out.push(A::If(c, a, vec![])); out.extend(b); }
                    continue;
                }
                if !b.is_empty() && !falls(&a) && (short(&a) && !short(&b) || falls(&b) && size(&a) <= 4) { out.push(A::If(c, a, vec![])); out.extend(b); continue; }
                if !b.is_empty() && !falls(&b) && (short(&b) || falls(&a) && size(&b) <= 4) { out.push(A::If(not(&c), b, vec![])); out.extend(a); continue; }
                out.push(A::If(c, a, b));
            }
            A::Select(e, arms, d) => {
                let mut arms: Vec<_> = arms.into_iter().map(|(k, b)| (k, tidy(b, fresh))).collect();
                let mut d = tidy(d, fresh);
                // `= 1 => a; <= 1 => NULL; ENDCASE => b`: `= 1 => a; > 1 => b; ENDCASE`
                if let (true, false, Some((ks, b))) = (arms.len() > 1, d.is_empty(), arms.last_mut()) {
                    if let ([k], true) = (&mut ks[..], b.is_empty()) {
                        if matches!(&**k, E::Bin { op: Op::Lt | Op::Le | Op::Gt | Op::Ge, .. }) { *k = not(k); *b = std::mem::take(&mut d); }
                    }
                }
                // `ENDCASE => SELECT x FROM ...` goes on with the same one
                if !e.acts() && arms.iter().all(|a| a.0.iter().all(|k| matches!(**k, E::K(_) | E::Cat(_) | E::KK(_)))) { if let [A::Select(e2, more, d2), tail @ ..] = &d[..] { if *e2 == e && matches!(tail, [] | [A::Ret(..)]) && tail.iter().all(|a| matches!(a, A::Ret(_, r) if r.is_empty())) {
                    let then = |b: &Vec<A>| if falls(b) { [b, tail].concat() } else { b.clone() };
                    arms.extend(more.iter().map(|a| (a.0.clone(), then(&a.1))));
                    d = then(d2);
                } } }
                // (or what follows is only for the rest)
                if !e.acts() && arms.iter().all(|a| a.0.iter().all(|k| matches!(**k, E::K(_) | E::Cat(_) | E::KK(_)))) { if let [A::Select(e2, more, d2), rest @ ..] = &d[..] { if *e2 == e && !rest.is_empty() && d2.is_empty() && more.iter().all(|a| !falls(&a.1)) {
                    let rest = rest.to_vec();
                    arms.extend(more.iter().cloned());
                    d = rest;
                } } }
                // `< 5 => a; <= 9 => b; ENDCASE => a`: `IN [5..9] => b; ENDCASE => a`
                if let [.., (k1, b1), (k2, _)] = &arms[..] { if let ([k1], [k2], true) = (&k1[..], &k2[..], *b1 == d) {
                    let (p, q) = (not(k1), k2.clone());
                    let r = match (&*p, &*q) {
                        (E::Bin { op: Op::Ge | Op::Gt, w: 1, .. }, E::Bin { op: Op::Le | Op::Lt, w: 1, .. }) => Some((p.clone(), q.clone())),
                        (E::Bin { op: Op::Le | Op::Lt, w: 1, .. }, E::Bin { op: Op::Ge | Op::Gt, w: 1, .. }) => Some((q.clone(), p.clone())),
                        _ => None,
                    };
                    if let Some((_, ks)) = r.and_then(|(p, q)| tests(&x(E::AndIf(with_value(&p, &e), with_value(&q, &e))))) { let (_, b) = arms.pop().unwrap(); *arms.last_mut().unwrap() = (ks, b); }
                } }
                // `ENDCASE => {SELECT x FROM 3 => NULL; ENDCASE => EXIT; a}`: a is the arm of 3
                if let [A::Select(e2, more, d2), rest @ ..] = &d[..] {
                    if *e2 == e && !rest.is_empty() && !d2.is_empty() && !falls(d2) && more.iter().all(|a| a.1.is_empty() && a.0.iter().all(|k| matches!(**k, E::K(_)))) {
                        arms.push((more.iter().flat_map(|a| a.0.clone()).collect(), rest.to_vec()));
                        d = d2.clone();
                    }
                }
                // `ENDCASE => {IF x = 3 AND c THEN RETURN[a]; RETURN[b]}`
                if let [A::If(c, a, b), last] = &d[..] {
                    if let (E::AndIf(p, q), true) = (&**c, b.is_empty() && plain(last)) { if let (true, Some((v, ks))) = (kept(p), tests(p)) { if v == e {
                        arms.push((ks, vec![A::If(q.clone(), a.clone(), vec![]), last.clone()]));
                        d = vec![last.clone()];
                    } } }
                }
                // `ENDCASE => IF x IN [3..5] THEN a ELSE b`, which tests the value that the SELECT kept
                if let [A::If(c, a, b), rest @ ..] = &d[..] { if kept(c) && (rest.is_empty() || b.is_empty() && !falls(a)) {
                    let other = if rest.is_empty() { b.clone() } else { rest.to_vec() };
                    if let Some((v, ks)) = tests(c) { if v == e { arms.push((ks, a.clone())); d = other; } }
                    else if let Some((v, ks)) = tests(&not(c)) { if v == e { arms.push((ks, other)); d = a.clone(); } }
                } }
                // `ENDCASE => IF x = 3 AND c THEN a`
                if let [A::If(c, a, b)] = &d[..] {
                    if let (E::AndIf(p, q), true) = (&**c, b.is_empty()) { if let (true, Some((v, ks))) = (kept(p), tests(p)) { if v == e {
                        arms.push((ks, vec![A::If(q.clone(), a.clone(), vec![])]));
                        d = vec![];
                    } } }
                }
                out.push(A::Select(e, arms, d));
            }
            A::Loop(id, mut head, body) => {
                let mut body = tidy(body, fresh);
                tail(&mut body, &A::Next(id), &[]);
                // RETRY: the statement again
                if matches!(head, Head::Ever) && !falls(&body) {
                    let k = body.iter().take_while(|a| matches!(a, A::Catch(..))).count();
                    let all: usize = body.iter().map(|a| count(std::slice::from_ref(a), &A::Next(id))).sum();
                    let mut b2 = body.clone();
                    swap(&mut b2[..k], &A::Next(id), &A::Retry, true);
                    if k > 0 && all > 0 && count(&b2, &A::Next(id)) == 0 && count(&b2, &A::Exit(id)) == 0 { out.extend(b2); continue; }
                }
                // the way out of a FOR may be a RETURN
                let mut ends = vec![];
                let mut around = None;
                if let (Head::Ever, Some(A::S(_, S::Set(t, _)))) = (&head, out.last()) {
                    let lone = |v: &[A]| v.len() == 1 && short(v) && !matches!(v[0], A::Next(_));
                    let steps = |v: &[A]| matches!(v.last(), Some(A::S(_, S::Set(q, _))) if q == t);
                    let mut flat = body.clone();
                    while let Some(A::If(c, a, b)) = flat.last().cloned() {
                        let (c, a, b) = if lone(&b) { (not(&c), b, a) } else if lone(&a) && !b.is_empty() { (c, a, b) } else { break };
                        flat.pop();
                        flat.push(A::If(c, a, vec![]));
                        flat.extend(b);
                    }
                    if steps(&flat) { body = flat; }
                    let kept = body.clone();
                    if !steps(&body) { if let Some(b) = unroll(id, &steps, &body) { body = b; } }
                    let mut turned = false;
                    if steps(&body) {
                        let n = body.len();
                        let turn = |k: usize, seq: bool| -> Option<(Vec<A>, Vec<A>)> {
                            let Some(A::If(c, a, b)) = body.get(k) else { return None };
                            if !b.is_empty() || falls(a) || count(a, &A::Next(id)) > 0 || count(a, &A::Exit(id)) > 0 { return None; }
                            let mut b2 = body.clone();
                            b2[k] = A::If(c.clone(), vec![A::Exit(id)], vec![]);
                            let h = for_loop(id, &Head::Ever, &b2, &out)?.0;
                            (seq || matches!(h, Head::For { .. })).then(|| (b2, a.clone()))
                        };
                        // where the code of a way out lies: behind the loop's, or in it
                        // (RETURN of the results as they are is behind everything)
                        let bare = |a: &A| matches!(a, A::If(_, b, _) if matches!(&b[..], [A::Ret(_, v)] if v.iter().all(|x| matches!(&**x, E::Loc { .. }))));
                        let lies = |k: usize| -> Option<bool> {
                            let A::If(_, a, _) = body.get(k)? else { return None };
                            let (lo, _) = extent(a)?;
                            let rest: Vec<A> = body.iter().enumerate().filter(|x| x.0 != k && !bare(x.1)).map(|x| x.1.clone()).collect();
                            let (_, hi) = extent(&rest)?;
                            Some(lo > hi)
                        };
                        let k2 = n.saturating_sub(2);
                        // (`{...; EXIT}` that stands in the loop isn't its test)
                        let exits = |k: usize| lies(k) == Some(false) && matches!(body.get(k), Some(A::If(_, a, _)) if a.len() > 1 && matches!(a.last(), Some(A::Goto(_))));
                        let turn = |k: usize, seq: bool| if exits(k) { None } else { turn(k, seq) };
                        // (a way out in the middle isn't the loop's own when another stands behind)
                        let inner = |k: usize| lies(k) == Some(false) && [k2, 0, 1].iter().any(|&q| q != k && body.get(q).is_some_and(|a| !bare(a)) && lies(q) == Some(true) && turn(q, true).is_some());
                        let found = turn(k2, false).or_else(|| [0, 1].into_iter().filter(|&k| !inner(k)).find_map(|k| turn(k, true)))
                            .or_else(|| [k2, 0, 1].into_iter().filter(|&k| lies(k) == Some(true)).find_map(|k| turn(k, true)));
                        if let Some((mut b2, a)) = found {
                            // the other ways out go around it: the FINISHED part
                            if count(&body, &A::Exit(id)) > 0 {
                                fresh.label += 1;
                                let m = fresh.label;
                                let mut b3 = body.clone();
                                swap(&mut b3, &A::Exit(id), &A::Goto(m), true);
                                let k = (0..n).find(|&k| b2[k] != body[k]).unwrap();
                                b3[k] = b2[k].clone();
                                b2 = b3;
                                around = Some(m);
                            }
                            body = b2;
                            ends = a;
                            turned = true;
                        }
                    }
                    if !turned && !steps(&kept) { body = kept; }
                    if !steps(&body) {
                        let mut b = body.clone();
                        if let Some(r) = hoist(&mut b, t, id) { b.extend(r); if matches!(for_loop(id, &Head::Ever, &b, &out), Some((Head::For { .. }, _))) { body = b; } }
                    }
                }
                // `... SELECT x FROM 1 => EXIT; ENDCASE => {...; IF i >= 9 THEN EXIT; i ← i + 1; LOOP}`
                if let (Head::Ever, Some(A::S(_, S::Set(t, _))), 1, false) = (&head, out.last(), count(&body, &A::Next(id)), falls(&body)) {
                    let t = t.clone();
                    let mut b = body.clone();
                    let to = fresh.label + 1;
                    if let Some(r) = inner_step(&mut b, &t, id, to) {
                        b.extend(r);
                        if let Some((h @ Head::For { .. }, mut b)) = for_loop(id, &Head::Ever, &b, &out) {
                            swap(&mut b, &A::Goto(to), &A::Next(id), true);
                            fresh.label += 1;
                            out.pop();
                            (head, body) = (h, b);
                        }
                    }
                }
                // `DO IF c THEN {...} ELSE {...; RETURN}; ENDLOOP`, whose last part comes after the loop in the code
                if let (Head::Ever, [A::If(c, a, b)], 0) = (&head, &body[..], count(&body, &A::Exit(id))) {
                    let leaves = |v: &[A], w: &[A]| {
                        let mut ls = BTreeMap::new();
                        gotos(v, &mut ls, true);
                        ls.is_empty() && !v.is_empty() && !falls(v) && falls(w) && count(v, &A::Next(id)) == 0 && before(w, v) && !among(v, w)
                    };
                    let (c, a, b) = if leaves(b, a) { (not(c), b.clone(), a.clone()) } else { (c.clone(), a.clone(), b.clone()) };
                    if leaves(&a, &b) { body = vec![A::If(c, vec![A::Exit(id)], vec![])]; body.extend(b); ends = a; }
                }
                let mut after = None;
                if matches!(head, Head::Ever) && count(&body, &A::Exit(id)) == 0 {
                    let mut ls: BTreeMap<usize, usize> = BTreeMap::new();
                    gotos(&body, &mut ls, true);
                    // the test at the head has the loop's own way out
                    let test = match &body[..] {
                        [A::If(_, a, b), ..] if b.is_empty() => if let [A::Goto(l)] = a[..] { Some(l) } else { None },
                        [A::If(_, a, b)] => if let [A::Goto(l)] = b[..] { Some(l) } else if let [A::Goto(l)] = a[..] { Some(l) } else { None },
                        _ => None,
                    };
                    if let Some(l) = test.or_else(|| ls.iter().max_by_key(|x| x.1).map(|x| *x.0)) { swap(&mut body, &A::Goto(l), &A::Exit(id), false); after = Some(l); }
                }
                let (head, body, init) = heading(id, head, body, &mut out);
                if let Some(i) = init { out.truncate(i); }
                if let Some(m) = around {
                    out.push(A::Block(m, [vec![A::Loop(id, head, body)], ends].concat(), vec![]));
                    continue;
                }
                out.push(A::Loop(id, head, body));
                out.extend(ends);
                if let Some(l) = after { out.push(A::Goto(l)); }
            }
            A::Catch(k, b) => { let b = tidy(b, fresh); out.push(A::Catch(k, b)); }
            A::Enable(k, b) => { let b = tidy(b, fresh); out.push(A::Enable(k, b)); }
            A::Scope(k, b) => { let b = tidy(b, fresh); out.push(A::Scope(k, b)); }
            A::Ret(pc, r) => {
                if let [c] = &r[..] { if let Some((v, ks)) = picks(c) { let ret = |k| vec![A::Ret(pc, vec![x(E::K(k))])]; out.push(A::Select(v, vec![(ks, ret(1))], ret(0))); continue; } }
                out.push(A::Ret(pc, r));
            }
            a => out.push(a),
        }
    }
    // `IF x THEN {...; RETURN}; RETURN`
    if let [.., A::If(_, a, b), r] = &mut out[..] { if matches!(r, A::Ret(_, v) if v.is_empty()) && b.is_empty() && a.len() > 1 { tail(a, r, &[]); } }
    // `BEGIN ...; RETURN; EXITS L => NULL; END; rest`: only L gets to the rest
    if let Some(i) = (0..out.len().saturating_sub(1)).find(|&i| matches!(&out[i], A::Block(_, b, h) if h.is_empty() && !falls(b) && !matches!(b.last(), Some(A::Goto(_))))) {
        let rest = out.split_off(i + 1);
        if let A::Block(_, _, h) = &mut out[i] { *h = rest; }
    }
    // `IF x = 1 THEN {...; RETURN}; IF x = 2 ...` that tests one value on the stack
    for i in (0..out.len().saturating_sub(1)).rev() {
        let A::If(c, a, b) = &out[i] else { continue };
        if !b.is_empty() || falls(a) { continue; }
        let kept = matches!(&out[i + 1], A::If(c, ..) if kept(c));
        if !kept {
            if let Some(s) = opened(&out[i + 1..]).and_then(|b| select(c, a, &b)) { out.truncate(i); out.push(s); }
            continue;
        }
        if let Some(s) = select_in(c, a, &out[i + 1..]) { out.truncate(i); out.extend(s); continue; }
        if let Some(s) = select(c, a, &out[i + 1..]) { out.truncate(i); out.push(s); } else if let Some(s) = select(c, a, &out[i + 1..i + 2]) { out.splice(i..i + 2, [s]); }
    }
    out
}

/// `x NOT IN [a..b]`
pub fn outside(c: &X) -> bool {
    let E::OrIf(p, q) = &**c else { return false };
    let p = if let E::OrIf(_, p) = &**p { p } else { p };
    matches!((&**p, &**q), (E::Bin { op: Op::Lt | Op::Le, w: 1, a, .. }, E::Bin { op: Op::Gt | Op::Ge, num, w: 1, a: b, .. }) if a == b && num.again())
}
/// `x = 1 OR x = 2` that tests one value on the stack.
pub fn picks(c: &X) -> Option<(X, Vec<X>)> {
    fn again(c: &X) -> bool { if let E::OrIf(p, q) = &**c { !outside(c) && (again(p) || again(q) || kept(q)) } else { false } }
    if again(c) { tests(c) } else { None }
}
pub fn kept(c: &X) -> bool { match &**c { E::Bin { num, .. } => num.again(), E::AndIf(p, _) | E::OrIf(p, _) => kept(p), _ => false } }

/// `IF x = 1 THEN a ELSE IF x = 2 THEN b ELSE c` that tests one value on the
/// stack, as a SELECT.
pub fn case(e: &E) -> Option<E> {
    let (on, mut arms, mut rest, n) = match e {
        E::Cond { c, a, b, n } => {
            let mut l = List { on: None, arms: vec![] };
            let rest = l.add(c, a, b, *n)?;
            (l.on?, l.arms, rest, *n)
        }
        E::Case { on: Some(on), arms, other, n } => (on.clone(), arms.clone(), other.clone(), *n),
        _ => return None,
    };
    let given = if matches!(e, E::Case { .. }) { arms.len() } else { 0 };
    loop {
        let mut l = List { on: Some(on.clone()), arms: arms.clone() };
        // (also `f[IF x = 2 THEN a ELSE b]`)
        let Some((c, a, b)) = super::ways::either(&rest, true) else { break };
        if !kept(&c) || !matches!(&*rest, E::Cond { .. }) && (is_error(&a) || is_error(&b)) { break; }
        let Some(r) = l.add(&c, &a, &b, n) else { break };
        (arms, rest) = (l.arms, r);
    }
    // (one arm for several values too)
    let several = || arms.len() == 1 && arms[0].0.len() > 1 && matches!(e, E::Cond { c, .. } if picks(c).is_some() || picks(&not(c)).is_some());
    if arms.len() == given || arms.len() < 2 && !several() { return None; }
    Some(E::Case { on: Some(on), arms, other: rest, n })
}

/// The tests of one value that a condition makes in turn, with what each
/// decides.
struct List { on: Option<X>, arms: Vec<(Vec<X>, X)> }
impl List {
    fn test(&self, c: &X) -> Option<(X, Vec<X>)> {
        let (v, ks) = tests(c)?;
        (self.arms.is_empty() && self.on.is_none() || kept(c) && self.on.as_ref() == Some(&v)).then_some((v, ks))
    }
    fn arm(&mut self, t: (X, Vec<X>), v: X) { self.on = Some(t.0); self.arms.push((t.1, v)); }
    /// Take in `IF c THEN t ELSE f`; what is left after the tests.
    fn add(&mut self, c: &X, t: &X, f: &X, n: u32) -> Option<X> {
        if let Some(k) = self.test(c) { self.arm(k, t.clone()); return Some(f.clone()); }
        if let Some(k) = self.test(&not(c)) { self.arm(k, f.clone()); return Some(t.clone()); }
        let whole = |c: &X| if matches!((&**t, &**f), (E::K(1), E::K(0))) { c.clone() } else { x(E::Cond { c: c.clone(), a: t.clone(), b: f.clone(), n }) };
        // (each way is written once, unless it is short)
        let brief = |e: &X| matches!(&**e, E::K(_) | E::KK(_) | E::Loc { .. } | E::Tmp { .. } | E::Glo { .. });
        let (or, p, q) = match &**c { E::OrIf(p, q) => (true, p, q), E::AndIf(p, q) => (false, p, q), _ => return None };
        match (or, &**p) {
            (true, E::OrIf(a, b)) => return self.add(&x(E::OrIf(a.clone(), x(E::OrIf(b.clone(), q.clone())))), t, f, n),
            (false, E::AndIf(a, b)) if self.test(p).is_none() => return self.add(&x(E::AndIf(a.clone(), x(E::AndIf(b.clone(), q.clone())))), t, f, n),
            _ => {}
        }
        let (out, on) = if or { (t, f) } else { (f, t) };
        // `x = 1 OR ...`, `x # 1 AND ...`
        let first = if or { p.clone() } else { not(p) };
        if let Some(k) = self.test(&first) {
            if !brief(out) { return None; }
            self.arm(k, out.clone());
            if !kept(q) && !kept(&not(q)) { return Some(whole(q)); }
            return self.add(q, t, f, n);
        }
        // `x = 1 AND c`, `x # 1 OR c`
        if self.arms.is_empty() || !brief(out) || q.any(&mut |e| matches!(e, E::Bin { num, .. } if num.again())) { return None; }
        let k = self.test(&not(&first))?;
        self.arm(k, whole(q));
        let _ = on;
        Some(out.clone())
    }
}
/// AND and OR of tests of one value, some for TRUE and some for FALSE.
pub fn decides(c: &X) -> Option<E> {
    if tests(c).is_some() || tests(&not(c)).is_some() { return None; }
    let e = case(&E::Cond { c: c.clone(), a: x(E::K(1)), b: x(E::K(0)), n: 1 })?;
    if let E::Case { arms, .. } = &e { if arms.iter().all(|a| *a.1 == E::K(1)) { return None; } }
    Some(e)
}

/// Put the arms of SELECTs and IFs in the order that their strings have in the
/// code, which is the order of the source: the jumps don't always tell.
pub fn by_strings(v: &mut Vec<A>, at: &dyn Fn(u32) -> (u32, u32), seen: &mut Vec<(u32, u32)>) {
    // the strings that come first in `v`, with the group they are loaded with
    let strings = |v: &[A], seen: &[(u32, u32)]| -> Vec<(u32, u32)> {
        let mut r = vec![];
        each(v, &mut |e| e.count(&mut |e| if let E::Str { wd, local: true } = e { let wd = at(*wd); if !r.contains(&wd) && !seen.contains(&wd) { r.push(wd); } }));
        r
    };
    /// Pairs in the wrong order, one of each side, when a stands before b.
    fn wrong(a: &[(u32, u32)], b: &[(u32, u32)]) -> usize { b.iter().filter(|x| !a.contains(x)).map(|x| a.iter().filter(|y| y.0 == x.0 && y.1 > x.1).count()).sum() }
    let mut k = 0;
    while k < v.len() {
        // `IF c THEN {...; RETURN}; rest` whose rest comes first
        if let A::If(c, a, b) = &v[k] {
            if b.is_empty() && !falls(a) && k + 1 < v.len() && !matches!(v[k + 1..], [A::Ret(..)]) {
                let (p, q) = (strings(a, seen), strings(&v[k + 1..], seen));
                if wrong(&p, &q) > wrong(&q, &p) {
                    let (c, a) = (not(c), a.clone());
                    let rest = v.split_off(k + 1);
                    v[k] = A::If(c, rest, a);
                }
            }
        }
        let a = &mut v[k];
        k += 1;
        match a {
            A::If(c, a, b) => {
                seen.extend(strings(&[A::Ret(0, vec![c.clone()])], seen));
                if !a.is_empty() && !b.is_empty() {
                    let (p, q) = (strings(a, seen), strings(b, seen));
                    if wrong(&p, &q) > wrong(&q, &p) { *c = not(c); std::mem::swap(a, b); }
                }
                by_strings(a, at, seen);
                by_strings(b, at, seen);
            }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => by_strings(b, at, seen),
            // (its strings can be its own)
            A::Catch(_, b) => by_strings(b, at, &mut vec![]),
            A::Block(_, a, b) => { by_strings(a, at, seen); by_strings(b, at, seen); }
            A::Select(_, arms, d) => {
                let mut s: Vec<Vec<(u32, u32)>> = arms.iter().map(|a| strings(&a.1, seen)).collect();
                for i in 1..arms.len() {
                    // over arms without strings too
                    let mut k = i;
                    while let Some(j) = (0..k).rev().find(|&j| !s[j].is_empty()) {
                        if s[k].is_empty() || wrong(&s[j], &s[k]) <= wrong(&s[k], &s[j]) { break; }
                        arms[j..=k].rotate_right(1);
                        s[j..=k].rotate_right(1);
                        k = j;
                    }
                }
                for a in arms.iter_mut() { by_strings(&mut a.1, at, seen); }
                by_strings(d, at, seen);
            }
            a => { let n = strings(std::slice::from_ref(a), seen); seen.extend(n); }
        }
    }
}

/// `b ← x; a ← x` as `a ← b ← x`, where the code keeps x on the stack.
pub fn chains(cx: &Cx, v: &mut Vec<A>) {
    fn has(v: &X, d: &X, e: &X) -> bool { if d == e || v == e { return true; } if let E::Set(d, v) = &**v { has(v, d, e) } else { false } }
    fn go(cx: &Cx, s: &Sym, v: &mut Vec<A>) {
        for a in v.iter_mut() { match a {
            A::If(_, a, b) | A::Block(_, a, b) => { go(cx, s, a); go(cx, s, b); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => go(cx, s, b),
            A::Select(_, arms, d) => { for a in arms { go(cx, s, &mut a.1); } go(cx, s, d); }
            _ => {}
        } }
        let fits = |a: &X, b: &X| { let (p, q) = (cx.ty(a), cx.ty(b)); p != 0 && q != 0 && (s.under(p) == s.under(q) || s.is_num(p) && s.is_num(q)) };
        let mut k = 1;
        while k < v.len() {
            if let (A::S(_, S::Set(b, x1)), A::S(pc, S::Set(a, x2))) = (&v[k - 1], &v[k]) {
                if cx.chained.borrow().contains(pc) && super::render::room(x1).is_none() && has(x1, b, x2) && !matches!(&**a, E::Tmp { .. }) && !matches!(&**b, E::Tmp { .. }) && fits(a, b) {
                    let one = x(E::Set(b.clone(), x1.clone()));
                    v[k] = A::S(*pc, S::Set(a.clone(), one));
                    v.remove(k - 1);
                    continue;
                }
            }
            k += 1;
        }
    }
    let Some(s) = cx.sym else { return };
    go(cx, s, v);
    // the temporaries that kept the values
    let mut n = BTreeMap::new();
    each(v, &mut |e| tmps_in(e, &mut n));
    direct(v, &n);
}

/// `t ← x; a ← b ← t` as `a ← b ← x`.
fn direct(v: &mut Vec<A>, n: &BTreeMap<u32, u32>) {
    for a in v.iter_mut() { match a {
        A::If(_, a, b) | A::Block(_, a, b) => { direct(a, n); direct(b, n); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => direct(b, n),
        A::Select(_, arms, d) => { for a in arms { direct(&mut a.1, n); } direct(d, n); }
        _ => {}
    } }
    let mut k = 1;
    while k < v.len() {
        let one = if let (A::S(_, S::Set(t, y)), A::S(pc, S::Set(a, e))) = (&v[k - 1], &v[k]) {
            let mut last = e;
            while let E::Set(_, x) = &**last { last = x; }
            match (&**t, &**last) { (E::Tmp { id, .. }, E::Tmp { id: j, .. }) if id == j && n.get(id) == Some(&2) && last != e => Some(A::S(*pc, S::Set(a.clone(), map_tmp(e, *id, y)))), _ => None }
        } else { None };
        if let Some(one) = one { v[k] = one; v.remove(k - 1); } else { k += 1; }
    }
}

/// The tested value and the constants of `x = 1 OR x = 2`, `x IN [1..3]`.
pub fn tests(c: &X) -> Option<(X, Vec<X>)> {
    match &**c {
        E::Bin { op: Op::Eq, a, b, w, .. } if *w == 1 && matches!(&**b, E::K(_)) || *w == 2 && matches!(&**b, E::KK(_) | E::SDesc(_) | E::Link(_)) => if a.acts() { None } else { Some((a.clone(), vec![b.clone()])) },
        E::Bin { op, w: 1, a, b, .. } if op.is_rel() && *op != Op::Ne => if a.acts() || b.acts() { None } else { Some((a.clone(), vec![bare(c)])) },
        E::OrIf(..) if outside(c) => None,
        E::OrIf(p, q) => { let (a, mut ks) = tests(p)?; let (b, k2) = tests(q)?; if a != b || !kept(q) && !(consts(&ks) && consts(&k2)) { return None; } ks.extend(k2); Some((a, ks)) }
        // a <= x AND x <= b
        E::AndIf(p, q) => {
            let (E::Bin { op: Op::Ge, num, w: 1, a, b: lo }, E::Bin { op: Op::Le, num: m, w: 1, a: a2, b: hi }) = (&**p, &**q) else {
                let (E::Bin { op: Op::Ge | Op::Gt, num, w: 1, a, b: lo }, E::Bin { op: Op::Lt | Op::Le, num: m, w: 1, a: a2, b: hi }) = (&**p, &**q) else { return None };
                return (a == a2 && num.plain() == m.plain() && !a.acts() && !lo.acts() && !hi.acts()).then(|| (a.clone(), vec![bare(c)]));
            };
            if a != a2 || num.plain() != m.plain() || a.acts() || lo.acts() || hi.acts() { return None; }
            if !matches!((&**lo, &**hi), (E::K(_), E::K(_))) { return Some((a.clone(), vec![bare(c)])); }
            Some((a.clone(), vec![x(E::Cat(vec![lo.clone(), hi.clone()]))]))
        }
        _ => None,
    }
}

/// A test without the value tested, which the SELECT says.
fn bare(c: &X) -> X { with_value(c, &x(E::K(0))) }
pub fn with_value(c: &X, v: &X) -> X {
    match &**c {
        E::Bin { op, num, w, b, .. } => x(E::Bin { op: *op, num: num.plain(), w: *w, a: v.clone(), b: b.clone() }),
        E::AndIf(p, q) => x(E::AndIf(with_value(p, v), with_value(q, v))),
        _ => c.clone(),
    }
}
fn consts(ks: &[X]) -> bool { ks.iter().all(|k| !matches!(&**k, E::Bin { .. } | E::AndIf(..))) }

/// The condition that tests of a SELECT on `v` stand for.
pub fn untest(v: &X, ks: &[X]) -> X {
    let rel = |op, num, b: &X| x(E::Bin { op, num, w: v.words(), a: v.clone(), b: b.clone() });
    ks.iter().map(|k| match &**k {
        E::Cat(r) if r.len() == 2 => x(E::AndIf(rel(Op::Ge, Num::Unsigned, &r[0]), rel(Op::Le, Num::Unsigned, &r[1]))),
        E::Bin { op, .. } if op.is_rel() => with_value(k, v),
        E::AndIf(..) => with_value(k, v),
        _ => rel(Op::Eq, Num::Any, k),
    }).reduce(|p, q| x(E::OrIf(p, q))).unwrap()
}

/// Whether a condition tests what the one before it left on the stack.
fn again(c: &X) -> bool {
    match &**c {
        E::Bin { op, num, w: 1, .. } if op.is_rel() => num.again(),
        E::AndIf(p, _) | E::OrIf(p, _) => again(p),
        _ => true,
    }
}

/// `RETURN[IF c THEN x ELSE y]`, `f[IF c THEN x ELSE y]` as an IF, where `c`
/// tests a value that is still on the stack.
fn opened(v: &[A]) -> Option<Vec<A>> {
    let [a] = v else { return None };
    let split = |e: &X| super::ways::either(e, true).filter(|k| kept(&k.0));
    let (c, p, q) = match a {
        A::S(pc, S::Do(e)) => { let (c, p, q) = split(e)?; (c, A::S(*pc, S::Do(p)), A::S(*pc, S::Do(q))) }
        A::S(pc, S::Set(d, e)) if !d.acts() => { let (c, p, q) = split(e)?; if is_error(&p) || is_error(&q) { return None; } (c, A::S(*pc, S::Set(d.clone(), p)), A::S(*pc, S::Set(d.clone(), q))) }
        A::Ret(pc, r) if r.len() == 1 => {
            let (c, p, q) = split(&r[0])?;
            let way = |e: X| if is_error(&e) { A::S(*pc, S::Do(e)) } else { A::Ret(*pc, vec![e]) };
            (c, way(p), way(q))
        }
        _ => return None,
    };
    Some(vec![A::If(c, vec![p], vec![q])])
}

/// A test with a condition in its arm: `1 => {...; RETURN}; 2 => IF c THEN
/// {...; RETURN}; ENDCASE; rest`.
fn select_in(c: &X, a: &[A], b: &[A]) -> Option<Vec<A>> {
    let (v, ks) = tests(c)?;
    let [A::If(c2, a2, b2), rest @ ..] = b else { return None };
    if falls(a2) || !b2.is_empty() && !rest.is_empty() { return None; }
    let other = if rest.is_empty() { &b2[..] } else { rest };
    if other.is_empty() { return None; }
    let same = |p: &X| tests(p).filter(|t| t.0 == v).map(|t| t.1);
    match &**c2 {
        // `x # 2 OR c THEN RETURN; rest`
        E::OrIf(p, q) if kept(p) => Some(vec![A::Select(v.clone(), vec![(ks, a.to_vec()), (same(&not(p))?, vec![A::If(not(q), other.to_vec(), a2.clone())])], a2.clone())]),
        // `x = 2 AND c THEN {...; RETURN}; rest`
        E::AndIf(p, q) if kept(p) && !falls(a) => {
            let mut w = vec![A::Select(v.clone(), vec![(ks, a.to_vec()), (same(p)?, vec![A::If(q.clone(), a2.clone(), vec![])])], vec![])];
            w.extend(other.to_vec());
            Some(w)
        }
        _ => None,
    }
}

/// A chain of tests of one value.
fn select(c: &X, a: &[A], b: &[A]) -> Option<A> {
    let (v, ks) = tests(c)?;
    match b {
        [A::If(c2, a2, b2), rest @ ..] if rest.is_empty() || b2.is_empty() && !falls(a2) => {
            if !again(c2) && !(matches!(&*v, E::Tmp { .. }) && consts(&ks) && [c2.clone(), not(c2)].iter().all(|c| tests(c).is_none_or(|t| consts(&t.1)))) { return None; }
            let other = if rest.is_empty() { &b2[..] } else { rest };
            if let Some((v2, k2)) = tests(c2) { if v2 == v { return Some(A::Select(v, vec![(ks, a.to_vec()), (k2, a2.clone())], other.to_vec())); } }
            // `x = 2 AND c`, a test within the arm for 2
            if let (E::AndIf(p, q), true) = (&**c2, other.is_empty()) {
                if let (true, Some((v2, k2))) = (kept(p), tests(p)) { if v2 == v { return Some(A::Select(v, vec![(ks, a.to_vec()), (k2, vec![A::If(q.clone(), a2.clone(), vec![])])], vec![])); } }
            }
            let (v2, k2) = tests(&not(c2))?;
            if v2 != v { return None; }
            Some(A::Select(v, vec![(ks, a.to_vec()), (k2, other.to_vec())], a2.clone()))
        }
        [A::Select(v2, arms, d)] if *v2 == v => {
            let mut arms = arms.clone();
            arms.insert(0, (ks, a.to_vec()));
            Some(A::Select(v, arms, d.clone()))
        }
        [A::Select(v2, arms, d), rest @ ..] if *v2 == v && d.is_empty() && arms.iter().all(|a| !falls(&a.1)) => {
            let mut arms = arms.clone();
            arms.insert(0, (ks, a.to_vec()));
            Some(A::Select(v, arms, rest.to_vec()))
        }
        // `SELECT v FROM k => NULL; ENDCASE => EXIT; rest`: the rest is the arm of k
        [A::Select(v2, arms, d), rest @ ..] if *v2 == v && !d.is_empty() && !rest.is_empty() && !falls(d) && arms.iter().all(|a| a.1.is_empty()) => {
            let k2 = arms.iter().flat_map(|a| a.0.clone()).collect();
            Some(A::Select(v, vec![(ks, a.to_vec()), (k2, rest.to_vec())], d.clone()))
        }
        _ => None,
    }
}

/// `IF t = 1 THEN {...; RETURN}; IF t = 2 ...` on one temporary.
fn chain(v: Vec<A>) -> Vec<A> {
    let mut out: Vec<A> = vec![];
    let mut i = 0;
    while i < v.len() {
        if let A::If(c, _, b) = &v[i] {
            let tests = |c: &X| tests(c).filter(|t| consts(&t.1));
            let t0 = tests(c).or_else(|| tests(&not(c)));
            if let Some((on, _)) = t0.filter(|t| matches!(&*t.0, E::Tmp { .. })) {
                let mut arms = vec![];
                let mut j = i;
                let mut other: Option<Vec<A>> = None;
                let _ = b;
                while let Some(A::If(c, a, b)) = v.get(j) {
                    let (ks, yes, no) = if let Some((o, ks)) = tests(c) { if o != on { break; } (ks, a, b) } else if let Some((o, ks)) = tests(&not(c)) { if o != on || b.is_empty() && falls(a) { break; } (ks, b, a) } else { break };
                    if yes.is_empty() { break; }
                    arms.push((ks, yes.clone()));
                    j += 1;
                    if !no.is_empty() { other = Some(no.clone()); break; }
                    if falls(yes) { other = Some(vec![]); break; }
                }
                if arms.len() > 1 {
                    let d = match other { Some(d) => d, None => { let r = v[j..].to_vec(); j = v.len(); r } };
                    let d = if let [A::Select(o, a2, d2)] = &d[..] { if *o == on { arms.extend(a2.clone()); d2.clone() } else { d } } else { d };
                    out.push(A::Select(on, arms, d));
                    i = j;
                    continue;
                }
            }
        }
        out.push(v[i].clone());
        i += 1;
    }
    // the temporary's only use is the SELECT
    let mut k = 1;
    while k < out.len() {
        if let (A::S(_, S::Set(t, e)), A::Select(on, arms, d)) = (&out[k - 1], &out[k]) {
            if let E::Tmp { id, .. } = &**t {
                if t == on && arms.iter().all(|a| uses(&a.1, *id) == 0) && uses(d, *id) == 0 && uses(&out[k + 1..], *id) == 0 {
                    out[k] = A::Select(e.clone(), arms.clone(), d.clone());
                    out.remove(k - 1);
                    continue;
                }
            }
        }
        k += 1;
    }
    out
}

fn is_exit(v: &[A], id: usize) -> bool { v == [A::Exit(id)] }

/// WHILE, UNTIL and FOR from a loop's first test and last assignment.
/// Returns how much of `before` to keep when its last statement is the
/// FOR's first value.
/// A loop's body with the way on, which ends in a step, as its last part.
fn unroll(id: usize, steps: &dyn Fn(&[A]) -> bool, v: &[A]) -> Option<Vec<A>> {
    let v = if v.last() == Some(&A::Next(id)) { &v[..v.len() - 1] } else { v };
    if steps(v) { return Some(v.to_vec()); }
    let leaves = |v: &[A]| !v.is_empty() && !falls(v) && count(v, &A::Next(id)) == 0;
    for k in (0..v.len()).rev() {
        let A::If(c, a, b) = &v[k] else { continue };
        let rest = &v[k + 1..];
        let (c, u, r) = if rest.is_empty() && leaves(b) { (not(c), a, &b[..]) } else if rest.is_empty() && leaves(a) { (c.clone(), b, &a[..]) } else if b.is_empty() && !falls(a) && leaves(rest) { (not(c), a, rest) } else { return None };
        let u = unroll(id, steps, u)?;
        return Some([&v[..k], &[A::If(c, r.to_vec(), vec![])], &u[..]].concat());
    }
    None
}
/// Take the step of a loop (and the test before it) out of the one way that
/// gets to it: `SELECT x FROM 1 => RETURN; ENDCASE => {...; i ← i + 1}`.
fn hoist(v: &mut Vec<A>, t: &X, id: usize) -> Option<Vec<A>> {
    match v.last_mut()? {
        A::S(_, S::Set(q, e)) if q == t && !e.acts() => {
            let n = v.len();
            let k = if n > 1 && matches!(&v[n - 2], A::If(c, a, b) if is_exit(a, id) && b.is_empty() && !c.acts()) { n - 2 } else { n - 1 };
            Some(v.split_off(k))
        }
        A::If(_, a, b) if falls(a) != falls(b) => {
            let r = hoist(if falls(a) { a } else { b }, t, id)?;
            if let Some(A::If(c, a, b)) = v.last_mut() { if a.is_empty() { *c = not(c); std::mem::swap(a, b); } }
            Some(r)
        }
        A::Select(_, arms, d) => {
            let mut ways: Vec<&mut Vec<A>> = arms.iter_mut().map(|a| &mut a.1).chain([d]).filter(|w| falls(w)).collect();
            if ways.len() != 1 { return None; }
            hoist(ways.remove(0), t, id)
        }
        A::Enable(_, b) | A::Scope(_, b) => hoist(b, t, id),
        A::Block(_, b, h) if !falls(b) => hoist(h, t, id),
        _ => None,
    }
}
/// The one step of a loop (with the test before it) that goes on from inside
/// the body: a jump to `to` is left there.
fn inner_step(v: &mut Vec<A>, t: &X, id: usize, to: usize) -> Option<Vec<A>> {
    for i in 0..v.len() {
        let steps = |v: &[A]| matches!(v, [A::S(_, S::Set(q, e)), A::Next(n), ..] if q == t && !e.acts() && *n == id);
        if steps(&v[i..]) {
            if i == 0 || !matches!(&v[i - 1], A::If(c, a, b) if is_exit(a, id) && b.is_empty() && !c.acts()) { return None; }
            let r = v[i - 1..=i].to_vec();
            v.splice(i - 1..i + 2, [A::Goto(to)]);
            return Some(r);
        }
        if let A::If(c, a, b) = &v[i] {
            let off = b.is_empty() && matches!(v.get(i + 1), Some(A::Exit(n)) if *n == id);
            let (test, s) = if steps(a) && a.len() == 2 && (is_exit(b, id) || off) { (not(c), a[0].clone()) } else if steps(b) && b.len() == 2 && is_exit(a, id) { (c.clone(), b[0].clone()) } else { (c.clone(), A::Never) };
            if s != A::Never && !test.acts() {
                v.splice(i..i + 1 + off as usize, [A::Goto(to)]);
                return Some(vec![A::If(test, vec![A::Exit(id)], vec![]), s]);
            }
        }
        let r = match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) => inner_step(a, t, id, to).or_else(|| inner_step(b, t, id, to)),
            A::Select(_, arms, d) => arms.iter_mut().find_map(|a| inner_step(&mut a.1, t, id, to)).or_else(|| inner_step(d, t, id, to)),
            A::Enable(_, b) | A::Scope(_, b) => inner_step(b, t, id, to),
            _ => None,
        };
        if r.is_some() { return r; }
    }
    None
}
fn heading(id: usize, head: Head, mut body: Vec<A>, before: &mut [A]) -> (Head, Vec<A>, Option<usize>) {
    if !matches!(head, Head::Ever | Head::While(_) | Head::Until(_)) { return (head, body, None); }
    if let Some((h, b)) = for_loop(id, &head, &body, before) {
        return (h, b, Some(before.len() - 1));
    }
    if let Some((h, b)) = counted(id, &head, &body, before) { let own = matches!(&h, Head::For { v, a, .. } if v == a); return (h, b, if own { None } else { Some(before.len() - 1) }); }
    if matches!(head, Head::Ever) {
        if let Some(A::If(c, a, b)) = body.first().cloned() {
            if is_exit(&a, id) && b.is_empty() { body.remove(0); return (until(c), body, None); }
            // IF c THEN {body} ELSE EXIT
            if body.len() == 1 && is_exit(&b, id) { return (until(not(&c)), a, None); }
            if body.len() == 1 && is_exit(&a, id) { return (until(c), b, None); }
        }
    }
    (head, body, None)
}
/// `t ← n; i ← 0; WHILE i < t DO ...; i ← i + 1 ENDLOOP`, where every way through
/// the body has its own step: FOR i IN [0..n). (Only a FOR keeps its limit in
/// a temporary.)
fn counted(id: usize, head: &Head, body: &[A], before: &[A]) -> Option<(Head, Vec<A>)> {
    let A::S(_, S::Set(d, init)) = before.last()? else { return None };
    let (c, rest) = match (head, body.first()) {
        (Head::While(c), _) => (c.clone(), body),
        (Head::Until(c), _) => (not(c), body),
        (Head::Ever, Some(A::If(c, a, b))) if is_exit(a, id) && b.is_empty() => (not(c), &body[1..]),
        _ => return None,
    };
    let E::Bin { op, a, b, .. } = &*c else { return None };
    let (v, limit, down) = match (op, &**a, &**b) {
        (Op::Lt | Op::Gt, E::Loc { lvl: 0, n: 1, v: 1.., .. }, E::Tmp { .. }) => (a, b, *op == Op::Gt),
        (Op::Lt | Op::Gt, E::Tmp { .. }, E::Loc { lvl: 0, n: 1, v: 1.., .. }) => (b, a, *op == Op::Lt),
        _ => return None,
    };
    // (`FOR i IN [i..n)` sets nothing before it but the limit)
    let init = if d == v { init } else if d == limit { v } else { return None };
    if sets(rest, limit) { return None; }
    let mut rest = rest.to_vec();
    if !unstep(&mut rest, v, down, id, true) || sets(&rest, v) { return None; }
    let cond = until_first(&mut rest, id);
    Some((Head::For { v: v.clone(), a: init.clone(), b: limit.clone(), closed: down, open: down, down, cond }, rest))
}
/// Take `v ← v + 1` from the end of every way to the next turn of a loop.
fn unstep(b: &mut Vec<A>, v: &X, down: bool, id: usize, end: bool) -> bool {
    let is = |a: Option<&A>| matches!(a, Some(A::S(_, S::Set(q, e))) if q == v && step(e) == Some((v.clone(), down)));
    if matches!(b.last(), Some(A::Next(n)) if *n == id) {
        let n = b.len();
        if n < 2 || !is(b.get(n - 2)) { return false; }
        b.remove(n - 2);
        if end { b.pop(); }
    } else if end && falls(b) {
        if is(b.last()) { b.pop(); } else {
            let ok = match b.last_mut() {
                Some(A::If(_, p, q)) => unstep(p, v, down, id, true) && unstep(q, v, down, id, true),
                Some(A::Select(_, arms, d)) => arms.iter_mut().all(|a| unstep(&mut a.1, v, down, id, true)) && unstep(d, v, down, id, true),
                Some(A::Enable(_, b) | A::Scope(_, b)) => unstep(b, v, down, id, true),
                _ => false,
            };
            // (the rest of the list has jumps of its own)
            return ok && inner(&mut b[..], v, down, id, 1);
        }
    }
    fn inner(b: &mut [A], v: &X, down: bool, id: usize, but: usize) -> bool {
        let n = b.len() - but;
        b[..n].iter_mut().all(|a| match a {
            A::If(_, a, b) | A::Block(_, a, b) => unstep(a, v, down, id, false) && unstep(b, v, down, id, false),
            A::Select(_, arms, d) => arms.iter_mut().all(|a| unstep(&mut a.1, v, down, id, false)) && unstep(d, v, down, id, false),
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => unstep(b, v, down, id, false),
            A::Next(n) => *n != id,
            _ => true,
        })
    }
    let but = usize::from(matches!(b.last(), Some(A::Next(n)) if *n == id));
    inner(&mut b[..], v, down, id, but)
}
pub fn until(c: X) -> Head { if matches!(&*c, E::Bin { op, .. } if *op != Op::Eq) || matches!(&*c, E::Not(_)) { Head::While(not(&c)) } else { Head::Until(c) } }

/// `UNTIL (v ← f[]) = NIL DO`, where the code leaves the loop with the jump
/// that the test is, and `DO IF v = NIL THEN EXIT;`, where it doesn't.
fn heads(v: &mut Vec<A>, b: &[Block]) {
    let mut i = 0;
    while i < v.len() {
        let last = i + 1 == v.len();
        let mut after = None;
        match &mut v[i] {
            A::Loop(id, h, body) => {
                let k = b.get(*id).filter(|k| k.way != Way::Unknown);
                let way = k.map_or(Way::Unknown, |k| k.way);
                let out = |a: &[A]| is_exit(a, *id) || matches!(a, [A::Ret(..)]) && count(&[A::Block(0, body.clone(), vec![])], &A::Exit(*id)) == 0;
                let found = match (&*h, &body[..], way) {
                    (Head::Ever, [A::If(c, a, e), ..], Way::Falls) if e.is_empty() && k.is_some_and(|k| k.s.is_empty()) && behind(a, &body[1..]) && out(a) => Some((1, c.clone(), a.clone())),
                    (Head::Ever, [A::S(_, S::Set(d, x1)), A::If(c, a, e), ..], Way::Falls) if e.is_empty() && k.is_some_and(|k| k.s.len() == 1) && (is_exit(a, *id) || behind(a, &body[2..])) && out(a) && !matches!(&**d, E::Tmp { .. }) => first(c, d, &x(E::Set(d.clone(), x1.clone()))).map(|c| (2, c, a.clone())),
                    _ => None,
                };
                if let Some((n, c, a)) = found {
                    // (what RETURNs without a value at the end is just the end)
                    if n == 2 || !a.is_empty() {
                        body.drain(..n);
                        *h = until(c);
                        if let [A::Ret(_, r)] = &a[..] { if !(last && r.is_empty()) { after = Some(a[0].clone()); } }
                    }
                } else if way == Way::Leaves {
                    let c = match h { Head::Until(c) => Some(c.clone()), Head::While(c) => Some(not(c)), Head::Seq { cond, .. } => cond.clone(), _ => None };
                    if let Some(c) = c {
                        match h { Head::Seq { cond, .. } => *cond = None, h => *h = Head::Ever }
                        body.insert(0, A::If(c, vec![A::Exit(*id)], vec![]));
                    }
                }
                heads(body, b);
            }
            A::If(_, a, c) | A::Block(_, a, c) => { heads(a, b); heads(c, b); }
            A::Enable(_, a) | A::Scope(_, a) | A::Catch(_, a) => heads(a, b),
            A::Select(_, arms, d) => { for a in arms { heads(&mut a.1, b); } heads(d, b); }
            _ => {}
        }
        if let Some(a) = after { v.insert(i + 1, a); }
        i += 1;
    }
}
/// Whether the RETURN `a` stands after `body`.
fn behind(a: &[A], body: &[A]) -> bool { matches!(a, [r @ A::Ret(..)] if body.iter().all(|k| { let p = pcs(k, None); p.0 == usize::MAX || p.1 < pcs(r, None).0 })) }
/// `c` with `new` for the variable `d` that it reads first, and only once.
fn first(c: &X, d: &X, new: &X) -> Option<X> {
    let mut n = 0;
    c.count(&mut |e| if *e == **d { n += 1; });
    if n != 1 { return None; }
    fn go(e: &X, d: &X, new: &X) -> Option<X> {
        if e == d { return Some(new.clone()); }
        let kids = e.kids();
        let k = go(kids.first()?, d, new)?;
        let mut at = 0;
        Some(x(e.map(&mut |q| { at += 1; if at == 1 { k.clone() } else { q.clone() } })))
    }
    go(c, d, new)
}
fn uses(v: &[A], id: u32) -> u32 {
    let mut n = 0;
    each(v, &mut |e| n += e.uses_tmp(id));
    n
}
/// The end of what the lock taken by statement `i` covers: `UNLOCK` further on
/// in the same list, with no way out in between.
pub fn locked(v: &[A], i: usize) -> Option<usize> {
    if !matches!(v[i], A::S(_, S::Lock(_))) { return None; }
    let n = v[i + 1..].iter().position(|a| matches!(a, A::S(_, S::Lock(_) | S::Unlock(_))))?;
    if !matches!(v[i + 1 + n], A::S(_, S::Unlock(_))) { return None; }
    fn inside(v: &[A], loops: &mut Vec<usize>, labels: &mut Vec<usize>) -> bool {
        v.iter().all(|a| match a {
            A::Ret(..) | A::Leave(..) => false,
            A::S(_, S::Lock(_) | S::Unlock(_)) => false,
            A::Goto(l) => labels.contains(l),
            A::Exit(l) | A::Next(l) => loops.contains(l),
            A::If(_, a, b) => inside(a, loops, labels) && inside(b, loops, labels),
            A::Loop(l, _, b) => { loops.push(*l); let r = inside(b, loops, labels); loops.pop(); r }
            A::Block(l, a, b) => { labels.push(*l); let r = inside(a, loops, labels); labels.pop(); r && inside(b, loops, labels) }
            A::Select(_, arms, d) => arms.iter().all(|a| inside(&a.1, loops, labels)) && inside(d, loops, labels),
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => inside(b, loops, labels),
            _ => true,
        })
    }
    inside(&v[i + 1..i + 1 + n], &mut vec![], &mut vec![]).then_some(i + 1 + n)
}
/// Locks and unlocks that are one INLINE procedure's in one list each: out of
/// an ENABLE that ends with the unlock, into the arms that took the lock.
pub fn pair_locks(v: &mut Vec<A>) {
    // whether the lock it takes is held at its end
    fn open(v: &[A]) -> bool {
        match v.iter().rposition(|a| matches!(a, A::S(_, S::Lock(_) | S::Unlock(_)))) {
            Some(k) => matches!(v[k], A::S(_, S::Lock(_))),
            None => match v.last() { Some(A::If(_, a, b)) => ends(a) && ends(b) && (open(a) || open(b)), _ => false },
        }
    }
    fn ends(v: &[A]) -> bool { !falls(v) || open(v) }
    fn put(v: &mut Vec<A>, u: &A) {
        if !v.iter().any(|a| matches!(a, A::S(_, S::Lock(_)))) { if let Some(A::If(_, a, b)) = v.last_mut() { for k in [a, b] { if falls(k) { put(k, u); } } return; } }
        v.push(u.clone());
    }
    for a in v.iter_mut() {
        match a {
            A::If(_, a, b) | A::Block(_, a, b) => { pair_locks(a); pair_locks(b); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => pair_locks(b),
            A::Select(_, arms, d) => { for k in arms { pair_locks(&mut k.1); } pair_locks(d); }
            _ => {}
        }
    }
    // (each arm gives it back at its end, or before a value it has for what follows)
    let back = |b: &[A]| -> Option<Vec<A>> {
        let k = b.iter().rposition(|a| matches!(a, A::S(_, S::Unlock(_))))?;
        let rest = |a: &A| matches!(a, A::S(_, S::Set(d, e)) if matches!(&**d, E::Tmp { .. }) && matches!(&**e, E::K(_) | E::KK(_) | E::Loc { .. }));
        if b[..k].iter().any(|a| has(a, &|a| matches!(a, A::S(_, S::Unlock(_) | S::Lock(_)) | A::Ret(..)))) || !b[k + 1..].iter().all(rest) { return None; }
        Some(b[..k].iter().chain(&b[k + 1..]).cloned().collect())
    };
    let mut i = 1;
    while i < v.len() {
        let open = v[..i].iter().rev().find_map(|a| match a { A::S(_, S::Lock(_)) => Some(true), A::S(_, S::Unlock(_)) => Some(false), _ => None }) == Some(true);
        if let (true, A::If(c, p, q)) = (open, &v[i]) {
            if let (Some(a), Some(b), Some(u)) = (back(p), back(q), p.iter().find(|a| matches!(a, A::S(_, S::Unlock(_)))).cloned()) {
                let new = A::If(c.clone(), a, b);
                v.splice(i..=i, [new, u]);
            }
        }
        i += 1;
    }
    let mut i = 0;
    while i < v.len() {
        if let A::Enable(_, b) | A::Scope(_, b) = &mut v[i] {
            if matches!(b.last(), Some(A::S(_, S::Unlock(_)))) && !b.iter().any(|a| matches!(a, A::S(_, S::Lock(_)))) {
                let u = b.pop().unwrap();
                v.insert(i + 1, u);
            }
        }
        // (and into the scope of the procedure's own variables, that took it)
        if i > 0 && matches!(v[i], A::S(_, S::Unlock(_))) && matches!(&v[i - 1], A::Scope(_, b) if open(b)) {
            let u = v.remove(i);
            if let A::Scope(_, b) = &mut v[i - 1] { b.push(u); }
            continue;
        }
        if i > 0 && matches!(v[i], A::S(_, S::Unlock(_))) && matches!(v[i - 1], A::If(..)) && open(&v[i - 1..i]) {
            let u = v.remove(i);
            let mut one = vec![v.remove(i - 1)];
            put(&mut one, &u);
            v.insert(i - 1, one.pop().unwrap());
            continue;
        }
        i += 1;
    }
}
/// The statements after a lock is taken, where all go to a RETURN that has the
/// lock given back just before it: without that.
pub fn returns_unlocked(v: &[A]) -> Option<Vec<A>> {
    fn go(v: &[A], open: &mut Vec<usize>, some: &mut bool) -> Option<Vec<A>> {
        let mut out: Vec<A> = vec![];
        for (i, a) in v.iter().enumerate() {
            let new = match a {
                A::S(_, S::Unlock(_)) if matches!(v.get(i + 1), Some(A::Ret(..))) => continue,
                A::S(_, S::Lock(_) | S::Unlock(_)) | A::Leave(..) => return None,
                A::Ret(pc, r) => {
                    if i == 0 || !matches!(v[i - 1], A::S(_, S::Unlock(_))) { return None; }
                    *some = true;
                    // (its value is computed before)
                    let e = match (out.last(), &r[..]) { (Some(A::S(_, S::Set(d, e))), [t]) if d == t && matches!(&**t, E::Tmp { .. }) => Some(e.clone()),
                        (Some(A::S(_, S::Extract(ds, e))), [t]) if matches!(&**t, E::Tmp { .. }) && matches!(&ds.iter().filter(|d| d.0.is_some()).collect::<Vec<_>>()[..], [d] if d.0.as_ref() == Some(t)) => ds.iter().find(|d| d.0.is_some()).map(|d| x(sub_e(e.clone(), d.1, d.2))),
                        _ => None };
                    if let Some(e) = e { out.pop(); A::Ret(*pc, vec![e]) } else { a.clone() }
                }
                A::Goto(l) | A::Exit(l) | A::Next(l) if !open.contains(l) => return None,
                A::If(c, p, q) => A::If(c.clone(), go(p, open, some)?, go(q, open, some)?),
                A::Loop(l, h, b) => { open.push(*l); let b = go(b, open, some); open.pop(); A::Loop(*l, h.clone(), b?) }
                A::Block(l, p, q) => { open.push(*l); let p = go(p, open, some); open.pop(); A::Block(*l, p?, go(q, open, some)?) }
                A::Select(c, arms, d) => { let mut n = vec![]; for k in arms { n.push((k.0.clone(), go(&k.1, open, some)?)); } A::Select(c.clone(), n, go(d, open, some)?) }
                A::Enable(k, b) => A::Enable(*k, go(b, open, some)?),
                A::Scope(k, b) => A::Scope(*k, go(b, open, some)?),
                a => a.clone(),
            };
            out.push(new);
        }
        Some(out)
    }
    let mut some = false;
    let b = go(v, &mut vec![], &mut some)?;
    (some && !falls(&b)).then_some(b)
}
/// The statements without those under a lock.
pub fn unlocked(v: &[A]) -> Vec<A> {
    let mut out = vec![];
    let mut i = 0;
    while i < v.len() {
        if let Some(j) = locked(v, i) { i = j + 1; continue; }
        out.push(match &v[i] {
            A::If(c, a, b) => A::If(c.clone(), unlocked(a), unlocked(b)),
            A::Loop(l, h, b) => A::Loop(*l, h.clone(), unlocked(b)),
            A::Block(l, a, b) => A::Block(*l, unlocked(a), unlocked(b)),
            A::Select(e, arms, d) => A::Select(e.clone(), arms.iter().map(|a| (a.0.clone(), unlocked(&a.1))).collect(), unlocked(d)),
            A::Enable(k, b) => A::Enable(*k, unlocked(b)),
            A::Scope(k, b) => A::Scope(*k, unlocked(b)),
            A::Catch(k, b) => A::Catch(*k, unlocked(b)),
            a => a.clone(),
        });
        i += 1;
    }
    out
}
/// Whether a lock is taken somewhere in the statements.
pub fn has_lock(v: &[A]) -> bool { v.iter().any(|a| has(a, &|a| matches!(a, A::S(_, S::Lock(_))))) }
/// The statement without those in it.
pub fn hollow(a: &A) -> A {
    match a {
        A::If(c, ..) => A::If(c.clone(), vec![], vec![]),
        A::Loop(k, h, _) => A::Loop(*k, h.clone(), vec![]),
        A::Select(e, arms, _) => A::Select(e.clone(), arms.iter().map(|a| (a.0.clone(), vec![])).collect(), vec![]),
        a => a.clone(),
    }
}
/// `[a, b] ← f[]` for `[t1, t2] ← f[]; b ← t2; a ← t1`, where several ways end
/// in the same stores.
pub fn taken(v: &mut Vec<A>) {
    // the stores after a call's results that just take one of them
    fn sites(v: &[A], i: usize) -> Vec<u32> {
        let A::S(_, S::Extract(ds, _)) = &v[i] else { return vec![] };
        let of = |e: &X| if let E::Tmp { id, .. } = &**e { ds.iter().any(|d| d.0.as_ref() == Some(e)).then_some(*id) } else { None };
        v[i + 1..].iter().map_while(|a| match a { A::S(_, S::Set(q, v)) if matches!(&**q, E::Loc { .. } | E::Glo { .. }) => of(v), _ => None }).collect()
    }
    fn lists(v: &mut Vec<A>, f: &mut dyn FnMut(&mut Vec<A>)) {
        f(v);
        for a in v { match a {
            A::If(_, a, b) | A::Block(_, a, b) => { lists(a, f); lists(b, f); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => lists(b, f),
            A::Select(_, arms, d) => { for a in arms { lists(&mut a.1, f); } lists(d, f); }
            _ => {}
        } }
    }
    // `a ← t1; b ← t1 + 1`: what else reads it, if all of that comes just after
    fn again(v: &mut [A], i: usize, id: u32, mut left: u32) -> bool {
        let A::S(_, S::Set(q, t)) = &v[i + 1] else { return false };
        let (q, t) = (q.clone(), t.clone());
        fn put(e: &X, t: &X, q: &X) -> X { if e == t { q.clone() } else { x(e.map(&mut |k| put(k, t, q))) } }
        let mut new = vec![];
        for a in &v[i + 2..] {
            if left == 0 { break; }
            let mut n = 0;
            each(std::slice::from_ref(&hollow(a)), &mut |e| n += e.uses_tmp(id));
            let b = match a {
                A::S(pc, s) => A::S(*pc, s.map(&mut |e| put(e, &t, &q))),
                A::If(c, a, b) if n == left => A::If(put(c, &t, &q), a.clone(), b.clone()),
                _ => return false,
            };
            if n > left { return false; }
            left -= n;
            if left > 0 && (matches!(a, A::S(_, s) if s.exprs().iter().any(|e| e.acts())) || sets(std::slice::from_ref(a), &q)) { return false; }
            new.push(b);
        }
        if left > 0 { return false; }
        for (k, b) in new.into_iter().enumerate() { v[i + 2 + k] = b; }
        true
    }
    let mut n: std::collections::HashMap<u32, (u32, u32)> = Default::default();
    lists(v, &mut |v| for i in 0..v.len() { for id in sites(v, i) { n.entry(id).or_default().0 += 2; } });
    if n.is_empty() { return; }
    each(v, &mut |e| { e.count(&mut |e| if let E::Tmp { id, .. } = e { if let Some(k) = n.get_mut(id) { k.1 += 1; } }); });
    lists(v, &mut |v| {
        let mut i = 0;
        while i < v.len() {
            for id in sites(v, i) {
                let (k, all) = n[&id];
                if k != all && !(k == 2 && again(v, i, id, all - 2)) { break; }
                let A::S(_, S::Set(q, t)) = v.remove(i + 1) else { unreachable!() };
                if let A::S(_, S::Extract(ds, _)) = &mut v[i] { for d in ds.iter_mut() { if d.0.as_ref() == Some(&t) { d.0 = Some(q.clone()); } } }
            }
            i += 1;
        }
    });
}
/// Every expression, including destinations.
pub fn each(v: &[A], f: &mut dyn FnMut(&X)) {
    for a in v {
        match a {
            A::S(_, s) => { for e in s.exprs() { f(e); } match s { S::Set(d, _) => f(d), S::Extract(ds, _) => for d in ds { if let Some(d) = &d.0 { f(d); } }, _ => {} } }
            A::If(c, a, b) => { f(c); each(a, f); each(b, f); }
            A::Loop(_, h, b) => { match h { Head::Ever => {} Head::While(c) | Head::Until(c) => f(c), Head::For { v, a, b, cond, .. } | Head::Seq { v, a, b, cond } => { f(v); f(a); f(b); if let Some(c) = cond { f(c); } } } each(b, f); }
            A::Block(_, a, b) => { each(a, f); each(b, f); }
            A::Ret(_, v) | A::Resume(v) => for e in v { f(e); },
            A::Select(e, arms, d) => { f(e); for (_, b) in arms { each(b, f); } each(d, f); }
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => each(b, f),
            _ => {}
        }
    }
}

/// `v` stepped by one: (value, down).
pub fn step(e: &X) -> Option<(X, bool)> {
    let one = |e: &X| matches!(**e, E::K(1) | E::KK(1));
    match &**e { E::Bin { op: Op::Add, a, b, .. } if one(b) => Some((a.clone(), false)), E::Bin { op: Op::Sub, a, b, .. } if one(b) => Some((a.clone(), true)), _ => None }
}

/// The FOR whose control value goes round on the stack.
fn for_loop(id: usize, head: &Head, body: &[A], before: &[A]) -> Option<(Head, Vec<A>)> {
    let A::S(_, S::Set(t, init)) = before.last()? else { return None };
    // `v ← 1; DO ...; IF v >= 9 THEN EXIT; v ← v + 1; ENDLOOP`
    if let (E::Loc { lvl: 0, n: 1, v: 1.., .. }, E::K(lo), Head::Ever, [mid @ .., A::If(c, a, e), A::S(_, S::Set(t2, next))]) = (&**t, &**init, head, body) {
        if let (E::Bin { op, a: v, b: hi, .. }, Some((s, down))) = (&**c, step(next)) { if let E::K(h) = &**hi {
            let ends = match (op, down) { (Op::Ge | Op::Eq, false) => lo <= h, (Op::Le | Op::Eq, true) => lo >= h, _ => false };
            if t == t2 && v == t && s == *t && ends && is_exit(a, id) && e.is_empty() && count(mid, &A::Next(id)) == 0 && !sets(mid, t) {
                return Some((Head::For { v: t.clone(), a: init.clone(), b: hi.clone(), closed: true, open: false, down, cond: None }, mid.to_vec()));
            }
        } }
    }
    // `v ← n; WHILE v > a DO v ← v - 1; ... ENDLOOP`: from the end down
    if let E::Loc { lvl: 0, n: 1, v: 1.., .. } | E::Tmp { n: 1, .. } = &**t {
        let (c, k) = match (head, body.first()) {
            (Head::Until(c), _) => (Some(c.clone()), 0),
            (Head::While(c), _) => (Some(not(c)), 0),
            (Head::Ever, Some(A::If(c, a, b))) if is_exit(a, id) && b.is_empty() => (Some(c.clone()), 1),
            _ => (None, 0),
        };
        if let (Some(c), Some(A::S(_, S::Set(v, next)))) = (c, body.get(k)) {
            // `v ← a; WHILE v + 1 < b DO v ← v + 1; ... ENDLOOP`: (a..b), and (a..b] where the value goes round on the stack
            if let (E::Bin { op, a, b: end, .. }, Some((from, down))) = (&*c, step(next)) {
                let both = a == next && *op == if down { Op::Le } else { Op::Ge };
                let last = matches!(body.last(), Some(A::S(_, S::Set(t2, back))) if t2 == t && back == v);
                if from == *t && matches!(&**v, E::Loc { lvl: 0, n: 1, v: 1.., .. } | E::Tmp { n: 1, .. }) && (v == t && both || v != t && last && (a == next || a == t && !down) && *op == if down { Op::Le } else { Op::Ge }) {
                    let mut rest = body[k + 1..].to_vec();
                    if v != t {
                        rest.pop();
                        if let Some(A::Block(l, b, h)) = rest.last().cloned() { if h.is_empty() {
                            let mut b2 = b;
                            swap(&mut b2, &A::Goto(l), &A::Next(id), false);
                            if count(&b2, &A::Goto(l)) == 0 { rest.pop(); rest.extend(b2); }
                        } }
                    }
                    let mine = |e: &X| if let E::Tmp { id, .. } = &**t { e.uses_tmp(*id) > 0 } else { e.any(&mut |e| *e == **t) };
                    if !sets(&rest, v) && !sets(&rest, t) && !mine(end) && (v == t || matches!(&**t, E::Tmp { id, .. } if uses(&rest, *id) == 0)) {
                        let cond = until_first(&mut rest, id);
                        // (one with no name counts only)
                        let v = match &**v { E::Tmp { id, .. } => if down || v == t || uses(&rest, *id) > 0 || cond.is_some() { return None; } else { x(E::K(0)) }, _ => v.clone() };
                        return Some((Head::For { v, a: init.clone(), b: end.clone(), closed: a == t, open: true, down, cond }, rest));
                    }
                }
            }
            // (or with the value on the stack: `t ← n; WHILE t > a DO v ← t - 1; ...; t ← v ENDLOOP`)
            if let (E::Bin { op: Op::Le, a, b: lo, .. }, E::Tmp { id: tid, .. }, E::Loc { lvl: 0, n: 1, v: 1.., .. }, true, Some(A::S(_, S::Set(t2, back)))) = (&*c, &**t, &**v, step(next) == Some((t.clone(), true)), body.last()) {
                let mut rest = body[k + 1..body.len().max(k + 2) - 1].to_vec();
                if let Some(A::Block(l, b, h)) = rest.last().cloned() { if h.is_empty() {
                    let mut b2 = b;
                    swap(&mut b2, &A::Goto(l), &A::Next(id), false);
                    if count(&b2, &A::Goto(l)) == 0 { rest.pop(); rest.extend(b2); }
                } }
                if a == t && t2 == t && back == v && !sets(&rest, v) && uses(&rest, *tid) == 0 && lo.uses_tmp(*tid) == 0 {
                    let cond = until_first(&mut rest, id);
                    return Some((Head::For { v: v.clone(), a: init.clone(), b: lo.clone(), closed: false, open: false, down: true, cond }, rest));
                }
            }
            if let (E::Bin { op: Op::Le, a, b: lo, .. }, true) = (&*c, v == t && step(next) == Some((t.clone(), true))) {
                let mut rest = body[k + 1..].to_vec();
                if a == t && !sets(&rest, t) && !lo.any(&mut |e| *e == **t) {
                    let cond = until_first(&mut rest, id);
                    return Some((Head::For { v: t.clone(), a: init.clone(), b: lo.clone(), closed: false, open: false, down: true, cond }, rest));
                }
            }
        }
    }
    let E::Tmp { id: tid, .. } = &**t else { return None };
    let mut body = body.to_vec();
    // the last statement steps the value
    let A::S(_, S::Set(t2, next)) = body.last()?.clone() else { return None };
    if t2 != *t { return None; }
    body.pop();
    // jumps to the step are LOOPs
    if let Some(A::Block(l, b, h)) = body.last().cloned() {
        if h.is_empty() {
            let mut b2 = b;
            swap(&mut b2, &A::Goto(l), &A::Next(id), false);
            if count(&b2, &A::Goto(l)) == 0 { body.pop(); body.extend(b2); }
        }
    }
    // an early test, before the control variable has its value
    let mut first: Option<X> = match head { Head::Until(c) => Some(c.clone()), Head::While(c) => Some(not(c)), _ => None };
    if first.is_none() { if let Some(A::If(c, a, b)) = body.first() { if is_exit(a, id) && b.is_empty() && c.uses_tmp(*tid) > 0 { first = Some(c.clone()); body.remove(0); } } }
    let (mut init, mut next) = (init.clone(), next);
    let var = match body.first() {
        Some(A::S(_, S::Set(v, s))) if s == t => { let v = v.clone(); body.remove(0); Some(v) }
        // `FOR v ← a.next, v.next`, which fetch it in one place
        Some(A::S(_, S::Set(v, s))) if first.is_none() && !s.acts() && s.uses_tmp(*tid) == 1 && matches!(&**v, E::Loc { .. }) && next == *v && !s.any(&mut |e| *e == **v) => {
            let v = v.clone();
            init = map_tmp(s, *tid, &init);
            next = map_tmp(s, *tid, &next);
            body.remove(0);
            Some(v)
        }
        _ => None,
    };
    // the value on the stack is the variable's
    if let Some(v) = &var { if !sets(&body, v) { let id = *tid; body = map(&body, &mut |e| map_tmp(e, id, v)); } }
    // a loop that only counts has no variable
    let vx = var.clone().unwrap_or_else(|| t.clone());
    let lone = var.is_none();
    if let Some(c) = first {
        // [a..b), and from the end down (a..b]
        if let E::Bin { op, a, b, .. } = &*c {
            if let (Some((s, down)), true) = (step(&next), a == t && b.uses_tmp(*tid) == 0) {
                let ok = matches!((op, down), (Op::Ge, false) | (Op::Lt | Op::Le, true));
                if ok && (s == vx) && uses(&body, *tid) == 0 || ok && lone && s == *t {
                    if down { return Some((Head::For { v: vx, a: init.clone(), b: b.clone(), closed: true, open: *op == Op::Le, down, cond: until_first(&mut body, id) }, body)); }
                    let cond = until_first(&mut body, id);
                    return Some((Head::For { v: vx, a: init.clone(), b: b.clone(), closed: false, open: false, down, cond }, body));
                }
            }
        }
        return None;
    }
    if lone { return None; }
    // [a..b]: the test is at the end
    if let (Some((s, down)), Some(A::If(c, a, e))) = (step(&next), body.last().cloned()) {
        if s == vx && is_exit(&a, id) && e.is_empty() && uses(&body, *tid) == 0 {
            // (other reasons to leave come before it)
            let (early, c) = match &*c { E::OrIf(p, q) => (Some(p.clone()), q.clone()), _ => (None, c.clone()) };
            if let E::Bin { op, a, b, .. } = &*c {
                if *a == vx && matches!((op, down), (Op::Ge | Op::Eq, false) | (Op::Le | Op::Eq, true)) {
                    body.pop();
                    if let Some(p) = early { body.push(A::If(p, vec![A::Exit(id)], vec![])); }
                    let cond = until_first(&mut body, id);
                    return Some((Head::For { v: vx, a: init.clone(), b: b.clone(), closed: true, open: false, down, cond }, body));
                }
            }
        }
    }
    if uses(&body, *tid) != 0 || next.uses_tmp(*tid) != 0 { return None; }
    let cond = until_first(&mut body, id);
    // `FOR v IN [a..b)` over long numbers: the limit has a temporary
    if let (Some((s, down)), Some(c), 2) = (step(&next), &cond, vx.words()) {
        let (c, more) = match &**c { E::OrIf(p, q) => (p, Some(q.clone())), _ => (c, None) };
        if let E::Bin { op, a, b, .. } = &**c {
            if s == vx && *a == vx && down && *op == Op::Le && !b.acts() { return Some((Head::For { v: vx, a: init.clone(), b: b.clone(), closed: true, open: true, down, cond: more }, body)); }
            if s == vx && *a == vx && !down && *op == Op::Ge && matches!(&**b, E::Tmp { .. } | E::KK(_)) { return Some((Head::For { v: vx, a: init.clone(), b: b.clone(), closed: false, open: false, down, cond: more }, body)); }
        }
    }
    Some((Head::Seq { v: vx, a: init.clone(), b: next, cond }, body))
}
/// Statements with every expression mapped.
pub fn map(v: &[A], f: &mut dyn FnMut(&X) -> X) -> Vec<A> {
    v.iter().map(|a| match a {
        A::S(pc, s) => A::S(*pc, s.map(f)),
        A::If(c, a, b) => { let c = f(c); let a = map(a, f); A::If(c, a, map(b, f)) }
        A::Block(l, a, b) => { let a = map(a, f); A::Block(*l, a, map(b, f)) }
        A::Loop(id, h, b) => {
            let h = match h {
                Head::Ever => Head::Ever,
                Head::While(c) => Head::While(f(c)),
                Head::Until(c) => Head::Until(f(c)),
                Head::For { v, a, b, closed, open, down, cond } => Head::For { v: v.clone(), a: f(a), b: f(b), closed: *closed, open: *open, down: *down, cond: cond.as_ref().map(&mut *f) },
                Head::Seq { v, a, b, cond } => Head::Seq { v: v.clone(), a: f(a), b: f(b), cond: cond.as_ref().map(&mut *f) },
            };
            A::Loop(*id, h, map(b, f))
        }
        A::Select(e, arms, d) => { let e = f(e); let arms = arms.iter().map(|(k, b)| (k.iter().map(&mut *f).collect(), map(b, f))).collect(); A::Select(e, arms, map(d, f)) }
        A::Enable(k, b) => A::Enable(*k, map(b, f)),
        A::Scope(k, b) => A::Scope(*k, map(b, f)),
        A::Catch(k, b) => A::Catch(*k, map(b, f)),
        A::Ret(pc, v) => A::Ret(*pc, v.iter().map(&mut *f).collect()),
        A::Resume(v) => A::Resume(v.iter().map(&mut *f).collect()),
        a => a.clone(),
    }).collect()
}
/// Whether statements assign to a variable.
fn sets(v: &[A], d: &X) -> bool {
    v.iter().any(|a| match a {
        A::S(_, S::Set(t, x)) => t == d || x.any(&mut |e| matches!(e, E::Set(t, _) if t == d)),
        A::S(_, S::Extract(ds, _)) => ds.iter().any(|t| t.0.as_ref() == Some(d)),
        A::If(_, a, b) | A::Block(_, a, b) => sets(a, d) || sets(b, d),
        A::Loop(_, h, b) => matches!(h, Head::For { v, .. } | Head::Seq { v, .. } if v == d) || sets(b, d),
        A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => sets(b, d),
        A::Select(_, arms, o) => arms.iter().any(|a| sets(&a.1, d)) || sets(o, d),
        _ => false,
    })
}
fn until_first(body: &mut Vec<A>, id: usize) -> Option<X> {
    if let Some(A::If(c, a, b)) = body.first() { if is_exit(a, id) && b.is_empty() { let c = c.clone(); body.remove(0); return Some(c); } }
    None
}

/// A constant's value.
fn konst(e: &X) -> Option<u32> {
    match &**e {
        E::K(k) => Some(*k as u32),
        E::KK(k) => Some(*k as u32),
        E::Cat(v) => if let [a, b] = &v[..] { if let (E::K(a), E::K(b)) = (&**a, &**b) { Some(*a as u32 & 0xffff | (*b as u32) << 16) } else { None } } else { None },
        _ => None,
    }
}

/// The pcs of the statements in `a`.
pub fn span(a: &A) -> (usize, usize) { pcs(a, None) }
/// The same, with a RETURN where the last call in it is.
struct Ends<'a> { rets: BTreeMap<usize, usize>, tests: &'a Tests }
/// Conditions, told apart by where they are and not by what they say.
type Tests = std::cell::RefCell<Vec<(X, usize)>>;
fn test_at(t: &Tests, c: &X) -> Option<usize> { t.borrow().iter().find(|q| std::rc::Rc::ptr_eq(&q.0, c)).map(|q| q.1) }
fn reach(a: &A, ends: &Ends) -> (usize, usize) { pcs(a, Some(ends)) }
fn pcs(a: &A, last: Option<&Ends>) -> (usize, usize) {
    let mut r = (usize::MAX, 0);
    let mut add = |p: (usize, usize)| { r.0 = r.0.min(p.0); r.1 = r.1.max(p.1); };
    if let (Some(l), A::If(c, ..) | A::Select(c, ..)) = (last, a) { if let Some(pc) = test_at(l.tests, c) { add((pc, pc)); } }
    match a {
        A::Ret(pc, v) if last.is_some() => {
            let mut at = 0;
            for e in v { e.count(&mut |e| if let E::Call(c) = e { at = at.max(c.pc as usize); }); }
            // (the ENABLE around `RETURN[a]` covers a, and what gives the lock
            // back, and not the RET)
            let end = last.and_then(|l| l.rets.get(pc)).copied().unwrap_or(*pc);
            let at = if at > 0 { at } else if end <= *pc { end } else { end - 1 };
            add((at, at));
        }
        A::S(pc, _) | A::Ret(pc, _) => add((*pc, *pc)),
        A::If(_, a, b) | A::Block(_, a, b) => for k in a.iter().chain(b) { add(pcs(k, last)); },
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => for k in b { add(pcs(k, last)); },
        A::Select(_, arms, d) => { for (_, b) in arms { for k in b { add(pcs(k, last)); } } for k in d { add(pcs(k, last)); } }
        _ => {}
    }
    r
}

/// What comes before a block whose end is outside an ENABLE goes into the
/// block, so that the ENABLE can end in it.
fn sink(v: &mut Vec<A>, part: &dyn Fn(&A) -> bool, within: &dyn Fn(&A) -> bool) {
    let hit: Vec<usize> = v.iter().enumerate().filter(|(_, a)| part(a)).map(|(i, _)| i).collect();
    let (Some(&lo), Some(&hi)) = (hit.first(), hit.last()) else { return };
    if within(&v[hi]) { return; }
    if let A::Block(_, b, x) = &v[hi] {
        if lo < hi && (x.iter().any(part) || b.iter().all(|a| !part(a) || !within(a) && !matches!(a, A::Block(..)))) { return; }
        let before: Vec<A> = v.drain(lo..hi).collect();
        if let A::Block(_, b, _) = &mut v[lo] { b.splice(0..0, before); }
        super::ways::each_list(&mut v[lo], &mut |b| sink(b, part, within));
    } else if lo == hi { super::ways::each_list(&mut v[hi], &mut |b| sink(b, part, within)); }
}

/// `IF c THEN {...; LOOP}; GO TO l` as one statement.
fn rejoin(v: &mut Vec<A>, tests: &Tests) {
    for a in v.iter_mut() { super::ways::each_list(a, &mut |b| rejoin(b, tests)); }
    for i in (1..v.len()).rev() {
        let on = matches!((&v[i - 1], &v[i]), (A::If(c, a, b), A::Goto(_) | A::Next(_)) if b.is_empty() && !falls(a) && test_at(tests, c).is_some());
        if on { let g = v.remove(i); if let A::If(_, _, b) = &mut v[i - 1] { b.push(g); } }
    }
}

/// Put `wrap` around the statements that satisfy `inside`, in the innermost
/// list that holds them all, and around those next to them that are `within`.  False when there are none.
/// Take what comes first and last in the statements `on` says out of them, so
/// that an ENABLE can end between.
fn flatten(v: &mut Vec<A>, on: &dyn Fn(&A) -> bool, aims: &dyn Fn(usize, &A) -> bool, tests: &Tests) {
    let mut i = 0;
    while i < v.len() {
        if !on(&v[i]) { i += 1; continue; }
        match v[i].clone() {
            A::Block(k, mut b, x) => {
                let g = A::Goto(k);
                let n = b.iter().take_while(|a| count(std::slice::from_ref(a), &g) == 0 && !aims(k, a)).count().min(b.len().saturating_sub(1));
                let mut new: Vec<A> = b.drain(..n).collect();
                if !x.is_empty() && !falls(&b) && !x.iter().any(|a| aims(k, a)) { new.push(A::Block(k, b, vec![])); new.extend(x); } else { new.push(A::Block(k, b, x)); }
                if new.len() > 1 { v.splice(i..=i, new); continue; }
            }
            A::If(c, a, b) if !a.is_empty() && !b.is_empty() && (!falls(&a) || !falls(&b)) => {
                // (a jump away stays with its test)
                let away = |v: &[A]| matches!(v, [A::Goto(_) | A::Next(_)]);
                let (c, a, b) = if !falls(&a) && !(away(&b) && !away(&a)) { (c, a, b) } else {
                    let (n, at) = (not(&c), test_at(tests, &c));
                    if let Some(pc) = at { tests.borrow_mut().push((n.clone(), pc)); }
                    (n, b, a)
                };
                let new = std::iter::once(A::If(c, a, vec![])).chain(b);
                v.splice(i..=i, new);
                continue;
            }
            _ => {}
        }
        match &mut v[i] {
            A::If(_, a, b) | A::Block(_, a, b) => { flatten(a, on, aims, tests); flatten(b, on, aims, tests); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => flatten(b, on, aims, tests),
            A::Select(_, arms, d) => { for a in arms { flatten(&mut a.1, on, aims, tests); } flatten(d, on, aims, tests); }
            _ => {}
        }
        i += 1;
    }
}

/// `deep` says of a statement whether what it consists of may be looked into
/// although `inside` is true of it.
pub fn enclose(v: &mut Vec<A>, inside: &dyn Fn(&A) -> bool, within: &dyn Fn(&A) -> bool, whole: bool, deep: &dyn Fn(&A) -> bool, wrap: &mut dyn FnMut(Vec<A>) -> A) -> bool {
    let hit: Vec<usize> = v.iter().enumerate().filter(|(_, a)| has(a, inside)).map(|(i, _)| i).collect();
    let (Some(&lo), Some(&hi)) = (hit.first(), hit.last()) else { return false };
    let (mut lo, mut hi) = (lo, hi);
    // (what an outer variable is set to first can be its first value)
    while lo > 0 && within(&v[lo - 1]) && !matches!(&v[lo - 1], A::S(_, S::Set(d, _)) if matches!(&**d, E::Loc { lvl: 0, .. })) { lo -= 1; }
    while hi + 1 < v.len() && within(&v[hi + 1]) { hi += 1; }
    if lo == hi && (!inside(&v[lo]) || deep(&v[lo])) {
        let dive = matches!(&v[lo], A::Block(..)) && deep(&v[lo]);
        let mut lists: Vec<&mut Vec<A>> = match &mut v[lo] {
            A::If(_, a, b) | A::Block(_, a, b) => vec![a, b],
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => vec![b],
            A::Select(_, arms, d) => { let mut l: Vec<&mut Vec<A>> = arms.iter_mut().map(|a| &mut a.1).collect(); l.push(d); l }
            _ => vec![],
        };
        // (what a block's EXITS stand for can be a jump in it)
        if dive { lists.truncate(1); }
        let with: Vec<usize> = lists.iter().enumerate().filter(|(_, l)| l.iter().any(|a| has(a, inside))).map(|(i, _)| i).collect();
        // (or, with `whole`, not when the other parts lie in it too)
        let more = whole && lists.iter().enumerate().any(|(i, l)| Some(&i) != with.first() && l.iter().any(|a| within(a)));
        if with.len() == 1 && !more { return enclose(lists[with[0]], inside, within, whole, deep, wrap); }
    }
    // a lock taken in it is also released in it
    let held = v[lo..=hi].iter().rev().find_map(|a| match a { A::S(_, S::Lock(_)) => Some(true), A::S(_, S::Unlock(_)) => Some(false), _ => None });
    let hi = if held == Some(true) && matches!(v.get(hi + 1), Some(A::S(_, S::Unlock(_)))) { hi + 1 } else { hi };
    let part: Vec<A> = v.drain(lo..=hi).collect();
    v.insert(lo, wrap(part));
    true
}
pub fn has(a: &A, f: &dyn Fn(&A) -> bool) -> bool {
    f(a) || match a {
        A::If(_, p, q) | A::Block(_, p, q) => p.iter().chain(q).any(|k| has(k, f)),
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => b.iter().any(|k| has(k, f)),
        A::Select(_, arms, d) => arms.iter().any(|a| a.1.iter().any(|k| has(k, f))) || d.iter().any(|k| has(k, f)),
        _ => false,
    }
}

pub type Labels = HashMap<usize, String>;

/// `WITH z: list.First[] SELECT FROM`: what is selected on has its value from a
/// call, which stands for `z` in the arms too, so it is made again there.  Such
/// tests of a value kept from the call are a SELECT on the call's tag.
pub fn select_calls(v: &mut Vec<A>) -> bool {
    // (where each is says nothing of what it is)
    fn plain(e: &X) -> X { let e = x(e.map(&mut |k| plain(k))); if let E::Call(c) = &*e { x(E::Call(std::rc::Rc::new(Call { pc: 0, ..(**c).clone() }))) } else { e } }
    fn tested(a: &A, t: u32) -> Option<(X, Vec<(Vec<X>, Vec<A>)>, Vec<A>)> {
        let of = |on: &X| matches!(&**on, E::Bin { op: Op::Shift, a, b, .. } if matches!(&**a, E::Sub { e, n: 1, .. } if matches!(&**e, E::Tmp { id, .. } if *id == t)) && matches!(&**b, E::K(0xFFF1..)));
        match a {
            A::Select(on, arms, other) if of(on) => Some((on.clone(), arms.clone(), other.clone())),
            A::If(c, p, q) => {
                let E::Bin { op: op @ (Op::Eq | Op::Ne), w: 1, a: on, b: k, .. } = &**c else { return None };
                if !of(on) || !matches!(&**k, E::K(_)) { return None; }
                let (p, q) = if *op == Op::Eq { (p, q) } else { (q, p) };
                let (mut arms, mut other) = (vec![(vec![k.clone()], p.clone())], q.clone());
                // (what follows the test is for each that gets there: the same
                // statement at the ends of several arms has its code once)
                if let [a, after @ ..] = &q[..] { if let Some((o, mut more, mut rest)) = tested(a, t) { if o == *on && (after.len() <= 2 || more.iter().all(|a| !falls(&a.1))) {
                    for b in more.iter_mut().map(|a| &mut a.1).chain([&mut rest]) { if falls(b) { b.extend(after.iter().cloned()); } }
                    arms.extend(more);
                    other = rest;
                } } }
                Some((on.clone(), arms, other))
            }
            _ => None,
        }
    }
    // `t ← z.a; IF t = b THEN ...` is one on a field of it
    fn on_field(v: &mut Vec<A>) {
        let Some(A::S(_, S::Set(d, e))) = v.first() else { return };
        let E::Tmp { id, .. } = **d else { return };
        if !e.any(&mut |e| matches!(e, E::Sub { e, .. } if matches!(&**e, E::Call(_)))) { return; }
        fn arms(v: &[A], id: u32, to: &mut Vec<(Vec<X>, Vec<A>)>) -> Vec<A> {
            if let Some(A::If(c, p, q)) = v.first() { if let E::Bin { op: op @ (Op::Eq | Op::Ne), a, b, .. } = &**c {
                let (p, q) = if *op == Op::Eq { (p, q) } else { (q, p) };
                if matches!(&**a, E::Tmp { id: i, .. } if *i == id) && b.uses_tmp(id) == 0 && !b.acts() && uses(p, id) == 0 && (v.len() == 1 || !falls(p)) {
                    to.push((vec![b.clone()], p.clone()));
                    let rest: Vec<A> = q.iter().chain(&v[1..]).cloned().collect();
                    return if q.is_empty() || v.len() == 1 || falls(q) { arms(&rest, id, to) } else { q.clone() };
                }
            } }
            v.to_vec()
        }
        let mut found = vec![];
        let rest = arms(&v[1..], id, &mut found);
        if found.len() < 2 || uses(&rest, id) > 0 { return; }
        *v = vec![A::Select(e.clone(), found, rest)];
    }
    let mut some = false;
    for a in v.iter_mut() {
        let mut new = false;
        super::ways::each_list(a, &mut |b| new |= select_calls(b));
        if let (A::Loop(id, _, b), true) = (a, new) { let id = *id; tail(b, &A::Next(id), &[]); }
        some |= new;
    }
    let mut i = 0;
    while i + 1 < v.len() {
        i += 1;
        let A::S(_, S::Set(d, call)) = &v[i - 1] else { continue };
        let (E::Tmp { id, .. }, E::Call(_)) = (&**d, &**call) else { continue };
        let Some((on, arms, other)) = tested(&v[i], *id) else { continue };
        let call = plain(call);
        // it is made again in an arm, and what is kept of it is only for the tests
        let mut again = false;
        for (_, b) in &arms { each(b, &mut |e| again |= e.any(&mut |e| matches!(e, E::Sub { e, .. } if matches!(&**e, E::Call(_)) && plain(e) == call))); }
        if !again || arms.iter().map(|a| uses(&a.1, *id)).sum::<u32>() + uses(&other, *id) + uses(&v[i + 1..], *id) > 0 { continue; }
        let E::Bin { a: word, b: by, .. } = &*on else { continue };
        let (E::Sub { off, .. }, E::K(by)) = (&**word, &**by) else { continue };
        let tag = x(E::Bits { e: x(E::Sub { e: call, off: *off, n: 1 }), pos: 0, size: 16 - by.wrapping_neg() as u32 });
        let mut arms = arms;
        for a in arms.iter_mut() { on_field(&mut a.1); }
        v[i] = A::Select(tag, arms, other);
        v.remove(i - 1);
        some = true;
    }
    some
}
