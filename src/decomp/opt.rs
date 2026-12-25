//! Tidying blocks: compiler temporaries become expressions again, tests
//! joined by jumps become AND and OR, and values chosen by jumps become IF
//! expressions.

use super::ir::*;
use super::render::Ren;
use super::lift::{Kind, Proc};
use super::place::*;
use super::sym::{Field, Ty};
use anyhow::{bail, Result};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use std::rc::Rc;
pub fn run(cx: &Cx, p: &mut Proc) -> Result<()> {
    super::big::run(cx, p)?;
    signals(cx, p);
    fills(cx, p);
    locks(cx, p);
    reachable(cx, p);
    while dead(p) {}
    super::rows::values(cx, p);
    super::rows::joins(cx, p);
    super::rows::run(cx, p, true);
    tails(cx, p);
    webs(cx, p)?;
    params(cx, p);
    halves(cx, p);
    kept(cx, p);
    let mut first = true;
    for _ in 0..200 {
        let mut again = dead(p) | narrows(p) | or_errors(p);
        // `v ← 1; IF v` rather than `v ← 1; IF 1`
        if first { again |= copies(p); }
        first = false;
        again |= packed(cx, p);
        again |= pieces(cx, p);
        again |= shared_store(p);
        again |= steps(p);
        again |= inline(p);
        again |= copies(p);
        again |= pairs(cx, p) | whole(p);
        again |= zones(cx, p);
        if cx.sym.is_none() { again |= decided(p); }
        again |= thread(p);
        again |= shorts(cx, p);
        again |= diamonds(p, false);
        if !again { again = pull(p); }
        if !again { again = diamonds(p, true); }
        if !again { again = coalesce(p, &[]); }
        if !again { break; }
    }
    super::rows::run(cx, p, false);
    // `v ← TRUE; IF v`, where the code tests the value it has just stored
    for b in p.b.iter_mut() {
        let T::If(c, ..) = &mut b.t else { continue };
        let E::Bin { op, num, w: 1, a, b: z } = &**c else { continue };
        let Some((_, S::Set(d, v))) = b.s.last() else { continue };
        if let (E::K(_), E::K(_), E::Loc { v: 1.., .. }) = (&**a, &**z, &**d) { if a == v { *c = x(E::Bin { op: *op, num: *num, w: 1, a: d.clone(), b: z.clone() }); } }
    }
    names(p);
    resumes(cx, p);
    returned(cx, p);
    extracts(cx, p);
    split(cx, p);
    while dead(p) | inline(p) {}
    parts(cx, p);
    types(cx, p);
    super::rows::settle(cx, p);
    super::rows::vars(cx, p);
    while dead(p) | inline(p) {}
    one_return(p);
    super::rows::news(cx, p);
    if cx.sym.is_none() { descriptors(cx, p); }
    Ok(())
}
/// A block copied by an instruction whose operands have turned out to be
/// constants: where to, and what.
pub fn copied(e: &X) -> Option<(X, X)> {
    let E::Inst { code, args, .. } = &**e else { return None };
    let ([op @ 0o363..=0o366], [from, n, to]) = (&code[..], &args[..]) else { return None };
    let &E::K(n @ 1..) = &**n else { return None };
    let n = n as u32;
    let at = |p: &X| x(match &**p {
        E::LA { lvl, wd, v } => E::Loc { lvl: *lvl, wd: *wd, n, v: *v },
        E::GA { wd, .. } => E::Glo { wd: *wd, n },
        E::Lp(q) => match &**q { E::LA { lvl, wd, v } => E::Loc { lvl: *lvl, wd: *wd, n, v: *v }, E::GA { wd, .. } => E::Glo { wd: *wd, n }, _ => E::Mem { p: p.clone(), off: 0, n } },
        _ => E::Mem { p: p.clone(), off: 0, n },
    });
    fn constant(from: &X, n: u32) -> Option<X> {
        Some(x(match &**from {
            E::K(wd) => E::Code { wd: *wd as u32, i: None, n },
            E::Cond { c, a, b, n: 1 } => E::Cond { c: c.clone(), a: constant(a, n)?, b: constant(b, n)?, n },
            E::Call(c) if c.to == Callee::Sys(0o46) => return Some(from.clone()),
            E::Case { on, arms, other, n: 1 } => E::Case { on: on.clone(), arms: arms.iter().map(|(l, v)| Some((l.clone(), constant(v, n)?))).collect::<Option<_>>()?, other: constant(other, n)?, n },
            _ => return None,
        }))
    }
    let v = if *op < 0o365 { at(from) } else { constant(from, n)? };
    Some((at(to), v))
}
/// Descriptors of the module's own signals and procedures in code without
/// symbols, where the parts have come together only now.
fn descriptors(cx: &Cx, p: &mut Proc) {
    fn go(cx: &Cx, e: &X, phrase: bool) -> X {
        let e = x(e.map(&mut |k| go(cx, k, phrase)));
        match &*e {
            // what a catch phrase is for
            E::Bin { op: op @ (Op::Eq | Op::Ne), num, w: 2, a, b } if phrase && matches!(&**a, E::Loc { lvl: 0, wd: 1, n: 2, .. }) => {
                let E::Cat(v) = &**b else { return e };
                let [g, k] = &v[..] else { return e };
                let (E::GA { wd: 0, long: false }, E::K(k)) = (&**g, &**k) else { return e };
                x(E::Bin { op: *op, num: *num, w: 2, a: a.clone(), b: x(E::SDesc(*k as u32)) })
            }
            // (both halves are arguments of their own where ways meet)
            E::Call(c) if c.args.len() > 1 => {
                let mut c = (**c).clone();
                let mut i = 0;
                while i + 1 < c.args.len() {
                    let pair = x(E::Cat(vec![c.args[i].clone(), c.args[i + 1].clone()]));
                    if let d @ E::PDesc(_) = &*super::lift::desc(cx.u, pair) { c.args.splice(i..i + 2, [x(d.clone())]); }
                    i += 1;
                }
                x(E::Call(c.into()))
            }
            _ => e,
        }
    }
    let phrase = matches!(p.kind, Kind::Catch(_));
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() {
            *s = s.map(&mut |e| go(cx, e, phrase));
            if let S::Do(e) = s { if let Some((d, v)) = copied(e) { *s = S::Set(d, v); } }
        }
        b.t = b.t.map(&mut |e| go(cx, e, phrase));
    }
}

/// Two values loaded by one instruction and then only used one by one (two
/// arguments, say) are each a temporary of its own.
fn halves(cx: &Cx, p: &mut Proc) {
    let (_, d) = counts(p);
    for i in 0..p.b.len() {
        let mut k = 0;
        while k < p.b[i].s.len() {
            k += 1;
            let (pc, S::Set(t, c)) = p.b[i].s[k - 1].clone() else { continue };
            let E::Tmp { id, n: 2 } = &*t else { continue };
            let v = match &*c { E::Cat(v) if v.len() == 2 => v.clone(), E::KK(k) => vec![x(E::K(*k as u16)), x(E::K((*k >> 16) as u16))], _ => continue };
            if d.get(id) != Some(&1) { continue; }
            let id = *id;
            // how often it is used as a whole and by halves
            let (mut all, mut half) = (0, 0);
            for b in &p.b { for e in b.s.iter().flat_map(|s| s.1.exprs()).chain(b.t.exprs()) { all += e.uses_tmp(id); e.count(&mut |e| if matches!(e, E::Sub { e, n: 1, .. } if matches!(&**e, E::Tmp { id: i, .. } if *i == id)) { half += 1; }); } }
            if half == 0 || all != half { continue; }
            let q: Vec<X> = v.iter().map(|e| if matches!(&**e, E::K(_)) { e.clone() } else { cx.new_tmp(1, 0) }).collect();
            fn go(e: &X, id: u32, q: &[X]) -> X {
                if let E::Sub { e, off, n: 1 } = &**e { if matches!(&**e, E::Tmp { id: i, .. } if *i == id) { return q[*off as usize].clone(); } }
                if e.uses_tmp(id) == 0 { return e.clone(); }
                x(e.map(&mut |k| go(k, id, q)))
            }
            for b in p.b.iter_mut() { for (_, s) in b.s.iter_mut() { if s.uses(id) > 0 { *s = s.map(&mut |e| go(e, id, &q)); } } b.t = b.t.map(&mut |e| go(e, id, &q)); }
            let sets: Vec<(usize, S)> = q.iter().zip(&v).filter(|(q, _)| matches!(&***q, E::Tmp { .. })).map(|(q, v)| (pc, S::Set(q.clone(), v.clone()))).collect();
            let m = sets.len();
            p.b[i].s.splice(k - 1..k, sets);
            k = k + m - 1;
        }
    }
}

/// The temporaries of the code that are to stay, those with a variable's
/// value first.
fn kept(cx: &Cx, p: &mut Proc) {
    let (u, d) = counts(p);
    let mut all: Vec<(bool, u32, X)> = vec![];
    for b in &p.b { for (_, s) in &b.s { if let S::Set(t, v) = s { if let E::Tmp { id, .. } = &**t {
        if u.get(id) != Some(&1) || d.get(id) != Some(&1) || matches!(&**v, E::K(_) | E::KK(_) | E::LA { .. } | E::GA { .. } | E::Link(_) | E::Row { .. } | E::Tmp { .. }) { continue; }
        all.push((!matches!(&**v, E::Loc { .. }), *id, t.clone()));
    } } } }
    // `THROUGH (a..b]`, whose value goes round on the stack
    let sets: Vec<(X, X)> = p.b.iter().flat_map(|b| &b.s).filter_map(|(_, s)| if let S::Set(d, v) = s { Some((d.clone(), v.clone())) } else { None }).collect();
    for (d, v) in &sets {
        let (E::Tmp { id, n: 1 }, Some((t, _))) = (&**d, super::tree::step(v)) else { continue };
        if matches!(&*t, E::Tmp { .. }) && t != *d && sets.iter().any(|(q, v)| *q == t && v == d) { p.keep.push(*id); }
    }
    all.sort_by_key(|k| k.0);
    for (_, id, t) in all { if cx.asks(super::ways::Kind::Kept, &t) { p.keep.push(id); } }
}

/// The several results of one call or another, taken after both: after each.
fn tails(cx: &Cx, p: &mut Proc) {
    if cx.sym.is_none() { return; }
    let mut all = preds(&p.b);
    for j in 0..p.b.len() {
        let pr = &all[j];
        if pr.len() < 2 || pr.len() > 6 || pr.contains(&j) { continue; }
        let mut id = None;
        let ok = pr.iter().all(|&i| {
            let (T::Jump(_), Some((_, S::Set(d, v)))) = (&p.b[i].t, p.b[i].s.last()) else { return false };
            // (it goes through a temporary of its own)
            let v = match (&**v, p.b[i].s.iter().rev().nth(1)) { (E::Tmp { .. }, Some((_, S::Set(q, c)))) if q == v => c, _ => v };
            let (E::Tmp { id: t, n: 3.. }, E::Call(c)) = (&**d, &**v) else { return false };
            !matches!(c.to, Callee::Sys(_)) && *id.get_or_insert(*t) == *t
        });
        let (true, Some(t)) = (ok, id) else { continue };
        let b = p.b[j].clone();
        let uses = |s: &S| s.exprs().iter().any(|e| e.uses_tmp(t) > 0);
        let ret = matches!(&b.t, T::Ret(v) if v.iter().any(|e| e.uses_tmp(t) > 0));
        if !ret && b.t.exprs().iter().any(|e| e.uses_tmp(t) > 0) { continue; }
        let n = if ret { b.s.len() } else { b.s.iter().rposition(|s| uses(&s.1)).map_or(0, |k| k + 1) };
        if n > 8 || !ret && n == 0 || b.s[..n].iter().any(|s| s.1.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Call(_))))) { continue; }
        let pr = pr.clone();
        for i in pr {
            p.b[i].s.extend(b.s[..n].iter().cloned());
            if ret { p.b[i].t = b.t.clone(); p.b[i].end += 1; }
        }
        p.b[j].s.drain(..n);
        if ret { all = preds(&p.b); }
    }
}

/// A nested procedure's results that a catch phrase resumes with: what the
/// call leaves on the stack wasn't known when it was read.
fn resumes(cx: &Cx, p: &mut Proc) {
    let Some(sy) = cx.sym else { return };
    for b in p.b.iter_mut() {
        let T::Resume(v) = &b.t else { continue };
        if !v.is_empty() { continue; }
        let Some((_, S::Do(e))) = b.s.last() else { continue };
        let E::Call(c) = &**e else { continue };
        if c.n > 0 || matches!(c.to, Callee::Sys(_)) { continue; }
        let n: u32 = sy.args(cx.callee_type(&c.to), true).unwrap_or_default().iter().map(|f| sy.words(f.ty)).sum();
        if n == 0 { continue; }
        let mut c = (**c).clone();
        c.n = n;
        b.s.pop();
        b.t = T::Resume(vec![x(E::Call(Rc::new(c)))]);
    }
}

/// A value of several words on the stack that is stored through a pointer from
/// its end: `p.a ← f[]`.
fn pieces(cx: &Cx, p: &mut Proc) -> bool {
    let mut any = false;
    // (several results of a call go to their places one by one)
    let mut several = BTreeSet::new();
    for (_, s) in p.b.iter().flat_map(|b| &b.s) {
        let S::Set(d, v) = s else { continue };
        if let (E::Tmp { id, .. }, E::Call(c)) = (&**d, &**v) { if xfer(cx, c).and_then(|t| cx.sym?.args(t, true)).is_some_and(|f| f.len() > 1) { several.insert(*id); } }
    }
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i < b.s.len() {
            // where from the pointer, which value, which word of it, how many
            let part = |s: &(usize, S)| -> Option<(X, u32, X, u32, u32)> {
                let S::Set(d, v) = &s.1 else { return None };
                let E::Sub { e, off: at, n: m } = &**v else { return None };
                // (a variable: where it is, from the first word of all)
                let (p, off, n) = match &**d {
                    E::Mem { p, off, n } => (p.clone(), off, n),
                    E::Loc { lvl, wd, n, v: v @ 1.. } => (x(E::LA { lvl: *lvl, wd: 0, v: *v }), wd, n),
                    E::Glo { wd, n } => (x(E::GA { wd: 0, long: false }), wd, n),
                    _ => return None,
                };
                (n == m && matches!(&**e, E::Tmp { id, .. } if !several.contains(id))).then(|| (p, *off, e.clone(), *at, *n))
            };
            let Some((q, off, t, at, n)) = part(&b.s[i]) else { i += 1; continue };
            i += 1;
            if at == 0 || at + n != t.words() || off < at || q.uses_tmp(if let E::Tmp { id, .. } = &*t { *id } else { 0 }) > 0 || q.acts() { continue; }
            let (to, mut left, mut k) = (off - at, at, i);
            while left > 0 {
                let Some((q2, off, t2, at, n)) = b.s.get(k).and_then(part) else { break };
                if q2 != q || t2 != t || off != to + at || at + n != left { break; }
                left = at;
                k += 1;
            }
            if left > 0 { continue; }
            let pc = b.s[k - 1].0;
            let n = t.words();
            let d = match (&b.s[i - 1].1, &*q) {
                (S::Set(d, _), E::LA { lvl, v, .. }) if matches!(&**d, E::Loc { .. }) => E::Loc { lvl: *lvl, wd: to, n, v: *v },
                (S::Set(d, _), E::GA { .. }) if matches!(&**d, E::Glo { .. }) => E::Glo { wd: to, n },
                _ => mem(q, to, n),
            };
            b.s.splice(i - 1..k, [(pc, S::Set(x(d), t))]);
            any = true;
        }
    }
    any
}

/// Elements of packed arrays whose pointer and index have come together only
/// now.
fn packed(cx: &Cx, p: &mut Proc) -> bool {
    fn go(cx: &Cx, e: &X, any: &mut bool) -> X {
        let e = x(e.map(&mut |e| go(cx, e, any)));
        if let E::Inst { code, args, .. } = &*e { if let ([0o151], [p, d]) = (&code[..], &args[..]) { if let Some(e) = cx.elem(p, d) { *any = true; return x(e); } } }
        e
    }
    let mut any = false;
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() {
            if s.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Inst { code, .. } if code[..] == [0o151]))) { *s = s.map(&mut |e| go(cx, e, &mut any)); }
            let S::Do(e) = &*s else { continue };
            let E::Inst { code, args, .. } = &**e else { continue };
            if let ([0o164], [v, p, d]) = (&code[..], &args[..]) { if let Some(e) = cx.elem(p, d) { any = true; *s = S::Set(x(e), v.clone()); } }
        }
        if b.t.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Inst { code, .. } if code[..] == [0o151]))) { b.t = b.t.map(&mut |e| go(cx, e, &mut any)); }
    }
    any
}

/// Descriptors whose two words have come together only now.
fn names(p: &mut Proc) {
    fn go(e: &X) -> X {
        let e = x(e.map(&mut go));
        match &*e {
            E::Cat(v) => if let [d, z] = &v[..] {
                // (one of several, too)
                fn all(e: &X) -> bool { match &**e { E::PDesc(_) => true, E::Cond { a, b, .. } => all(a) && all(b), _ => false } }
                if matches!(**z, E::K(0)) && all(d) { return d.clone(); }
            },
            E::Call(c) if matches!(c.to, Callee::Sys(0o40..=0o45)) => if let Some(E::Cat(v)) = c.args.last().map(|a| &**a) {
                if let [g, k] = &v[..] { if let (E::GA { wd: 0 | 1, .. }, E::K(k)) = (&**g, &**k) {
                    let mut c = (**c).clone();
                    *c.args.last_mut().unwrap() = x(E::SDesc(*k as u32));
                    return x(E::Call(Rc::new(c)));
                } }
            },
            _ => {}
        }
        e
    }
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() { *s = s.map(&mut go); }
        b.t = b.t.map(&mut go);
    }
}

/// The first and last fields of a word, which the code gets by shifting and
/// masking the word.
fn parts(cx: &Cx, p: &mut Proc) {
    fn bits(cx: &Cx, e: &X, pos: u8, size: u8) -> Option<X> {
        if !matches!(&**e, E::Loc { n: 1, .. } | E::Glo { n: 1, .. } | E::Mem { n: 1, .. }) { return None; }
        let b = E::Bits { e: e.clone(), pos: pos as _, size: size as _ };
        cx.place(&b, 0).filter(|p| p.ty != 0 && !p.sel.is_empty()).map(|_| x(b))
    }
    fn go(cx: &Cx, e: &X) -> X {
        if let E::Bin { op, w: 1, a, b, .. } = &**e {
            if let E::K(k) = &**b {
                let (k, s) = (*k, *k as i16);
                let part = match op {
                    Op::Shift if (-15..0).contains(&s) => bits(cx, a, 0, (16 + s) as u8),
                    Op::And if k != 0 && k != 0xFFFF && k & (k + 1) == 0 => {
                        let m = k.trailing_ones() as u8;
                        match &**a {
                            E::Bin { op: Op::Shift, w: 1, a, b, .. } => match &**b { E::K(s) if (*s as i16) < 0 && -(*s as i16) + (m as i16) < 16 => bits(cx, a, 16 - m - (s.wrapping_neg() as u8), m), _ => None },
                            _ => bits(cx, a, 16 - m, m),
                        }
                    }
                    _ => None,
                };
                if let Some(x) = part { return x; }
            }
        }
        x(e.map(&mut |k| go(cx, k)))
    }
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(cx, e)); }
        b.t = b.t.map(&mut |e| go(cx, e));
    }
}

/// Signals of this module compiled with /o: the global frame's address and
/// the signal's number.
fn signals(cx: &Cx, p: &mut Proc) {
    if cx.u.long_globals { return; }
    fn go(cx: &Cx, e: &X) -> X {
        if let E::Cat(v) = &**e { if let [g, k] = &v[..] { if let (E::GA { wd: 0, long: false }, E::K(k)) = (&**g, &**k) { if cx.signals.contains_key(&(*k as u32)) { return x(E::SDesc(*k as u32)); } } } }
        x(e.map(&mut |k| go(cx, k)))
    }
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(cx, e)); }
        b.t = b.t.map(&mut |e| go(cx, e));
    }
}

/// A word stored and copied on to the words after it: `ALL[x]`, unless those
/// are another variable's (`i, j: CARDINAL ← 0`).
fn fills(cx: &Cx, p: &mut Proc) {
    // the word, the destination of the copy, and its source, as one
    let whole = |a: &E, b: &E, c: &E| -> Option<E> { match (a, b, c) {
        (E::Loc { lvl, wd, n: 1, v }, E::Loc { lvl: l2, wd: w2, n, v: v2 }, E::Loc { lvl: l3, wd: w3, n: n3, .. }) if (*v == *v2 || *v == 0 || *v2 == 0) && lvl == l2 && l2 == l3 && wd == w3 && *w2 == wd + 1 && n == n3 => Some(E::Loc { lvl: *lvl, wd: *wd, n: n + 1, v: *v }),
        (E::Glo { wd, n: 1 }, E::Glo { wd: w2, n }, E::Glo { wd: w3, n: n3 }) if wd == w3 && *w2 == wd + 1 && n == n3 && !cx.globals.iter().any(|g| g.bit == w2 * 16) => Some(E::Glo { wd: *wd, n: n + 1 }),
        (E::Mem { p, off, n: 1 }, E::Mem { p: p2, off: o2, n }, E::Mem { p: p3, off: o3, n: n3 }) if p == p2 && p == p3 && off == o3 && *o2 == off + 1 && n == n3 => Some(E::Mem { p: p.clone(), off: *off, n: n + 1 }),
        _ => None,
    } };
    // variables that a copy splits into several still make one
    for b in p.b.iter_mut() {
        let mut k = 1;
        while k < b.s.len() {
            // (the address the copy goes to is computed in between)
            if k > 1 {
                if let (S::Set(a, _), S::Set(t, e), S::Set(_, c)) = (&b.s[k - 2].1, &b.s[k - 1].1, &b.s[k].1) {
                    if matches!((&**a, &**t, &**c), (E::Mem { p, off, n: 1 }, E::Tmp { .. }, E::Mem { p: q, off: o, .. }) if p == q && off == o && matches!(&**p, E::Tmp { .. }) && p != t) && !e.acts() && !e.any(&mut |e| matches!(e, E::Mem { .. })) { b.s.swap(k - 2, k - 1); }
                }
            }
            // `p^ ← ALL[x]` has the pointer from the first store, and loads it again
            if let (S::Set(a, _), S::Set(d, c)) = (&b.s[k - 1].1, &b.s[k].1) {
                if let (E::Mem { p, n: 1, .. }, E::Mem { p: q, off, n }, E::Mem { p: r, .. }) = (&**a, &**d, &**c) {
                    if p == r && p != q && matches!(&**p, E::Tmp { .. }) && b.s[..k - 1].iter().rev().find_map(|s| match &s.1 { S::Set(t, v) if t == p => Some(v == q), _ => None }) == Some(true) {
                        let d = x(E::Mem { p: p.clone(), off: *off, n: *n });
                        let c = c.clone();
                        b.s[k].1 = S::Set(d, c);
                    }
                }
            }
            // (the pointer to an element, kept in a word of the frame for the copy)
            if let S::Set(d, c) = &b.s[k].1 { if let (E::Mem { p: q, off, n }, E::Mem { p: r, off: o, n: m }) = (&**d, &**c) {
                let quiet = |s: &S| matches!(s, S::Set(t, e) if matches!(&**t, E::Tmp { .. } | E::Loc { v: 0, .. }) && t != r && !e.acts() && !e.any(&mut |e| matches!(e, E::Mem { .. })));
                let j = (k.saturating_sub(3)..k).rev().find(|&j| !quiet(&b.s[j].1));
                if let (Some(j), true) = (j, n == m && *off == o + 1 && matches!(&**r, E::Tmp { .. })) {
                    let same = q == r || b.s[j + 1..k].iter().any(|s| matches!(&s.1, S::Set(t, v) if t == q && v == r));
                    if let (S::Set(a, v), true) = (&b.s[j].1, same && j + 1 < k) { if matches!(&**a, E::Mem { p, off: x, n: 1 } if p == r && x == o) && matches!(&**v, E::K(_)) {
                        b.s[k].1 = S::Set(x(E::Mem { p: r.clone(), off: *o, n: n + 1 }), x(E::All(v.clone(), n + 1)));
                        b.s.remove(j);
                        continue;
                    } }
                }
            } }
            if let (S::Set(a, v), S::Set(d, c)) = (&b.s[k - 1].1, &b.s[k].1) {
                if let (Some(e), false) = (whole(a, d, c), v.acts()) {
                    let n = e.words();
                    b.s[k].1 = S::Set(x(e), x(E::All(v.clone(), n)));
                    b.s.remove(k - 1);
                    continue;
                }
            }
            k += 1;
        }
    }
}

/// Types for temporaries that several ways set: what is stored in them, or
/// what is wanted where they are used.
pub fn types(cx: &Cx, p: &Proc) {
    let Some(s) = cx.sym else { return };
    let mut from: BTreeMap<u32, Vec<Ty>> = BTreeMap::new();
    let mut want: BTreeMap<u32, Vec<Ty>> = BTreeMap::new();
    let id = |e: &X| if let E::Tmp { id, .. } = &**e { Some(*id) } else { None };
    let results = if let Kind::Proc(e) = p.kind { cx.procs.get(&e).and_then(|&i| s.args(s.st.id_type(i), true)).unwrap_or_default() } else { vec![] };
    fn calls(cx: &Cx, s: &super::sym::Sym, e: &E, f: &mut dyn FnMut(&X, Ty)) {
        e.count(&mut |e| if let E::Call(c) = e {
            if let Callee::Inline(k) = c.to { for (p, a) in cx.inlines[k as usize].params.iter().zip(&c.args) { f(a, p.ty); } }
            let (t, a) = match &c.to { Callee::Sys(0o41 | 0o43 | 0o45 | 0o52 | 0o56) => (c.args.last().map_or(0, |d| cx.ty(d)), &c.args[..c.args.len().max(1) - 1]), Callee::Sys(_) => (0, &[][..]), to => (cx.callee_type(to), &c.args[..]) };
            if let Some(fs) = s.args(t, false) { for (f1, a) in fs.iter().zip(a) { f(a, f1.ty); } }
        });
    }
    for b in &p.b {
        for (_, st) in &b.s {
            match st {
                S::Set(d, v) => {
                    if let Some(i) = id(d) { if !matches!(&**v, E::K(_) | E::KK(_)) { from.entry(i).or_default().push(cx.ty(v)); } }
                    else if let Some(i) = id(v) { want.entry(i).or_default().push(cx.ty(d)); }
                }
                S::Extract(_, _) => {}
                _ => {}
            }
            for e in st.exprs() { calls(cx, s, e, &mut |a, t| if let Some(i) = id(a) { want.entry(i).or_default().push(t); }); }
        }
        for e in b.t.exprs() { calls(cx, s, e, &mut |a, t| if let Some(i) = id(a) { want.entry(i).or_default().push(t); }); }
        if let T::Ret(v) = &b.t { if v.len() == results.len() { for (a, f) in v.iter().zip(&results) { if let Some(i) = id(a) { want.entry(i).or_default().push(f.ty); } } } }
    }
    let ids: BTreeSet<u32> = from.keys().chain(want.keys()).copied().collect();
    let one = |v: Option<&Vec<Ty>>, known: bool| -> Ty {
        let Some(v) = v else { return 0 };
        let good = |t: Ty| t != 0 && !s.is_unspec(t);
        if known && v.iter().any(|&t| !good(t)) { return 0; }
        let Some(&t) = v.iter().find(|&&t| good(t)) else { return 0 };
        if v.iter().all(|&q| !good(q) || s.same(q, t)) { t } else { 0 }
    };
    for i in ids {
        let n = cx.tmps.borrow().get(&i).map_or(0, |t| t.n);
        let (a, b) = (one(from.get(&i), true), one(want.get(&i), false));
        let t = [a, b].into_iter().find(|&t| t != 0 && s.words(t) == n);
        if let Some(t) = t { if let Some(q) = cx.tmps.borrow_mut().get_mut(&i) { q.ty = t; } }
    }
}

/// Which frame words calls and pointers can reach.
fn reachable(cx: &Cx, p: &Proc) {
    let nested = p.body != super::lift::NO_BODY && cx.sym.is_some_and(|s| super::lift::has_inner(s, p.body)) || matches!(p.kind, Kind::Catch(_));
    if nested { set_shared(None); return; }
    let mut t: BTreeSet<u32> = BTreeSet::new();
    let mut add = |e: &X| e.count(&mut |e| if let E::LA { lvl: 0, wd, v } = e {
        t.insert(*wd);
        if *v == 0 { t.extend(*wd..*wd + 64); }
        for (_, _, f) in p.scope.levels.first().into_iter().flatten() { if f.sei == *v { t.extend(f.bit / 16..(f.bit + f.bits.max(1)).div_ceil(16)); } }
    });
    for b in &p.b { for (_, s) in &b.s { for e in s.exprs() { add(e); } if let S::Set(d, _) = s { add(d); } } for e in b.t.exprs() { add(e); } }
    t.extend(p.reached.iter().copied());
    set_shared(Some(t));
}

/// `t ← v; a ← t`: a stands for t.  And temporaries that hold a variable
/// that doesn't change.
fn copies(p: &mut Proc) -> bool {
    let (u, d) = counts(p);
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut k = 0;
        while k < b.s.len() {
            // t ← a
            if let S::Set(t, a) = &b.s[k].1 {
                if let (E::Tmp { id, .. }, E::Loc { lvl: 0, wd, n, v }) = (&**t, &**a) {
                    if *v != 0 && d.get(id) == Some(&1) && !shared(*wd, *n) && !p.keep.contains(id) {
                        let (id, a) = (*id, a.clone());
                        let mut left = u.get(&id).copied().unwrap_or(0);
                        let mut j = k + 1;
                        while j < b.s.len() && left > 0 { left -= b.s[j].1.uses(id).min(left); if left > 0 && clash(&b.s[j].1, &a) { break; } j += 1; }
                        if j == b.s.len() { left -= b.t.exprs().iter().map(|e| e.uses_tmp(id)).sum::<u32>().min(left); }
                        if left == 0 {
                            for (_, s) in b.s[k + 1..].iter_mut() { if s.uses(id) > 0 { *s = s.map(&mut |e| map_tmp(e, id, &a)); } }
                            b.t = b.t.map(&mut |e| map_tmp(e, id, &a));
                            b.s.remove(k);
                            ch = true;
                            continue;
                        }
                    }
                }
            }
            // t ← v; ...; a ← t, and t is not wanted elsewhere
            if let S::Set(a, t) = &b.s[k].1 {
                if let (E::Tmp { id, .. }, E::Loc { lvl: 0, wd, n, v }) = (&**t, &**a) {
                    if *v != 0 && d.get(id) == Some(&1) && u.get(id).copied().unwrap_or(0) > 1 && k > 0 {
                        let out = shared(*wd, *n);
                        let (id, a) = (*id, a.clone());
                        if let Some(i) = (0..k).rev().find(|&i| matches!(&b.s[i].1, S::Set(q, _) if matches!(&**q, E::Tmp { id: q, .. } if *q == id))) {
                            let S::Set(_, v) = &b.s[i].1 else { unreachable!() };
                            // a is not used or set between
                            let quiet = (i + 1..k).all(|j| !clash(&b.s[j].1, &a) && !b.s[j].1.exprs().iter().any(|e| e.any(&mut |q| *q == *a || matches!((q, &*a), (E::Loc { lvl: 0, wd, n, .. }, E::Loc { wd: w, n: m, .. }) if *wd < w + m && *w < wd + n))));
                            let v = v.clone();
                            let mut left = u[&id];
                            let mut j = i + 1;
                            // a variable that others can reach may change in a call
                            let calls = |e: &X| e.any(&mut |e| matches!(e, E::Call(_)));
                            let mut called = false;
                            while j < b.s.len() && left > 0 { called |= j > k && b.s[j].1.exprs().into_iter().any(calls); left -= b.s[j].1.uses(id).min(left); if left > 0 && j > k && clash(&b.s[j].1, &a) { break; } j += 1; }
                            if j == b.s.len() && left > 0 { called |= b.t.exprs().into_iter().any(calls); left -= b.t.exprs().iter().map(|e| e.uses_tmp(id)).sum::<u32>().min(left); }
                            if quiet && left == 0 && !(out && called) {
                                b.s[i].1 = S::Set(a.clone(), v);
                                b.s.remove(k);
                                for (_, s) in b.s[i + 1..].iter_mut() { if s.uses(id) > 0 { *s = s.map(&mut |e| map_tmp(e, id, &a)); } }
                                b.t = b.t.map(&mut |e| map_tmp(e, id, &a));
                                ch = true;
                                continue;
                            }
                        }
                    }
                }
            }
            k += 1;
        }
    }
    ch
}

/// A temporary copied to or from a variable (or another temporary), where
/// the two never hold different values that are both wanted, is that variable.
fn coalesce(p: &mut Proc, these: &[u32]) -> bool {
    let mut tries: Vec<(u32, X)> = vec![];
    for b in &p.b { for (_, s) in &b.s { if let S::Set(d, v) = s {
        for (t, o) in [(v, d), (d, v)] {
            if let E::Tmp { id, .. } = &**t { if t != o { match &**o {
                E::Loc { lvl: 0, wd, n, v } if *v != 0 && !shared(*wd, *n) => tries.push((*id, o.clone())),
                E::Tmp { .. } => tries.push((*id, o.clone())),
                _ => {}
            } } }
        }
    } } }
    tries.sort_by_key(|t| matches!(&*t.1, E::Tmp { .. }));
    // the control value of a FOR goes round on the stack, and tells it from a WHILE
    let round: Vec<u32> = round(p).into_iter().filter(|i| !these.contains(i)).collect();
    let mut seen: Vec<(u32, X)> = vec![];
    for (id, v) in tries {
        if round.contains(&id) || p.keep.contains(&id) || matches!(&*v, E::Tmp { id, .. } if round.contains(id)) { continue; }
        if seen.iter().any(|s| s.0 == id && s.1 == v) { continue; }
        if !apart(p, id, &v) {
            for b in p.b.iter_mut() {
                for (_, s) in b.s.iter_mut() { *s = rename(s, id, &v); }
                b.s.retain(|(_, s)| !matches!(s, S::Set(d, x) if d == x));
                b.t = b.t.map(&mut |e| map_tmp(e, id, &v));
            }
            return true;
        }
        seen.push((id, v));
    }
    false
}
/// A loop entered at two places: the piece of code that is the second way in
/// is copied for those outside.
pub fn reduce(p: &mut Proc) {
    for _ in 0..8 {
        let succ: Vec<Vec<usize>> = p.b.iter().map(|k| { let mut v = k.t.succs(); v.extend(&k.x); v }).collect();
        let order = super::lift::rpo(&succ, &[0]);
        let mut pos = vec![usize::MAX; p.b.len()];
        for (i, &k) in order.iter().enumerate() { pos[k] = i; }
        // whether `k` is reached without going through `t`
        let around = |t: usize, k: usize| -> bool {
            if t == 0 { return false; }
            let mut seen = vec![false; succ.len()];
            let mut st = vec![0];
            seen[0] = true;
            while let Some(i) = st.pop() { if i == k { return true; } for &j in &succ[i] { if j != t && !seen[j] { seen[j] = true; st.push(j); } } }
            false
        };
        let pr = preds(&p.b);
        let bad = order.iter().find(|&&k| matches!(p.b[k].t, T::Jump(t) if pos[t] <= pos[k] && around(t, k)) && p.b[k].s.len() <= 4 && pr[k].len() > 1 && k != 0).copied();
        // or the block gone back to, when that is the small one
        let bad = bad.or_else(|| order.iter().flat_map(|&k| succ[k].iter().map(move |&t| (k, t))).find(|&(k, t)| t != 0 && pos[t] <= pos[k] && around(t, k) && matches!(p.b[t].t, T::Jump(_)) && p.b[t].s.len() <= 4 && pr[t].len() > 1).map(|e| e.1));
        let Some(k) = bad else { return };
        for &q in &pr[k][1..] {
            if p.b[q].x.contains(&k) { return; }
            let n = p.b.len();
            let copy = p.b[k].clone();
            p.b.push(copy);
            p.b[q].t.retarget(&mut |t| if t == k { n } else { t });
        }
    }
}
/// Temporaries that a loop's variable is set from as each turn begins.
pub fn round(p: &Proc) -> Vec<u32> {
    (0..p.b.len()).filter_map(|j| {
        let Some((_, S::Set(d, v))) = p.b[j].s.first() else { return None };
        let id = match (&**d, &**v) {
            (E::Loc { .. } | E::Tmp { .. }, E::Tmp { id, .. }) => *id,
            // `FOR v IN (a..b]`, `FOR v DECREASING IN [a..b)`
            (E::Loc { lvl: 0, .. } | E::Tmp { .. }, E::Bin { w: 1, .. }) => {
                let Some((t, _)) = super::tree::step(v) else { return None };
                let E::Tmp { id, .. } = &*t else { return None };
                if !p.b.iter().flat_map(|b| &b.s).any(|(_, s)| matches!(s, S::Set(q, x) if *q == t && x == d)) { return None; }
                *id
            }
            // `FOR v ← a.next, v.next`, which fetch it in one place
            (E::Loc { lvl: 0, .. }, E::Mem { p: q, .. }) => {
                let E::Tmp { id, .. } = &**q else { return None };
                let sets: Vec<&X> = p.b.iter().flat_map(|b| &b.s).filter_map(|(_, s)| match s { S::Set(t, x) if t == q => Some(x), _ => None }).collect();
                if sets.len() < 2 || !sets.contains(&d) { return None; }
                *id
            }
            _ => return None,
        };
        loops_back(&p.b, j).then_some(id)
    }).collect()
}
/// Join these temporaries, of loops that are no FOR, to their variables.
pub fn settle(cx: &Cx, p: &mut Proc, these: &[u32]) -> bool {
    let mut ch = false;
    p.keep.retain(|k| !p.b.iter().flat_map(|b| &b.s).any(|(_, s)| matches!(s, S::Set(t, v) if matches!((&**t, &**v), (E::Tmp { id, .. }, E::Tmp { id: v, .. }) if v == k && these.contains(id)))));
    while coalesce(p, these) { ch = true; }
    if ch { while dead(p) | inline(p) | thread(p) {} types(cx, p); }
    ch
}
/// A temporary replaced in a statement, also where it is set.
fn rename(s: &S, id: u32, v: &X) -> S {
    let dest = |d: &X| map_tmp(d, id, v);
    match s {
        S::Set(d, x) => S::Set(dest(d), map_tmp(x, id, v)),
        S::Extract(ds, x) => S::Extract(ds.iter().map(|(d, o, n)| (d.as_ref().map(dest), *o, *n)).collect(), map_tmp(x, id, v)),
        s => s.map(&mut |e| map_tmp(e, id, v)),
    }
}
/// Whether temporary `id` and `v` may differ while both are wanted.
fn apart(p: &Proc, id: u32, v: &X) -> bool {
    let is_t = |e: &E| matches!(e, E::Tmp { id: i, .. } if *i == id);
    let is_v = |e: &E| match (e, &**v) {
        (E::Tmp { id: i, .. }, E::Tmp { id: j, .. }) => i == j,
        (E::Loc { lvl: 0, wd, n, .. }, E::Loc { wd: w, n: m, .. }) => *wd < w + m && *w < wd + n,
        _ => false,
    };
    let is_v = |e: &E| is_v(e) || matches!((e, &**v), (E::LA { lvl: 0, wd, .. }, E::Loc { wd: w, n: m, .. }) if w <= wd && *wd < w + m);
    // an assignment inside an expression is more than this can follow
    let inside = |e: &X| e.any(&mut |e| matches!(e, E::Set(d, _) if d.any(&mut |e| is_t(e) || is_v(e))));
    for b in &p.b { if b.s.iter().any(|(_, s)| s.exprs().into_iter().any(inside)) || b.t.exprs().into_iter().any(inside) { return true; } }
    // (t, v) live at the start of each block
    let mut live = vec![(false, false); p.b.len()];
    let uses = |es: Vec<&X>, l: &mut (bool, bool)| for e in es { l.0 |= e.any(&mut |e| is_t(e)); l.1 |= e.any(&mut |e| is_v(e)); };
    // the effect of a statement on what is live, and whether the two part in it
    let step = |s: &S, l: &mut (bool, bool)| -> bool {
        let mut bad = false;
        let ds: Vec<(&X, Option<&X>)> = match s { S::Set(d, x) => vec![(d, Some(x))], S::Extract(v, _) => v.iter().filter_map(|d| d.0.as_ref()).map(|d| (d, None)).collect(), _ => vec![] };
        for (d, x) in &ds {
            let base = |d: &X| match &**d { E::Sub { e, .. } | E::Bits { e, .. } => e.clone(), _ => (*d).clone() };
            let b = base(d);
            if is_t(&b) { bad |= l.1 && x.is_none_or(|x| x != v); }
            if is_v(&b) { bad |= l.0 && !(**d == *v && x.is_some_and(|x| is_t(x))); }
        }
        for (d, _) in &ds { if is_t(d) { l.0 = false; } if *d == v { l.1 = false; } }
        uses(s.exprs(), l);
        // a part set leaves the rest
        for (d, _) in &ds { if let E::Sub { e, .. } | E::Bits { e, .. } = &***d { if is_t(e) { l.0 = true; } } if is_v(d) && *d != v { l.1 = true; } }
        bad
    };
    loop {
        let mut ch = false;
        for i in (0..p.b.len()).rev() {
            let b = &p.b[i];
            let mut l = (false, false);
            for k in b.t.succs().iter().chain(&b.x) { l.0 |= live[*k].0; l.1 |= live[*k].1; }
            uses(b.t.exprs(), &mut l);
            for (_, s) in b.s.iter().rev() { step(s, &mut l); }
            if !b.x.is_empty() { for k in &b.x { l.0 |= live[*k].0; l.1 |= live[*k].1; } }
            if l != live[i] { live[i] = l; ch = true; }
        }
        if !ch { break; }
    }
    // a parameter has its value from the start
    if live.first().is_some_and(|l| l.0) { return true; }
    for b in &p.b {
        let mut l = (false, false);
        for k in b.t.succs().iter().chain(&b.x) { l.0 |= live[*k].0; l.1 |= live[*k].1; }
        uses(b.t.exprs(), &mut l);
        let thrown = b.x.iter().fold((false, false), |a, k| (a.0 | live[*k].0, a.1 | live[*k].1));
        for (_, s) in b.s.iter().rev() { l.0 |= thrown.0; l.1 |= thrown.1; if step(s, &mut l) { return true; } }
    }
    false
}

pub fn preds(b: &[Block]) -> Vec<Vec<usize>> {
    let mut v = vec![vec![]; b.len()];
    let live = reach(b);
    for (i, k) in b.iter().enumerate() {
        if !live[i] { continue; }
        for t in k.t.succs().into_iter().chain(k.x.iter().copied()) { if !v[t].contains(&i) { v[t].push(i); } }
    }
    v
}
pub fn reach(b: &[Block]) -> Vec<bool> {
    let mut seen = vec![false; b.len()];
    let mut st = vec![0];
    while let Some(i) = st.pop() { if seen[i] { continue; } seen[i] = true; st.extend(b[i].t.succs()); st.extend(b[i].x.iter()); }
    seen
}

fn is_inst(e: &X, c: &[u8]) -> bool { matches!(&**e, E::Inst { code, .. } if code.starts_with(c)) }

/// The arguments of an INLINE ENTRY procedure are stored before block `i`,
/// where it takes the lock and its variables begin: they have its names.
fn locked_with(p: &mut Proc, i: usize, lock: &X) {
    let pc = p.b[i].pc;
    let is = |f: &Field, wd: u32, n: u32| f.bit == wd * 16 && f.bits == n * 16;
    let pr: Vec<usize> = preds(&p.b)[i].iter().copied().filter(|&q| q != i).collect();
    let [q] = pr[..] else { return };
    // the lock itself, or else what is stored last before it
    let (wd, n) = match (&**lock, p.b[q].s.last()) {
        (&E::Loc { lvl: 0, wd, n, v: 0 }, _) => (wd, n),
        (_, Some((_, S::Set(d, _)))) => { let E::Loc { lvl: 0, wd, n, v: 0 } = **d else { return }; (wd, n) }
        _ => return,
    };
    let Some(fs) = p.scope.blocks.iter().filter(|b| b.0 >= pc && b.2.iter().any(|f| is(f, wd, n))).min_by_key(|b| (b.0, std::cmp::Reverse(b.1))).map(|b| b.2.clone()) else { return };
    let name = |e: &X| -> X { match &**e { E::Loc { lvl: 0, wd, n, v: 0 } => fs.iter().find(|f| is(f, *wd, *n)).map_or(e.clone(), |f| x(E::Loc { lvl: 0, wd: *wd, n: *n, v: f.sei })), _ => e.clone() } };
    for (_, s) in p.b[q].s.iter_mut().rev() { match s { S::Set(d, _) if name(d) != *d => *d = name(d), _ => break } }
    for (_, s) in p.b.iter_mut().flat_map(|b| &mut b.s) { match s { S::Lock(l) | S::Unlock(l) if *l == *lock => *l = name(l), _ => {} } }
}

/// ENTRY's lock, WAIT's retry loop.
fn locks(cx: &Cx, p: &mut Proc) {
    // in another procedure the lock is an INLINE ENTRY procedure's
    let entry = cx.sym.is_none_or(|s| {
        let mut b = p.body;
        if matches!(p.kind, Kind::Catch(_)) { while b != super::lift::NO_BODY && s.st.bb_nesting(b) == crate::mesac::symtab::body::CATCH { b = super::lift::outer(s, b); } }
        b == super::lift::NO_BODY || b == crate::mesac::symtab::BT_NULL || s.st.bb_entry(b)
    // (a catch phrase can only give back the lock taken outside it)
    }) || matches!(p.kind, Kind::Catch(_)) && !p.b.iter().any(|b| b.t.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Inst { code, .. } if code[..] == [0o361]))));
    let n = p.b.len();
    for i in 0..n {
        let T::If(c, a, b) = p.b[i].t.clone() else { continue };
        let E::Bin { op, a: l, b: z, .. } = &*c else { continue };
        if !matches!(&**z, E::K(0)) { continue; }
        let (again, next) = match op { Op::Eq => (a, b), Op::Ne => (b, a), _ => continue };
        if again != i || !p.b[i].s.is_empty() { continue; }
        if is_inst(l, &[0o361]) {
            let E::Inst { args, .. } = &**l else { continue };
            // (an ENTRY procedure can call such a one of another module)
            let other = !entry || p.entry_lock.as_ref().is_some_and(|l| *l != args[0]);
            if other && (matches!(&*args[0], E::GA { .. } | E::Lp(_)) || cx.sym.is_some() && args[0].words() == 2) {
                let pc = p.b[i].pc;
                let l = args[0].clone();
                p.b[i].s.push((pc, S::Lock(l.clone())));
                locked_with(p, i, &l);
            } else { p.entry_lock = Some(args[0].clone()); }
            p.b[i].t = T::Jump(next);
        } else if is_inst(l, &[0o370, 3]) {
            let E::Inst { args, code, .. } = &**l else { continue };
            let catch = code.get(2).map(|&c| c as u32);
            let pr: Vec<usize> = preds(&p.b)[i].iter().copied().filter(|&q| q != i).collect();
            for q in pr { if p.b[q].s.last().is_some_and(|s| matches!(&s.1, S::Do(e) if is_inst(e, &[0o370, 2]))) { p.b[q].s.pop(); } }
            let pc = p.b[i].pc;
            p.b[i].s.push((pc, S::Wait(args[1].clone(), catch)));
            p.b[i].t = T::Jump(next);
        }
    }
    if p.entry_lock.is_some() || entry && matches!(p.kind, Kind::Catch(_)) {
        let others: Vec<X> = p.b.iter().flat_map(|b| &b.s).filter_map(|s| if let S::Lock(l) = &s.1 { Some(l.clone()) } else { None }).collect();
        for b in p.b.iter_mut() {
            let n = b.s.len();
            b.s.retain(|s| !matches!(&s.1, S::Unlock(l) if others.iter().all(|o| o != l)));
            p.unwinds |= b.s.len() < n && matches!(p.kind, Kind::Catch(_));
        }
    }
}

fn visit(b: &Block, f: &mut dyn FnMut(&X)) { for (_, s) in &b.s { for e in s.exprs() { f(e); } } for e in b.t.exprs() { f(e); } }

/// A place in the frame for the descriptors of several nested procedures, one
/// after the other, as a place for each.
pub fn places(p: &mut Proc) {
    let slot = |s: &S| if let S::Set(d, v) = s { if let E::Loc { lvl: 0, wd, n, v: 0 } = &**d { return Some((*wd, *n, if let (E::PDesc(k), 2) = (&**v, *n) { Some(*k) } else { None })); } None } else { None };
    let mut all: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for (_, s) in p.b.iter().flat_map(|b| &b.s) { if let Some((wd, _, Some(k))) = slot(s) { all.entry(wd).or_default().insert(k); } }
    let pr = preds(&p.b);
    let live = reach(&p.b);
    for (wd, ks) in all {
        if ks.len() < 2 { continue; }
        // (as a descriptor, its address has a zero after it)
        let (mut all, mut pairs) = (0, 0);
        for b in &p.b {
            visit(b, &mut |e| e.count(&mut |e| match e {
                E::LA { lvl: 0, wd: w, v: 0 } if *w == wd => all += 1,
                E::Cat(v) => pairs += v.windows(2).filter(|v| matches!((&*v[0], &*v[1]), (E::LA { lvl: 0, wd: w, v: 0 }, E::K(0)) if *w == wd)).count(),
                _ => {}
            }));
        }
        if pairs == 0 || pairs != all { continue; }
        let new = |k: u32| wd + 0x1000 * (1 + ks.iter().position(|q| *q == k).unwrap() as u32);
        // what is there: nothing yet, one of them, or something else
        #[derive(Clone, Copy, PartialEq)]
        enum Has { No, One(u32), Other }
        let step = |h: Has, s: &S| match slot(s) { Some((w, _, Some(k))) if w == wd => Has::One(k), Some((w, n, _)) if w < wd + 2 && wd < w + n => Has::Other, _ => h };
        let mut out = vec![Has::No; p.b.len()];
        let start = |out: &[Has], i: usize| pr[i].iter().filter(|q| live[**q]).fold(Has::No, |h, &q| match (h, out[q]) { (Has::No, o) | (o, Has::No) => o, (a, b) if a == b => a, _ => Has::Other });
        for _ in 0..p.b.len() + 1 {
            let mut ch = false;
            for i in 0..p.b.len() { let o = p.b[i].s.iter().fold(start(&out, i), |h, s| step(h, &s.1)); if o != out[i] { out[i] = o; ch = true; } }
            if !ch { break; }
        }
        fn put(e: &X, wd: u32, to: u32) -> X { if let E::LA { lvl: 0, wd: w, v: 0 } = &**e { if *w == wd { return x(E::LA { lvl: 0, wd: to, v: 0 }); } } x(e.map(&mut |k| put(k, wd, to))) }
        for i in 0..p.b.len() {
            if !live[i] { continue; }
            let mut h = start(&out, i);
            let b = &mut p.b[i];
            for (_, s) in b.s.iter_mut() {
                if let Has::One(k) = h { *s = s.map(&mut |e| put(e, wd, new(k))); }
                h = step(h, s);
                if let (Some((w, _, Some(k))), S::Set(d, _)) = (slot(s), &mut *s) { if w == wd { *d = x(E::Loc { lvl: 0, wd: new(k), n: 2, v: 0 }); } }
            }
            if let Has::One(k) = h { b.t = b.t.map(&mut |e| put(e, wd, new(k))); }
        }
    }
}

/// Unnamed frame words, which the compiler reuses, as one temporary for each
/// set of assignments and uses that belong together.
fn webs(cx: &Cx, p: &mut Proc) -> Result<()> {
    let mut taken = p.reached.clone();
    while webs_but(cx, p, &mut taken)? {}
    Ok(())
}
/// All but the words `taken`.  True when more of them must be: nothing is
/// done then.
fn webs_but(cx: &Cx, p: &mut Proc, taken: &mut BTreeSet<u32>) -> Result<bool> {
    // words whose address is taken stay as they are
    // a catch phrase finds its signal there
    if matches!(p.kind, Kind::Catch(_)) { taken.extend([1, 2]); }
    for b in &p.b { visit(b, &mut |e| e.count(&mut |e| if let E::LA { lvl: 0, wd, v: 0 } = e { taken.insert(*wd); })); for (_, s) in &b.s { if let S::Set(d, _) = s { d.count(&mut |e| if let E::LA { lvl: 0, wd, v: 0 } = e { taken.insert(*wd); }); } } }
    // and so do the other words of what is read or set with one of them
    let mut spans: Vec<(u32, u32)> = vec![];
    let mut see = |e: &X| e.count(&mut |e| if let E::Loc { lvl: 0, wd, n: n @ 2.., v: 0 } = e { spans.push((*wd, wd + n)); });
    for b in &p.b { visit(b, &mut see); for (_, s) in &b.s { if let S::Set(d, _) = s { see(d); } } }
    spans.sort_unstable();
    spans.dedup();
    loop {
        let was = taken.len();
        for &(a, b) in &spans { if taken.range(a..b).next().is_some() { taken.extend(a..b); } }
        if taken.len() == was { break; }
    }
    let known = taken.clone();
    let is = |e: &E| -> Option<(u32, u32)> { match e { E::Loc { lvl: 0, wd, n, v: 0 } if !(*wd..wd + n).any(|w| known.contains(&w)) => Some((*wd, *n)), _ => None } };
    let dest = |d: &E| -> Option<(u32, u32, bool)> { match d { E::Bits { e, .. } => is(e).map(|(a, b)| (a, b, false)), d => is(d).map(|(a, b)| (a, b, true)) } };
    // definitions, numbered
    let mut defs: Vec<(u32, u32)> = vec![];
    type Map = BTreeMap<u32, BTreeSet<usize>>;
    let n = p.b.len();
    let mut gen: Vec<Map> = vec![Map::new(); n];
    let mut ids: HashMap<(usize, usize), usize> = HashMap::new();
    for (i, b) in p.b.iter().enumerate() {
        for (k, (_, s)) in b.s.iter().enumerate() {
            if let S::Set(d, _) = s { if let Some((w, m, whole)) = dest(d) {
                let id = defs.len();
                defs.push((w, m));
                ids.insert((i, k), id);
                for q in w..w + m { let e = gen[i].entry(q).or_default(); if whole { e.clear(); } e.insert(id); }
            } }
        }
    }
    let mut any = !defs.is_empty();
    if !any { for b in &p.b { visit(b, &mut |e| e.count(&mut |e| any |= is(e).is_some())); } }
    if !any { return Ok(false); }
    let pr = preds(&p.b);
    let mut inn: Vec<Map> = vec![Map::new(); n];
    loop {
        let mut ch = false;
        for i in 0..n {
            let mut m = Map::new();
            for &q in &pr[i] {
                for (w, s) in &inn[q] { if !gen[q].contains_key(w) || true { let kill = gen[q].get(w).is_some_and(|_| p.b[q].s.iter().any(|(_, s)| matches!(s, S::Set(d, _) if matches!(dest(d), Some((a, b, true)) if a <= *w && *w < a + b)))); if !kill { m.entry(*w).or_default().extend(s.iter()); } } }
                for (w, s) in &gen[q] { m.entry(*w).or_default().extend(s.iter()); }
            }
            if m != inn[i] { inn[i] = m; ch = true; }
        }
        if !ch { break; }
    }
    // join what reaches the same use
    let mut up: Vec<usize> = (0..defs.len()).collect();
    fn find(u: &mut Vec<usize>, i: usize) -> usize { let mut r = i; while u[r] != r { r = u[r]; } u[i] = r; r }
    let mut uses: Vec<(u32, u32, usize)> = vec![]; // word, words, some definition
    let mut none: BTreeMap<u32, usize> = BTreeMap::new();
    // each use's definition, in visiting order
    let mut pick: HashMap<(usize, usize, u32, u32), usize> = HashMap::new();
    for i in 0..n {
        let mut now = inn[i].clone();
        let m = p.b[i].s.len();
        for k in 0..=m {
            let mut es: Vec<X> = if k < m { p.b[i].s[k].1.exprs().into_iter().cloned().collect() } else { p.b[i].t.exprs().into_iter().cloned().collect() };
            if k < m { if let S::Set(d, _) = &p.b[i].s[k].1 { if let E::Bits { e, .. } = &**d { es.push(e.clone()); } } }
            for e in es {
                let mut found = vec![];
                e.count(&mut |e| if let Some(r) = is(e) { found.push(r); });
                for (w, c) in found {
                    let mut first: Option<usize> = None;
                    for q in w..w + c {
                        let ds: Vec<usize> = now.get(&q).map(|s| s.iter().copied().collect()).unwrap_or_default();
                        let ds = if ds.is_empty() { let id = *none.entry(q).or_insert_with(|| { defs.push((q, 1)); up.push(up.len()); defs.len() - 1 }); vec![id] } else { ds };
                        for d in ds { let r = find(&mut up, d); match first { None => first = Some(r), Some(f) => { let f = find(&mut up, f); if f != r { up[r] = f; } first = Some(f); } } }
                    }
                    let f = first.unwrap();
                    uses.push((w, c, f));
                    pick.insert((i, k, w, c), f);
                }
            }
            if k < m { if let Some(&id) = ids.get(&(i, k)) { let (w, c) = defs[id]; let whole = matches!(&p.b[i].s[k].1, S::Set(d, _) if dest(d).is_some_and(|d| d.2)); for q in w..w + c { let e = now.entry(q).or_default(); if whole { e.clear(); } e.insert(id); } } }
        }
    }
    // a word that is read though nothing sets it, or set though nothing reads it,
    // is of the array or record before it whose address is given to something
    if cx.sym.is_none() {
        let mut bases = BTreeSet::new();
        for b in &p.b { visit(b, &mut |e| e.count(&mut |e| if let E::LA { lvl: 0, wd, v: 0 } = e { bases.insert(*wd); })); for (_, s) in &b.s { if let S::Set(d, _) = s { d.count(&mut |e| if let E::LA { lvl: 0, wd, v: 0 } = e { bases.insert(*wd); }); } } }
        let read: HashSet<usize> = uses.iter().map(|u| u.2).collect::<Vec<_>>().into_iter().map(|d| find(&mut up, d)).collect();
        let mut odd: BTreeSet<u32> = none.keys().copied().collect();
        for i in 0..defs.len() { if !read.contains(&find(&mut up, i)) { odd.extend(defs[i].0..defs[i].0 + defs[i].1); } }
        let mut more = false;
        // (what follows it at once may be of it too, set by whoever has the address)
        let mut used: BTreeSet<u32> = BTreeSet::new();
        let mut see = |e: &X| e.count(&mut |e| if let E::Loc { lvl: 0, wd, n, v: 0 } = e { used.extend(*wd..wd + n); });
        for b in &p.b { for (_, s) in &b.s { for e in s.exprs() { see(e); } if let S::Set(d, _) = s { see(d); } } for e in b.t.exprs() { see(e); } }
        for &b in &bases { let mut w = b + 1; while used.contains(&w) || taken.contains(&w) { more |= taken.insert(w); w += 1; } }
        for w in odd { if let Some(&b) = bases.range(..w).next_back() { for q in b..=w { more |= taken.insert(q); } } }
        if more { return Ok(true); }
    }
    let mut span: HashMap<usize, (u32, u32)> = HashMap::new();
    for i in 0..defs.len() { let r = find(&mut up, i); let (w, c) = defs[i]; let e = span.entry(r).or_insert((w, w + c)); *e = (e.0.min(w), e.1.max(w + c)); }
    for (w, c, d) in &uses { let r = find(&mut up, *d); let e = span.entry(r).or_insert((*w, w + c)); *e = (e.0.min(*w), e.1.max(w + c)); }
    let mut tmp: HashMap<usize, X> = HashMap::new();
    let mut rep = |r: usize, w: u32, c: u32| -> X {
        let (lo, hi) = span[&r];
        let t = tmp.entry(r).or_insert_with(|| { let t = cx.new_tmp(hi - lo, 0); if let E::Tmp { id, .. } = &*t { cx.tmp_at.borrow_mut().insert(*id, lo); } t }).clone();
        x(sub_e(t, w - lo, c))
    };
    fn walk(e: &X, f: &mut dyn FnMut(&E) -> Option<X>) -> X { if let Some(r) = f(e) { return r; } x(e.map(&mut |k| walk(k, f))) }
    for i in 0..n {
        let m = p.b[i].s.len();
        for k in 0..=m {
            let mut f = |e: &E| -> Option<X> { let (w, c) = is(e)?; let d = *pick.get(&(i, k, w, c))?; let r = find(&mut up, d); Some(rep(r, w, c)) };
            if k < m {
                let s = p.b[i].s[k].1.map(&mut |e| walk(e, &mut f));
                let s = match s {
                    S::Set(d, v) => {
                        let d = match (&*d, ids.get(&(i, k))) {
                            (E::Bits { pos, size, .. }, Some(&id)) => { let (w, c) = defs[id]; let r = find(&mut up, id); x(E::Bits { e: rep(r, w, c), pos: *pos, size: *size }) }
                            (_, Some(&id)) => { let (w, c) = defs[id]; let r = find(&mut up, id); rep(r, w, c) }
                            _ => d,
                        };
                        S::Set(d, v)
                    }
                    s => s,
                };
                p.b[i].s[k].1 = s;
            } else { p.b[i].t = p.b[i].t.map(&mut |e| walk(e, &mut f)); }
        }
    }
    // a temporary has the type of what it is set to
    for _ in 0..3 {
        for b in &p.b { for (_, s) in &b.s { if let S::Set(d, v) = s { if let E::Tmp { id, .. } = &**d { if cx.tmp_ty(*id) == 0 { let t = cx.ty(v); if t != 0 { if let Some(q) = cx.tmps.borrow_mut().get_mut(id) { q.ty = t; } } } } } } }
    }
    if p.b.len() > 5000 { bail!("too many blocks") }
    Ok(false)
}

/// Drop the stores that put parameters in their variables.
fn params(cx: &Cx, p: &mut Proc) {
    let id = p.param_tmp;
    let homes: Vec<(u32, u32)> = match (cx.sym, p.kind) {
        (Some(s), Kind::Proc(_)) if p.body != super::lift::NO_BODY => s.args(s.st.bb_io_type(p.body), false).unwrap_or_default().iter().map(|f| (f.sei, f.bit / 16)).collect(),
        _ => vec![],
    };
    let mut gone = vec![];
    let mut names: Vec<(u32, u32, u32)> = vec![];
    for (k, (_, s)) in p.b[0].s.iter().enumerate() {
        let S::Set(d, v) = s else { continue };
        let (off, n) = match &**v { E::Sub { e, off, n } if matches!(&**e, E::Tmp { id: i, .. } if *i == id) => (*off, *n), E::Tmp { id: i, n } if *i == id => (0, *n), _ => continue };
        match &**d {
            E::Loc { lvl: 0, wd, v, .. } if *v != 0 => {
                let s = cx.sym.unwrap();
                let at = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(*v)).wd;
                if homes.iter().any(|h| h.0 == *v && h.1 + (wd - at) == off) { gone.push(k); }
            }
            E::Tmp { id: t, .. } if cx.sym.is_none() => { names.push((off, n, *t)); gone.push(k); }
            _ => {}
        }
    }
    for k in gone.into_iter().rev() { p.b[0].s.remove(k); }
    // parameters used straight from the stack
    if let Some(s) = cx.sym {
        let mut homes: Vec<(u32, u32, X)> = homes.iter().filter(|h| !s.id(h.0).is_empty()).map(|&(id, off)| { let n = s.words(s.st.id_type(id)); (off, n, x(E::Loc { lvl: 0, wd: crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(id)).wd, n, v: id })) }).collect();
        fn go(e: &X, id: u32, h: &[(u32, u32, X)]) -> X {
            let (off, n) = match &**e { E::Sub { e, off, n } if matches!(&**e, E::Tmp { id: i, .. } if *i == id) => (*off, *n), E::Tmp { id: i, n } if *i == id => (0, *n), _ => (0, 0) };
            if n > 0 { if let Some(q) = h.iter().find(|q| q.0 <= off && off + n <= q.0 + q.1) { return x(sub_e(q.2.clone(), off - q.0, n)); } return e.clone(); }
            if e.uses_tmp(id) == 0 { return e.clone(); }
            x(e.map(&mut |k| go(k, id, h)))
        }
        // (one that is changed later still has its value at the start)
        let mut still = homes.clone();
        for (_, s) in p.b[0].s.iter_mut() {
            *s = s.map(&mut |e| go(e, id, &still));
            let mut gone = |v: u32| s.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::LA { v: w, .. } if *w == v))) || matches!(s, S::Set(d, _) if matches!(&**d, E::Loc { v: w, .. } if *w == v) || d.any(&mut |e| matches!(e, E::Loc { v: w, .. } if *w == v)));
            still.retain(|h| !matches!(&*h.2, E::Loc { v, .. } if gone(*v)));
        }
        p.b[0].t = p.b[0].t.map(&mut |e| go(e, id, &still));
        homes.retain(|h| !p.b.iter().any(|b| b.s.iter().any(|(_, s)| matches!(s, S::Set(d, _) if matches!((&**d, &*h.2), (E::Loc { v, .. }, E::Loc { v: w, .. }) if v == w)))));
        for b in p.b.iter_mut() { for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(e, id, &homes)); } b.t = b.t.map(&mut |e| go(e, id, &homes)); }
    }
    if cx.sym.is_none() {
        let set: HashSet<u32> = counts(p).1.into_keys().collect();
        let homes: Vec<(u32, u32, u32)> = names.iter().filter(|n| !set.contains(&n.2)).copied().collect();
        fn go(e: &X, id: u32, h: &[(u32, u32, u32)]) -> X {
            let (off, n) = match &**e { E::Sub { e, off, n } if matches!(&**e, E::Tmp { id: i, .. } if *i == id) => (*off, *n), E::Tmp { id: i, n } if *i == id => (0, *n), _ => (0, 0) };
            if n > 0 { if let Some(q) = h.iter().find(|q| q.0 <= off && off + n <= q.0 + q.1) { return x(sub_e(x(E::Tmp { id: q.2, n: q.1 }), off - q.0, n)); } return e.clone(); }
            if e.uses_tmp(id) == 0 { return e.clone(); }
            x(e.map(&mut |k| go(k, id, h)))
        }
        for b in p.b.iter_mut() { for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(e, id, &homes)); } b.t = b.t.map(&mut |e| go(e, id, &homes)); }
    }
    for (off, _, t) in names { if let Some(q) = cx.tmps.borrow_mut().get_mut(&t) { q.name = format!("arg{off}"); } }
    // a catch phrase's arguments come from the message
    if matches!(p.kind, Kind::Catch(_)) {
        for b in p.b.iter_mut() { b.s.retain(|(_, s)| !matches!(s, S::Set(d, v) if matches!(&**d, E::Tmp { .. }) && matches!(&**v, E::MsgPtr))); }
        // whose words it copies to its frame first
        let d = counts(p).1;
        let from: Vec<(u32, X)> = p.b.iter().flat_map(|b| &b.s).filter_map(|(_, s)| match s { S::Set(t, v) => match (&**t, &**v) { (E::Tmp { id, .. }, E::Mem { p, .. }) if matches!(&**p, E::MsgPtr) && d.get(id) == Some(&1) => Some((*id, v.clone())), _ => None }, _ => None }).collect();
        for (id, v) in from {
            for b in p.b.iter_mut() {
                b.s.retain(|(_, s)| !matches!(s, S::Set(t, _) if matches!(&**t, E::Tmp { id: i, .. } if *i == id)));
                for (_, s) in b.s.iter_mut() { if s.uses(id) > 0 { *s = s.map(&mut |e| map_tmp(e, id, &v)); } }
                b.t = b.t.map(&mut |e| map_tmp(e, id, &v));
            }
        }
    }
}

fn counts(p: &Proc) -> (Counts, Counts) {
    let (mut u, mut d) = (Counts::default(), Counts::default());
    let live = reach(&p.b);
    for (i, b) in p.b.iter().enumerate() {
        if !live[i] { continue; }
        visit(b, &mut |e| e.count(&mut |e| if let E::Tmp { id, .. } = e { *u.entry(*id).or_insert(0) += 1; }));
        for (_, s) in &b.s {
            let mut set = |e: &X| { e.count(&mut |e| if let E::Tmp { id, .. } = e { *d.entry(*id).or_insert(0) += 1; }) };
            match s { S::Set(e, _) if e.kids().is_empty() || matches!(&**e, E::Sub { .. } | E::Bits { .. }) => set(e), S::Extract(v, _) => for e in v.iter().filter_map(|e| e.0.as_ref()) { if e.kids().is_empty() { set(e); } }, _ => {} }
        }
    }
    (u, d)
}

/// Values set and never used.
fn dead(p: &mut Proc) -> bool {
    let (u, _) = counts(p);
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut k = 0;
        while k < b.s.len() {
            if let S::Set(d, v) = &b.s[k].1 {
                if let E::Tmp { id, .. } = &**d {
                    if v == d { b.s.remove(k); ch = true; continue; }
                    if !u.contains_key(id) { ch = true; if v.needed() { b.s[k].1 = S::Do(v.clone()); } else { b.s.remove(k); continue; } }
                }
            }
            k += 1;
        }
    }
    ch
}

/// Whether doing `s` can change what `e` reads, or see what `e` does.
fn clash(s: &S, e: &E) -> bool {
    let acts = e.acts();
    let es = s.exprs();
    if es.iter().any(|v| v.acts()) && (acts || e.reads()) { return true; }
    if acts && es.iter().any(|v| v.reads()) { return true; }
    // temporaries it reads
    let hits_tmp = |d: &X| -> bool { if let E::Tmp { id, .. } = &**d { e.uses_tmp(*id) > 0 } else if let E::Sub { e: t, .. } | E::Bits { e: t, .. } = &**d { if let E::Tmp { id, .. } = &**t { e.uses_tmp(*id) > 0 } else { false } } else { false } };
    let hit = |d: &X| -> bool {
        if hits_tmp(d) { return true; }
        match &**d {
            E::Tmp { .. } => false,
            E::Sub { e: t, .. } if matches!(&**t, E::Tmp { .. }) => false,
            _ if acts => true,
            E::Loc { lvl, wd, n, .. } => e.any(&mut |k| matches!(k, E::Loc { lvl: l, wd: w, n: m, .. } if l == lvl && *w < wd + n && *wd < w + m) || matches!(k, E::Mem { .. } | E::Byte { .. } | E::Elem { .. })),
            E::Glo { wd, n } => e.any(&mut |k| matches!(k, E::Glo { wd: w, n: m } if *w < wd + n && *wd < w + m) || matches!(k, E::Mem { .. } | E::Byte { .. } | E::Elem { .. })),
            _ => e.reads(),
        }
    };
    match s {
        S::Set(d, _) => hit(d),
        S::Extract(v, _) => v.iter().filter_map(|d| d.0.as_ref()).any(hit),
        S::Do(_) => false,
        _ => acts || e.reads(),
    }
}

/// Whether `e` can move to where temporary `id` is used in these expressions:
/// nothing evaluated before that place may clash.  But calls among the
/// arguments of a call are done before the rest of them, the last one first,
/// and wait in the frame.
fn moves_to(es: &[&X], id: u32, e: &E) -> bool {
    // Some(true): found and fine; Some(false): something before it clashes
    fn go(k: &X, id: u32, acts: bool, reads: bool, waits: bool) -> Option<bool> {
        if matches!(&**k, E::Tmp { id: i, .. } if *i == id) { return Some(true); }
        let lazy = |i: usize| match &**k { E::AndIf(..) | E::OrIf(..) => i > 0, E::Cond { .. } => i > 0, E::Case { .. } => i > 0, _ => false };
        for (i, c) in k.kids().into_iter().enumerate() {
            if let Some(r) = go(c, id, acts, reads, waits) { return Some(r && !(lazy(i) && acts)); }
            if waits && (!c.acts() || matches!(&**k, E::Call(_) | E::Row { .. } | E::Cat(_))) { continue; }
            if acts && (c.reads() || c.acts()) || reads && c.acts() { return if k.uses_tmp(id) > 0 { Some(false) } else { None }; }
        }
        None
    }
    let (acts, reads) = (e.acts(), e.reads());
    let waits = e.any(&mut |e| matches!(e, E::Call(_)));
    for k in es {
        if let Some(r) = go(k, id, acts, reads, waits) { return r; }
        if waits && !k.acts() { continue; }
        if acts && (k.reads() || k.acts()) || reads && k.acts() { return false; }
    }
    false
}

/// `t ← g[]; i ← i + 1; a[i] ← t`: a[i ← i + 1] ← g[].
fn steps(p: &mut Proc) -> bool {
    let (u, d) = counts(p);
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i + 2 < b.s.len() {
            i += 1;
            let k = i - 1;
            let (S::Set(t, v), S::Set(var, step), S::Set(to, val)) = (&b.s[k].1, &b.s[k + 1].1, &b.s[k + 2].1) else { continue };
            let (E::Tmp { id, .. }, E::Loc { v: 1.., n: 1, .. } | E::Glo { n: 1, .. }) = (&**t, &**var) else { continue };
            if u.get(id) != Some(&1) || d.get(id) != Some(&1) || val != t || step.acts() || !v.any(&mut |e| matches!(e, E::Call(_))) { continue; }
            let (mut n, mut other) = (0, false);
            to.count(&mut |e| { if *e == **var { n += 1; } other |= matches!(e, E::Set(..) | E::Call(_)); });
            if n != 1 || other || to == var { continue; }
            let set = x(E::Set(var.clone(), step.clone()));
            fn go(e: &X, var: &X, set: &X) -> X { if e == var { return set.clone(); } x(e.map(&mut |k| go(k, var, set))) }
            let s = S::Set(go(to, var, &set), v.clone());
            b.s[k + 2].1 = s;
            b.s.drain(k..k + 2);
            ch = true;
        }
    }
    ch
}

/// `g[] = t`, where t is the value of a call done before: with t first.
fn first(e: &X, id: u32) -> X {
    if e.uses_tmp(id) == 0 { return e.clone(); }
    if let E::Bin { op, num, w, a, b } = &**e {
        let turned = match op { Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Eq | Op::Ne => Some(*op), Op::Lt => Some(Op::Gt), Op::Gt => Some(Op::Lt), Op::Le => Some(Op::Ge), Op::Ge => Some(Op::Le), _ => None };
        if let (Some(op), true, true) = (turned, a.acts() && !num.again(), b.uses_tmp(id) > 0) { return x(E::Bin { op, num: *num, w: *w, a: b.clone(), b: a.clone() }); }
    }
    x(e.map(&mut |k| first(k, id)))
}

/// Whether this is MIN or MAX.
fn least(e: &X) -> bool {
    let E::Cond { c, a, b, .. } = &**e else { return false };
    matches!(&**c, E::Bin { op: Op::Lt | Op::Le | Op::Gt | Op::Ge, a: p, b: q, num, .. } if num.plain() != Num::Any && (p == a && q == b || p == b && q == a))
}

/// Whether the text of `e` has temporary `id` once, though the code uses it
/// more often.
fn written_once(e: &X, id: u32, acts: bool) -> bool {
    let is = |e: &X| matches!(&**e, E::Tmp { id: i, .. } if *i == id);
    match &**e {
        E::Tmp { .. } => true,
        E::Cond { c, a, b, .. } => match &**c {
            E::Bin { op: Op::Lt | Op::Le | Op::Gt | Op::Ge, a: p, b: q, num, .. } if num.plain() != Num::Any && (p == a && q == b || p == b && q == a) => {
                let (x, y) = (p.uses_tmp(id), q.uses_tmp(id));
                if x > 0 && y > 0 { false } else if x > 0 { written_once(p, id, acts) } else { written_once(q, id, acts) }
            }
            _ => false,
        },
        E::Call(c) if c.to == Callee::Sys(SYS_NEW) && !acts => {
            // its size, and the store of the length
            c.args.len() > 2 && c.args[0].uses_tmp(id) == 0 && c.args[2..].iter().filter(|a| a.uses_tmp(id) > 0).all(|a| matches!(&**a, E::Set(q, n) if is(n) && matches!(&**q, E::Mem { n: 1, .. }))) && c.args[2..].iter().filter(|a| a.uses_tmp(id) > 0).count() == 1
        }
        _ => {
            let k: Vec<&X> = e.kids().into_iter().filter(|k| k.uses_tmp(id) > 0).collect();
            matches!(k[..], [k] if written_once(k, id, acts))
        }
    }
}

/// Put values set once and used once where they are used.
fn inline(p: &mut Proc) -> bool {
    let (u, d) = counts(p);
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut i = b.s.len();
        while i > 0 {
            i -= 1;
            let S::Set(t, v) = &b.s[i].1 else { continue };
            let E::Tmp { id, .. } = &**t else { continue };
            if matches!(&**v, E::Row { t: 0, .. }) || p.keep.contains(id) { continue; }
            if u.get(id) != Some(&1) || d.get(id) != Some(&1) {
                if d.get(id) == Some(&1) && !matches!(&**v, E::K(_) | E::KK(_) | E::LA { .. } | E::GA { .. } | E::Link(_)) && !matches!(&**v, E::Cond { a, b, .. } if !least(v) && a != b) {
                    let (id, v) = (*id, v.clone());
                    // MIN and MAX, and the length of a new object, are written with
                    // the value once
                    let Some(&all) = u.get(&id) else { continue };
                    let once = |e: &X| written_once(e, id, v.acts());
                    if let Some((_, s)) = b.s.get(i + 1) {
                        if s.uses(id) == all && s.exprs().iter().map(|e| if e.uses_tmp(id) == 0 { 0 } else if once(e) { 1 } else { 2 }).sum::<u32>() == 1 { let s = s.map(&mut |e| map_tmp(e, id, &v)); b.s[i + 1].1 = s; b.s.remove(i); return true; }
                    } else if b.t.exprs().iter().map(|e| e.uses_tmp(id)).sum::<u32>() == all && b.t.exprs().iter().map(|e| if e.uses_tmp(id) == 0 { 0 } else if once(e) { 1 } else { 2 }).sum::<u32>() == 1 { b.t = b.t.map(&mut |e| map_tmp(e, id, &v)); b.s.remove(i); return true; }
                    continue;
                }
                // constants and addresses can be repeated
                if !(d.get(id) == Some(&1) && matches!(&**v, E::K(_) | E::KK(_) | E::LA { .. } | E::GA { .. } | E::Link(_))) { continue; }
                let (id, v) = (*id, v.clone());
                let mut left = u.get(&id).copied().unwrap_or(0);
                for (_, s) in b.s[i + 1..].iter_mut() { left -= s.uses(id).min(left); if s.uses(id) > 0 { *s = s.map(&mut |e| map_tmp(e, id, &v)); } }
                if b.t.exprs().iter().any(|e| e.uses_tmp(id) > 0) { left -= b.t.exprs().iter().map(|e| e.uses_tmp(id)).sum::<u32>().min(left); b.t = b.t.map(&mut |e| map_tmp(e, id, &v)); }
                if left == 0 { b.s.remove(i); ch = true; }
                continue;
            }
            let (id, v) = (*id, v.clone());
            let mut j = i + 1;
            let mut ok = true;
            while j < b.s.len() && b.s[j].1.uses(id) == 0 { if clash(&b.s[j].1, &v) { ok = false; break; } j += 1; }
            if !ok { continue; }
            if j < b.s.len() {
                // an assignment's own destination is written after its value
                if v.acts() && !moves_to(&b.s[j].1.exprs(), id, &v) { b.s[j].1 = b.s[j].1.map(&mut |e| first(e, id)); }
                if !moves_to(&b.s[j].1.exprs(), id, &v) { continue; }
                if matches!(&b.s[j].1, S::Extract(..)) && v.words() != 1 && v.acts() { continue; }
                b.s[j].1 = b.s[j].1.map(&mut |e| map_tmp(e, id, &v));
            } else {
                if b.t.exprs().iter().all(|e| e.uses_tmp(id) == 0) { continue; }
                if v.acts() && !moves_to(&b.t.exprs(), id, &v) { b.t = b.t.map(&mut |e| first(e, id)); }
                if !moves_to(&b.t.exprs(), id, &v) { continue; }
                b.t = b.t.map(&mut |e| map_tmp(e, id, &v));
            }
            b.s.remove(i);
            ch = true;
        }
    }
    ch
}

/// `IF c THEN v ← f[] ELSE v ← g[]`, of large values, whose store the
/// compiler has only once, after both calls (and `tails` in each way again).
fn shared_store(p: &mut Proc) -> bool {
    // how often each is mentioned, and in `t ← f[]; v ← t`
    let mut all: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
    let fits = |a: &S, b: &S| match (a, b) {
        (S::Set(t, v), S::Set(d, k)) if k == t && matches!(&**v, E::Call(_)) && matches!(&**d, E::Loc { v: 1.., .. } | E::Glo { .. }) => if let E::Tmp { id, n: 3.. } = &**t { Some(*id) } else { None },
        _ => None,
    };
    for b in &p.b {
        for e in b.s.iter().flat_map(|s| match &s.1 { S::Set(d, v) => vec![d, v], s => s.exprs() }).chain(b.t.exprs()) { e.count(&mut |e| if let E::Tmp { id, .. } = e { all.entry(*id).or_default().0 += 1; }); }
        for w in b.s.windows(2) { if let Some(id) = fits(&w[0].1, &w[1].1) { all.entry(id).or_default().1 += 2; } }
    }
    let mut any = false;
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i + 1 < b.s.len() {
            if fits(&b.s[i].1, &b.s[i + 1].1).is_some_and(|id| all[&id].0 == all[&id].1) {
                let (pc, S::Set(d, _)) = b.s.remove(i + 1) else { unreachable!() };
                let S::Set(_, v) = &b.s[i].1 else { unreachable!() };
                b.s[i] = (pc, S::Set(d, v.clone()));
                any = true;
            }
            i += 1;
        }
    }
    any
}

/// Neighbouring words stored one after the other are one store.
fn pairs(cx: &Cx, p: &mut Proc) -> bool {
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut k = 0;
        while k + 1 < b.s.len() {
            let (S::Set(d1, v1), S::Set(d2, v2)) = (&b.s[k].1, &b.s[k + 1].1) else { k += 1; continue };
            let j = match (&**d1, &**d2) {
                (E::Sub { e: a, off: o1, n: n1 }, E::Sub { e: c, off: o2, n: n2 }) if a == c && matches!(&**a, E::Tmp { .. }) => if o1 + n1 == *o2 { Some((false, sub_e(a.clone(), *o1, n1 + n2))) } else if o2 + n2 == *o1 { Some((true, sub_e(a.clone(), *o2, n1 + n2))) } else { None },
                // a descriptor stored in two pieces
                (E::Loc { lvl, wd, n, v }, E::Loc { lvl: l2, wd: w2, n: m, v: q }) if (lvl, v) == (l2, q) && *v != 0 && w2 + m == *wd && m + n == 3 && cx.sym.is_some_and(|s| s.descriptor(s.st.id_type(*v)).is_some() || cx.place(&E::Loc { lvl: *lvl, wd: *w2, n: 3, v: *v }, 0).is_some_and(|p| s.descriptor(p.ty).is_some())) => {
                    let e = cat_e(vec![v2.clone(), v1.clone()]);
                    if matches!(&e, E::Cat(p) if p.len() == 2 && p[0].words() == 2) && !clash(&b.s[k].1, v2) {
                        b.s[k].1 = S::Set(x(E::Loc { lvl: *lvl, wd: *w2, n: 3, v: *v }), x(e));
                        b.s.remove(k + 1);
                        ch = true;
                        continue;
                    }
                    None
                }
                (E::Loc { lvl, wd, n, v }, E::Loc { lvl: l2, wd: w2, n: m, v: q }) if lvl == l2 && v == q && *v != 0 => if wd + n == *w2 { Some((false, E::Loc { lvl: *lvl, wd: *wd, n: n + m, v: *v })) } else if w2 + m == *wd { Some((true, E::Loc { lvl: *lvl, wd: *w2, n: n + m, v: *v })) } else { None },
                (E::Glo { wd, n }, E::Glo { wd: w2, n: m }) if w2 + m == *wd && m + n == 3 => {
                    let v = cat_e(vec![v2.clone(), v1.clone()]);
                    let whole = cx.globals.iter().any(|g| g.bit == w2 * 16 && g.bits == 48 && cx.sym.is_some_and(|s| s.descriptor(g.ty).is_some()));
                    if whole && matches!(&v, E::Cat(p) if p.len() == 2 && p[0].words() == 2) && !clash(&b.s[k].1, v2) {
                        b.s[k].1 = S::Set(x(E::Glo { wd: *w2, n: 3 }), x(v));
                        b.s.remove(k + 1);
                        ch = true;
                        continue;
                    }
                    None
                }
                _ => None,
            };
            let Some((rev, d)) = j else { k += 1; continue };
            // (two calls, one word of the value each)
            let calls = !rev && v1.acts() && v2.acts() && matches!(&**d1, E::Sub { e: t, .. } if matches!(&**t, E::Tmp { id, .. } if v2.uses_tmp(*id) == 0));
            if !calls && (clash(&b.s[k].1, v2) || v1.acts() && v2.acts()) || matches!(&d, E::Loc { .. }) && (v1.words() != 1 || v2.words() != 1) { k += 1; continue; }
            let v = if rev { cat_e(vec![v2.clone(), v1.clone()]) } else { cat_e(vec![v1.clone(), v2.clone()]) };
            if let E::Loc { v: id, .. } = &d { if *id != 0 && cx.sym.is_some_and(|s| s.words(s.st.id_type(*id)) < 2) { k += 1; continue; } }
            // only for halves of one value
            if matches!(&d, E::Loc { .. }) && matches!(v, E::Cat(_)) { k += 1; continue; }
            b.s[k].1 = S::Set(x(d), x(v));
            b.s.remove(k + 1);
            ch = true;
        }
    }
    ch
}

/// Two temporaries that are always set together, and only used as the halves
/// of one long value, are one.
fn whole(p: &mut Proc) -> bool {
    let mut found: Vec<(X, X)> = vec![];
    let mut seen = |e: &E| if let E::Cat(v) = e { if let [a, b] = &v[..] { if let (E::Tmp { id: i, n: 1 }, E::Tmp { id: j, n: 1 }) = (&**a, &**b) { if i != j && !found.iter().any(|f| f.0 == *a || f.1 == *b) { found.push((a.clone(), b.clone())); } } } };
    for b in &p.b { for e in b.s.iter().flat_map(|s| s.1.exprs()).chain(b.t.exprs()) { e.count(&mut seen); } }
    for (a, c) in found {
        let (E::Tmp { id: i, .. }, E::Tmp { id: j, .. }) = (&*a, &*c) else { continue };
        let both = x(E::Cat(vec![a.clone(), c.clone()]));
        let (mut one, mut two, mut pair, mut sets, mut ok) = (0, 0, 0, 0, true);
        for b in &p.b {
            for e in b.s.iter().flat_map(|s| s.1.exprs()).chain(b.t.exprs()) { one += e.uses_tmp(*i); two += e.uses_tmp(*j); e.count(&mut |e| if *e == *both { pair += 1; }); }
            for (k, (_, s)) in b.s.iter().enumerate() { match s {
                S::Set(d, _) if *d == a => {
                    sets += 1;
                    ok &= matches!(b.s.get(k + 1), Some((_, S::Set(d, v))) if *d == c && v.uses_tmp(*i) == 0);
                }
                S::Set(d, _) if *d == c => ok &= k > 0 && matches!(&b.s[k - 1].1, S::Set(d, _) if *d == a),
                S::Set(d, _) => ok &= d.uses_tmp(*i) + d.uses_tmp(*j) == 0,
                S::Extract(ds, _) => ok &= !ds.iter().filter_map(|d| d.0.as_ref()).any(|d| d.uses_tmp(*i) + d.uses_tmp(*j) > 0),
                _ => {}
            } }
        }
        if !ok || sets < 2 || one != pair || two != pair { continue; }
        let new = x(E::Tmp { id: *i, n: 2 });
        fn put(e: &X, both: &X, new: &X) -> X { if e == both { new.clone() } else { x(e.map(&mut |e| put(e, both, new))) } }
        for b in p.b.iter_mut() {
            let mut k = 0;
            while k < b.s.len() {
                if let S::Set(d, v) = &b.s[k].1 { if *d == a {
                    let S::Set(_, w) = &b.s[k + 1].1 else { unreachable!() };
                    let v = x(cat_e(vec![v.clone(), w.clone()]));
                    b.s[k].1 = S::Set(new.clone(), put(&v, &both, &new));
                    b.s.remove(k + 1);
                    k += 1;
                    continue;
                } }
                b.s[k].1 = b.s[k].1.map(&mut |e| put(e, &both, &new));
                k += 1;
            }
            b.t = b.t.map(&mut |e| put(e, &both, &new));
        }
        return true;
    }
    false
}

/// NEW with a constructor, FREE with its store of NIL.
fn zones(cx: &Cx, p: &mut Proc) -> bool {
    // whether word `off` of what `t` points to is the length of a sequence
    let length = |t: &X, off: u32| -> bool {
        let Some(s) = cx.sym else { return false };
        let Some((r, _)) = s.referent(cx.ty(t)) else { return false };
        if s.is_unspec(r) || s.is_string_body(r) { return false; }
        s.fields(r).last().is_some_and(|f| s.tag(f.ty) == crate::mesac::symtab::tc::SEQUENCE && { let q = s.under(f.ty); s.st.seq_controlled(q) && crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(s.st.seq_tag_sei(q))).wd == off })
    };
    let (u, d) = counts(p);
    let mut ch = false;
    for b in p.b.iter_mut() {
        let mut k = 0;
        while k < b.s.len() {
            // t ← v; v ← NIL; free[z, t], with the zone in a temporary
            if let S::Do(c) = &b.s[k].1 { if let E::Call(c) = &**c { if c.to == Callee::Sys(SYS_FREE) && c.args.len() == 2 {
                let quiet = |s: &S| matches!(s, S::Set(t, v) if matches!(&**t, E::Tmp { .. }) && !v.acts());
                let nil = (k.saturating_sub(3)..k).rev().find(|&j| matches!(&b.s[j].1, S::Set(_, z) if matches!(&**z, E::K(0) | E::KK(0))));
                if let Some(j) = nil {
                    let S::Set(v2, _) = &b.s[j].1 else { unreachable!() };
                    let at = (j.saturating_sub(3)..j).rev().find(|&i| matches!(&b.s[i].1, S::Set(t, v) if *t == c.args[1] && v == v2));
                    if let Some(i) = at { if (i + 1..k).all(|m| m == j || quiet(&b.s[m].1)) {
                        let mut c = (**c).clone();
                        c.args[1] = v2.clone();
                        c.args.push(x(E::KK(0)));
                        b.s[k].1 = S::Do(x(E::Call(c.into())));
                        b.s.remove(j);
                        b.s.remove(i);
                        k -= 2;
                        ch = true;
                    } }
                }
            } } }
            // NEW of one variant sets the tag
            if let (S::Set(t, c), Some((_, S::Set(q, n)))) = (&b.s[k].1, b.s.get(k + 1)) {
                if let (E::Call(c), E::Bits { e, pos, size }, E::K(v)) = (&**c, &**q, &**n) { if let (Callee::Sys(SYS_NEW), 2, E::Mem { p, off, n: 1 }) = (&c.to, c.args.len(), &**e) {
                    if p == t && variant_tag(cx, cx.ty(t), off * 16 + pos, *size, *v) { b.s.remove(k + 1); ch = true; continue; }
                } }
            }
            // v ← NEW[..n..]; v.length ← n
            if let (S::Set(t, c), Some((_, S::Set(q, n)))) = (&b.s[k].1, b.s.get(k + 1)) {
                if let (E::Loc { .. } | E::Glo { .. }, E::Call(c), E::Mem { p, off, n: 1 }) = (&**t, &**c, &**q) {
                    if c.to == Callee::Sys(SYS_NEW) && c.args.len() == 2 && p == t && !n.acts() && length(t, *off as u32) && n.words() == 1 && !matches!(&**n, E::K(_)) && c.args[1].any(&mut |e| *e == **n) {
                        let mut c = (**c).clone();
                        c.args.push(x(E::Set(x(E::Mem { p: x(E::MsgPtr), off: *off, n: 1 }), n.clone())));
                        b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                        b.s.remove(k + 1);
                        ch = true;
                    }
                }
            }
            // s ← NEW; s^ ← [maxlength: m, length: 0]: a string's body
            if let S::Set(t, c) = &b.s[k].1 {
                let word = |i: usize, o: u32| match b.s.get(k + i) { Some((_, S::Set(q, v))) => match (&**q, &**v) { (E::Mem { p, off, n: 1 }, E::K(v)) if p == t && *off == o => Some(*v as u32), _ => None }, _ => None };
                if let (E::Loc { .. } | E::Glo { .. } | E::Tmp { .. }, E::Call(c)) = (&**t, &**c) {
                    if c.to == Callee::Sys(SYS_NEW) && c.args.len() == 2 && word(2, 0) == Some(0) && matches!((&*c.args[1], word(1, 1)), (E::K(w), Some(m)) if *w as u32 == 2 + m.div_ceil(2)) {
                        let mut c = (**c).clone();
                        for i in 1..3 { if let S::Set(q, v) = &b.s[k + i].1 { if let E::Mem { off, .. } = &**q { c.args.push(x(E::Set(x(E::Mem { p: x(E::MsgPtr), off: *off, n: 1 }), v.clone()))); } } }
                        b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                        b.s.drain(k + 1..k + 3);
                        ch = true;
                    }
                    // the same for a length that isn't a constant
                    else if c.to == Callee::Sys(SYS_NEW) && c.args.len() == 2 && word(2, 0) == Some(0) && b.s.get(k + 1).is_some_and(|s| matches!(&s.1, S::Set(q, v) if !v.acts() && string_room(&c.args[1], v) && matches!(&**q, E::Mem { p, off: 1, n: 1 } if p == t))) {
                        let mut c = (**c).clone();
                        let S::Set(_, m) = &b.s[k + 1].1 else { unreachable!() };
                        let at = |off, v: X| x(E::Set(x(E::Mem { p: x(E::MsgPtr), off, n: 1 }), v));
                        c.args[1] = x(E::K(2));
                        c.args.extend([at(1, m.clone()), at(0, x(E::K(0)))]);
                        b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                        b.s.drain(k + 1..k + 3);
                        ch = true;
                    }
                    // p ← NEW[ARRAY ...]; p^ ← [a, b]: every word, one by one
                    else if let (Callee::Sys(SYS_NEW), 2, E::K(w @ 2..=8), true) = (&c.to, c.args.len(), c.args.get(1).map_or(&E::MsgPtr, |a| &**a), cx.sym.is_none_or(|s| s.referent(cx.ty(t)).is_none_or(|r| s.is_unspec(r.0)))) {
                        let mut seen = 0u32;
                        let mut j = k + 1;
                        let mut sets = vec![];
                        while let Some((_, S::Set(q, v))) = b.s.get(j) {
                            let E::Mem { p, off: off @ 0..=15, n: n @ 1 } = &**q else { break };
                            let bit = 1u32 << off;
                            if p != t || v.acts() || v.any(&mut |e| *e == **t || matches!(e, E::Mem { .. })) || seen & bit != 0 || bit < seen { break; }
                            seen |= bit;
                            sets.push(x(E::Set(x(E::Mem { p: x(E::MsgPtr), off: *off, n: *n }), v.clone())));
                            j += 1;
                        }
                        if seen == (1u32 << w) - 1 && sets.len() > 1 {
                            let mut c = (**c).clone();
                            c.args.extend(sets);
                            b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                            b.s.drain(k + 1..j);
                            ch = true;
                        }
                    }
                }
            }
            // v ← NEW; v^... ← x, the pointer staying on the stack
            if let S::Set(t, c) = &b.s[k].1 {
                if let (E::Loc { .. } | E::Glo { .. }, E::Call(c)) = (&**t, &**c) {
                    let rec = cx.sym.is_some_and(|s| s.referent(cx.ty(t)).is_some_and(|(r, _)| s.tag(r) == crate::mesac::symtab::tc::RECORD));
                    if c.to == Callee::Sys(SYS_NEW) && c.args.len() == 2 && rec {
                        let rows = cx.rows.borrow();
                        let mut sets = vec![];
                        let (mut merged, mut copied) = (0, 0);
                        for (pc, s) in &b.s[k + 1..] {
                            let S::Set(q, v) = s else { break };
                            let base = match &**q { E::Bits { e, .. } => e, _ => q };
                            if !matches!(&**base, E::Mem { p, .. } if p == t) || v.any(&mut |e| *e == **t) || v.acts() { break; }
                            // (words that are copied, among fields stored one by one)
                            let Some(r) = rows.get(pc) else {
                                if !matches!((&**q, &**v), (E::Mem { n: 3.., .. }, E::Mem { n: 3.., .. } | E::Loc { n: 3.., .. } | E::Glo { n: 3.., .. } | E::Code { n: 3.., .. })) { break; }
                                sets.push(x(E::Set(q.clone(), v.clone())));
                                copied += 1;
                                continue;
                            };
                            copied = 0;
                            // (a variable: it was loaded again, for a statement of its own)
                            if matches!(&*r.p, E::Loc { v: 1.., .. }) { break; }
                            // (all of it can have been made one value)
                            let all = |rt: u32| rt == 0 || rt == NO_TYPE || cx.sym.is_some_and(|s| s.referent(cx.ty(t)).is_some_and(|r| s.same(r.0, rt)));
                            if let (E::Row { st, .. }, E::Mem { p, off, .. }, true) = (&**v, &**q, matches!(&**v, E::Row { t: rt, .. } if all(*rt))) {
                                for (at, size, v) in st {
                                    let m = |n| x(E::Mem { p: p.clone(), off: off + at / 16, n });
                                    sets.push(x(E::Set(if size % 16 == 0 { m(size / 16) } else { x(E::Bits { e: m(1), pos: at % 16, size: *size }) }, v.clone())));
                                }
                                merged += st.len() - 1;
                            } else { sets.push(x(E::Set(q.clone(), v.clone()))); }
                            if !r.keep { break; }
                        }
                        sets.truncate(sets.len() - copied);
                        let fits = || {
                            let s = cx.sym?;
                            let r = s.referent(cx.ty(t))?.0;
                            let mut st = vec![];
                            for k in &sets {
                                let E::Set(q, v) = &**k else { return None };
                                let (m, pos, size) = match &**q { E::Bits { e, pos, size } => (e, *pos, *size), _ => (q, 0, q.words() * 16) };
                                let E::Mem { off, .. } = &**m else { return None };
                                st.push((off * 16 + pos, size, v.clone()));
                            }
                            let w = Ren::new(cx, s);
                            let st = w.split_constants(r, st)?;
                            // (not every field can be left without a value)
                            if w.left_out(r, &st) || w.in_sequence(r, &st) { return None; }
                            w.fields_value(r, &st, 0)
                        };
                        if sets.len() > 1 && fits().is_some() {
                            let n = sets.len() - merged;
                            let mut c = (**c).clone();
                            for s in sets { c.args.push(map_ptr(&s, 0)); }
                            b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                            b.s.drain(k + 1..k + 1 + n);
                            ch = true;
                        }
                    }
                }
            }
            // v ← NEW[T[n]]; v.f ← 0: the first values that the type gives a
            // record that must have some
            if let (S::Set(t, c), Some((_, S::Set(q, n)))) = (&b.s[k].1, b.s.get(k + 1)) {
                if let (E::Loc { .. } | E::Glo { .. }, E::Call(c), E::Mem { p, off, n: w }, Some(s)) = (&**t, &**c, &**q, cx.sym) {
                    let r = s.referent(cx.ty(t)).map_or(0, |r| r.0);
                    if c.to == Callee::Sys(SYS_NEW) && p == t && matches!(&**n, E::K(_) | E::KK(_) | E::Code { i: None, .. } | E::All(..)) && r != 0 && s.tag(r) == crate::mesac::symtab::tc::RECORD
                        && s.fields(r).last().is_some_and(|f| s.tag(f.ty) == crate::mesac::symtab::tc::SEQUENCE) && Ren::new(cx, s).first_words(r, *off as u32, *w, n) {
                        let mut c = (**c).clone();
                        c.args.push(map_ptr(&x(E::Set(q.clone(), n.clone())), 0));
                        b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                        b.s.remove(k + 1);
                        ch = true;
                    }
                }
            }
            // v ← NEW; v^ ← x, the pointer staying on the stack: something
            // that is no record, or a sequence whose length is its first word
            if let (S::Set(t, c), Some((pc, S::Set(q, n)))) = (&b.s[k].1, b.s.get(k + 1)) {
                if let (E::Loc { .. } | E::Glo { .. }, E::Call(c), E::Mem { p, off: 0, n: w }, Some(s)) = (&**t, &**c, &**q, cx.sym) {
                    let kept = cx.rows.borrow().get(pc).is_some_and(|r| r.keep && !matches!(&*r.p, E::Loc { v: 1.., .. }));
                    if c.to == Callee::Sys(SYS_NEW) && c.args.len() == 2 && p == t && kept && !n.acts() && !n.any(&mut |e| *e == **t) {
                        let r = s.referent(cx.ty(t)).map_or(0, |r| r.0);
                        let whole = r != 0 && !s.is_unspec(r) && !matches!(s.tag(r), crate::mesac::symtab::tc::RECORD | crate::mesac::symtab::tc::ARRAY) && s.words(r) == *w && matches!(&*c.args[1], E::K(k) if *k as u32 == *w);
                        if whole || (r == 0 || s.is_unspec(r)) && counted(&c.args[1], n) {
                            let mut c = (**c).clone();
                            c.args.push(map_ptr(&x(E::Set(q.clone(), n.clone())), 0));
                            b.s[k].1 = S::Set(t.clone(), x(E::Call(c.into())));
                            b.s.remove(k + 1);
                            ch = true;
                        }
                    }
                }
            }
            // t ← NEW; t^... ← v; ...
            if let S::Set(t, c) = &b.s[k].1 {
                if let (E::Tmp { id, .. }, E::Call(c)) = (&**t, &**c) {
                    // (values after it in one array are statements of their own)
                    let record = || c.args.len() > 2 && cx.ty(t) == 0 || cx.sym.is_some_and(|s| s.referent(cx.ty(t)).is_some_and(|(r, _)| s.tag(r) == crate::mesac::symtab::tc::RECORD));
                    if c.to == Callee::Sys(SYS_NEW) && (d.get(id) == Some(&1) || record()) {
                        let id = *id;
                        let mut sets = vec![];
                        let mut j = k + 1;
                        while j < b.s.len() {
                            let S::Set(q, v) = &b.s[j].1 else { break };
                            let base = match &**q { E::Bits { e, .. } => e, _ => q };
                            if !matches!(&**base, E::Mem { p, .. } if matches!(&**p, E::Tmp { id: i, .. } if *i == id)) || v.uses_tmp(id) > 0 || v.acts() && !matches!(&**v, E::Row { .. }) { break; }
                            sets.push(x(E::Set(q.clone(), v.clone())));
                            j += 1;
                        }
                        if !sets.is_empty() && u.get(&id).copied().unwrap_or(0) as usize > sets.len() {
                            let mut c = (**c).clone();
                            // in the constructor the new storage is the message
                            for s in sets { c.args.push(map_ptr(&s, id)); }
                            let t = t.clone();
                            b.s[k].1 = S::Set(t, x(E::Call(c.into())));
                            b.s.drain(k + 1..j);
                            ch = true;
                        }
                    }
                }
            }
            k += 1;
        }
    }
    ch
}
/// Whether `e` is the words of a sequence of `n` words after its length.
pub fn counted(e: &X, n: &X) -> bool {
    match (&**e, &**n) { (E::K(e), E::K(n)) => *n > 0 && *e == n.wrapping_add(1), (E::Bin { op: Op::Add, a, b, .. }, _) => a == n && matches!(&**b, E::K(1)), _ => false }
}
/// Whether `e` is the words of a string's body for `n` characters.
pub fn string_room(e: &X, n: &X) -> bool {
    let E::Bin { op: Op::Add, a, b, .. } = &**e else { return false };
    let E::Bin { op: half, a: h, b: by, .. } = &**a else { return false };
    let E::Bin { op: Op::Add, a: m, b: one, .. } = &**h else { return false };
    matches!((&**b, &**one), (E::K(2), E::K(1))) && matches!((half, &**by), (Op::Div, E::K(2)) | (Op::Shift, E::K(0xFFFF))) && m == n
}
/// Whether pointer type `t` is to one variant of a record, whose tag is the
/// `size` bits at `at`, with the value `v`.
fn variant_tag(cx: &Cx, t: Ty, at: u32, size: u32, v: u16) -> bool {
    let Some(s) = cx.sym else { return false };
    let Some((r, _)) = s.referent(t) else { return false };
    let u = s.under(r);
    if u == 0 || s.st.cons_tag(u) != crate::mesac::symtab::tc::RECORD || !s.st.rec_linked(u) { return false; }
    let Some(un) = s.union_of(s.st.rec_link_type(u)) else { return false };
    let tag = s.st.union_tag_sei(un);
    let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
    a.wd * 16 + a.bd == at && s.st.id_info(tag) == size && s.case_for(un, v as u32).is_some_and(|c| s.under(c) == u)
}
fn map_ptr(s: &X, id: u32) -> X {
    let E::Set(d, v) = &**s else { return s.clone() };
    let f = |m: &X| -> X { if let E::Mem { off, n, .. } = &**m { x(E::Mem { p: x(E::MsgPtr), off: *off, n: *n }) } else { m.clone() } };
    let d = match &**d { E::Bits { e, pos, size } => x(E::Bits { e: f(e), pos: *pos, size: *size }), _ => f(d) };
    let _ = id;
    x(E::Set(d, v.clone()))
}

/// `NARROW[p]`: `IF p # NIL AND p.tag # k THEN fault`, with `p` used after it.
fn narrows(p: &mut Proc) -> bool {
    let mut ch = false;
    let (pr, live) = (preds(&p.b), reach(&p.b));
    let eq = |c: &X, yes: usize, no: usize| -> Option<(X, X, usize, usize)> {
        let E::Bin { op, a, b, .. } = &**c else { return None };
        match op { Op::Eq => Some((a.clone(), b.clone(), yes, no)), Op::Ne => Some((a.clone(), b.clone(), no, yes)), _ => None }
    };
    for f in 0..p.b.len() {
        if !live[f] || !matches!(p.b[f].t, T::Never) { continue; }
        let [(_, S::Do(call))] = &p.b[f].s[..] else { continue };
        let E::Call(fault) = &**call else { continue };
        if fault.to != Callee::Sys(0o47) { continue; }
        let from = |j: usize| -> Option<usize> { let mut v = pr[j].iter().filter(|q| live[**q]); let q = *v.next()?; v.next().is_none().then_some(q) };
        let Some(b) = from(f) else { continue };
        if !p.b[b].s.is_empty() { continue; }
        let Some(a) = from(b) else { continue };
        let (T::If(c, y, n), T::If(d, y2, n2)) = (&p.b[a].t, &p.b[b].t) else { continue };
        let (Some((v, nil, ok, b2)), Some((tag, k, ok2, f2))) = (eq(c, *y, *n), eq(d, *y2, *n2)) else { continue };
        if ok != ok2 || b2 != b || f2 != f || !matches!(&*nil, E::K(0) | E::KK(0)) || pr[ok].iter().any(|&q| live[q] && q != a && q != b) { continue; }
        let E::K(_) = &*k else { continue };
        let (m, pos, size) = match &*tag { E::Bits { e, pos, size } => (e.clone(), *pos, *size), _ => (tag.clone(), 0, 16) };
        let E::Mem { p: w, off, n: 1 } = &*m else { continue };
        let args = |e: X| vec![e, k.clone(), x(E::K((*off * 16 + pos) as u16)), x(E::K(size as u16))];
        let made = |e: X| x(E::Call(Rc::new(Call { args: args(e), to: Callee::Sys(SYS_NARROW), n: v.words(), ..(**fault).clone() })));
        let st = &p.b[a].s;
        let mut new = None;
        if let E::Tmp { .. } = &*v {
            // the value, and a copy of it for the test
            let copy = *w != v;
            let at = st.len().wrapping_sub(1 + copy as usize);
            let fine = !copy || matches!(st.last(), Some((_, S::Set(d, e))) if d == w && *e == v);
            if let (true, Some((pc, S::Set(d, e)))) = (fine, st.get(at)) {
                if *d == v { let mut s = st[..at].to_vec(); s.push((*pc, S::Set(d.clone(), made(e.clone())))); new = Some((s, None)); }
            }
        } else if *w == v {
            // the first use after the test is of the value tested
            let mut done = false;
            let mut put = |e: &X| -> X {
                fn go(e: &X, v: &X, to: &X, done: &mut bool) -> X {
                    if *done { return e.clone(); }
                    if e == v { *done = true; return to.clone(); }
                    x(e.map(&mut |i| go(i, v, to, done)))
                }
                go(e, &v, &made(v.clone()), &mut done)
            };
            let mut s: Vec<(usize, S)> = vec![];
            let mut wrong = false;
            let mut left = p.b[ok].s.iter();
            for (pc, q) in left.by_ref() {
                // the variable is stored first
                let q2 = match q {
                    S::Set(d, e) if *d == v => { let e2 = put(e); wrong = e2 == *e; S::Set(d.clone(), e2) }
                    q => q.map(&mut put),
                };
                let hit = wrong || q2 != *q;
                s.push((*pc, q2));
                if hit { break; }
            }
            if wrong { continue; }
            s.extend(left.cloned());
            let same = s == p.b[ok].s;
            let t = if same { let t = p.b[ok].t.map(&mut put); if t == p.b[ok].t { continue; } t } else { p.b[ok].t.clone() };
            new = Some((st.clone(), Some((s, t))));
        }
        let Some((s, then)) = new else { continue };
        let out = p.b[f].x.clone();
        p.b[a].s = s;
        p.b[a].t = T::Jump(ok);
        let to = if then.is_some() { ok } else { a };
        for o in out { if !p.b[to].x.contains(&o) { p.b[to].x.push(o); } }
        if let Some((s, t)) = then { p.b[ok].s = s; p.b[ok].t = t; }
        ch = true;
        break;
    }
    ch
}
/// What a test of constants says.
fn truth(c: &E) -> Option<bool> {
    let k = |e: &X| match &**e { E::K(k) => Some(*k as u32), E::KK(k) => Some(*k), _ => None };
    match c {
        E::Bin { op, num, w, a, b } => {
            let (a, b) = (k(a)?, k(b)?);
            let long = |k: u32| if *w == 1 { k as u16 as i16 as i64 } else { k as i32 as i64 };
            let (a, b) = match (op, num) {
                (Op::Eq | Op::Ne, n) if *n != Num::Real => (a as i64, b as i64),
                (_, Num::Unsigned) => (a as i64, b as i64),
                (_, Num::Signed) => (long(a), long(b)),
                _ => return None,
            };
            Some(match op { Op::Eq => a == b, Op::Ne => a != b, Op::Lt => a < b, Op::Ge => a >= b, Op::Gt => a > b, Op::Le => a <= b, _ => return None })
        }
        E::Not(c) => truth(c).map(|t| !t),
        E::AndIf(a, b) => match (truth(a), truth(b)) { (Some(false), _) => Some(false), (Some(true), t) => t, _ => None },
        E::OrIf(a, b) => match (truth(a), truth(b)) { (Some(true), _) => Some(true), (Some(false), t) => t, _ => None },
        _ => None,
    }
}

/// Tests of constants, which come of a value that several ways leave on the
/// stack for one test: `IF 0 # 0` is no statement of the source.  (With
/// symbols the text has to give the same code again, and they stay.)
fn decided(p: &mut Proc) -> bool {
    fn known(e: &E) -> Option<X> {
        match e {
            E::Cond { c, a, b, .. } => truth(c).map(|t| if t { a.clone() } else { b.clone() }),
            E::AndIf(a, b) => if truth(a) == Some(true) { Some(b.clone()) } else if truth(b) == Some(true) { Some(a.clone()) } else { None },
            E::OrIf(a, b) => if truth(a) == Some(false) { Some(b.clone()) } else if truth(b) == Some(false) { Some(a.clone()) } else { None },
            _ => None,
        }
    }
    fn less(e: &X) -> X { match known(e) { Some(e) => less(&e), None => x(e.map(&mut less)) } }
    let has = |e: &X| e.any(&mut |e| known(e).is_some());
    let mut ch = false;
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() { if s.exprs().into_iter().any(has) { *s = s.map(&mut less); ch = true; } }
        if b.t.exprs().into_iter().any(has) { b.t = b.t.map(&mut less); ch = true; }
        if let T::If(c, a, d) = &b.t { if let Some(t) = truth(c) { b.t = T::Jump(if t { *a } else { *d }); ch = true; } }
    }
    ch
}

/// Jumps to jumps, and blocks with one way in and one way out.
fn thread(p: &mut Proc) -> bool {
    let mut ch = false;
    let n = p.b.len();
    // a block that takes over from an empty one is where that was
    let (pr, live) = (preds(&p.b), reach(&p.b));
    for i in 1..n { if let (T::Jump(j), true, true) = (&p.b[i].t, live[i], p.b[i].s.is_empty()) { let j = *j; if j != 0 && j != i && pr[j].iter().all(|&q| q == i || !live[q]) { if p.b[i].jumps && matches!(p.b[j].t, T::Ret(_)) && p.b[j].s.is_empty() { p.b[j].end = p.b[i].end + 1; } p.b[j].pc = p.b[i].pc; } } }
    let to: Vec<usize> = (0..n).map(|i| { let mut t = i; for _ in 0..n { match &p.b[t] { Block { s, t: T::Jump(q), x, .. } if s.is_empty() && *q != t && x.is_empty() => t = *q, _ => break } } t }).collect();
    let keep: BTreeSet<usize> = p.b.iter().flat_map(|b| b.x.iter().copied()).collect();
    for b in p.b.iter_mut() {
        let old = b.t.succs();
        b.t.retarget(&mut |t| if keep.contains(&t) { t } else { to[t] });
        if b.t.succs() != old { ch = true; }
        if let T::If(c, a, q) = &b.t { if a == q && !c.acts() { b.t = T::Jump(*a); ch = true; } }
    }
    let pr = preds(&p.b);
    let live = reach(&p.b);
    for i in 0..n {
        if !live[i] { continue; }
        while let T::Jump(j) = p.b[i].t {
            if j == i || j == 0 || pr[j].len() != 1 || pr[j][0] != i && !p.b[j].s.is_empty() && false || keep.contains(&j) || p.b[i].x != p.b[j].x { break; }
            // `EXIT` after the last statement of an arm, and what follows the loop
            if p.b[i].jumps && !p.b[i].s.is_empty() && !(p.b[j].s.is_empty() && matches!(p.b[j].t, T::Ret(_))) && p.b.iter().any(|h| h.pc < p.b[i].pc && p.b[i].end < h.back && h.back < p.b[j].pc) { break; }
            if !pr[j].iter().all(|&q| q == i) { // merged already: its only pred was folded into i
                break;
            }
            let b = std::mem::replace(&mut p.b[j], Block { pc: 0, end: 0, jumps: false, back: 0, s: vec![], t: T::Never, x: vec![], way: Way::Unknown });
            p.b[i].s.extend(b.s);
            p.b[i].t = b.t;
            // (a jump to a RET stands for it)
            if p.b[i].jumps && matches!(p.b[i].t, T::Ret(_)) { p.b[i].end += 1; } else { p.b[i].end = b.end; }
            p.b[i].jumps = b.jumps;
            p.b[i].way = b.way;
            return true;
        }
    }
    ch
}

/// `IF a THEN IF b ...` that share an outcome: AND and OR.
fn shorts(cx: &Cx, p: &mut Proc) -> bool {
    let (pr, live) = (preds(&p.b), reach(&p.b));
    for i in 0..p.b.len() {
        let T::If(c, a, b) = p.b[i].t.clone() else { continue };
        for (k, other, first) in [(a, b, true), (b, a, false)] {
            if k == i || k == 0 || pr[k].len() != 1 || pr[k][0] != i || p.b[k].s.len() > 1 || p.b[k].x != p.b[i].x || p.b.iter().any(|q| q.x.contains(&k)) { continue; }
            let T::If(mut d, da, db) = p.b[k].t.clone() else { continue };
            if da == k || db == k { continue; }
            // (an ENABLE begins or ends between the two)
            if cx.edges.borrow().iter().any(|&e| p.b[i].end < e && e <= p.b[k].end) { continue; }
            // `IF a OR (v ← f[]) = NIL THEN x ELSE y`: x stands before y
            if let Some((_, s)) = p.b[k].s.first() {
                let S::Set(v, e) = s else { continue };
                if !matches!(&**v, E::Loc { .. } | E::Glo { .. }) || matches!(&**e, E::Row { .. }) { continue; }
                let far = if da == other { db } else { da };
                if !(p.b[k].pc < p.b[other].pc && p.b[other].pc < p.b[far].pc) { continue; }
                // (a test of the tag of what it reads is an arm of WITH)
                if let E::Bin { op: Op::Eq | Op::Ne, a: t, .. } = &*c { let t = if let E::Bits { e, .. } = &**t { e } else { t }; if let E::Mem { p: at, .. } = &**t { if e.any(&mut |e| matches!(e, E::Mem { p, .. } if p == at)) { continue; } } }
                let Some(n) = set_first(&d, v, e) else { continue };
                d = n;
            }
            // `IF c THEN <jump away>; IF d ...`, not one test
            if p.b[i].way == Way::Leaves && p.b[i].pc < p.b[k].pc && !(0..p.b.len()).any(|q| live[q] && p.b[i].pc < p.b[q].pc && p.b[q].pc < p.b[k].pc) { continue; }
            let t = if first {
                if db == other { Some(T::If(x(E::AndIf(c.clone(), d)), da, db)) } else if da == other { Some(T::If(x(E::AndIf(c.clone(), not(&d))), db, da)) } else { None }
            } else if da == other { Some(T::If(x(E::OrIf(c.clone(), d)), da, db)) } else if db == other { Some(T::If(x(E::OrIf(c.clone(), not(&d))), db, da)) } else { None };
            if let Some(t) = t { p.b[i].t = t; p.b[i].way = p.b[k].way; p.b[i].end = p.b[k].end; p.b[i].jumps = p.b[k].jumps; p.b[k] = Block { pc: 0, end: 0, jumps: false, back: 0, s: vec![], t: T::Never, x: vec![], way: Way::Unknown }; return true; }
        }
    }
    false
}

fn sets_tmp(b: &Block) -> Option<(X, X, usize)> {
    if b.s.len() != 1 || !b.x.is_empty() { return None; }
    let (S::Set(t, v), T::Jump(j)) = (&b.s[0].1, &b.t) else { return None };
    if matches!(&**v, E::Row { t: 0, .. }) { return None; }
    matches!(&**t, E::Tmp { .. }).then(|| (t.clone(), v.clone(), *j))
}

/// The value of two ways, `a` the first in the code.  A condition as a value
/// has its own order: a relation leaves FALSE first, AND and OR leave TRUE
/// first.  The other orders come of IF c THEN TRUE ELSE FALSE and its like.
pub fn cond(c: &X, a: X, b: X) -> X {
    let range = |c: &X| match &**c { E::AndIf(p, q) | E::OrIf(p, q) => matches!((&**p, &**q), (E::Bin { op: Op::Ge | Op::Lt | Op::Gt | Op::Le, a, .. }, E::Bin { op: Op::Le | Op::Lt | Op::Gt | Op::Ge, a: b, .. }) if a == b && (super::tree::kept(q) || matches!(**p, E::Bin { op: Op::Ge | Op::Lt, .. }))), _ => false };
    match (&*a, &*b) {
        (E::K(1), E::K(0)) if matches!(&**c, E::AndIf(..) | E::OrIf(..)) && !range(c) => return c.clone(),
        (E::K(0), E::K(1)) if matches!(&**c, E::Bin { op, .. } if op.is_rel()) || range(c) => return not(c),
        _ => {}
    }
    let n = a.words();
    x(E::Cond { c: c.clone(), a, b, n })
}

/// What a way with more than one statement leaves in a temporary, if one
/// expression can say it: `IF (v ← a) > b THEN ERROR e ELSE v`.  These come
/// from INLINE procedures in expressions.
fn arm_value(p: &Proc, pr: &[Vec<usize>], k: usize) -> Option<(X, X, usize)> {
    let b = &p.b[k];
    if !b.x.is_empty() { return None; }
    let (t, mut v, j, sets) = match &b.t {
        T::Jump(j) => { let ((_, l), r) = b.s.split_last()?; let S::Set(t, v) = l else { return None }; (t.clone(), v.clone(), *j, r) }
        T::If(c, e, o) if c.words() > 0 => {
            let err = |q: usize| match &p.b[q] { Block { s, t: T::Never, x, .. } if x.is_empty() && pr[q].len() == 1 => match &s[..] { [(_, S::Do(e))] if matches!(&**e, E::Call(c) if c.catch.is_none() && matches!(c.to, Callee::Sys(0o42..=0o47))) => Some(e.clone()), _ => None }, _ => None };
            let (c, e, o) = if let Some(e) = err(*e) { (c.clone(), e, *o) } else { (not(c), err(*o)?, *e) };
            if pr[o].len() != 1 { return None; }
            let (t, v, j) = arm_value(p, pr, o)?;
            let n = t.words();
            // whichever comes first in the code
            let first = p.b[k].t.succs().iter().all(|&q| p.b[o].pc >= p.b[q].pc);
            (t.clone(), x(if first { E::Cond { c, a: e, b: v, n } } else { E::Cond { c: not(&c), a: v, b: e, n } }), j, &b.s[..])
        }
        _ => return None,
    };
    if !matches!(&*t, E::Tmp { .. }) || matches!(&*v, E::Row { t: 0, .. }) { return None; }
    for (_, s) in sets.iter().rev() {
        let S::Set(d, y) = s else { return None };
        if !matches!(&**d, E::Loc { v: 1.., .. } | E::Glo { .. }) { return None; }
        v = set_first(&v, d, y)?;
    }
    Some((t, v, j))
}

/// `v` with its first operand `d` set to `y` on the way.
pub fn set_first(v: &X, d: &X, y: &X) -> Option<X> {
    if v == d { return Some(x(E::Set(d.clone(), y.clone()))); }
    let k = match &**v { E::Set(_, v) => v, E::Bin { a, .. } => a, E::Cond { c, .. } => c, E::AndIf(a, _) | E::OrIf(a, _) | E::Not(a) | E::Neg(a) | E::Lint(a) | E::Lp(a) | E::Sem(a) => a, E::Sub { e, .. } | E::Bits { e, .. } => e, E::Mem { p, .. } => p, _ => return None };
    let new = set_first(k, d, y)?;
    let mut first = true;
    Some(x(v.map(&mut |e| if std::mem::take(&mut first) { new.clone() } else { e.clone() })))
}

/// Two ways that set the same temporary.  What follows them stands after
/// both, or else the compiler has merged the ends of the two (`pull`).
fn diamonds(p: &mut Proc, all: bool) -> bool {
    // a procedure's results and an instruction's have no type in common
    let apart = |a: &X, b: &X| a.words() > 2 && matches!((&**a, &**b), (E::Call(_), E::Inst { .. }) | (E::Inst { .. }, E::Call(_)));
    let pr = preds(&p.b);
    for i in 0..p.b.len() {
        match p.b[i].t.clone() {
            T::If(c, a, b) => {
                if a == b { continue; }
                let one = |k: usize| pr[k].len() == 1;
                // `v ← IF c THEN p ELSE q`, of conditions
                let test = |k: usize| match &p.b[k] { Block { s, t: T::If(c, a, b), x, .. } if s.is_empty() && x.is_empty() && one(k) && a != b => Some((c.clone(), *a, *b)), _ => None };
                if let (Some((c1, a1, b1)), Some((c2, a2, b2))) = (test(a), test(b)) {
                    let known = |k: usize| if pr[k].len() == 2 { sets_tmp(&p.b[k]).and_then(|v| if let E::K(n @ 0..=1) = &*v.1 { Some((v.0, *n, v.2)) } else { None }) } else { None };
                    if let (true, Some((t1, n1, j1)), Some((t2, n2, j2))) = (a1 == a2 && b1 == b2 || a1 == b2 && b1 == a2, known(a1), known(b1)) { if t1 == t2 && j1 == j2 && n1 != n2 {
                        let c1 = if n1 == 1 { c1 } else { not(&c1) };
                        let c2 = if (n1 == 1) == (a1 == a2) { c2 } else { not(&c2) };
                        let v = if p.b[b].pc < p.b[a].pc { x(E::Cond { c: not(&c), a: c2, b: c1, n: 1 }) } else { x(E::Cond { c, a: c1, b: c2, n: 1 }) };
                        let pc = p.b[a1].s[0].0.max(p.b[b1].s[0].0);
                        p.b[i].s.push((pc, S::Set(t1, v)));
                        p.b[i].t = T::Jump(j1);
                        return true;
                    } }
                }
                if let (true, true, Some((t1, v1, j1)), Some((t2, v2, j2))) = (one(a), one(b), arm_value(p, &pr, a), arm_value(p, &pr, b)) {
                    // RETURN in each way rather than assignments in its value
                    if (p.b[a].s.len() > 1 || p.b[b].s.len() > 1) && p.b[j1].s.is_empty() && matches!(p.b[j1].t, T::Ret(_)) { continue; }
                    if t1 == t2 && j1 == j2 && !apart(&v1, &v2) && (all || p.b[j1].pc > p.b[a].pc.max(p.b[b].pc)) {
                        let (pa, pb) = (p.b[a].pc, p.b[b].pc);
                        let v = if pb < pa { cond(&not(&c), v2, v1) } else { cond(&c, v1, v2) };
                        p.b[i].s.push((pa.max(pb), S::Set(t1, v)));
                        p.b[i].t = T::Jump(j1);
                        return true;
                    }
                }
                let (Some((t1, v1, j1)), Some((t2, v2, j2))) = (sets_tmp(&p.b[a]), sets_tmp(&p.b[b])) else { continue };
                if t1 != t2 || j1 != j2 || !one(a) || !one(b) || !all && p.b[j1].pc < p.b[a].pc.max(p.b[b].pc) { continue; }
                if apart(&v1, &v2) { continue; }
                let pc = p.b[a].s[0].0;
                let v = if p.b[b].pc < p.b[a].pc { cond(&not(&c), v2, v1) } else { cond(&c, v1, v2) };
                p.b[i].s.push((pc, S::Set(t1, v)));
                p.b[i].t = T::Jump(j1);
                return true;
            }
            T::Switch(v, ts, d) => {
                let mut arms: Vec<(Vec<X>, X)> = vec![];
                let mut at: Vec<usize> = vec![];
                // a way may be an ERROR
                let err = |q: usize| match &p.b[q] { Block { s, t: T::Never, x, .. } if x.is_empty() => match &s[..] { [(_, S::Do(e))] if is_error(e) => Some(e.clone()), _ => None }, _ => None };
                let Some((t, _, j)) = ts.iter().chain([&d]).find_map(|&q| sets_tmp(&p.b[q])) else { continue };
                let sets_tmp = |b: &Block, q: usize| err(q).map(|e| (t.clone(), e, j)).or_else(|| sets_tmp(b));
                let Some((t1, dv, j1)) = sets_tmp(&p.b[d], d) else { continue };
                if t1 != t || j1 != j || err(d).is_some() && p.b[j].pc < p.b[d].pc { continue; }
                let mut ok = pr[d].len() == 1;
                for (k, &q) in ts.iter().enumerate() {
                    if q == d { continue; }
                    let Some((t2, v2, j2)) = sets_tmp(&p.b[q], q) else { ok = false; break };
                    if t2 != t || j2 != j || pr[q].len() != 1 { ok = false; break; }
                    let kx = x(E::K(k as u16));
                    match at.iter().position(|&w| w == q) { Some(i) => arms[i].0.push(kx), None => { at.push(q); arms.push((vec![kx], v2)); } }
                }
                if !ok || v.acts() { continue; }
                let mut arms: Vec<_> = arms.into_iter().zip(at).collect();
                arms.sort_by_key(|a| p.b[a.1].pc);
                let mut arms: Vec<_> = arms.into_iter().map(|a| a.0).collect();
                // what a table has named for certain, where that is as ENDCASE
                if matches!(&*dv, E::K(_) | E::KK(_) | E::Loc { .. } | E::Glo { .. }) || dv.words() == 0 {
                    let named = |i: usize| ts[i] != d || i == 0 || i + 1 == ts.len();
                    let mut short = ((ts.len() + 5) / 3 + 1).saturating_sub((0..ts.len()).filter(|&i| named(i)).count());
                    let too: Vec<X> = (0..ts.len()).filter(|&i| ts[i] == d && (named(i) || short > 0 && { short -= 1; true })).map(|i| x(E::K(i as u16))).collect();
                    if !too.is_empty() { arms.push((too, dv.clone())); }
                }
                let (v, low) = from_low(&v);
                for a in &mut arms { for k in &mut a.0 { if let E::K(n) = **k { *k = x(E::K(low.wrapping_add(n))); } } }
                let n = t.words();
                let pc = p.b[d].s[0].0;
                p.b[i].s.push((pc, S::Set(t, x(E::Case { on: Some(v), arms, other: dv, n }))));
                p.b[i].t = T::Jump(j);
                return true;
            }
            _ => {}
        }
    }
    false
}

/// `v ← IF c THEN a ELSE ERROR`, whose ERROR lies between the value and what
/// goes on with it; `IF NOT c THEN ERROR; v ← a` has it before.
fn or_errors(p: &mut Proc) -> bool {
    let pr = preds(&p.b);
    let live = reach(&p.b);
    let err = |q: usize| match &p.b[q] { Block { s, t: T::Never, x, .. } if x.is_empty() => match &s[..] { [(_, S::Do(e))] if is_error(e) => Some(e.clone()), _ => None }, _ => None };
    for i in 0..p.b.len() {
        let T::If(c, a, b) = &p.b[i].t else { continue };
        if !live[i] || a == b { continue; }
        for (c, a, b) in [(c.clone(), *a, *b), (not(c), *b, *a)] {
            let (Some((t, v, j)), Some(e)) = (sets_tmp(&p.b[a]), err(b)) else { continue };
            if pr[a].len() != 1 || pr[b].len() != 1 || pr[j].len() != 1 || !(p.b[a].pc < p.b[b].pc && p.b[b].pc < p.b[j].pc) { continue; }
            let (pc, n) = (p.b[b].pc, t.words());
            p.b[i].s.push((pc, S::Set(t, x(E::Cond { c, a: v, b: e, n }))));
            p.b[i].t = T::Jump(j);
            return true;
        }
    }
    false
}

/// `RETURN[a = b]`: the two values stand together, and what the compiler has
/// made one of them and those of other RETURNs goes back to them, where
/// `IF a = b THEN RETURN[TRUE]; RETURN[FALSE]` would go on to the last.
fn one_return(p: &mut Proc) {
    let mut new = vec![];
    let (pr, live) = (preds(&p.b), reach(&p.b));
    let value = |k: usize| match &p.b[k] { Block { s, t: T::Ret(v), x, .. } if s.is_empty() && x.is_empty() => match &v[..] { [v] if matches!(&**v, E::K(_)) => Some(v.clone()), _ => None }, _ => None };
    for i in 0..p.b.len() {
        let T::If(c, a, b) = &p.b[i].t else { continue };
        if !live[i] || a == b || p.b[*a].pc == p.b[*b].pc { continue; }
        let (Some(va), Some(vb)) = (value(*a), value(*b)) else { continue };
        let turn = p.b[*b].pc < p.b[*a].pc;
        let (c, q, r, vq, vr) = if turn { (not(c), *b, *a, vb, va) } else { (c.clone(), *a, *b, va, vb) };
        let (pq, pe) = (p.b[q].pc, p.b[r].pc);
        if p.b[i].pc >= pq || (0..p.b.len()).any(|k| live[k] && pq < p.b[k].pc && p.b[k].pc < pe) { continue; }
        let back = pr[q].iter().chain(&pr[r]).any(|&k| p.b[k].pc > pe);
        let both = pr[q].len() > 1 && pr[r].len() > 1 && pr[q].iter().all(|k| pr[r].contains(k));
        if !back && !both { continue; }
        let v = cond(&c, vq.clone(), vr.clone());
        if matches!((&*vq, &*vr), (E::K(0 | 1), E::K(0 | 1))) && matches!(&*v, E::Cond { .. }) { continue; }
        new.push((i, v));
    }
    for (i, v) in new { p.b[i].t = T::Ret(vec![v]); }
}

/// Undo cross jumping: a statement that several ways share, using a value
/// each has set, goes back into each.
fn pull(p: &mut Proc) -> bool {
    let pr = preds(&p.b);
    let (u, _) = counts(p);
    let live = reach(&p.b);
    for j in 1..p.b.len() {
        if !live[j] || pr[j].len() < 2 { continue; }
        // the temporary the ways in set last
        let ts: Vec<Option<X>> = pr[j].iter().map(|&q| match (&p.b[q].t, p.b[q].s.last()) { (T::Jump(k), Some((_, S::Set(t, _)))) if *k == j && matches!(&**t, E::Tmp { .. }) => Some(t.clone()), _ => None }).collect();
        let Some(t) = ts[0].clone() else { continue };
        if ts.iter().any(|q| q.as_ref() != Some(&t)) || pr[j].contains(&j) { continue; }
        let E::Tmp { id, .. } = &*t else { continue };
        let id = *id;
        // not into a loop: that is its FOR
        if loop_head(&p.b, j) { continue; }
        if p.b.iter().any(|b| b.x.contains(&j)) { continue; }
        // other temporaries that every way in sets just before
        let run = |q: usize| -> Vec<u32> { p.b[q].s.iter().rev().map_while(|(_, s)| if let S::Set(t, _) = s { if let E::Tmp { id, .. } = &**t { Some(*id) } else { None } } else { None }).collect() };
        let mut all = run(pr[j][0]);
        for &q in &pr[j][1..] { let r = run(q); all.retain(|i| r.contains(i)); }
        all.retain(|&i| i != id);
        // (the same temporary can be another value elsewhere)
        let done = |i: u32, n: u32, from: Option<usize>| u.get(&i).copied().unwrap_or(0) == n || !wanted(&p.b, j, from, i);
        let more = |from: Option<usize>, uses: &dyn Fn(u32) -> u32| -> Option<Vec<u32>> { let mut v = vec![id]; for &i in &all { let n = uses(i); if n > 0 { if !done(i, n, from) { return None; } v.push(i); } } Some(v) };
        if let Some((pc, s)) = p.b[j].s.first().cloned() {
            if s.uses(id) == 0 || !done(id, s.uses(id), Some(1)) { continue; }
            let Some(ids) = more(Some(1), &|i| s.uses(i)) else { continue };
            // (what comes first in the code is told by the ways in)
            let call = s.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Call(_))));
            for &q in &pr[j] { let at = p.b[q].s.last().map_or(pc, |s| s.0); p.b[q].s.push((if call { pc } else { at }, s.clone())); }
            p.b[j].s.remove(0);
            // each way now has its own copy of the temporary
            for id in ids { split_tmp(p, &pr[j], id); }
            return true;
        }
        let n: u32 = p.b[j].t.exprs().iter().map(|e| e.uses_tmp(id)).sum();
        if n == 0 || !done(id, n, None) { continue; }
        let t = p.b[j].t.clone();
        let Some(ids) = more(None, &|i| t.exprs().iter().map(|e| e.uses_tmp(i)).sum()) else { continue };
        let way = p.b[j].way;
        for &q in &pr[j] { p.b[q].t = t.clone(); p.b[q].way = way; }
        for id in ids { split_tmp(p, &pr[j], id); }
        return true;
    }
    false
}
/// Whether temporary `id` is used after statement `from` of block `j` (after
/// its end, for None) without being set again.
fn wanted(b: &[Block], j: usize, from: Option<usize>, id: u32) -> bool {
    // (true: it is used; false: it is set)
    let look = |k: usize, at: usize| -> Option<bool> {
        for (_, s) in b[k].s.iter().skip(at) {
            if s.uses(id) > 0 { return Some(true); }
            if matches!(s, S::Set(t, _) if matches!(&**t, E::Tmp { id: i, .. } if *i == id)) { return Some(false); }
        }
        b[k].t.exprs().iter().any(|e| e.uses_tmp(id) > 0).then_some(true)
    };
    if let Some(at) = from { if let Some(y) = look(j, at) { return y; } }
    let mut seen = vec![false; b.len()];
    let mut st: Vec<usize> = b[j].t.succs().into_iter().chain(b[j].x.iter().copied()).collect();
    while let Some(k) = st.pop() {
        if std::mem::replace(&mut seen[k], true) { continue; }
        match look(k, 0) { Some(true) => return true, Some(false) => {} None => { st.extend(b[k].t.succs()); st.extend(b[k].x.iter()); } }
    }
    false
}
fn loops_back(b: &[Block], j: usize) -> bool {
    let mut seen = vec![false; b.len()];
    let mut st = b[j].t.succs();
    while let Some(i) = st.pop() { if i == j { return true; } if seen[i] { continue; } seen[i] = true; st.extend(b[i].t.succs()); }
    false
}
/// Whether `j` is the head of a loop: some way into it only comes from it.
fn loop_head(b: &[Block], j: usize) -> bool {
    let mut seen = vec![false; b.len()];
    let mut st = vec![0];
    while let Some(i) = st.pop() { if i == j || seen[i] { continue; } seen[i] = true; st.extend(b[i].t.succs()); st.extend(b[i].x.iter()); }
    let live = reach(b);
    b.iter().enumerate().any(|(q, b)| live[q] && !seen[q] && b.t.succs().contains(&j))
}
fn split_tmp(p: &mut Proc, at: &[usize], id: u32) {
    // the copies are used once each, right after their assignment: substitute
    for &q in at {
        let b = &mut p.b[q];
        let Some(k) = b.s.iter().rposition(|(_, s)| matches!(s, S::Set(t, _) if matches!(&**t, E::Tmp { id: i, .. } if *i == id))) else { continue };
        let S::Set(_, v) = b.s[k].1.clone() else { continue };
        if k + 1 < b.s.len() { b.s[k + 1].1 = b.s[k + 1].1.map(&mut |e| map_tmp(e, id, &v)); } else { b.t = b.t.map(&mut |e| map_tmp(e, id, &v)); }
        b.s.remove(k);
    }
}

/// A call's several results, each in a temporary of its own.
fn split(cx: &Cx, p: &mut Proc) {
    if cx.sym.is_none() { return; }
    let (_, d) = counts(p);
    let live = reach(&p.b);
    // the calls that a value is one of
    fn calls(e: &E) -> Option<Vec<&Call>> {
        match e {
            E::Call(c) => Some(vec![c]),
            E::Cond { a, b, .. } => { let mut v = calls(a)?; v.extend(calls(b)?); Some(v) }
            _ => None,
        }
    }
    for i in 0..p.b.len() {
        if !live[i] { continue; }
        for k in 0..p.b[i].s.len() {
            let S::Set(t, c) = p.b[i].s[k].1.clone() else { continue };
            let (E::Tmp { id, n }, Some(of)) = (&*t, calls(&c)) else { continue };
            if *n < 2 { continue; }
            let several = |call: &Call| -> Option<Vec<super::sym::Field>> {
                let fs = results(cx, call)?;
                (fs.len() > 1 && fs.iter().map(|f| f.bits / 16).sum::<u32>() == *n).then_some(fs)
            };
            let Some(fs) = several(of[0]) else { continue };
            // every call that sets it has results of the same sizes
            let sizes = |fs: &[super::sym::Field]| fs.iter().map(|f| f.bits / 16).collect::<Vec<_>>();
            let mut sets: Vec<(usize, usize)> = vec![];
            for (i, b) in p.b.iter().enumerate().filter(|b| live[b.0]) { for (k, (_, st)) in b.s.iter().enumerate() { if let S::Set(u, c) = st { if *u == t && calls(c).is_some_and(|c| c.iter().all(|c| several(c).is_some_and(|f| sizes(&f) == sizes(&fs)))) { sets.push((i, k)); } } } }
            if d.get(id) != Some(&(sets.len() as u32)) { continue; }
            let parts: Vec<(u32, u32, X)> = fs.iter().map(|f| { let w = f.bits / 16; (f.bit / 16, w, cx.new_tmp(w, f.ty)) }).collect();
            let id = *id;
            fn go(e: &X, id: u32, parts: &[(u32, u32, X)]) -> X {
                let (off, n) = match &**e { E::Sub { e, off, n } if matches!(&**e, E::Tmp { id: i, .. } if *i == id) => (*off, *n), E::Tmp { id: i, n } if *i == id => (0, *n), _ => (0, 0) };
                if n > 0 {
                    let v = parts.iter().filter(|q| q.0 < off + n && off < q.0 + q.1).map(|q| { let (lo, hi) = (off.max(q.0), (off + n).min(q.0 + q.1)); x(sub_e(q.2.clone(), lo - q.0, hi - lo)) }).collect();
                    return x(cat_e(v));
                }
                if e.uses_tmp(id) == 0 { return e.clone(); }
                x(e.map(&mut |k| go(k, id, parts)))
            }
            for b in p.b.iter_mut() { for (_, s) in b.s.iter_mut() { if s.uses(id) > 0 { *s = s.map(&mut |e| go(e, id, &parts)); } } b.t = b.t.map(&mut |e| go(e, id, &parts)); }
            for (i, k) in sets {
                let S::Set(_, c) = p.b[i].s[k].1.clone() else { continue };
                p.b[i].s[k].1 = S::Extract(parts.iter().map(|q| (Some(q.2.clone()), q.0, q.1)).collect(), c);
            }
        }
    }
    // the first of several results without names
    for b in p.b.iter_mut() { for (_, st) in b.s.iter_mut() {
        let S::Set(d, v) = &*st else { continue };
        let E::Sub { e, off, n } = &**v else { continue };
        let E::Call(c) = &**e else { continue };
        if results(cx, c).is_some_and(|f| f.len() > 1 && f.iter().any(|f| f.name.is_empty())) { *st = S::Extract(vec![(Some(d.clone()), *off, *n)], e.clone()); }
    } }
    fields(cx, p);
    // results nobody takes, and variables that take them
    let (u, _) = counts(p);
    for b in p.b.iter_mut() {
        for k in 0..b.s.len() {
            let S::Extract(ds, c) = b.s[k].1.clone() else { continue };
            let mut ds = ds;
            for d in ds.iter_mut() { if matches!(&d.0, Some(t) if matches!(&**t, E::Tmp { id, .. } if !u.contains_key(id))) { d.0 = None; } }
            ds.retain(|d| d.0.is_some());
            b.s[k].1 = if ds.is_empty() { S::Do(c) } else { S::Extract(ds, c) };
        }
        let mut k = 0;
        while k < b.s.len() {
            if let S::Extract(ds, c) = b.s[k].1.clone() {
                let mut ds = ds;
                while k + 1 < b.s.len() {
                    let S::Set(q, v) = &b.s[k + 1].1 else { break };
                    let E::Tmp { id, .. } = &**v else { break };
                    if u.get(id) != Some(&1) || q.acts() || q.any(&mut |e| matches!(e, E::Tmp { id, .. } if ds.iter().any(|d| matches!(&d.0, Some(t) if matches!(&**t, E::Tmp { id: j, .. } if j == id))))) { break; }
                    let Some(d) = ds.iter_mut().find(|d| d.0.as_ref() == Some(v)) else { break };
                    d.0 = Some(q.clone());
                    b.s.remove(k + 1);
                }
                b.s[k].1 = S::Extract(ds, c);
            }
            k += 1;
        }
    }
}

/// Results stored in other pieces than the fields they are: whole ones.
fn fields(cx: &Cx, p: &mut Proc) {
    for b in p.b.iter_mut() {
        let mut k = 0;
        while k < b.s.len() {
            k += 1;
            let (pc, S::Extract(ds, c)) = b.s[k - 1].clone() else { continue };
            let E::Call(call) = &*c else { continue };
            let Some(fs) = results(cx, call) else { continue };
            let fs: Vec<(u32, u32, u32)> = fs.iter().map(|f| (f.bit / 16, f.bits / 16, f.ty)).collect();
            if ds.iter().all(|d| fs.iter().any(|f| f.0 == d.1 && f.1 == d.2)) { continue; }
            let mut out: Vec<(Option<X>, u32, u32)> = vec![];
            let mut after = vec![];
            let mut bad = false;
            for &(at, n, t) in &fs {
                let mine: Vec<&(Option<X>, u32, u32)> = ds.iter().filter(|d| d.1 < at + n && at < d.1 + d.2).collect();
                if mine.is_empty() { continue; }
                if mine.iter().any(|d| d.1 < at || d.1 + d.2 > at + n) { bad = true; break; }
                let whole = mine.iter().map(|d| d.2).sum::<u32>() == n && mine.windows(2).all(|w| w[0].1 + w[0].2 == w[1].1);
                if let (true, Some(v)) = (whole, mine.iter().map(|d| d.0.clone()).collect::<Option<Vec<X>>>()) {
                    let e = cat_e(v);
                    if !matches!(e, E::Cat(_)) { out.push((Some(x(e)), at, n)); continue; }
                }
                let q = cx.new_tmp(n, t);
                out.push((Some(q.clone()), at, n));
                for d in mine { if let Some(d0) = &d.0 { after.push((pc, S::Set(d0.clone(), x(sub_e(q.clone(), d.1 - at, d.2))))); } }
            }
            if bad { continue; }
            let one = if fs.len() == 1 { out[0].0.clone() } else { None };
            b.s[k - 1].1 = match one { Some(d) => S::Set(d, c), None => S::Extract(out, c) };
            let at = k;
            b.s.splice(at..at, after);
        }
    }
}
/// The parts of calls of INLINE procedures that have several results.
pub fn unpack(cx: &Cx, p: &mut Proc) {
    let many = |e: &X| e.any(&mut |e| matches!(e, E::Call(c) if matches!(c.to, Callee::Inline(k) if cx.inlines[k as usize].results.len() > 1)));
    if p.b.iter().any(|b| b.s.iter().any(|s| s.1.exprs().into_iter().any(many)) || b.t.exprs().into_iter().any(many)) { split(cx, p); extracts(cx, p); }
}
/// The results of a call.
fn results(cx: &Cx, call: &Call) -> Option<Vec<super::sym::Field>> {
    if let Callee::Inline(k) = call.to { return cx.inlines.get(k as usize).map(|i| i.fields()); }
    cx.sym?.args(xfer(cx, call)?, true)
}
/// The type of the procedure (or signal) called.
fn xfer(cx: &Cx, call: &Call) -> Option<u32> {
    Some(match &call.to { Callee::Sys(0o41) => call.args.last().map_or(0, |d| cx.ty(d)), Callee::Sys(_) => return None, Callee::Value(p) if matches!(&**p, E::Call(j) if j.to == Callee::Sys(0o53)) => { let E::Call(j) = &**p else { return None }; cx.ty(&j.args[0]) } to => cx.callee_type(to) })
}

/// `RETURN f[]`, where f has the results that this procedure has.
fn returned(cx: &Cx, p: &mut Proc) {
    let (u, d) = counts(p);
    let Some(s) = cx.sym else { return };
    for b in p.b.iter_mut() {
        let T::Ret(v) = &b.t else { continue };
        let all = cat_e(v.clone());
        let E::Tmp { id, n } = &all else { continue };
        if *n < 2 || d.get(id) != Some(&1) || u.get(id) != Some(&(v.len() as u32)) { continue; }
        let Some((_, S::Set(t, c))) = b.s.last() else { continue };
        if **t != all { continue; }
        let Some(fs) = several(c).and_then(|c| results(cx, c)) else { continue };
        if fs.len() < 2 || fs.iter().map(|f| s.words(f.ty)).sum::<u32>() != *n { continue; }
        b.t = T::Ret(vec![c.clone()]);
        b.s.pop();
    }
}

/// The first of the calls that a value comes from one of.
fn several(e: &E) -> Option<&Call> {
    match e { E::Call(c) if c.n > 0 => Some(c), E::Cond { a, b, .. } => several(a).or_else(|| several(b)), E::Case { arms, other, .. } => arms.iter().find_map(|a| several(&a.1)).or_else(|| several(other)), _ => None }
}

/// The parts of a call's results stored one by one: `[a, b] ← f[]`.
fn extracts(cx: &Cx, p: &mut Proc) {
    let (u, d) = counts(p);
    for b in p.b.iter_mut() {
        for k in 0..b.s.len() {
            let S::Set(t, c) = &b.s[k].1 else { continue };
            let E::Tmp { id, n } = &**t else { continue };
            let Some(from) = several(c) else { continue };
            if *n < 2 || d.get(id) != Some(&1) { continue; }
            let id = *id;
            let mut parts: Vec<(Option<X>, u32, u32)> = vec![];
            let mut j = k + 1;
            let mut seen = 0;
            while j < b.s.len() {
                let S::Set(q, v) = &b.s[j].1 else { break };
                let E::Sub { e, off, n } = &**v else { break };
                if !matches!(&**e, E::Tmp { id: i, .. } if *i == id) || q.uses_tmp(id) > 0 { break; }
                parts.push((Some(q.clone()), *off, *n));
                seen += 1;
                j += 1;
            }
            if seen == 0 || u.get(&id) != Some(&seen) { continue; }
            parts.sort_by_key(|p| p.1);
            if parts.windows(2).any(|w| w[0].1 + w[0].2 > w[1].1) { continue; }
            if !matches!(&**c, E::Call(_)) {
                let Some(fs) = results(cx, from) else { continue };
                if fs.len() < 2 || !parts.iter().all(|q| fs.iter().any(|f| f.bit == q.1 * 16 && f.bits == q.2 * 16)) { continue; }
            }
            let c = c.clone();
            b.s[k].1 = S::Extract(parts, c);
            b.s.drain(k + 1..j);
            extracts(cx, p);
            return;
        }
    }
}
