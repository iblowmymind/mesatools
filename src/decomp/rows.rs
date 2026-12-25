//! `p^ ← [a, b, c]`: the compiler keeps the pointer on the stack and stores
//! the fields one by one.  Such a run of stores is one store of a record.

use std::collections::HashMap;

use super::ir::*;
use super::lift::Proc;
use super::place::{Cx, SYS_NEW};
use super::render::Ren;
use crate::mesac::symtab::tc;

/// What a store through a pointer left on the stack was.
#[derive(Clone)]
pub struct Row {
    pub p: X,
    /// Bits from the pointer, and how many.
    pub at: u32,
    pub bits: u32,
    /// The pointer is pushed again.
    pub keep: bool,
    /// The pointer was there before the value: a constructor, not an assignment.
    pub under: bool,
}

/// (The first time, runs that go on in another block are left for the second,
/// when a value that is an IF is in one piece.)
pub fn run(cx: &Cx, p: &mut Proc, first: bool) {
    let Some(s) = cx.sym else { return };
    // how often each temporary is read
    let mut reads: HashMap<u32, usize> = HashMap::new();
    for b in &p.b {
        let mut see = |e: &X| { e.any(&mut |e| { if let E::Tmp { id, .. } = e { *reads.entry(*id).or_default() += 1; } false }); };
        for (_, s) in &b.s { match s { S::Set(d, v) if matches!(&**d, E::Tmp { .. }) => see(v), s => s.exprs().iter().for_each(|e| see(e)) } }
        b.t.exprs().iter().for_each(|e| see(e));
    }
    // temporaries with an address in the frame
    let frame: Vec<X> = p.b.iter().flat_map(|b| &b.s).filter_map(|(_, s)| match s { S::Set(d, v) if matches!(&**d, E::Tmp { .. }) && v.any(&mut |e| matches!(e, E::LA { .. })) => Some(d.clone()), _ => None }).collect();
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i < b.s.len() {
            if let Some((k, sets, p, copies)) = row(cx, &b.s[i..], i.checked_sub(1).map(|j| &b.s[j].1), &reads, first) {
                let on = |s: &(usize, S)| !matches!(&s.1, S::Set(d, _) if matches!(&**d, E::Tmp { .. }));
                if first && matches!(b.t, T::If(..)) && !p.any(&mut |e| matches!(e, E::LA { .. })) && !frame.contains(&p) && !b.s[i + k..].iter().any(on) && b.s[i..].iter().rev().find(|s| on(s)).is_some_and(|s| cx.rows.borrow().get(&s.0).is_some_and(|r| r.keep)) { break; }
                // where the pointer just came from says more of its type
                let e = match i.checked_sub(1).map(|j| &b.s[j].1) { Some(S::Set(t, e)) if *t == p && !e.acts() && matches!(&**t, E::Tmp { .. }) => Some(e.clone()), _ => None };
                // (a place in something else)
                let of = e.as_ref().filter(|e| matches!(&***e, E::Bin { op: Op::Add, a, b, .. } if matches!((&**a, &**b), (E::Loc { .. }, E::K(_))))).unwrap_or(&p).clone();
                if let Some(st) = e.and_then(|e| whole(cx, s, &e, &sets, first)).or_else(|| whole(cx, s, &p, &sets, first)).or_else(|| if first { None } else { some(cx, s, &of, &sets) }) {
                    let pc = b.s[i + k - 1].0;
                    let n = copies.len();
                    b.s.splice(i..i + k, copies.into_iter().chain([(pc, st)]));
                    i += n;
                }
            }
            i += 1;
        }
    }
}

/// Stores through the same pointer that the ends of several ways share, a
/// record's last fields: back into each of the ways.
pub fn joins(cx: &Cx, p: &mut Proc) {
    let all = super::opt::preds(&p.b);
    for j in 1..p.b.len() {
        let pr = all[j].clone();
        if pr.len() < 2 || pr.len() > 8 || pr.contains(&j) || p.b.iter().any(|b| b.x.contains(&j)) { continue; }
        let Some(t) = p.b[j].s.first().and_then(|s| cx.rows.borrow().get(&s.0).map(|r| r.p.clone())) else { continue };
        if !matches!(&*t, E::Tmp { .. }) { continue; }
        // what each way leaves on the stack
        let all: Vec<Vec<(usize, S)>> = p.b.iter().map(|b| b.s.clone()).collect();
        let ends = |q: usize| -> Vec<(X, X)> { all[q].iter().rev().map_while(|(_, s)| match s { S::Set(d, v) if matches!(&**d, E::Tmp { .. }) => Some((d.clone(), v.clone())), _ => None }).collect() };
        if !pr.iter().all(|&q| p.b[q].t == T::Jump(j) && ends(q).iter().any(|e| e.0 == t && !e.1.acts())) { continue; }
        // it goes on with stores that a way has begun
        let begun = pr.iter().any(|&q| p.b[q].s.iter().rev().find(|(_, s)| !matches!(s, S::Set(d, _) if matches!(&**d, E::Tmp { .. }))).is_some_and(|s| cx.rows.borrow().get(&s.0).is_some_and(|r| r.keep && ends(q).iter().any(|e| e.0 == t && e.1 == r.p))));
        if !begun { continue; }
        let n = p.b[j].s.iter().take_while(|s| cx.rows.borrow().get(&s.0).is_some_and(|r| r.p == t)).count();
        let own: Vec<(usize, S)> = p.b[j].s.drain(..n).collect();
        for &q in &pr {
            let known: Vec<(X, X)> = ends(q).into_iter().filter(|e| e.0 == t || matches!(&*e.1, E::K(_) | E::KK(_))).collect();
            fn go(e: &X, known: &[(X, X)]) -> X { if let Some(k) = known.iter().find(|k| k.0 == *e) { return k.1.clone(); } x(e.map(&mut |k| go(k, known))) }
            for (pc, s) in &own { let s = s.map(&mut |e| go(e, &known)); p.b[q].s.push((*pc, s)); }
        }
    }
}

/// How many statements are a run of stores through one pointer, what they
/// store, the pointer, and copies of it made on the way.
#[allow(clippy::type_complexity)]
fn row(cx: &Cx, s: &[(usize, S)], before: Option<&S>, reads: &HashMap<u32, usize>, first: bool) -> Option<(usize, Vec<(u32, u32, X)>, X, Vec<(usize, S)>)> {
    let rows = cx.rows.borrow();
    let mut out: Vec<(u32, u32, X)> = vec![];
    let mut of: Option<X> = None;
    let mut copies: Vec<(usize, S)> = vec![];
    // what is read from memory for one of the fields
    let mut read: Vec<(X, X)> = vec![];
    let mut k = 0;
    // whether the pointer is still on the stack
    let mut kept = false;
    while k < s.len() {
        // values worked out on the way
        if let (S::Set(d, v), true) = (&s[k].1, !out.is_empty()) {
            // (nothing else reads a temporary of the frame that is not finished)
            let own = matches!(of.as_deref(), Some(E::LA { lvl: 0, v: 0, .. }));
            if matches!(&**d, E::Tmp { .. }) && Some(v) != of.as_ref() && !v.any(&mut |e| matches!(e, E::Loc { lvl: 0, v: 0, .. }) || !own && matches!(e, E::Mem { .. })) { copies.push(s[k].clone()); k += 1; continue; }
            if let E::Tmp { id, .. } = &**d {
                let field = |s: &(usize, S)| rows.get(&s.0).is_some_and(|r| Some(&r.p) == of.as_ref()) && matches!(&s.1, S::Set(q, v) if !matches!(&**q, E::Tmp { .. }) && v.uses_tmp(*id) > 0);
                if !v.acts() && reads.get(id) == Some(&1) && s[k + 1..].iter().take_while(|s| matches!(&s.1, S::Set(q, _) if matches!(&**q, E::Tmp { .. })) || rows.get(&s.0).is_some_and(|r| Some(&r.p) == of.as_ref())).any(field) {
                    read.push((d.clone(), v.clone()));
                    k += 1;
                    continue;
                }
            }
        }
        // (what the stack holds at the end of a way)
        let Some(r) = rows.get(&s[k].0).filter(|_| !matches!(&s[k].1, S::Set(d, _) if matches!(&**d, E::Tmp { .. }))) else {
            // a block of words goes through the pointer from a temporary
            let (Some(p), S::Set(d, v)) = (&of, &s[k].1) else { break };
            if matches!(&**d, E::Loc { lvl: 0, v: 0, .. } | E::Tmp { .. }) && v == p { copies.push(s[k].clone()); k += 1; continue; }
            // (what else was on the stack is put away before a call for one of the values)
            if let (E::Loc { lvl: 0, wd, n, v: 0 }, E::LA { lvl: 0, wd: at, v: 0 }) = (&**d, &**p) {
                let end = out.iter().map(|o| (o.0 + o.1).div_ceil(16)).max().unwrap_or(1);
                if !v.acts() && !v.any(&mut |e| matches!(e, E::Mem { .. })) && (wd + n <= *at || at + end <= *wd) && !v.any(&mut |e| matches!(e, E::Loc { lvl: 0, wd, n, .. } if *wd < at + end && *at < wd + n)) { copies.push(s[k].clone()); k += 1; continue; }
            }
            let E::Mem { p: q, off, n } = &**d else { break };
            // (words are copied from elsewhere, constant ones from the code, with the pointer loaded again)
            let on = k > 0 && *n > 2 && q == p && !v.acts() && !v.any(&mut |e| matches!(e, E::Mem { p, .. } if p == q)) && kept && out.last().is_some_and(|l| l.0 + l.1 == off * 16);
            if !on && !copies.iter().any(|c| matches!(&c.1, S::Set(t, _) if t == q)) || out.last().is_some_and(|l| l.0 + l.1 > off * 16) { break; }
            out.push((off * 16, n * 16, v.clone()));
            k += 1;
            continue;
        };
        // a store that goes to several variables is several statements
        let mut parts = vec![];
        let mut j = k;
        while j < s.len() && s[j].0 == s[k].0 { let S::Set(d, v) = &s[j].1 else { return None }; if matches!(&**d, E::Tmp { .. }) { break; } parts.push(v.clone()); j += 1; }
        // (one that was made a whole record before)
        let wide: u32 = s[k..j].iter().map(|s| match &s.1 { S::Set(d, _) => match &**d { E::Bits { size, .. } => *size, d => d.words() * 16 }, _ => 0 }).sum();
        if wide != r.bits || !first && s[k..j].iter().any(|s| matches!(&s.1, S::Set(_, v) if matches!(&**v, E::Row { t: 1.., .. }))) { break; }
        // (its pointer can be another expression by now)
        let now = match &s[k].1 { S::Set(d, _) => match &**d { E::Bits { e, .. } => e, _ => d }, _ => return None };
        let own = match &**now { E::Mem { p, .. } if !first => p.clone(), _ if !first => return None, _ => r.p.clone() };
        // (stores that several ways shared have another name for the pointer)
        let same = |p: &X| *p == r.p || s[k..j].iter().all(|s| matches!(&s.1, S::Set(d, _) if matches!(match &**d { E::Bits { e, .. } => &**e, e => e }, E::Mem { p: q, .. } if q == p)));
        if parts.is_empty() || of.as_ref().is_some_and(|p| !same(p)) { break; }
        if out.last().is_some_and(|l| l.0 + l.1 > r.at) { break; }
        let v = x(cat_e(parts));
        if r.bits % 16 == 0 && v.words() * 16 != r.bits { return None; }
        // (the first store can still have what the pointer's copy was made of)
        if of.is_none() { of = Some(match before { Some(S::Set(t, e)) if *e == own && matches!(&**t, E::Tmp { .. }) => t.clone(), _ => own }); }
        out.push((r.at, r.bits, v));
        kept = r.keep;
        k = j;
        // (the address of a temporary is loaded again when a call comes between)
        if !r.keep && !matches!(&*r.p, E::LA { lvl: 0, v: 0, .. }) { break; }
    }
    if out.is_empty() || out.len() < 2 && !rows.get(&s[0].0).is_some_and(|r| r.keep || r.under && matches!(&*out[0].2, E::K(_))) { return None; }
    if !read.is_empty() {
        fn put(e: &X, read: &[(X, X)]) -> X { if let Some(r) = read.iter().find(|r| r.0 == *e) { return put(&r.1, read); } x(e.map(&mut |k| put(k, read))) }
        if read.iter().any(|(t, _)| !out.iter().any(|o| o.2.any(&mut |e| *e == **t)) && !read.iter().any(|r| r.1.any(&mut |e| *e == **t))) { return None; }
        for o in out.iter_mut() { o.2 = put(&o.2, &read); }
    }
    // (copies at the end are no part of it)
    while k > 0 && copies.last().is_some_and(|c| *c == s[k - 1]) { copies.pop(); k -= 1; }
    Some((k, out, of?, copies))
}

fn whole(cx: &Cx, s: &super::sym::Sym, p: &X, sets: &[(u32, u32, X)], raw: bool) -> Option<S> {
    // from the beginning of the variable
    if let ([only], E::LA { lvl: 0, wd, v: v @ 1.. }) = (sets, &**p) {
        let at = s.word_of(*v);
        if *wd > at { return whole(cx, s, &x(E::LA { lvl: 0, wd: at, v: *v }), &[(only.0 + (wd - at) * 16, only.1, only.2.clone())], raw); }
    }
    let first = sets[0].0 / 16;
    let end = sets.iter().map(|x| x.0 + x.1).max()?.div_ceil(16);
    // what the pointer points to, or a part of it
    for from in if first == 0 { vec![0] } else { vec![first, 0] } {
        for n in end - from..end - from + if sets.len() == 1 { 64 } else { 24 } {
            let d = x(mem(p.clone(), from, n));
            let Some(pl) = cx.place(&d, 0) else { continue };
            if pl.ty == 0 || !matches!(s.tag(pl.ty), tc::RECORD | tc::ARRAY) || s.words(pl.ty) != n { continue; }
            let st: Vec<(u32, u32, X)> = sets.iter().map(|k| (k.0 - from * 16, k.1, k.2.clone())).collect();
            let st = s.unpad(pl.ty, st);
            let r = Ren::new(cx, s);
            if r.in_sequence(pl.ty, &st) { continue; }
            if let Some(st) = r.split_constants(pl.ty, st.clone()).filter(|st| r.fields_value(pl.ty, st, 0).is_some()) { return Some(S::Set(d, x(E::Row { t: pl.ty, st, n }))); }
            // its variant part alone
            if r.variant_part(pl.ty, &st).is_some() {
                let part = s.fields(pl.ty).iter().rfind(|f| s.tag(f.ty) == tc::UNION)?.ty;
                return Some(S::Set(d, x(E::Row { t: part, st, n })));
            }
        }
    }
    // the variant part of a record that begins before it
    for from in (first.saturating_sub(16).max(1)..first).rev() {
        for n in end - from..end - from + 4 {
            let d = x(mem(p.clone(), from, n));
            let Some(pl) = cx.place(&d, 0) else { continue };
            if pl.ty == 0 || s.tag(pl.ty) != tc::RECORD || s.words(pl.ty) != n { continue; }
            let Some(part) = s.fields(pl.ty).into_iter().rfind(|f| s.tag(f.ty) == tc::UNION).filter(|f| f.bit == sets[0].0 - from * 16) else { continue };
            let st: Vec<(u32, u32, X)> = sets.iter().map(|k| (k.0 - from * 16, k.1, k.2.clone())).collect();
            if Ren::new(cx, s).variant_part(pl.ty, &st).is_some() { return Some(S::Set(d, x(E::Row { t: part.ty, st, n }))); }
        }
    }
    if !raw { return None; }
    // words side by side
    let mut at = sets[0].0;
    for k in sets { if k.0 != at { return None; } at += k.1; }
    let d = x(mem(p.clone(), first, end - first));
    if sets.len() < 2 || !matches!(&*d, E::Loc { v: 0, .. } | E::Mem { .. }) { return None; }
    let mem = matches!(&*d, E::Mem { .. });
    if mem && (end - first > 12 || sets.iter().all(|k| k.1 % 16 == 0)) { return None; }
    if sets.iter().any(|k| k.1 % 16 != 0) {
        // what the temporary is used for will tell the type
        if at % 16 != 0 || sets[0].0 % 16 != 0 { return None; }
        return Some(S::Set(d, x(E::Row { t: 0, st: sets.iter().map(|k| (k.0 - first * 16, k.1, k.2.clone())).collect(), n: end - first })));
    }
    Some(S::Set(d, x(cat_e(sets.iter().map(|k| k.2.clone()).collect()))))
}

/// `LOOPHOLE[p, LONG POINTER TO R]^ ← [a, b]`, where the pointer is to something
/// else: with the record type that the values fit.
fn some(cx: &Cx, s: &super::sym::Sym, p: &X, sets: &[(u32, u32, X)]) -> Option<S> {
    if sets.len() < 2 || sets[0].0 != 0 || matches!(&**p, E::LA { .. }) { return None; }
    let n = sets.iter().map(|x| x.0 + x.1).max()?.div_ceil(16);
    let r = Ren::new(cx, s);
    let mut found: Option<(u32, Vec<(u32, u32, X)>, String)> = None;
    for t in s.records(n) {
        if found.as_ref().is_some_and(|f| s.under(f.0) == s.under(t)) || !s.enough(t) { continue; }
        let Some(st) = r.split_constants(t, s.unpad(t, sets.to_vec())) else { continue };
        if !r.fits_value(t, &st, false) { continue; }
        let Some(v) = r.fields_value(t, &st, 0).filter(|v| !v.contains("LOOPHOLE[")) else { continue };
        // (the first of those with the same fields)
        match &found { Some(f) if f.2 != v => return None, Some(_) => {} None => found = Some((t, st, v)) }
    }
    let (t, st, _) = found?;
    // (a new object is of that type)
    if let E::Tmp { id, .. } = &**p {
        let q = s.pointer_to(t, p.words() == 2);
        if q != 0 && cx.ty(p) == 0 { if let Some(k) = cx.tmps.borrow_mut().get_mut(id) { k.ty = q; } }
    }
    Some(S::Set(x(E::Mem { p: p.clone(), off: 0, n }), x(E::Row { t, st, n })))
}

/// Records built in temporaries, once the temporaries have their types.
pub fn settle(cx: &Cx, p: &mut Proc) {
    let Some(s) = cx.sym else { return };
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i < b.s.len() {
            if let S::Set(d, v) = &b.s[i].1 { if let E::Row { t: 0, st, n } = &**v {
                let t = cx.ty(d);
                let r = Ren::new(cx, s);
                let fit = if t != 0 && s.words(t) == *n { r.split_constants(t, s.unpad(t, st.clone())).filter(|st| r.fields_value(t, st, 0).is_some()) } else { None };
                let (t, st) = match fit { Some(st) => (t, st), None => (NO_TYPE, st.clone()) };
                b.s[i].1 = S::Set(d.clone(), x(E::Row { t, st, n: *n }));
            } }
            i += 1;
        }
    }
}

/// `v ← [a, b, c]`, with the parts stored one after the other in a variable:
/// where one of them has no name of its own, or is of a variant.  So is a
/// global one's first value.
pub fn vars(cx: &Cx, p: &mut Proc) {
    let Some(s) = cx.sym else { return };
    let main = matches!(p.kind, super::lift::Kind::Proc(0));
    // the variable of a store, and the bits of it
    let part = |d: &X| -> Option<(u32, u32, u32)> {
        let word = |e: &X| -> Option<(u32, u32, u32)> {
            if let E::Glo { wd, n } = &**e {
                let g = cx.globals.iter().find(|g| main && g.bit <= wd * 16 && (wd + n) * 16 <= g.bit + g.bits)?;
                return Some((g.sei, wd * 16 - g.bit, n * 16));
            }
            let (v, wd, n) = match &**e { E::Loc { lvl: 0, wd, n, v } => (*v, *wd, *n), E::Mem { p, off, n } => if let E::LA { lvl: 0, wd, v } = &**p { (*v, wd + *off as u32, *n) } else { return None }, _ => return None };
            if v == 0 { return None; }
            let at = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(v));
            (wd >= at.wd && at.bd == 0).then(|| (v, (wd - at.wd) * 16, n * 16))
        };
        match &**d { E::Bits { e, pos, size } => word(e).map(|w| (w.0, w.1 + pos, *size)), _ => word(d) }
    };
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i < b.s.len() {
            i += 1;
            let i = i - 1;
            let S::Set(d, _) = &b.s[i].1 else { continue };
            let Some((id, ..)) = part(d) else { continue };
            let ty = s.st.id_type(id);
            let n = s.words(ty);
            if !matches!(s.tag(ty), tc::RECORD | tc::ARRAY) || n < 2 || n > 64 { continue; }
            let mut st: Vec<(u32, u32, X)> = vec![];
            let mut odd = false;
            let mut sizes: Vec<usize> = vec![];
            let own = |wd: u32| matches!(&**d, E::Glo { .. }) && cx.globals.iter().any(|g| g.sei == id && g.bit <= wd * 16 && wd * 16 < g.bit + g.bits);
            for (_, q) in &b.s[i..] {
                let S::Set(d, v) = q else { break };
                let Some((k, at, bits)) = part(d) else { break };
                let parts: Vec<(u32, u32)> = if let E::Row { st, .. } = &**v { st.iter().map(|k| (at + k.0, k.1)).collect() } else { vec![(at, bits)] };
                if k != id || at + bits > n * 16 || parts.iter().any(|p| st.iter().any(|x| x.0 < p.0 + p.1 && p.0 < x.0 + x.1)) { break; }
                if v.any(&mut |e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if *v == id) || matches!(e, E::Glo { wd, .. } | E::GA { wd, .. } if own(*wd))) || matches!(&**v, E::Set(..)) { break; }
                // (some of the fields, made one value before)
                if let E::Row { st: of, t, .. } = &**v {
                    if *t == 0 || *t == NO_TYPE || s.words(*t) * 16 != bits || s.tag(*t) != tc::RECORD { break; }
                    st.extend(of.iter().map(|k| (at + k.0, k.1, k.2.clone())));
                    sizes.push(of.len());
                    odd = true;
                    continue;
                }
                sizes.push(1);
                odd |= cx.place(d, 0).is_none_or(|p| p.sel.iter().any(|x| matches!(x, super::place::Sel::Variant(_))));
                st.push((at, bits, v.clone()));
            }
            // (all of it, in the order of the fields)
            let global = matches!(&**d, E::Glo { .. }).then(|| st.windows(2).all(|q| q[0].0 + q[0].1 == q[1].0) && st.first().is_some_and(|q| q.0 == 0) && st.last().is_some_and(|q| q.0 + q.1 == n * 16));
            if sizes.len() < 2 || !global.unwrap_or(odd) { continue; }
            let (k, pc) = (sizes.len(), b.s[i + sizes.len() - 1].0);
            st.sort_by_key(|x| x.0);
            let r = Ren::new(cx, s);
            let Some(st) = r.split_constants(ty, st) else { continue };
            if r.fields_value(ty, &st, 0).is_none() { continue; }
            let at = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(id)).wd;
            let d = if global.is_some() { E::Glo { wd: at, n } } else { E::Loc { lvl: 0, wd: at, n, v: id } };
            b.s.splice(i..i + k, [(pc, S::Set(x(d), x(E::Row { t: ty, st, n })))]);
        }
    }
}

/// `(IF c THEN f[] ELSE [a, b]).b`: a record that several ways leave in words
/// of the frame, of which the code keeps the address, as one value.
pub fn values(cx: &Cx, p: &mut Proc) {
    let places = |p: &Proc| {
        let mut defs: Vec<(u32, Vec<(usize, usize)>)> = vec![];
        for (i, b) in p.b.iter().enumerate() {
            for (k, (_, s)) in b.s.iter().enumerate() {
                let S::Set(d, _) = s else { continue };
                let E::Tmp { id, n: 1 } = &**d else { continue };
                match defs.iter_mut().find(|a| a.0 == *id) { Some(a) => a.1.push((i, k)), None => defs.push((*id, vec![(i, k)])) }
            }
        }
        defs
    };
    let ids: Vec<u32> = places(p).into_iter().filter(|d| d.1.len() > 1).map(|d| d.0).collect();
    for id in ids {
        // (where they are now: the one before may have moved them)
        let Some((_, mut at)) = places(p).into_iter().find(|d| d.0 == id) else { continue };
        let value = |p: &Proc, (i, k): (usize, usize)| if let S::Set(_, v) = &p.b[i].s[k].1 { v.clone() } else { unreachable!() };
        let frame = |e: &X| if let E::LA { lvl: 0, wd, v: 0 } = &**e { Some(*wd) } else { None };
        if at.len() < 2 || !at.iter().any(|&a| frame(&value(p, a)).is_some()) || at.iter().any(|&a| value(p, a).acts()) { continue; }
        // words of the frame that keep the address
        let mut kept: Vec<u32> = vec![];
        for (_, s) in p.b.iter().flat_map(|b| &b.s) {
            if let S::Set(d, v) = s { if let (E::Loc { lvl: 0, wd, n: 1, v: 0 }, E::Tmp { id: j, .. }) = (&**d, &**v) { if *j == id && !kept.contains(wd) { kept.push(*wd); } } }
        }
        let is = |e: &E| match e { E::Tmp { id: j, .. } => *j == id, E::Loc { lvl: 0, wd, n: 1, v: 0 } => kept.contains(wd), _ => false };
        // it may only be read through
        let mut most = 0;
        fn see(e: &X, is: &dyn Fn(&E) -> bool, most: &mut u32) -> bool {
            if let E::Mem { p, off, n } = &**e {
                let q = if let E::Lp(q) = &**p { q } else { p };
                if is(q) { *most = (*most).max(off + n); return true; }
            }
            !is(e) && e.kids().iter().all(|k| see(k, is, most))
        }
        let ok = p.b.iter().all(|b| b.s.iter().all(|(_, s)| {
            if let S::Set(d, v) = s {
                if is(d) { return matches!(&**d, E::Tmp { .. }) || matches!(&**v, E::Tmp { id: j, .. } if *j == id); }
                if let E::Mem { p, .. } = &**d { let q = if let E::Lp(q) = &**p { q } else { p }; if is(q) { return false; } }
            }
            s.exprs().iter().all(|e| see(e, &is, &mut most))
        }) && b.t.exprs().iter().all(|e| see(e, &is, &mut most)));
        if !ok || most == 0 { continue; }
        // what each way stores there
        let mut size = u32::MAX;
        let mut found: Vec<Vec<(usize, u32, u32)>> = vec![];
        for &(i, k) in &at {
            let mut st: Vec<(usize, u32, u32)> = vec![];
            if let Some(wd) = frame(&value(p, (i, k))) {
                for j in (0..k).rev() {
                    let S::Set(d, _) = &p.b[i].s[j].1 else { continue };
                    let E::Loc { lvl: 0, wd: w, n, v: 0 } = &**d else { continue };
                    if *w >= wd && st.iter().all(|a| a.1 >= w - wd + n || w - wd >= a.1 + a.2) { st.push((j, w - wd, *n)); }
                }
                st.sort_by_key(|a| a.1);
                let mut end = 0;
                for a in &st { if a.1 == end { end += a.2; } }
                size = size.min(end);
            }
            found.push(st);
        }
        if size < most || found.iter().any(|st| st.iter().any(|a| a.1 < size && a.1 + a.2 > size)) { continue; }
        let t = cx.new_tmp(size, 0);
        let mut ty = 0;
        // the last ones first, so that the places before them stay
        let mut order: Vec<usize> = (0..at.len()).collect();
        order.sort_by_key(|&a| std::cmp::Reverse(at[a]));
        for a in order {
            let (i, k) = at[a];
            let v = value(p, (i, k));
            let v = if frame(&v).is_some() {
                let parts: Vec<(usize, u32, u32)> = found[a].iter().copied().filter(|q| q.1 < size).collect();
                let mut cat = vec![];
                for &(j, _, n) in &parts {
                    let S::Set(_, v) = &mut p.b[i].s[j].1 else { unreachable!() };
                    let q = cx.new_tmp(n, cx.ty(v));
                    cat.push((j, q.clone(), std::mem::replace(v, q)));
                }
                let whole = x(cat_e(cat.iter().map(|c| c.1.clone()).collect()));
                if let [(_, _, v)] = &cat[..] { ty = if ty == 0 { cx.ty(v) } else { ty }; }
                p.b[i].s[k].1 = S::Set(t.clone(), whole.clone());
                cat.sort_by_key(|c| std::cmp::Reverse(c.0));
                for (j, q, v) in cat { let pc = p.b[i].s[j].0;
                    p.b[i].s.insert(j, (pc, S::Set(q, v)));
                    // the others of the block move on
                    for (b, k) in at.iter_mut() { if *b == i && *k >= j { *k += 1; } }
                    for (st, q) in found.iter_mut().zip(&at) { if q.0 == i { for f in st.iter_mut() { if f.0 >= j { f.0 += 1; } } } }
                }
                continue;
            } else if let E::LA { lvl: 0, wd, v } = &*v { E::Loc { lvl: 0, wd: *wd, n: size, v: *v } }
            else { E::Mem { p: v, off: 0, n: size } };
            let v = x(v);
            if ty == 0 { ty = cx.ty(&v); }
            p.b[i].s[k].1 = S::Set(t.clone(), v);
        }
        if let E::Tmp { id, .. } = &*t { if let Some(q) = cx.tmps.borrow_mut().get_mut(id) { q.ty = ty; } }
        fn part(e: &X, is: &dyn Fn(&E) -> bool, t: &X) -> X {
            if let E::Mem { p, off, n } = &**e {
                let q = if let E::Lp(q) = &**p { q } else { p };
                if is(q) { return x(sub_e(t.clone(), *off, *n)); }
            }
            x(e.map(&mut |k| part(k, is, t)))
        }
        for b in p.b.iter_mut() {
            b.s.retain(|(_, s)| !matches!(s, S::Set(d, v) if matches!(&**v, E::Tmp { id: j, .. } if *j == id) && is(d)));
            for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| part(e, &is, &t)); }
            b.t = b.t.map(&mut |e| part(e, &is, &t));
        }
    }
}

/// New objects whose first values make no constructor: the values stored one
/// by one after it is made.
pub fn news(cx: &Cx, p: &mut Proc) {
    let Some(s) = cx.sym.filter(|_| cx.apart.get()) else { return };
    // whether this NEW can't be written, where a `t` is wanted
    let hard = |c: &Call, t: u32| {
        if c.to != Callee::Sys(SYS_NEW) || c.args.len() < 3 { return false; }
        let r = Ren::new(cx, s);
        r.val(&E::Call(c.clone().into()), t);
        let bad = r.trouble.borrow().iter().any(|t| t.starts_with("a new object") || t.starts_with("a sequence's first"));
        bad
    };
    fn find(e: &X, t: u32, hard: &dyn Fn(&Call, u32) -> bool) -> Option<X> {
        if let E::Call(c) = &**e { if hard(c, t) { return Some(e.clone()); } }
        e.kids().iter().find_map(|k| find(k, 0, hard))
    }
    fn put(e: &X, was: &X, now: &X) -> X { if e == was { return now.clone(); } x(e.map(&mut |k| put(k, was, now))) }
    for b in p.b.iter_mut() {
        let mut i = 0;
        while i <= b.s.len() {
            let found = match b.s.get(i) {
                Some((_, S::Set(d, v))) => find(v, cx.ty(d), &hard).or_else(|| d.kids().iter().find_map(|k| find(k, 0, &hard))),
                Some((_, s)) => s.exprs().iter().find_map(|e| find(e, 0, &hard)),
                None => b.t.exprs().iter().find_map(|e| find(e, 0, &hard)),
            };
            let Some(was) = found else { i += 1; continue };
            let E::Call(c) = &*was else { unreachable!() };
            let plain = x(E::Call(Call { args: c.args[..2].to_vec(), ..(**c).clone() }.into()));
            let pc = b.s.get(i).or(b.s.last()).map_or(b.pc, |s| s.0);
            // the variable it goes to, unless the values are of what it was
            let own = match b.s.get(i) { Some((_, S::Set(d, v))) if *v == was && matches!(&**d, E::Loc { .. } | E::Glo { .. } | E::Tmp { .. }) && !c.args[2..].iter().any(|a| a.any(&mut |e| *e == **d)) => Some(d.clone()), _ => None };
            let q = own.clone().unwrap_or_else(|| cx.new_tmp(plain.words(), match b.s.get(i) { Some((_, S::Set(d, v))) if *v == was => cx.ty(d), _ => 0 }));
            let mut new = vec![(pc, S::Set(q.clone(), plain))];
            fn at(e: &X, q: &X) -> X { if matches!(&**e, E::MsgPtr) { return q.clone(); } x(e.map(&mut |k| at(k, q))) }
            // (NEW stores the length of a sequence)
            let tag = s.referent(cx.ty(&q)).filter(|r| s.tag(r.0) == tc::RECORD).and_then(|(r, _)| s.fields(r).last().filter(|f| s.tag(f.ty) == tc::SEQUENCE).map(|f| s.under(f.ty))).filter(|&q| s.st.seq_controlled(q))
                .map(|q| crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(s.st.seq_tag_sei(q))).wd);
            for a in &c.args[2..] {
                let E::Set(d, v) = &**a else { continue };
                match (&**d, &**v) {
                    (E::Mem { off, n: 1, .. }, _) if tag == Some(*off) => {}
                    (E::Mem { p, off, .. }, E::Row { t: 0 | NO_TYPE, st, .. }) => for (bit, size, v) in st {
                        let m = |n| x(E::Mem { p: at(p, &q), off: off + bit / 16, n });
                        new.push((pc, S::Set(if size % 16 == 0 { m(size / 16) } else { x(E::Bits { e: m(1), pos: bit % 16, size: *size }) }, v.clone())));
                    },
                    _ => new.push((pc, S::Set(at(d, &q), v.clone()))),
                }
            }
            if own.is_some() { b.s.splice(i..i + 1, new); continue; }
            if let Some((_, s)) = b.s.get_mut(i) { *s = if let S::Set(d, v) = &*s { S::Set(x(d.map(&mut |e| put(e, &was, &q))), put(v, &was, &q)) } else { s.map(&mut |e| put(e, &was, &q)) }; }
            else { b.t = b.t.map(&mut |e| put(e, &was, &q)); }
            b.s.splice(i..i, new);
        }
    }
}
