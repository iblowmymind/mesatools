//! Argument and result records that the stack can't hold (over 12 words)
//! go through a frame that the caller allocates (AF) and the callee frees
//! (FF).  This puts their fields back as the arguments and results.

use super::ir::*;
use super::lift::{Kind, Proc};
use super::place::Cx;
use super::sym::Field;
use anyhow::{bail, Result};

pub const MAX: u32 = 12;

fn is_af(e: &E) -> bool { matches!(e, E::Inst { code, .. } if code[..] == [0o370, 0o12]) }
fn ff_of(s: &S) -> Option<u32> { if let S::Do(e) = s { if let E::Inst { code, args, .. } = &**e { if code[..] == [0o370, 0o13] { if let E::Tmp { id, .. } = &*args[0] { return Some(*id); } } } } None }

pub fn run(cx: &Cx, p: &mut Proc) -> Result<()> {
    let Some(s) = cx.sym else { return Ok(()) };
    // a record's address kept in the frame while its fields are worked out
    let mut now: Vec<(u32, X)> = vec![];
    let mut af: Vec<X> = vec![];
    // temporaries that point into one
    let mut same: Vec<(u32, X)> = vec![];
    for b in p.b.iter_mut() {
        b.s.retain_mut(|(_, s)| {
            *s = s.map(&mut |e| aliases(&words_of(e, &now), &same));
            let S::Set(d, v) = s else { return true };
            if is_af(v) { af.push(d.clone()); }
            if let E::Tmp { id, .. } = &**d {
                let base = |e: &E| { let e = if let E::Lp(q) = e { q } else { e }; let e = if let E::Bin { op: Op::Add, a, b, .. } = e { if matches!(&**b, E::K(_)) { a } else { e } } else { e }; af.iter().any(|a| **a == *e) };
                if base(v) { same.push((*id, v.clone())); return false; }
            }
            match &**d {
                E::Loc { lvl: 0, wd, n, v: 0 } => {
                    let (w, n) = (*wd, *n);
                    now.retain(|a| a.0 < w || a.0 >= w + n);
                    if n == 1 && af.contains(v) { now.push((w, v.clone())); return false; }
                }
                E::Mem { .. } => *d = aliases(&words_of(d, &now), &same),
                _ => {}
            }
            true
        });
        b.t = b.t.map(&mut |e| aliases(&words_of(e, &now), &same));
    }
    let sizes = |t: u32, out: bool| -> Vec<(u32, u32, Field)> { s.args(t, out).unwrap_or_default().into_iter().map(|f| (f.bit / 16, s.words(f.ty), f)).collect() };
    let total = |v: &[(u32, u32, Field)]| v.iter().map(|f| f.1).sum::<u32>();
    // this procedure's own arguments
    if let Kind::Proc(e) = p.kind {
        let t = if e == 0 && p.body != super::lift::NO_BODY { s.st.bb_io_type(p.body) } else { cx.procs.get(&e).map_or(0, |&i| s.st.id_type(i)) };
        let a = sizes(t, false);
        if total(&a) > MAX {
            let id = p.param_tmp;
            let n = total(&a);
            if let Some(q) = cx.tmps.borrow_mut().get_mut(&id) { q.n = n; q.ty = 0; }
            each_block(p, &mut |e| deref(e, id, id, n));
            for b in p.b.iter_mut() { b.s.retain(|(_, s)| ff_of(s) != Some(id)); }
        }
        // what it returns
        let r = sizes(t, true);
        if total(&r) > MAX {
            for i in 0..p.b.len() {
                let T::Ret(v) = &p.b[i].t else { continue };
                let [q] = &v[..] else { bail!("a large RETURN") };
                let vals = gather(cx, p, i, usize::MAX, &q.clone(), &r)?;
                p.b[i].t = T::Ret(vals);
            }
        }
    }
    // calls
    for i in 0..p.b.len() {
        let mut k = 0;
        while k < p.b[i].s.len() {
            let c = match &p.b[i].s[k].1 { S::Set(_, c) | S::Do(c) => c.clone(), _ => { k += 1; continue } };
            let E::Call(c) = &*c else { k += 1; continue };
            let (t, sig) = match &c.to {
                Callee::Sys(0o40 | 0o42 | 0o44) => (c.args.last().map_or(0, |d| cx.ty(d)), true),
                Callee::Sys(0o52) => (c.args.last().map_or(0, |d| cx.ty(d)), true),
                Callee::Sys(_) => { k += 1; continue }
                to => (cx.callee_type(to), false),
            };
            let mut c2 = (**c).clone();
            let a = sizes(t, false);
            let mut changed = false;
            if total(&a) > if sig { MAX - 1 } else { MAX } {
                if c2.args.len() != 1 + sig as usize { bail!("a call with a large argument record") }
                let before = p.b[i].s.len();
                let mut vals = gather(cx, p, i, k, &c2.args[0].clone(), &a)?;
                k -= before - p.b[i].s.len();
                if sig { vals.push(c2.args[1].clone()); }
                c2.args = vals;
                if let Callee::Sys(q @ (0o40 | 0o42 | 0o44)) = c2.to { c2.to = Callee::Sys(q + 1); }
                changed = true;
            } else if matches!(c2.to, Callee::Sys(0o40 | 0o42 | 0o44)) { bail!("a signal with a large argument record") }
            let r = if sig { vec![] } else { sizes(t, true) };
            let n = total(&r);
            let mut to = None;
            if n > MAX {
                c2.n = n;
                changed = true;
                if let S::Set(q, _) = &p.b[i].s[k].1.clone() {
                    let E::Tmp { id, .. } = &**q else { bail!("large results") };
                    let id = *id;
                    let new = cx.new_tmp(n, if r.len() == 1 { r[0].2.ty } else { 0 });
                    let E::Tmp { id: nid, .. } = &*new else { unreachable!() };
                    let nid = *nid;
                    kept(p, i, k, q);
                    each_block(p, &mut |e| deref(e, id, nid, n));
                    for b in p.b.iter_mut() { b.s.retain(|(_, s)| ff_of(s) != Some(id)); }
                    to = Some(new);
                }
            }
            if changed {
                let e = x(E::Call(c2.into()));
                let old = p.b[i].s[k].1.clone();
                p.b[i].s[k].1 = match (old, to) { (S::Set(..), Some(t)) => S::Set(t, e), (S::Set(d, _), None) => S::Set(d, e), _ => S::Do(e) };
            }
            k += 1;
        }
    }
    Ok(())
}

/// The address of a result record, in `q` by statement `k` of block `i`, that
/// is kept in a word of the frame until the record is freed: `q` for the word.
fn kept(p: &mut Proc, i: usize, k: usize, q: &X) {
    let word = |s: &S| match s { S::Set(d, _) => match &**d { E::Loc { lvl: 0, wd, n: 1, v: 0 } => Some(*wd), _ => None }, _ => None };
    let Some(at) = p.b[i].s[k + 1..].iter().position(|(_, s)| matches!(s, S::Set(_, v) if v == q) && word(s).is_some()).map(|j| j + k + 1) else { return };
    let w = word(&p.b[i].s[at].1).unwrap();
    let frees = |s: &S| matches!(s, S::Do(e) if matches!(&**e, E::Inst { code, args, .. } if code[..] == [0o370, 0o13] && matches!(&*args[0], E::Loc { lvl: 0, wd, n: 1, v: 0 } if *wd == w)));
    let to = [(w, q.clone())];
    let here = p.b[i].s[at + 1..].iter().position(|(_, s)| frees(s) || word(s) == Some(w)).map(|j| j + at + 1);
    match here {
        Some(j) if frees(&p.b[i].s[j].1) => for (_, s) in &mut p.b[i].s[at + 1..=j] { *s = s.map(&mut |e| words_of(e, &to)); },
        None if p.b.iter().flat_map(|b| &b.s).filter(|(_, s)| word(s) == Some(w)).count() == 1 && p.b.iter().any(|b| b.s.iter().any(|(_, s)| frees(s))) => each_block(p, &mut |e| words_of(e, &to)),
        _ => return,
    }
    p.b[i].s.remove(at);
}

fn aliases(e: &X, same: &[(u32, X)]) -> X {
    if same.is_empty() { return e.clone(); }
    if let E::Tmp { id, .. } = &**e { if let Some(a) = same.iter().find(|a| a.0 == *id) { return a.1.clone(); } }
    x(e.map(&mut |k| aliases(k, same)))
}
fn words_of(e: &X, now: &[(u32, X)]) -> X {
    if now.is_empty() { return e.clone(); }
    if let E::Loc { lvl: 0, wd, n: 1, v: 0 } = &**e { if let Some(a) = now.iter().find(|a| a.0 == *wd) { return a.1.clone(); } }
    x(e.map(&mut |k| words_of(k, now)))
}

/// Words from pointer `id` as parts of the value `nid`.
fn deref(e: &X, id: u32, nid: u32, n: u32) -> X {
    if let E::Mem { p, off, n: m } = &**e {
        let q = if let E::Lp(q) = &**p { q } else { p };
        if matches!(&**q, E::Tmp { id: i, .. } if *i == id) { return x(sub_e(x(E::Tmp { id: nid, n }), *off, *m)); }
    }
    if e.uses_tmp(id) == 0 { return e.clone(); }
    x(e.map(&mut |k| deref(k, id, nid, n)))
}
fn each_block(p: &mut Proc, f: &mut dyn FnMut(&X) -> X) {
    for b in p.b.iter_mut() { for (_, s) in b.s.iter_mut() { *s = s.map(f); } b.t = b.t.map(f); }
}

/// The values stored in the frame `q` before statement `end` of block `i`,
/// one for each field.
fn gather(cx: &Cx, p: &mut Proc, i: usize, end: usize, q: &X, fs: &[(u32, u32, Field)]) -> Result<Vec<X>> {
    let E::Tmp { id, .. } = &**q else { bail!("a large argument record {q:?}") };
    let id = *id;
    let end = end.min(p.b[i].s.len());
    // the blocks are in the order of their code
    let is_def = |s: &S| matches!(s, S::Set(t, v) if t == q && is_af(v));
    let Some((first, at)) = (0..=i).rev().find_map(|j| { let n = if j == i { end } else { p.b[j].s.len() }; p.b[j].s[..n].iter().position(|(_, s)| is_def(s)).map(|k| (j, k)) }) else { bail!("a large argument record from elsewhere") };
    // the bits of the record that have a value, the last ones stored last
    let mut parts: Vec<(u32, u32, X)> = vec![];
    for j in first..=i {
        let b = &mut p.b[j];
        let (lo, hi) = (if j == first { at + 1 } else { 0 }, if j == i { end } else { b.s.len() });
        for k in lo..hi {
            if b.s[k].1.uses(id) == 0 { continue; }
            if let S::Set(d, v) = b.s[k].1.map(&mut |e| stored(e, id, &parts)) {
                let (m, pos, size) = match &*d { E::Bits { e, pos, size } => (e.clone(), *pos, Some(*size)), _ => (d.clone(), 0, None) };
                if let E::Mem { p: ptr, off, n } = &*m {
                    let ptr = if let E::Lp(q) = &**ptr { q } else { ptr };
                    // a word stored on into the ones after it fills them
                    if let (E::Tmp { id: j, .. }, E::Mem { p: q, off: o, n: m }, None) = (&**ptr, &*v, size) {
                        let q = if let E::Lp(q) = &**q { q } else { q };
                        if *j == id && q == ptr && o + 1 == *off && m == n {
                            if let Some(w) = parts.iter().rev().find(|q| q.0 <= o * 16 && o * 16 < q.0 + q.1).filter(|w| w.0 % 16 == 0 && w.1 % 16 == 0) {
                                let w = x(sub_e(w.2.clone(), o - w.0 / 16, 1));
                                parts.push((o * 16, (n + 1) * 16, x(E::All(w, n + 1))));
                                b.s[k].1 = S::Do(x(E::K(0)));
                                continue;
                            }
                        }
                    }
                    if matches!(&**ptr, E::Tmp { id: j, .. } if *j == id) && v.uses_tmp(id) == 0 {
                        let (bit, bits) = (off * 16 + pos, size.unwrap_or(n * 16));
                        let was = parts.iter().position(|p| p.0 == bit && p.1 == bits);
                        let t = match was {
                            Some(k) => parts.remove(k),
                            None => { let f = fs.iter().find(|f| f.0 * 16 == bit && f.1 * 16 == bits); (bit, bits, cx.new_tmp(if size.is_some() { 1 } else { *n }, f.map_or(0, |f| f.2.ty))) }
                        };
                        parts.push(t.clone());
                        b.s[k].1 = S::Set(t.2, v);
                        continue;
                    }
                }
            }
            b.s[k].1 = b.s[k].1.map(&mut |e| stored(e, id, &parts));
            if b.s[k].1.uses(id) > 0 { bail!("a large argument record used as a whole: {:?}", b.s[k].1) }
        }
    }
    p.b[first].s.remove(at);
    for b in &mut p.b[first..=i] { b.s.retain(|s| !matches!(&s.1, S::Do(e) if matches!(&**e, E::K(_)))); }
    let mut out = vec![];
    for (off, n, f) in fs {
        let (lo, hi) = (off * 16, (off + n) * 16);
        // the pieces of the field that each part is the last to give a value
        let mut st: Vec<(u32, u32, X)> = vec![];
        let mut at = lo;
        while at < hi {
            let Some(q) = parts.iter().rev().find(|q| q.0 <= at && at < q.0 + q.1) else { at += 1; continue };
            let mut to = at + 1;
            while to < (q.0 + q.1).min(hi) && parts.iter().rev().find(|k| k.0 <= to && to < k.0 + k.1).is_some_and(|k| std::ptr::eq(k, q)) { to += 1; }
            let v = if at == q.0 && to == q.0 + q.1 { q.2.clone() }
                else if at % 16 == 0 && to % 16 == 0 && q.0 % 16 == 0 { x(sub_e(q.2.clone(), (at - q.0) / 16, (to - at) / 16)) }
                else { bail!("a part of a word of a large argument record") };
            st.push((at - lo, to - at, v));
            at = to;
        }
        let whole = st.iter().all(|f| f.0 % 16 == 0 && f.1 % 16 == 0) && st.iter().map(|f| f.1).sum::<u32>() == hi - lo;
        out.push(if whole { x(cat_e(st.into_iter().map(|f| f.2).collect())) } else { x(E::Row { t: f.ty, st: right(cx, f.ty, st), n: *n }) });
    }
    Ok(out)
}

/// Words read back from the record in the frame `id`, where they are known.
fn stored(e: &X, id: u32, parts: &[(u32, u32, X)]) -> X {
    if let E::Mem { p, off, n } = &**e {
        let q = if let E::Lp(q) = &**p { q } else { p };
        if matches!(&**q, E::Tmp { id: i, .. } if *i == id) {
            let (lo, hi) = (off * 16, (off + n) * 16);
            if let Some(q) = parts.iter().rev().find(|q| q.0 < hi && lo < q.0 + q.1) {
                if q.0 <= lo && hi <= q.0 + q.1 && q.0 % 16 == 0 { return x(sub_e(q.2.clone(), off - q.0 / 16, *n)); }
            }
            return e.clone();
        }
    }
    if e.uses_tmp(id) == 0 { return e.clone(); }
    x(e.map(&mut |k| stored(k, id, parts)))
}

/// The parts of a record narrower than its word, which is at the word's right.
fn right(cx: &Cx, t: u32, st: Vec<(u32, u32, X)>) -> Vec<(u32, u32, X)> {
    let bits = cx.sym.map_or(16, |s| s.bits(t));
    if bits >= 16 || bits == 0 || st.iter().any(|f| f.0 + f.1 > 16 || f.0 + f.1 <= 16 - bits) { return st; }
    let gap = 16 - bits;
    st.into_iter().map(|(at, n, v)| if at >= gap { (at - gap, n, v) } else { (0, at + n - gap, v) }).collect()
}
