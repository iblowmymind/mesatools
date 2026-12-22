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
                if let S::Set(q, _) = &p.b[i].s[k].1 {
                    let E::Tmp { id, .. } = &**q else { bail!("large results") };
                    let id = *id;
                    let new = cx.new_tmp(n, if r.len() == 1 { r[0].2.ty } else { 0 });
                    let E::Tmp { id: nid, .. } = &*new else { unreachable!() };
                    let nid = *nid;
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
    let mut parts: Vec<(u32, u32, X)> = vec![];
    for j in first..=i {
        let b = &mut p.b[j];
        let (lo, hi) = (if j == first { at + 1 } else { 0 }, if j == i { end } else { b.s.len() });
        for k in lo..hi {
            if let S::Set(d, v) = b.s[k].1.clone() {
                if let E::Mem { p: ptr, off, n } = &*d {
                    let ptr = if let E::Lp(q) = &**ptr { q } else { ptr };
                    if matches!(&**ptr, E::Tmp { id: j, .. } if *j == id) {
                        let t = match parts.iter().find(|p| p.0 == *off && p.1 == *n) {
                            Some(p) => p.2.clone(),
                            None => { let f = fs.iter().find(|f| f.0 == *off && f.1 == *n); let t = cx.new_tmp(*n, f.map_or(0, |f| f.2.ty)); parts.push((*off, *n, t.clone())); t }
                        };
                        b.s[k].1 = S::Set(t, v);
                        continue;
                    }
                }
            }
            if b.s[k].1.uses(id) > 0 { bail!("a large argument record used as a whole: {:?}", b.s[k].1) }
        }
    }
    p.b[first].s.remove(at);
    parts.sort_by_key(|p| p.0);
    let mut out = vec![];
    for (off, n, _) in fs {
        let mut at = *off;
        let mut v = vec![];
        while at < off + n {
            let Some(q) = parts.iter().rev().find(|q| q.0 <= at && at < q.0 + q.1) else { bail!("a large argument record with nothing at word {at}") };
            let k = (q.0 + q.1).min(off + n) - at;
            v.push(x(sub_e(q.2.clone(), at - q.0, k)));
            at += k;
        }
        out.push(x(cat_e(v)));
    }
    Ok(out)
}
