//! The module's own INLINE procedures.  A module's symbols have only their
//! names and types: what they do is where they are called.  An expansion that
//! has variables of its own is a block with the names of the procedure's
//! parameters, results and variables, all of whose code has the place of one
//! statement in the source (lines.rs).  Such a block is read back as the
//! procedure's body and a call.  Which way of reading it is right the search
//! for other ways (ways.rs) finds: the module is compiled again with each.

use super::ir::*;
use super::render::{uses_var, Ren};
use super::sym::*;
use super::tree::{self, Head, A};
use super::ways::each_list;
use crate::mesac::symtab::{ext_type, tc, xm, SEIndex};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// A procedure's text without its head.
pub type Text = Vec<String>;
/// The first line of an ENTRY procedure's.
pub const ENTRY: &str = "ENTRY ";

/// What is known of a module's INLINE procedures, by their ids.
#[derive(Default)]
pub struct Own {
    /// Whether to look for what they can be.
    pub collect: bool,
    /// That, and the procedures (by entry index) that have it.
    pub found: BTreeMap<SEIndex, BTreeMap<Text, BTreeSet<u32>>>,
    /// What they are.
    pub defs: BTreeMap<SEIndex, Text>,
}

struct Inline { sei: SEIndex, params: Vec<Field>, results: Vec<Field> }

/// One way to read an expansion: the procedure's body, and the statements with
/// its call.
struct Reading { sei: SEIndex, text: Text, with: Vec<A> }

/// Stands for the call.
const CALL: u32 = super::inl::HOLE;

struct Work<'r, 'c, 'a> {
    r: &'r Ren<'c, 'a>,
    inlines: Vec<Inline>,
    entry: u32,
    lines: &'r [(usize, u32)],
    /// How often each variable is named in the whole procedure.
    all: HashMap<u32, u32>,
}

/// Whether it is only another name: `P: PROCEDURE = Interface.Q`.
fn same_as(s: &Sym, i: SEIndex) -> bool {
    if !s.st.id_extended(i) { return false; }
    let (k, t) = s.st.find_extension(i);
    k == ext_type::VALUE && s.tree_text(t, s.st.id_type(i), 0).is_some_and(|t| !t.is_empty())
}

/// The module's own INLINE procedures, and those that are real ones.
pub fn inlines(s: &Sym) -> Vec<SEIndex> {
    s.ids(s.outer_ctx()).into_iter().filter(|&i| s.st.id_constant(i) && !s.is_type_id(i) && s.mode(s.st.id_type(i)) == xm::PROC && !s.id(i).is_empty() && !same_as(s, i)).collect()
}

/// Write the calls in the statements of procedure `entry`.
pub fn calls(r: &Ren, t: &mut Vec<A>, entry: u32, lines: &[(usize, u32)]) {
    let s = r.s;
    let procs: HashSet<SEIndex> = r.cx.procs.values().copied().collect();
    let inlines: Vec<Inline> = inlines(s).into_iter().filter(|i| !procs.contains(i)).filter_map(|i| {
        let ty = s.st.id_type(i);
        Some(Inline { sei: i, params: s.args(ty, false)?, results: s.args(ty, true)? })
    }).filter(|i| !i.params.is_empty() || !i.results.is_empty()).collect();
    if inlines.is_empty() || lines.is_empty() { return; }
    let w = Work { r, inlines, entry, lines, all: mentions(t) };
    w.list(t);
}

pub fn mentions(t: &[A]) -> HashMap<u32, u32> {
    let mut m = HashMap::new();
    tree::each(t, &mut |e| e.count(&mut |e| if let E::Loc { v, .. } | E::LA { v, .. } = e { *m.entry(*v).or_insert(0) += 1; }));
    m
}
/// The expression with `f`'s for those parts that it gives one for.
fn put(e: &X, f: &mut dyn FnMut(&X) -> Option<X>) -> X { if let Some(v) = f(e) { return v; } x(e.map(&mut |k| put(k, f))) }
/// How often `is` is so of a part of the statement's own expressions.
fn times(a: &A, is: &dyn Fn(&E) -> bool) -> u32 {
    let mut n = 0;
    tree::each(std::slice::from_ref(a), &mut |e| e.count(&mut |e| n += is(e) as u32));
    n
}
/// The expressions a statement computes, but not where it puts them.
fn values(a: &A) -> Vec<X> {
    let mut v = vec![];
    match a {
        A::S(_, S::Set(d, e)) => { v.push(e.clone()); if let E::Mem { p, .. } = &**d { v.push(p.clone()); } }
        A::S(_, s) => v.extend(s.exprs().into_iter().cloned()),
        // (a block of what the call's value is for)
        A::Scope(_, b) => if let Some(a) = b.first() { v = values(a); },
        A::Block(..) | A::Enable(..) | A::Catch(..) => {}
        a => tree::each(&[tree::hollow(a)], &mut |e| v.push(e.clone())),
    }
    v
}
/// The statement with `f`'s for parts of its own expressions.
fn with(a: &A, f: &mut dyn FnMut(&X) -> Option<X>) -> A {
    match a {
        A::S(pc, s) => A::S(*pc, s.map(&mut |e| put(e, f))),
        A::If(c, p, q) => A::If(put(c, f), p.clone(), q.clone()),
        A::Select(c, arms, d) => A::Select(put(c, f), arms.iter().map(|k| (k.0.iter().map(|e| put(e, f)).collect(), k.1.clone())).collect(), d.clone()),
        A::Ret(pc, r) => A::Ret(*pc, r.iter().map(|e| put(e, f)).collect()),
        A::Scope(k, b) => A::Scope(*k, b.iter().enumerate().map(|(i, a)| if i == 0 { with(a, f) } else { a.clone() }).collect()),
        A::Resume(r) => A::Resume(r.iter().map(|e| put(e, f)).collect()),
        A::Loop(k, h, b) => { let Some(A::Loop(_, h, _)) = tree::map(&[A::Loop(*k, h.clone(), vec![])], &mut |e| put(e, f)).pop() else { unreachable!() }; A::Loop(*k, h, b.clone()) }
        a => a.clone(),
    }
}
/// The assignments to temporary `id` that end the statements, as RETURNs;
/// false where there are others.
fn tails(v: &mut Vec<A>, id: u32) -> bool {
    let n = v.len();
    if n == 0 { return false; }
    match &mut v[n - 1] {
        A::S(pc, S::Set(d, e)) if matches!(&**d, E::Tmp { id: i, .. } if *i == id) => { let a = A::Ret(*pc, vec![e.clone()]); v[n - 1] = a; true }
        A::If(_, p, q) => tails(p, id) && tails(q, id),
        A::Select(_, arms, d) => arms.iter_mut().all(|a| tails(&mut a.1, id)) && tails(d, id),
        _ => !tree::falls(v),
    }
}
fn returns(v: &[A]) -> bool {
    let mut y = false;
    for a in v { if let A::Ret(..) = a { y = true; } else { let mut a = a.clone(); if !matches!(a, A::Catch(..)) { each_list(&mut a, &mut |b| y |= returns(b)); } } }
    y
}

impl Work<'_, '_, '_> {
    fn list(&self, v: &mut Vec<A>) {
        let mut i = 0;
        while i < v.len() {
            each_list(&mut v[i], &mut |b| self.list(b));
            if let A::Scope(k, b) = &v[i] {
                let k = *k;
                let mut own = self.r.cx.u.own.borrow_mut();
                let mut new = None;
                for a in self.readings(k, b) {
                    if own.collect { own.found.entry(a.sei).or_default().entry(a.text.clone()).or_default().insert(self.entry); }
                    if new.is_none() && own.defs.get(&a.sei) == Some(&a.text) { new = Some(a); }
                }
                if let Some(a) = new {
                    self.r.called.borrow_mut().insert(a.sei);
                    self.r.scope_tmps.borrow_mut().remove(&k);
                    let n = a.with.len();
                    v.splice(i..=i, a.with);
                    i += n;
                    continue;
                }
            }
            i += 1;
        }
    }

    /// The ways to read the block `k` with statements `b`.
    fn readings(&self, k: usize, b: &[A]) -> Vec<Reading> {
        let r = self.r;
        let Some(&(lo, hi)) = r.scope_at.borrow().get(&k) else { return vec![] };
        // all of it has the place of one statement
        let first = self.lines.iter().rev().find(|l| l.0 <= lo + 1).map(|l| l.1);
        if self.lines.iter().any(|l| l.0 > lo && l.0 < hi && Some(l.1) != first) { return vec![]; }
        let fs = r.scopes.borrow()[k].clone();
        let here = mentions(b);
        // its variables, those of blocks in it, and those of its loops
        let mut own: HashSet<SEIndex> = fs.iter().map(|f| f.sei).collect();
        fn inner(v: &[A], f: &mut dyn FnMut(usize)) { for a in v { if let A::Scope(k, _) = a { f(*k); } let mut a = a.clone(); each_list(&mut a, &mut |b| inner(b, f)); } }
        inner(b, &mut |k| own.extend(r.scopes.borrow()[k].iter().map(|f| f.sei)));
        own.extend(here.iter().filter(|(v, n)| r.loop_vars.borrow().contains(v) && self.all.get(v) == Some(n)).map(|v| *v.0));
        let mut out: Vec<Reading> = vec![];
        // (what is known of more of its variables is more likely it)
        let count = |i: &Inline| fs.iter().filter(|f| i.params.iter().chain(&i.results).any(|p| p.name == f.name)).count();
        let most = self.inlines.iter().map(count).max().unwrap_or(0);
        for i in self.inlines.iter().filter(|i| count(i) == most) {
            let known = |f: &Field| i.params.iter().chain(&i.results).find(|p| p.name == f.name);
            if !fs.iter().any(|f| known(f).is_some()) || fs.iter().any(|f| known(f).is_some_and(|p| !r.s.same(p.ty, f.ty))) { continue; }
            // the arguments are stored first
            let mut args: Vec<Option<X>> = vec![None; i.params.len()];
            let mut n = 0;
            while let Some(A::S(_, S::Set(d, e))) = b.get(n) {
                let E::Loc { lvl: 0, v, .. } = &**d else { break };
                let Some(f) = fs.iter().find(|f| f.sei == *v) else { break };
                let Some(p) = i.params.iter().position(|p| p.name == f.name) else { break };
                if args[p].is_some() || d.words() != r.s.words(f.ty) || self.names(e, &own) { break; }
                args[p] = Some(e.clone());
                n += 1;
            }
            // (or where the first of its statements needs them)
            let mut b = b[n..].to_vec();
            if let Some(first) = b.first_mut() {
                *first = with(first, &mut |e| {
                    let E::Set(d, v) = &**e else { return None };
                    let E::Loc { lvl: 0, v: var, .. } = &**d else { return None };
                    let f = fs.iter().find(|f| f.sei == *var)?;
                    let p = i.params.iter().position(|p| p.name == f.name)?;
                    if args[p].is_some() || d.words() != r.s.words(f.ty) || self.names(v, &own) { return None; }
                    args[p] = Some(v.clone());
                    Some(d.clone())
                });
            }
            if fs.iter().any(|f| i.params.iter().zip(&args).any(|(p, a)| p.name == f.name && a.is_none())) { continue; }
            // an ENTRY procedure takes the lock then, and gives it back
            let mut entry = false;
            if let Some(A::S(_, S::Lock(l))) = b.first().filter(|a| r.is_lock(a)) {
                let mut at = (1..b.len()).filter(|&j| matches!(&b[j], A::S(_, S::Unlock(u)) if u == l));
                if let (Some(j), None) = (at.next(), at.next()) { b.remove(j); b.remove(0); entry = true; }
            }
            for (body, with) in self.split(i, &fs, &own, &b) {
                for (args, body) in self.arguments(i, &args, &own, body) {
                    let Some(mut text) = self.text(&fs, &own, &body, i) else { continue };
                    if entry { text.insert(0, ENTRY.into()); }
                    if out.iter().any(|o| o.sei == i.sei && o.text == text) { continue; }
                    let n = i.results.iter().map(|f| r.s.words(f.ty)).sum();
                    let call = x(E::Call(std::rc::Rc::new(Call { to: Callee::Own(i.sei), args, n, catch: None, pc: 0 })));
                    let with = tree::map(&with, &mut |e| put(e, &mut |e| matches!(&**e, E::Tmp { id: CALL, .. }).then(|| call.clone())));
                    out.push(Reading { sei: i.sei, text, with });
                }
            }
        }
        out
    }

    fn names(&self, e: &X, own: &HashSet<SEIndex>) -> bool { e.any(&mut |e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if own.contains(v))) }

    /// Which of the statements are the procedure's, and what is left of the
    /// others with its call.
    fn split(&self, i: &Inline, fs: &[Field], own: &HashSet<SEIndex>, b: &[A]) -> Vec<(Vec<A>, Vec<A>)> {
        let s = self.r.s;
        let mut out = vec![];
        let words: u32 = i.results.iter().map(|f| s.words(f.ty)).sum();
        let call = x(E::Tmp { id: CALL, n: words });
        // (what follows the statement with its call and names nothing of it)
        let mine = |e: &E| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if own.contains(v));
        fn deep(a: &A, is: &dyn Fn(&E) -> bool) -> bool { let mut y = false; tree::each(std::slice::from_ref(a), &mut |e| y |= e.any(&mut |e| is(e))); y }
        let end = b.iter().rposition(|a| deep(a, &mine)).map_or(b.len(), |k| k + 1);
        if end < b.len() && !returns(&b[..end]) {
            for (body, mut with) in self.split(i, fs, own, &b[..end]) { with.extend(b[end..].iter().cloned()); out.push((body, with)); }
        }
        let Some((last, body)) = b.split_last() else { return out };
        // all the ends are the caller's RETURN[f[...]]
        if !tree::falls(b) && returns(b) && !i.results.is_empty() { out.push((b.to_vec(), vec![A::Ret(0, vec![call.clone()])])); }
        let named: Option<Vec<SEIndex>> = i.results.iter().map(|p| fs.iter().find(|f| f.name == p.name).map(|f| f.sei)).collect();
        if i.results.is_empty() { if !returns(b) { out.push((b.to_vec(), vec![A::S(0, S::Do(call))])); } return out; }
        if i.results.len() > 1 {
            let Some(named) = named else { return out };
            if let A::Ret(pc, r) = last { if r.len() == named.len() && r.iter().zip(&named).all(|(e, n)| matches!(&**e, E::Loc { lvl: 0, v, .. } if v == n)) && !returns(body) { out.push((body.to_vec(), vec![A::Ret(*pc, vec![call.clone()])])); return out; } }
            // `x ← a; y ← b` of the results a and b
            let mut to: Vec<Option<X>> = vec![None; named.len()];
            let mut n = b.len();
            while n > 0 {
                let A::S(_, S::Set(d, e)) = &b[n - 1] else { break };
                let Some(j) = named.iter().position(|v| matches!(&**e, E::Loc { lvl: 0, v: w, .. } if v == w)) else { break };
                if to[j].is_some() || self.names(d, own) || e.words() != s.words(i.results[j].ty) { break; }
                to[j] = Some(d.clone());
                n -= 1;
            }
            if returns(&b[..n]) || n == 0 { return out; }
            let mut at = 0;
            let ds = to.into_iter().zip(&i.results).map(|(d, f)| { let w = s.words(f.ty); at += w; (d, at - w, w) }).collect();
            out.push((b[..n].to_vec(), vec![A::S(0, S::Extract(ds, call))]));
            return out;
        }
        if !returns(body) {
            if let Some(v) = named.map(|n| n[0]) {
                let is = |e: &E| matches!(e, E::Loc { v: w, .. } | E::LA { v: w, .. } if *w == v);
                let whole = |e: &X| matches!(&**e, E::Loc { lvl: 0, v: w, n, .. } if *w == v && *n == words);
                // (what uses it is the statement after it)
                if times(last, &is) == 1 && values(last).iter().any(|e| e.any(&mut |e| whole(&x(e.clone())))) && !body.is_empty() {
                    out.push((body.to_vec(), vec![with(last, &mut |e| whole(e).then(|| call.clone()))]));
                }
                if !returns(b) { out.push((b.to_vec(), vec![A::S(0, S::Do(call.clone()))])); }
            }
            // an expression that has all that is left of it
            let mine = |e: &E| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if own.contains(v));
            let n = times(last, &mine);
            let mut found: Vec<X> = vec![];
            for e in values(last) {
                e.count(&mut |e| {
                    let e = x(e.clone());
                    let mut k = 0;
                    if e.words() == words && !matches!(&*e, E::Loc { .. }) { e.count(&mut |e| k += mine(e) as u32); }
                    if k > 0 && k == n && found.len() < 4 && !found.contains(&e) && self.fits(&e, i.results[0].ty) { found.push(e); }
                });
            }
            for e in found {
                let mut done = false;
                let new = with(last, &mut |k| (!done && *k == e).then(|| { done = true; call.clone() }));
                let mut v = body.to_vec();
                v.push(A::Ret(0, vec![e]));
                out.push((v, vec![new]));
            }
        }
        // a temporary for the value of several RETURNs
        for n in [b.len(), b.len() - 1] {
            let Some(A::If(..) | A::Select(..)) = b[..n].last() else { continue };
            let mut ids = BTreeSet::new();
            tree::each(&b[n - 1..n], &mut |e| if let E::Tmp { id, .. } = &**e { ids.insert(*id); });
            for id in ids {
                let mut v = b[..n].to_vec();
                let is = |e: &E| matches!(e, E::Tmp { id: i, .. } if *i == id);
                if !tails(&mut v, id) || v.iter().any(|a| times(a, &is) > 0) { continue; }
                let rest = match b.get(n) {
                    None => vec![A::S(0, S::Set(x(E::Tmp { id, n: words }), call.clone()))],
                    Some(a) if times(a, &is) == 1 && times(a, &|e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if own.contains(v))) == 0 => vec![with(a, &mut |e| is(e).then(|| call.clone()))],
                    _ => continue,
                };
                out.push((v, rest));
            }
        }
        out
    }

    /// The types of a call's parameters.
    fn takes(&self, c: &Call) -> Vec<Ty> {
        if let Callee::Inline(k) = c.to { return self.r.cx.inlines[k as usize].params.iter().map(|p| p.ty).collect(); }
        self.r.s.args(self.r.cx.callee_type(&c.to), false).unwrap_or_default().iter().map(|f| f.ty).collect()
    }
    fn fits(&self, e: &X, t: Ty) -> bool {
        let s = self.r.s;
        let k = self.r.cx.ty(e);
        k == 0 || s.same(k, t) || s.type_text(k) == s.type_text(t) || s.is_num(k) && s.is_num(t)
    }

    /// Whether the statements are only of what is theirs.
    fn closed(&self, b: &[A], own: &HashSet<SEIndex>) -> bool {
        let mut set: HashSet<u32> = HashSet::new();
        tree::each(b, &mut |e| if let E::Tmp { id, .. } = &**e { set.insert(*id); });
        fn sets(v: &[A], to: &mut HashSet<u32>) { for a in v {
            match a { A::S(_, S::Set(d, _)) => if let E::Tmp { id, .. } = &**d { to.insert(*id); }, A::S(_, S::Extract(ds, _)) => for d in ds { if let Some(E::Tmp { id, .. }) = d.0.as_deref() { to.insert(*id); } },
                A::Loop(_, Head::For { v, .. } | Head::Seq { v, .. }, _) => if let E::Tmp { id, .. } = &**v { to.insert(*id); }, _ => {} }
            let mut a = a.clone();
            each_list(&mut a, &mut |b| sets(b, to));
        } }
        set.clear();
        sets(b, &mut set);
        tree::each(b, &mut |e| e.count(&mut |e| if let E::Set(d, _) = e { if let E::Tmp { id, .. } = &**d { set.insert(*id); } }));
        let mut y = true;
        tree::each(b, &mut |e| e.count(&mut |e| match e {
            E::Loc { v, .. } | E::LA { v, .. } => y &= own.contains(v),
            E::Tmp { id, .. } => y &= set.contains(id),
            _ => {}
        }));
        fn jumps(v: &[A], within: &mut Vec<usize>, y: &mut bool) { for a in v {
            match a {
                A::Goto(l) | A::Exit(l) | A::Next(l) => *y &= within.contains(l),
                A::Leave(..) => *y = false,
                A::Block(l, p, q) => { within.push(*l); jumps(p, within, y); within.pop(); jumps(q, within, y); }
                A::Loop(l, _, b) => { within.push(*l); jumps(b, within, y); within.pop(); }
                a => { let mut a = a.clone(); each_list(&mut a, &mut |b| jumps(b, within, y)); }
            }
        } }
        jumps(b, &mut vec![], &mut y);
        y
    }

    /// The arguments that were not stored are in the body, wherever it has the
    /// parameter: which expressions they can be, and the body without them.
    fn arguments(&self, i: &Inline, args: &[Option<X>], own: &HashSet<SEIndex>, body: Vec<A>) -> Vec<(Vec<X>, Vec<A>)> {
        let (s, cx) = (self.r.s, self.r.cx);
        let missing: Vec<usize> = (0..args.len()).filter(|&k| args[k].is_none()).collect();
        let mut out = vec![];
        let mut can: Vec<Vec<X>> = vec![];
        for &k in &missing {
            let p = &i.params[k];
            let n = s.words(p.ty);
            let mut v: Vec<X> = vec![];
            tree::each(&body, &mut |e| e.count(&mut |e| {
                if e.words() != n || e.acts() || e.any(&mut |e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if own.contains(v))) { return; }
                let t = cx.ty(e);
                let e = x(e.clone());
                if !v.contains(&e) && (t != 0 && (s.same(t, p.ty) || s.is_num(t) && s.is_num(p.ty)) || matches!(&*e, E::K(_) | E::KK(_)) && s.tag(p.ty) != tc::RECORD) { v.push(e); }
            }));
            // (constants first where they are an argument of its type)
            let mut typed = vec![];
            tree::each(&body, &mut |e| e.count(&mut |e| if let E::Call(c) = e { for (a, ty) in c.args.iter().zip(self.takes(c)) { if ty != 0 && s.same(ty, p.ty) && !typed.contains(a) { typed.push(a.clone()); } } }));
            v.sort_by_key(|e| (!e.any(&mut |e| matches!(e, E::Loc { .. } | E::Tmp { .. })), !matches!(&**e, E::Loc { v, .. } if s.id(*v) == p.name), matches!(&**e, E::K(_) | E::KK(_)), !typed.contains(e)));
            v.truncate(5);
            if v.is_empty() { return out; }
            can.push(v);
        }
        let mut pick = vec![0; can.len()];
        for _ in 0..40 {
            let these: Vec<X> = pick.iter().zip(&can).map(|(&k, v)| v[k].clone()).collect();
            let to: Vec<(X, u32, SEIndex)> = these.iter().zip(&missing).map(|(e, &k)| (e.clone(), s.word_of(i.params[k].sei), i.params[k].sei)).collect();
            let mut own = own.clone();
            own.extend(to.iter().map(|t| t.2));
            let is_k = |e: &X| matches!(&**e, E::K(_) | E::KK(_));
            // a constant that is an argument of the parameter's type is it there only
            let mut there = HashSet::new();
            let body2 = tree::map(&body, &mut |e| put(e, &mut |e| {
                let E::Call(c) = &**e else { return None };
                let fs = self.takes(c);
                let mut c = (**c).clone();
                let mut hit = false;
                for (a, &ty) in c.args.iter_mut().zip(&fs) {
                    let Some((_, wd, p)) = to.iter().find(|t| is_k(&t.0) && t.0 == *a && ty != 0 && s.same(s.st.id_type(t.2), ty)) else { continue };
                    there.insert(*p);
                    hit = true;
                    *a = x(E::Loc { lvl: 0, wd: *wd, n: a.words(), v: *p });
                }
                hit.then(|| x(E::Call(std::rc::Rc::new(c))))
            }));
            let new = tree::map(&body2, &mut |e| put(e, &mut |e| to.iter().find_map(|(a, wd, p)| {
                if there.contains(p) { return None; }
                if e == a { return Some(x(E::Loc { lvl: 0, wd: *wd, n: a.words(), v: *p })); }
                match (&**a, &**e) {
                    (E::Loc { wd: first, n: w, v, .. }, E::Loc { wd: at, n, v: o, .. }) if v == o && *v != 0 && at >= first && at + n <= first + w => Some(x(E::Loc { lvl: 0, wd: wd + at - first, n: *n, v: *p })),
                    _ => None,
                }
            })));
            let used = to.iter().all(|t| uses_var(&new, t.2) > 0);
            let mut stores = false;
            fn stored(v: &[A], p: &dyn Fn(u32) -> bool, y: &mut bool) { for a in v {
                if let A::S(_, S::Set(d, _)) = a { let d = if let E::Bits { e, .. } = &**d { e } else { d }; if let E::Loc { v, .. } = &**d { *y |= p(*v); } }
                let mut a = a.clone();
                each_list(&mut a, &mut |b| stored(b, p, y));
            } }
            stored(&new, &|v| to.iter().any(|t| t.2 == v), &mut stores);
            if used && !stores && self.closed(&new, &own) {
                let mut these = these.into_iter();
                let all = args.iter().map(|a| a.clone().unwrap_or_else(|| these.next().unwrap())).collect();
                out.push((all, new));
                if out.len() >= 4 { break; }
            }
            let Some(k) = (0..pick.len()).find(|&k| pick[k] + 1 < can[k].len()) else { break };
            pick[k] += 1;
            for q in pick[..k].iter_mut() { *q = 0; }
        }
        out
    }

    /// The procedure's text with these statements.
    fn text(&self, fs: &[Field], own: &HashSet<SEIndex>, b: &[A], i: &Inline) -> Option<Text> {
        let r = self.r;
        let known = |f: &Field| i.params.iter().chain(&i.results).any(|p| p.name == f.name);
        let locals: Vec<Field> = fs.iter().filter(|f| !known(f) && uses_var(b, f.sei) > 0).cloned().collect();
        let names = r.names.borrow().clone();
        for v in own { r.names.borrow_mut().remove(v); }
        let way = r.cx.way.take();
        let results = r.results.replace(i.results.clone());
        let mine = r.own_results.replace(fs.iter().filter(|f| i.results.iter().any(|p| p.name == f.name)).map(|f| f.sei).collect());
        let trouble = r.trouble.take();
        let catches = r.catches.replace(super::emit::collect(b));
        let tmps = super::emit::tmps(&super::emit::outside(b));
        { let mut t = r.cx.tmps.borrow_mut(); for (n, id) in tmps.keys().enumerate() { if let Some(t) = t.get_mut(id) { t.name = format!("t{}", n + 1); } } }
        let pad = "    ";
        let (decls, rest) = r.with_inits(&locals, b);
        let mut out: Text = decls.into_iter().map(|d| format!("{pad}{d};")).collect();
        let inner: HashSet<u32> = { let t = r.scope_tmps.borrow(); let mut v = HashSet::new(); fn go(b: &[A], f: &mut dyn FnMut(usize)) { for a in b { if let A::Scope(k, _) = a { f(*k); } let mut a = a.clone(); each_list(&mut a, &mut |b| go(b, f)); } } go(b, &mut |k| v.extend(t.get(&k).into_iter().flatten().copied())); v };
        let free: Vec<(String, String)> = tmps.keys().filter(|id| !inner.contains(id) && !r.loop_tmps.borrow().contains(id)).map(|&id| (r.tmp(id), r.tmp_decl(id))).collect();
        out.extend(r.s.group(free).into_iter().map(|d| format!("{pad}{d};")));
        out.extend(r.body(&rest, 2));
        let bad = !r.trouble.replace(trouble).is_empty();
        r.catches.replace(catches);
        r.own_results.replace(mine);
        r.results.replace(results);
        r.cx.way.replace(way);
        r.names.replace(names);
        (!bad && !out.is_empty()).then_some(out)
    }
}
