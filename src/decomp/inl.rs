//! Calls of other modules' INLINE procedures.  The compiler expands them where
//! they are, but a module's symbols keep the names it used of each interface,
//! so the procedures are known.  Each is compiled by itself, in a procedure
//! that only returns its call, and lifted like any other code: that is the
//! pattern looked for in the module's own procedures.

use super::input::{self, Unit};
use super::ir::*;
use super::lift::{Kind, Lifter};
use super::place::{Cx, SYS_FREE};
use super::sym::*;
use crate::bcd::Bcd;
use crate::mesac::symtab::*;
use crate::words::to_words;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

/// What a parameter or result is of: its type here (0: the module has no name
/// for it), its words, and whether any number will do.
#[derive(Clone, Debug)]
pub struct Item { pub name: String, pub default: String, pub ty: Ty, pub words: u32, pub num: bool, pub text: String }

#[derive(Clone)]
pub struct Inline {
    /// As the module names it: `Space.PageFromLongPointer`.
    pub module: String,
    pub name: String,
    pub params: Vec<Item>,
    pub results: Vec<Item>,
    /// Its statements and results, with a temporary `HOLE + n` for parameter n.
    pub s: Vec<S>,
    pub ret: Vec<X>,
    /// Variables of its own, which are the temporaries after the parameters.
    locals: Vec<String>,
    /// Its results' names, where they are those of a call that it only stores
    /// in them: `{[n, why, sst] ← sH.get[sH, block, sH.options]}`.
    named: Vec<String>,
    /// The names of all its variables.
    names: BTreeSet<String>,
    /// Parameters that it changes, which are variables of its own then.
    changed: Vec<usize>,
    /// The condition for its statements, and whether they are for when it's true.
    pub only: Option<(X, bool)>,
    pub weight: i32,
    /// How many of the other interfaces its own knows.
    over: usize,
    /// Not PUBLIC: the module that uses it SHARES the interface.
    pub private: bool,
}

impl Inline {
    /// Its results as those of a procedure's type.
    pub fn fields(&self) -> Vec<Field> {
        let mut bit = 0;
        self.results.iter().map(|r| { let f = Field { sei: 0, name: r.name.clone(), bit, bits: r.words * 16, ty: r.ty }; bit += f.bits; f }).collect()
    }
}

/// An INLINE procedure that only gives its argument another type, as
/// `XString.ReaderFromWriter`: a LOOPHOLE that has a name.
#[derive(Clone)]
pub struct Cast { pub name: String, pub module: String, pub private: bool, from: (Ty, String), from_ref: Option<(Ty, String)>, to: (Ty, String), to_ref: Option<(Ty, String)> }

impl Cast {
    /// Whether it makes a `want` of a value of type `ty`, or of the address
    /// of an `at`.
    pub fn fits(&self, s: &Sym, ty: Ty, at: Option<Ty>, want: Ty) -> bool {
        let is = |t: Ty, k: &(Ty, String)| t != 0 && (k.0 != 0 && s.same(k.0, t) || s.type_text(t) == k.1);
        let to = |t: Ty, k: &(Ty, String), r: &Option<(Ty, String)>| is(t, k) || matches!((s.referent(t), r), (Some((a, true)), Some(r)) if is(a, r));
        to(want, &self.to, &self.to_ref) && match at { Some(a) => self.from_ref.as_ref().is_some_and(|r| is(a, r)), None => to(ty, &self.from, &self.from_ref) }
    }
}

/// Temporaries that stand for the parameters of a pattern.
pub const HOLE: u32 = 1 << 30;

/// One procedure to try, before it is compiled.
struct Try { cast: Option<Cast>, over: usize, module: String, real: String, name: String, private: bool, params: Vec<Item>, results: Vec<Item>, used: BTreeSet<String>, shares: BTreeSet<String> }

/// The INLINE procedures of other modules that this one used, as patterns.
pub fn find(u: &Unit, s: &Sym) -> (Vec<Inline>, Vec<Cast>) {
    if s.search.is_empty() { return (vec![], vec![]); }
    let mut tries = vec![];
    let all = s.interfaces();
    for (module, real, o) in &all {
        // (`IMPORTS XS: XString`: it is `XS.Empty`)
        let module = if s.imported(module) { module.clone() } else if let Some(n) = s.imported_as(real) { n } else { continue };
        let module = &module;
        let mut t = o.sym();
        t.set_home(real);
        let names = s.using(real);
        let over = all.iter().filter(|a| a.1 != *real && t.includes(&a.1)).count();
        for i in t.ids(t.outer_ctx()) {
            let n = t.id(i);
            let ty = t.st.id_type(i);
            if !t.st.id_constant(i) || t.is_type_id(i) || t.mode(ty) != xm::PROC || !names.contains(&n) { continue; }
            let (Some(a), Some(r)) = (t.args(ty, false), t.args(ty, true)) else { continue };
            t.used.borrow_mut().clear();
            t.shares.borrow_mut().clear();
            let mut item = |f: &Field| Item { name: f.name.clone(), default: t.default_text(f.sei), ty: here(s, &t, real, f.ty), words: t.words(f.ty), num: t.is_num(f.ty), text: t.type_text(f.ty) };
            let (params, results): (Vec<Item>, Vec<Item>) = (a.iter().map(&mut item).collect(), r.iter().map(&mut item).collect());
            if !t.st.id_public(i) { t.shares.borrow_mut().insert(real.clone()); }
            let cast = if let ([p], [r]) = (&a[..], &r[..]) {
                let of = |t0: Ty| t.referent(t0).filter(|r| r.1 && r.0 != 0 && !t.is_unspec(r.0)).map(|r| (here(s, &t, real, r.0), t.type_text(r.0)));
                Some(Cast { name: n.clone(), module: module.clone(), private: !t.st.id_public(i), from: (here(s, &t, real, p.ty), t.type_text(p.ty)), from_ref: of(p.ty), to: (here(s, &t, real, r.ty), t.type_text(r.ty)), to_ref: of(r.ty) })
            } else { None };
            tries.push(Try { cast, over, module: module.clone(), real: real.clone(), name: n, private: !t.st.id_public(i), params, results, used: t.used.borrow().clone(), shares: t.shares.borrow().clone() });
        }
    }
    let mut out = vec![];
    let mut casts = vec![];
    for (t, body) in compiled(u, tries, s) {
        let Some((mut st, mut ret, only, mut locals, names)) = body else { continue };
        let mut named = vec![];
        if let ([S::Extract(ds, v)], None, true) = (&st[..], &only, ret.len() > 1 && ret.len() == t.results.len()) {
            let of: Vec<Option<usize>> = ret.iter().map(|r| if let E::Tmp { id, .. } = &**r { (*id as usize).checked_sub(HOLE as usize + t.params.len()) } else { None }).collect();
            if ds.len() == ret.len() && ds.iter().zip(&ret).all(|(d, r)| d.0.as_ref() == Some(r)) && of.iter().all(|k| k.is_some_and(|k| k < locals.len())) && of.iter().collect::<BTreeSet<_>>().len() == locals.len() {
                named = of.into_iter().flatten().map(|k| locals[k].clone()).collect();
                locals.clear();
                let v = v.clone();
                (st, ret) = (vec![], vec![v]);
            }
        }
        // several results that are the parts of one value
        if let ([S::Set(d, v)], true) = (&st[..], ret.len() > 1) {
            let (n, mut at) = (d.words(), 0);
            if ret.iter().all(|r| matches!(&**r, E::Sub { e, off, n } if e == d && *off == at && { at += n; true })) && at == n { let v = v.clone(); (st, ret) = (vec![], vec![v]); }
        }
        let (mut weight, mut holes) = (0, BTreeSet::new());
        for e in st.iter().flat_map(|s| s.exprs()).chain(ret.iter()).chain(only.iter().map(|o| &o.0)) { e.count(&mut |e| { match e { E::Tmp { id, .. } if *id >= HOLE => { holes.insert(*id - HOLE); } E::Tmp { .. } => weight -= 1000, E::K(_) | E::KK(_) | E::Cat(_) | E::Sub { .. } | E::Lp(_) | E::Lint(_) => {} _ => weight += 1 } }); }
        if let ([], [r], None, Some(c)) = (&st[..], &ret[..], &only, t.cast) { if matches!(&**r, E::Tmp { id: HOLE, .. }) { casts.push(c); continue; } }
        // one that does nothing, or not with all it is given, can't be told
        if weight <= 0 || holes.len() != t.params.len() + locals.len() || t.results.len() > 1 && (!st.is_empty() || ret.len() != 1 || ret[0].words() != t.results.iter().map(|r| r.words).sum::<u32>()) { continue; }
        // calls of one procedure with the same arguments are that procedure's
        if let ([S::Do(e)], []) | ([], [e]) = (&st[..], &ret[..]) { if weight == 1 && only.is_none() && matches!(&**e, E::Call(c) if c.args.iter().all(|a| matches!(&**a, E::Tmp { .. }))) { continue; } }
        let mut changed = vec![];
        for s in &st {
            let mut hole = |e: &E| if let E::Tmp { id, .. } = e { if (HOLE..HOLE + t.params.len() as u32).contains(id) { changed.push((id - HOLE) as usize); } };
            if let S::Set(d, _) = s { hole(d); if let E::Sub { e, .. } = &**d { hole(e); } }
            for e in s.exprs() { e.count(&mut |e| if let E::Call(c) = e { if c.to == Callee::Sys(SYS_FREE) && c.args.len() == 3 { hole(&c.args[1]); } }); }
        }
        if !changed.is_empty() && only.is_some() { continue; }
        out.push(Inline { module: t.module, name: t.name, params: t.params, results: t.results, s: st, ret, locals, named, names, changed, only, weight, over: t.over, private: t.private });
    }
    // of two that do the same, that of the interface which has it from the other
    out.sort_by_key(|i| (std::cmp::Reverse(i.weight), std::cmp::Reverse(i.over)));
    (out, casts)
}

/// A type of another module, in this one's symbols.
fn here(s: &Sym, t: &Sym, real: &str, ty: Ty) -> Ty {
    if ty == 0 { return 0; }
    if !t.st.se_is_cons(ty) {
        let c = t.st.id_ctx(ty);
        let m = if c == t.outer_ctx() { Some(real.to_string()) } else { t.real_module(c) };
        if let Some(i) = m.and_then(|m| s.included(&m, &t.id(ty))) { return i; }
    }
    let u = t.under(ty);
    [T_BOOL, T_CHAR, T_INT, T_CARD, T_UNSPEC, T_REAL, T_STRING].into_iter().find(|&k| u != 0 && t.under(k) == u).unwrap_or(0)
}

type Body = Option<(Vec<S>, Vec<X>, Option<(X, bool)>, Vec<String>, BTreeSet<String>)>;

/// Compile the procedures' calls, and lift them.
fn compiled(u: &Unit, mut v: Vec<Try>, s: &Sym) -> Vec<(Try, Body)> {
    let mut out = vec![];
    for _ in 0..6 {
        if v.is_empty() { break; }
        let (mut dir, mut imports, mut shares) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        for t in &v { dir.insert(t.real.clone()); dir.extend(t.used.iter().cloned()); imports.insert(t.real.clone()); shares.extend(t.shares.iter().cloned()); }
        dir.extend(shares.iter().cloned());
        let list = |x: &BTreeSet<String>| x.iter().cloned().collect::<Vec<_>>().join(", ");
        let mut text = format!("DIRECTORY {};\nInlines0: PROGRAM IMPORTS {}{} = {{\n", list(&dir), list(&imports), if shares.is_empty() { String::new() } else { format!(" SHARES {}", list(&shares)) });
        for (k, t) in v.iter().enumerate() {
            let p: Vec<String> = t.params.iter().enumerate().map(|(i, p)| format!("a{i}: {}", p.text)).collect();
            let r: Vec<String> = t.results.iter().map(|p| p.text.clone()).collect();
            let a: Vec<String> = (0..p.len()).map(|i| format!("a{i}")).collect();
            let call = format!("{}.{}[{}]", t.real, t.name, a.join(", "));
            text += &format!("  P{k}x: PROCEDURE [{}]{} = {{{}}};\n", p.join(", "), if r.is_empty() { String::new() } else { format!(" RETURNS [{}]", r.join(", ")) }, if r.is_empty() { call } else if r.len() > 1 { format!("RETURN {call}") } else { format!("RETURN[{call}]") });
        }
        text += "  }.\n";
        let opts = crate::mesac::Options { switches: u.switches.clone(), search: s.search.clone(), source_name: "Inlines0.mesa".into(), object_name: "Inlines0.bcd".into(), compiler: u.compiler, ..Default::default() };
        let src = super::check::source_bytes(&text);
        let c = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::mesac::compile(&src, &opts)));
        let (obj, log) = match c { Ok(Ok(o)) => (o.object, o.log), Ok(Err(e)) => (None, format!("{e:#}")), Err(_) => (None, String::new()) };
        if let Some(b) = obj { let l = lifted(&b, &v, s); out.extend(v.into_iter().zip(l)); break; }
        // leave out what doesn't compile
        let mut bad: BTreeSet<usize> = BTreeSet::new();
        for w in log.split("at P").skip(1) { if let Some(k) = w.split_once('x').and_then(|k| k.0.parse().ok()) { bad.insert(k); } }
        if bad.is_empty() { break; }
        let mut k = 0;
        v.retain(|_| { k += 1; !bad.contains(&(k - 1)) });
    }
    out
}

fn lifted(obj: &[u8], tries: &[Try], s: &Sym) -> Vec<Body> {
    let n = tries.len();
    let none = || (0..n).map(|_| None).collect();
    let Ok(b) = Bcd::parse(&to_words(obj)) else { return none() };
    let Some((_, Ok(u))) = input::from_bcd(&b, "", &[], None).into_iter().next() else { return none() };
    let Some(st) = &u.syms else { return none() };
    let y = Sym::new(st);
    let cx = Cx::new(&u, Some(&y));
    // links are the module's own, by name
    let mut links: HashMap<u32, u32> = HashMap::new();
    let theirs: BTreeMap<String, u32> = (0..256).filter_map(|k| Some((s.link_name(k)?, k as u32))).collect();
    for k in 0..256 { if let Some(m) = y.link_name(k).and_then(|n| theirs.get(&n)) { links.insert(k as u32, *m); } }
    (0..n).map(|k| {
        let (&e, &id) = cx.procs.iter().find(|p| y.id(*p.1) == format!("P{k}x"))?;
        let body = super::lift::bodies(&y).into_iter().find(|&b| st.bb_id(b) == id)?;
        let mut p = Lifter::lift(&cx, Kind::Proc(e), *u.entries.get(e as usize)?, body, &[]).ok()?;
        super::opt::run(&cx, &mut p).ok()?;
        super::opt::reduce(&mut p);
        // `RETURN[IF a THEN b ELSE c]`, with a RET for each
        fn either(b: &[Block], k: usize, deep: u32) -> Option<X> {
            if !b[k].s.is_empty() || deep > 4 { return None; }
            match &b[k].t {
                T::Ret(v) => if let [v] = &v[..] { Some(v.clone()) } else { None },
                T::If(c, y, n) => {
                    let (c, y, n) = if b[*y].pc <= b[*n].pc { (c.clone(), *y, *n) } else { (super::ir::not(c), *n, *y) };
                    let (y, n) = (either(b, y, deep + 1)?, either(b, n, deep + 1)?);
                    let w = y.words();
                    (w == n.words()).then(|| x(E::Cond { c, a: y, b: n, n: w }))
                }
                _ => None,
            }
        }
        if let T::If(..) = p.b.first()?.t { if let Some(v) = either(&p.b, 0, 0) { p.b[0].t = T::Ret(vec![v]); } }
        // (blocks that nothing goes to are still there)
        let (b, ret, only) = match &p.b.first()?.t {
            T::Ret(r) => (&p.b[0], &r[..], None),
            // a condition for all it does
            T::If(c, y, n) if p.b[0].s.is_empty() && p.b[*y].t == T::Jump(*n) && p.b[*n].s.is_empty() && p.b[*n].t == T::Ret(vec![]) => (&p.b[*y], &[][..], Some((c, true))),
            T::If(c, n, y) if p.b[0].s.is_empty() && p.b[*y].t == T::Jump(*n) && p.b[*n].s.is_empty() && p.b[*n].t == T::Ret(vec![]) => (&p.b[*y], &[][..], Some((c, false))),
            _ => return None,
        };
        let params = y.args(st.id_type(id), false)?;
        let at: Vec<u32> = params.iter().map(|f| y.word_of(f.sei)).collect();
        // its own variables, and the parameters where they are kept first
        let own: Vec<Field> = super::lift::all_blocks(&y, body).into_iter().flat_map(|b| y.vars(st.bb_local_ctx(b))).filter(|f| f.bits > 0 && f.bits % 16 == 0 && f.bit % 16 == 0).collect();
        let names = own.iter().map(|f| f.name.clone()).chain(tries[k].params.iter().chain(&tries[k].results).map(|p| p.name.clone())).collect();
        let mut inner = Inner { own: vec![], copies: HashMap::new(), params: &params, at: &at, links: &links, tmps: vec![], ok: std::cell::Cell::new(true) };
        let mut st = &b.s[..];
        if only.is_none() {
            while let Some((_, S::Set(d, v))) = st.first() {
                let (E::Loc { lvl: 0, v: d, .. }, E::Loc { lvl: 0, v, .. }) = (&**d, &**v) else { break };
                let (Some(f), Some(i)) = (own.iter().find(|f| f.sei == *d), params.iter().position(|p| p.sei == *v)) else { break };
                if f.name != tries[k].params[i].name || f.bits != params[i].bits || inner.copies.contains_key(d) { break; }
                inner.copies.insert(*d, (i, f.bit / 16));
                st = &st[1..];
            }
            if st.iter().any(|s| matches!(&s.1, S::Set(d, _) if matches!(&**d, E::Loc { v, .. } if inner.copies.contains_key(v)))) { return None; }
        }
        inner.own = own.into_iter().filter(|f| !inner.copies.contains_key(&f.sei)).filter(|f| {
            let mut y = false;
            for e in st.iter().flat_map(|s| s.1.exprs()).chain(ret.iter()) { e.count(&mut |e| y |= matches!(e, E::Loc { v, .. } if *v == f.sei)); }
            y
        }).collect();
        // (what a lock is given back before is kept in a temporary)
        if st.iter().any(|s| matches!(s.1, S::Lock(_))) { for (_, s) in st { if let S::Set(d, _) = s { if let E::Tmp { id, .. } = &**d { inner.tmps.push(*id); } } } }
        let pat = |e: &X| pattern(e, &inner);
        let r = (st.iter().map(|s| if let S::Set(d, v) = &s.1 { S::Set(pat(d), pat(v)) } else if let S::Extract(ds, v) = &s.1 { S::Extract(ds.iter().map(|(d, o, n)| (d.as_ref().map(&pat), *o, *n)).collect(), pat(v)) } else { s.1.map(&mut |e| pat(e)) }).collect(), ret.iter().map(pat).collect(), only.map(|(c, y)| (pat(c), y)), inner.own.iter().map(|f| f.name.clone()).chain(inner.tmps.iter().map(|_| String::new())).collect(), names);
        inner.ok.get().then_some(r)
    }).collect()
}

/// What is known of an INLINE procedure compiled alone.
struct Inner<'a> {
    /// Variables of its own.
    own: Vec<Field>,
    /// Variables that parameters are copied to: which, and the first word.
    copies: HashMap<u32, (usize, u32)>,
    /// Temporaries that it stores something in.
    tmps: Vec<u32>,
    params: &'a [Field],
    /// Where the parameters are.
    at: &'a [u32],
    links: &'a HashMap<u32, u32>,
    ok: std::cell::Cell<bool>,
}

/// An expression of the procedure compiled alone, as a pattern.
fn pattern(e: &X, y: &Inner) -> X {
    let (links, ok) = (y.links, &y.ok);
    let link = |n: u32| links.get(&n).copied().unwrap_or_else(|| { ok.set(false); 0 });
    match &**e {
        E::Loc { lvl: 0, wd, n, v } if *v != 0 => {
            let (i, first, bits) = if let Some(i) = y.params.iter().position(|p| p.sei == *v) { (i, y.at.get(i).copied().unwrap_or(0), y.params[i].bits) }
                else if let Some(&(i, first)) = y.copies.get(v) { (i, first, y.params[i].bits) }
                else if let Some(i) = y.own.iter().position(|p| p.sei == *v) { (i + y.params.len(), y.own[i].bit / 16, y.own[i].bits) }
                else { ok.set(false); return e.clone() };
            let w = bits / 16;
            let h = x(E::Tmp { id: HOLE + i as u32, n: w });
            if *n == w { return h; }
            // the parameters are one after the other in the frame
            if *wd < first || wd + n > first + w { ok.set(false); return e.clone(); }
            x(E::Sub { e: h, off: wd - first, n: *n })
        }
        E::Loc { .. } | E::Glo { .. } | E::LA { .. } | E::GA { .. } | E::Code { .. } | E::CodeAddr(_) | E::Str { .. } | E::PDesc(_) | E::SDesc(_) | E::Room(_) => { ok.set(false); e.clone() }
        E::Tmp { id, n } if y.tmps.contains(id) => x(E::Tmp { id: HOLE + (y.params.len() + y.own.len() + y.tmps.iter().position(|t| t == id).unwrap()) as u32, n: *n }),
        E::Link(n) => x(E::Link(link(*n))),
        E::Call(c) => {
            let mut c = (**c).clone();
            c.pc = 0;
            if c.catch.is_some() { ok.set(false); }
            c.args = c.args.iter().map(|a| pattern(a, y)).collect();
            c.to = match &c.to { Callee::Link(n) => Callee::Link(link(*n)), Callee::Entry(_) => { ok.set(false); c.to.clone() } Callee::Value(v) => Callee::Value(pattern(v, y)), t => t.clone() };
            x(E::Call(Rc::new(c)))
        }
        _ => x(e.map(&mut |k| pattern(k, y))),
    }
}

// ------------------------------------------------------------ matching

/// Write the calls of `cx.inlines` where their code is.
pub fn calls(cx: &Cx, p: &mut super::lift::Proc) {
    if cx.inlines.is_empty() { return; }
    // those with a condition around them
    let pr = super::opt::preds(&p.b);
    for q in 0..p.b.len() {
        let T::If(c, y, n) = p.b[q].t.clone() else { continue };
        for (k, i) in cx.inlines.iter().enumerate() {
            let Some((only, when)) = &i.only else { continue };
            let (y, n) = if *when { (y, n) } else { (n, y) };
            if p.b[y].t != T::Jump(n) || pr[y].len() != 1 || p.b[y].s.len() != i.s.len() { continue; }
            let mut m = vec![None; i.params.len() + i.locals.len()];
            if !unify(only, &c, &mut m) || !i.s.iter().zip(&p.b[y].s).all(|(a, b)| statement(a, &b.1, &mut m)) { continue; }
            let pc = pc_of(&p.b[y].s.iter().flat_map(|s| s.1.exprs()).collect::<Vec<_>>());
            let end = p.b[y].s.last().map_or(p.b[q].pc, |s| s.0);
            let Some(e) = call(cx, k as u32, m, 0, pc) else { continue };
            p.b[q].s.push((end, S::Do(e)));
            p.b[q].t = T::Jump(n);
            break;
        }
    }
    let mut all = HashMap::new();
    for b in &p.b { for e in b.s.iter().flat_map(|s| parts(&s.1)).chain(b.t.exprs()) { mentions(e, &mut all); } }
    for b in p.b.iter_mut() {
        // those that are statements
        for (k, i) in cx.inlines.iter().enumerate().filter(|i| !i.1.s.is_empty() && i.1.only.is_none()) {
            let mut at = 0;
            while at + i.s.len() <= b.s.len() {
                let mut m = vec![None; i.params.len() + i.locals.len()];
                let n = i.s.len();
                if !i.s.iter().zip(&b.s[at..at + n]).all(|(p, s)| statement(p, &s.1, &mut m)) { at += 1; continue; }
                // (just stored there)
                if i.changed.iter().any(|&k| !m[k].as_ref().is_some_and(|v| matches!(&**v, E::Loc { v: 1.., .. }) && cx.sym.is_some_and(|s| matches!(&**v, E::Loc { v, .. } if s.id(*v) == i.params[k].name && all.get(v) == Some(&2))) && b.s[at.saturating_sub(2)..at].iter().any(|s| matches!(&s.1, S::Set(d, _) if d == v)))) { at += 1; continue; }
                if !i.locals.is_empty() {
                    let mut here = HashMap::new();
                    for e in b.s[at..at + n].iter().flat_map(|s| parts(&s.1)) { mentions(e, &mut here); }
                    if i.ret.len() == 1 { for e in b.s.get(at + n).map_or(b.t.exprs(), |s| parts(&s.1)) { mentions(e, &mut here); } }
                    if !own(cx, i, &m, &here, &all) { at += 1; continue; }
                }
                let end = b.s[at + n - 1].0;
                let pc = pc_of(&b.s[at..at + n].iter().flat_map(|s| s.1.exprs()).collect::<Vec<_>>());
                match &i.ret[..] {
                    [] => {
                        let Some(c) = call(cx, k as u32, m, 0, pc) else { at += 1; continue };
                        b.s.splice(at..at + n, [(end, S::Do(c))]);
                    }
                    // its value is in the statement after
                    [r] => {
                        let mut hit = None;
                        let mut f = |e: &X| -> X { let v = value(r, e, &mut hit, &|m2| { let mut m = m.clone(); let y = unify(r, m2, &mut m); (y && m.iter().all(|a| a.is_some())).then_some(m) }); v.map_or(e.clone(), |m| call(cx, k as u32, m, r.words(), pc).unwrap_or(e.clone())) };
                        if let Some((_, s)) = b.s.get(at + n) { let t = s.map(&mut f); if t.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Call(c) if c.to == Callee::Inline(k as u32)))) { let pc = b.s[at + n].0; b.s.splice(at..at + n + 1, [(pc, t)]); } }
                        else { let t = b.t.map(&mut f); if t.exprs().iter().any(|e| e.any(&mut |e| matches!(e, E::Call(c) if c.to == Callee::Inline(k as u32)))) { b.t = t; b.s.truncate(at); } }
                    }
                    _ => {}
                }
                at += 1;
            }
        }
        for (k, i) in cx.inlines.iter().enumerate().filter(|i| !i.1.named.is_empty()) { stores(cx, k as u32, i, b, &all); }
        for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| expr(cx, e)); }
        b.t = b.t.map(&mut |e| expr(cx, e));
    }
    given(cx, p);
    super::opt::unpack(cx, p);
    super::opt::types(cx, p);
}

/// `[n, why, ] ← Stream.GetBlock[s, block]`: the call's results are first in
/// variables of the INLINE's own.
fn stores(cx: &Cx, k: u32, i: &Inline, b: &mut super::ir::Block, all: &HashMap<u32, u32>) {
    let Some(s) = cx.sym else { return };
    for at in 0..b.s.len() {
        let S::Extract(ds, v) = &b.s[at].1 else { continue };
        let own: Vec<u32> = ds.iter().zip(&i.named).filter_map(|(d, name)| match d.0.as_deref() { Some(E::Loc { lvl: 0, v, .. }) if *v != 0 && s.id(*v) == *name => Some(*v), _ => None }).collect();
        if own.len() != i.named.len() || ds.len() != own.len() { continue; }
        let mut m = vec![None; i.params.len()];
        if !unify(&i.ret[0], v, &mut m) { continue; }
        let mut to: Vec<Option<X>> = vec![None; own.len()];
        let which = |e: &X| if let E::Loc { lvl: 0, v, n, .. } = &**e { own.iter().position(|o| o == v).filter(|&j| ds[j].2 == *n) } else { None };
        let mut n = 0;
        while let Some((_, S::Set(d, v))) = b.s.get(at + 1 + n) {
            let Some(j) = which(v) else { break };
            if to[j].is_some() || which(d).is_some() { break; }
            to[j] = Some(d.clone());
            n += 1;
        }
        let whole = matches!(&b.t, T::Ret(r) if n == 0 && at + 1 == b.s.len() && r.len() == own.len() && r.iter().enumerate().all(|(j, e)| which(e) == Some(j)));
        let uses = |j: usize| all.get(&own[j]).copied().unwrap_or(0);
        if !(0..own.len()).all(|j| uses(j) == (whole || to[j].is_some()) as u32) { continue; }
        let pc = pc_of(&[v]);
        let Some(c) = call(cx, k, m, ds.iter().map(|d| d.2).sum(), pc) else { continue };
        if whole { b.t = T::Ret(vec![c]); b.s.pop(); return; }
        let ds = ds.iter().zip(to).map(|(d, t)| (t, d.1, d.2)).collect();
        let end = b.s[at + n].0;
        b.s.splice(at..at + n + 1, [(end, S::Extract(ds, c))]);
        return stores(cx, k, i, b, all);
    }
}

/// The expressions of a statement, with the variable it sets.
fn parts(s: &S) -> Vec<&X> { let mut v = s.exprs(); if let S::Set(d, _) = s { if let E::Loc { .. } | E::Tmp { .. } = &**d { v.push(d); } } v }
/// How often each variable is named.
fn mentions(e: &X, m: &mut HashMap<u32, u32>) { e.count(&mut |e| if let E::Loc { v, .. } | E::LA { v, .. } = e { if *v != 0 { *m.entry(*v).or_default() += 1; } } else if let E::Tmp { id, .. } = e { *m.entry(TMP | id).or_default() += 1; }); }
/// A temporary among them.
const TMP: u32 = 1 << 31;

/// Whether what stands for an INLINE's own variables has their names and is
/// nowhere else.
fn own(cx: &Cx, i: &Inline, m: &[Option<X>], here: &HashMap<u32, u32>, all: &HashMap<u32, u32>) -> bool {
    let Some(s) = cx.sym else { return false };
    m[i.params.len()..].iter().zip(&i.locals).all(|(v, name)| match v.as_deref() {
        Some(E::Loc { lvl: 0, v, .. }) => *v != 0 && s.id(*v) == *name && here.get(v) == all.get(v),
        Some(E::Tmp { id, .. }) => name.is_empty() && here.get(&(TMP | id)) == all.get(&(TMP | id)),
        _ => false,
    })
}

/// An INLINE's arguments that are first stored in its parameters.
fn given(cx: &Cx, p: &mut super::lift::Proc) {
    let Some(s) = cx.sym else { return };
    let mut all = HashMap::new();
    for b in &p.b { for e in b.s.iter().flat_map(|s| parts(&s.1)).chain(b.t.exprs()) { mentions(e, &mut all); } }
    // (they are in a block of their own)
    let blocks: Vec<Vec<(u32, String)>> = p.scope.blocks.iter().map(|b| b.2.iter().map(|f| (f.sei, f.name.clone())).collect()).collect();
    let mut kept = vec![];
    for b in p.b.iter_mut() {
        let mut at = b.s.len();
        while at > 0 {
            at -= 1;
            // (a record can be stored part by part)
            let Some((from, d, v)) = stored(s, &b.s[..=at], &all) else { continue };
            let E::Loc { v: var, .. } = &*d else { continue };
            let Some(block) = blocks.iter().find(|b| b.iter().any(|f| f.0 == *var)) else { continue };
            let name = s.id(*var);
            let hit = std::cell::Cell::new(None);
            fn put(e: &X, f: &dyn Fn(&E) -> Option<X>) -> X { if let Some(v) = f(e) { return v; } x(e.map(&mut |k| put(k, f))) }
            let f = |e: &E| -> Option<X> {
                let E::Call(c) = e else { return None };
                let Callee::Inline(k) = c.to else { return None };
                if !block.iter().all(|f| cx.inlines[k as usize].names.contains(&f.1)) { return None; }
                let j = cx.inlines[k as usize].params.iter().zip(&c.args).position(|(p, a)| p.name == name && *a == d)?;
                hit.set(Some((k, j)));
                let mut c = (**c).clone();
                c.args[j] = v.clone();
                Some(x(E::Call(Rc::new(c))))
            };
            let pc = match b.s.get_mut(at + 1) { Some(s) => { let t = s.1.map(&mut |e| put(e, &f)); if hit.get().is_some() { s.1 = t; } s.0 } None => { let t = b.t.map(&mut |e| put(e, &f)); if hit.get().is_some() { b.t = t; } b.pc } };
            if let Some((k, j)) = hit.get() {
                kept.push((pc, k, j, d.clone()));
                b.s.drain(from..=at);
                at = from;
            }
        }
    }
    p.given.extend(kept);
}

/// The variable that the last statements store, its value, and the first of
/// them, if it is named once more and no more.
fn stored(s: &Sym, st: &[(usize, S)], all: &HashMap<u32, u32>) -> Option<(usize, X, X)> {
    let part = |k: usize| if let S::Set(d, v) = &st[k].1 { if let E::Loc { lvl: 0, wd, n, v: var @ 1.. } = &**d { return Some((*wd, *n, *var, v.clone())); } None } else { None };
    let last = st.len() - 1;
    let (mut wd, mut n, var, v) = part(last)?;
    let words = s.words(s.st.id_type(var));
    let mut from = last;
    let mut vals = vec![v];
    while n < words && from > 0 {
        let (w, k, o, v) = part(from - 1)?;
        if o != var || w + k != wd { return None; }
        from -= 1;
        (wd, n) = (w, n + k);
        vals.insert(0, v);
    }
    if n != words || all.get(&var) != Some(&(vals.len() as u32 + 1)) { return None; }
    let v = if let [v] = &vals[..] { v.clone() } else { x(E::Cat(vals)) };
    Some((from, x(E::Loc { lvl: 0, wd, n, v: var }), v))
}

/// The first place in `e` that `r` is.
fn value(_r: &X, e: &X, hit: &mut Option<()>, f: &dyn Fn(&X) -> Option<Vec<Option<X>>>) -> Option<Vec<Option<X>>> {
    if hit.is_some() { return None; }
    let m = f(e)?;
    *hit = Some(());
    Some(m)
}

/// (`pc`: where the first call in its code is, which says what ENABLE it is in)
fn call(cx: &Cx, k: u32, mut m: Vec<Option<X>>, n: u32, pc: u32) -> Option<X> {
    m.truncate(cx.inlines[k as usize].params.len());
    let args: Vec<X> = m.into_iter().collect::<Option<_>>()?;
    Some(x(E::Call(Rc::new(Call { to: Callee::Inline(k), args, n, catch: None, pc }))))
}
fn pc_of(es: &[&X]) -> u32 { let mut pc = 0; for e in es { e.count(&mut |e| if let E::Call(c) = e { if pc == 0 { pc = c.pc; } }); } pc }

fn expr(cx: &Cx, e: &X) -> X {
    for (k, i) in cx.inlines.iter().enumerate() {
        let ([], [r], true) = (&i.s[..], &i.ret[..], i.named.is_empty()) else { continue };
        if std::mem::discriminant(&**r) != std::mem::discriminant(&**e) { continue; }
        let mut m = vec![None; i.params.len() + i.locals.len()];
        if !unify(r, e, &mut m) || !sure(cx, i, &m) { continue; }
        let m = m.into_iter().map(|a| a.map(|a| expr(cx, &a))).collect();
        if let Some(c) = call(cx, k as u32, m, r.words(), pc_of(&[e])) { return c; }
    }
    x(e.map(&mut |k| expr(cx, k)))
}

/// Whether what little an INLINE does must be its: the arguments' types say so.
fn sure(cx: &Cx, i: &Inline, m: &[Option<X>]) -> bool {
    if i.weight > 2 { return true; }
    let Some(s) = cx.sym else { return false };
    if i.ret.iter().any(|r| r.any(&mut |e| matches!(e, E::Inst { .. } | E::Call(_) | E::Link(_)))) { return true; }
    // bits are only taken from words by these (what isn't just a variable
    // would have been stored first)
    if i.ret.iter().any(|r| matches!(&**r, E::Bin { op: Op::And | Op::Or | Op::Xor | Op::Shift, .. })) && m.iter().flatten().all(|a| matches!(&**a, E::Loc { .. } | E::Glo { .. } | E::Tmp { .. })) { return true; }
    let far = i.ret.iter().any(|r| r.any(&mut |e| matches!(e, E::Mem { .. })));
    i.params.iter().zip(m).all(|(p, a)| {
        let Some(a) = a else { return false };
        let t = cx.ty(a);
        if t == 0 { return false; }
        s.type_text(t) == p.text && p.text.contains('.') || !far && !p.num && s.referent(t).is_some()
    })
}

fn statement(p: &S, s: &S, m: &mut Vec<Option<X>>) -> bool {
    match (p, s) {
        (S::Set(a, b), S::Set(c, d)) => unify(a, c, m) && unify(b, d, m),
        (S::Do(a), S::Do(b)) | (S::Lock(a), S::Lock(b)) | (S::Unlock(a), S::Unlock(b)) => unify(a, b, m),
        _ => false,
    }
}

/// Whether `e` is what the pattern `p` says, with `m` for its parameters.
fn unify(p: &X, e: &X, m: &mut Vec<Option<X>>) -> bool {
    let mut bind = |i: u32, v: X| match &mut m[i as usize] { Some(w) => *w == v, w => { *w = Some(v); true } };
    match (&**p, &**e) {
        (E::Tmp { id, n }, _) if *id >= HOLE => e.words() == *n && bind(id - HOLE, e.clone()),
        (E::Sub { e: h, off, n }, _) if matches!(&**h, E::Tmp { id, .. } if *id >= HOLE) => {
            let E::Tmp { id, n: w } = &**h else { return false };
            if e.words() != *n { return false; }
            let v = match &**e {
                E::Sub { e: a, off: o, n: k } if o == off && k == n && a.words() == *w => a.clone(),
                E::Loc { lvl, wd, v, .. } if *v != 0 && wd >= off => x(E::Loc { lvl: *lvl, wd: wd - off, n: *w, v: *v }),
                E::Glo { wd, .. } if wd >= off => x(E::Glo { wd: wd - off, n: *w }),
                E::Mem { p, off: o, .. } if o >= off => x(E::Mem { p: p.clone(), off: o - off, n: *w }),
                _ => return false,
            };
            bind(id - HOLE, v)
        }
        // (a constant string's length)
        (E::Mem { p: a, off, n }, E::Mem { p: b, off: o, n: k }) if matches!(&**b, E::Str { .. }) && a.words() == 2 => off == o && n == k && unify(a, &x(E::Lp(b.clone())), m),
        // (what the address given is of: `r.limit` with r = @rb is `rb.limit`)
        (E::Mem { p: h, off, n }, _) if matches!(&**h, E::Tmp { id, .. } if *id >= HOLE && m[(id - HOLE) as usize].is_some()) => {
            let E::Tmp { id, .. } = &**h else { return false };
            m[(id - HOLE) as usize].as_ref().is_some_and(|w| mem(w.clone(), *off, *n) == **e || matches!(&**e, E::Mem { p, off: o, n: k } if p == w && o == off && k == n))
        }
        (E::Call(a), E::Call(b)) => {
            if a.n != b.n || b.catch.is_some() || a.args.len() != b.args.len() { return false; }
            match (&a.to, &b.to) { (Callee::Value(f), Callee::Value(g)) => if !unify(f, g, m) { return false; }, (f, g) => if f != g { return false; } }
            a.args.iter().zip(&b.args).all(|(a, b)| unify(a, b, m))
        }
        _ => {
            if std::mem::discriminant(&**p) != std::mem::discriminant(&**e) { return false; }
            let (a, b) = (p.kids(), e.kids());
            if a.len() != b.len() { return false; }
            if a.is_empty() { return p == e; }
            // the same but for the operands
            let same = match (&**p, &**e) {
                (E::Mem { off, n, .. }, E::Mem { off: o, n: k, .. }) => off == o && n == k,
                (E::Bits { pos, size, .. }, E::Bits { pos: o, size: k, .. }) => pos == o && size == k,
                (E::Sub { off, n, .. }, E::Sub { off: o, n: k, .. }) => off == o && n == k,
                (E::Byte { off, .. }, E::Byte { off: o, .. }) => off == o,
                (E::Elem { by, at, size, .. }, E::Elem { by: b, at: a, size: s, .. }) => (by, at, size) == (b, a, s),
                (E::All(_, n), E::All(_, k)) => n == k,
                (E::Bin { op, num, w, .. }, E::Bin { op: o, num: k, w: v, .. }) => op == o && w == v && (num.plain() == k.plain() || op == &Op::Eq || op == &Op::Ne),
                (E::LDiv { rem, .. }, E::LDiv { rem: r, .. }) => rem == r,
                (E::Row { st, n, .. }, E::Row { st: t, n: k, .. }) => n == k && st.iter().zip(t).all(|(a, b)| (a.0, a.1) == (b.0, b.1)),
                (E::Inst { code, n, .. }, E::Inst { code: d, n: k, .. }) => code == d && n == k,
                (E::Lp(_), _) | (E::Lint(_), _) | (E::Neg(_), _) | (E::Not(_), _) | (E::Sem(_), _) | (E::MulL(..), _) | (E::AndIf(..), _) | (E::OrIf(..), _) | (E::Cat(_), _) | (E::Cond { .. }, _) => true,
                _ => false,
            };
            if !same { return false; }
            // (which comes first can depend on where they are)
            if let (E::Bin { op: Op::Eq | Op::Ne, .. }, [p, q], [d, e]) = (&**p, &a[..], &b[..]) {
                let mut n = m.clone();
                if unify(p, d, &mut n) && unify(q, e, &mut n) { *m = n; return true; }
                return unify(p, e, m) && unify(q, d, m);
            }
            a.iter().zip(&b).all(|(a, b)| unify(a, b, m))
        }
    }
}
