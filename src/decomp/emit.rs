//! Whole modules: the heading, the declarations in the order of the symbol
//! table (which is the source's), and the procedures.

use super::input::Unit;
use super::ir::*;
use super::lift::{self, Kind, Lifter, Proc};
use super::place::Cx;
use super::render::*;
use super::sym::*;
use super::tree::{self, Extra, Head, A};
use crate::mesac::symtab::*;
use anyhow::{bail, Result};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// A module's text, and the procedures that could not be written.
pub struct Output { pub text: String, pub failed: Vec<(String, String)>, pub procs: usize,
    /// The statements and jumps of each procedure written, by entry index.
    pub texts: BTreeMap<u32, String>,
    /// String literals in the global frame.
    pub strings: Strings }

/// ENABLE: catch index, first pc, pc after, level.
pub struct Enable { pub catch: u32, pub lo: usize, pub hi: usize, pub level: usize }

/// String literals copied into a frame: word there, word in the code, count.
pub type Strings = Vec<(u32, u32, u32)>;

struct M<'c, 'a> {
    /// Blocks of the procedure at hand that have procedures, and which scope each became.
    placed: std::cell::RefCell<HashMap<u32, usize>>,
    gstrings: RefCell<Strings>,
    u: &'a Unit,
    s: &'a Sym<'a>,
    cx: &'c Cx<'a>,
    r: Ren<'c, 'a>,
    catch_pcs: Vec<usize>,
    enables: Vec<Enable>,
    failed: Vec<(String, String)>,
    procs: usize,
    /// Internal procedures that others than ENTRY and INTERNAL ones call: from
    /// INLINE entry procedures.
    outside: BTreeSet<u32>,
    /// What each INTERNAL procedure calls.
    inside: BTreeMap<u32, BTreeSet<u32>>,
    texts: BTreeMap<u32, String>,
    /// The catch phrases of the procedure at hand.
    /// The words in the code of the strings that the text has.
    strs: RefCell<HashSet<u32>>,
    caught: RefCell<BTreeMap<u32, Proc>>,
    descs: RefCell<HashMap<u32, Rc<HashMap<u32, X>>>>,
    /// LOCKS: the lock, and the parameter it is found with, and its type.
    locks: Option<(String, String, String)>,
}

/// What writing a procedure gave: the search for other ways (ways.rs) writes
/// a module many times over, and each time most of it is as before.
#[derive(Default)]
pub struct Kept {
    inlines: Option<(Vec<super::inl::Inline>, Vec<super::inl::Cast>)>,
    /// By entry index and all that the text depends on.
    procs: HashMap<String, Rc<One>>,
    /// Procedures without catch phrases before their statements are made.
    lifted: HashMap<(u32, bool), Rc<Lifted>>,
    /// What each procedure does (`Output::texts`).
    flats: HashMap<(u32, bool), String>,
    others: Rc<std::cell::RefCell<super::sym::Others>>,
}
/// A procedure's blocks, which are the same however it is written, and what
/// making them left behind.
struct Lifted {
    p: Proc,
    levels: Vec<Strings>,
    tmps: Vec<(u32, super::place::Tmp)>,
    next_tmp: u32,
    chained: Vec<usize>,
    rows: Vec<(usize, super::rows::Row)>,
    nested: Vec<((u32, u32), u32)>,
    frame: Vec<Vec<Field>>,
    shape: Option<(u32, u32)>,
    shared: Option<BTreeSet<u32>>,
    gstrings: Strings,
}
struct One {
    value: Rc<dyn std::any::Any>,
    used: BTreeSet<String>,
    shares: BTreeSet<String>,
    ops: BTreeMap<String, String>,
    failed: Vec<(String, String)>,
    procs: usize,
    texts: BTreeMap<u32, String>,
    outside: BTreeSet<u32>,
    inside: BTreeMap<u32, BTreeSet<u32>>,
    names: Vec<(SEIndex, String)>,
    inner_used: BTreeMap<SEIndex, String>,
    locked_by: Vec<(String, String)>,
    locks: Option<(String, String, String)>,
    locked: usize,
    gstrings: Strings,
    shapes: Vec<(u32, (u32, u32))>,
    places: Vec<(u32, u16)>,
    called: BTreeSet<SEIndex>,
}

/// What the calls in the modules of one file, and the procedures themselves,
/// say about how many words each procedure takes and returns, where there are
/// no symbols.
#[derive(Default)]
pub struct Calls {
    /// By the module's name: where its entries are, their shapes, and the words
    /// of the frames around them that they use.
    entries: HashMap<String, (Vec<usize>, HashMap<u32, (u32, u32)>, HashMap<Kind, BTreeSet<(u32, u32)>>)>,
    /// By the name of a link: how many words each call gives it, and how many
    /// of its results the code after each uses.
    links: HashMap<String, (Vec<u32>, Vec<u32>)>,
}

/// Look through the modules without symbols of one file, for what they say
/// about each other's procedures: a call whose results are the arguments of
/// the next one looks like two calls otherwise.
pub fn learn(units: &mut [Unit]) {
    if units.iter().filter(|u| u.syms.is_none()).count() < 2 { return; }
    // (again with what the first time shows: the calls that take a result then
    // say how many words they take)
    for _ in 0..2 {
        let mut all = Calls::default();
        for u in units.iter().filter(|u| u.syms.is_none()) {
            with_module(u, |m| {
                m.told();
                m.shapes();
                all.entries.insert(u.name.clone(), (u.entries.clone(), m.cx.shapes.borrow().clone(), m.cx.outer.borrow().clone()));
                for (&(k, _), n) in m.cx.given.borrow().iter() { all.links.entry(u.link_key(k as usize)).or_default().0.push(*n); }
                for (&(k, _), n) in m.cx.used.borrow().iter() { all.links.entry(u.link_key(k as usize)).or_default().1.push(*n); }
            });
        }
        let all = Rc::new(RefCell::new(all));
        for u in units.iter_mut().filter(|u| u.syms.is_none()) { u.calls = all.clone(); }
    }
}

/// How many words a procedure takes, by those on the stack at the calls of it.
/// (There are fewer where a call before it isn't known to leave some, and too
/// many after a mistake.)
fn usual(given: &[u32]) -> u32 {
    let often = |n: u32| given.iter().filter(|&&g| g == n).count();
    given.iter().copied().filter(|&n| n > 0).max_by_key(|&n| (often(n), n)).unwrap_or(0)
}

pub fn module(u: &Unit) -> Output {
    with_module(u, |m| {
        if u.syms.is_some() { return m.module(); }
        m.told();
        m.bare()
    })
}

fn with_module<T>(u: &Unit, f: impl FnOnce(&mut M) -> T) -> T {
    let own;
    let st = match &u.syms { Some(s) => s, None => { own = super::nosym::table(u); &own } };
    let mut s = Sym::new(st);
    s.search = u.search.clone();
    s.others = u.kept.borrow().others.clone();
    let mut cx = Cx::new(u, u.syms.as_ref().map(|_| &s));
    cx.dicentra.set(Lifter::for_dicentra(&Cx::new(u, u.syms.as_ref().map(|_| &s))));
    if u.syms.is_some() {
        let known = u.kept.borrow().inlines.clone();
        (cx.inlines, cx.casts) = known.unwrap_or_else(|| super::inl::find(u, &s));
        if u.kept.borrow().inlines.is_none() { u.kept.borrow_mut().inlines = Some((cx.inlines.clone(), cx.casts.clone())); }
    }
    let (catch_pcs, enables) = catch_table(u);
    cx.edges.replace(enables.iter().flat_map(|e| [e.lo, e.hi]).collect());
    let r = Ren::new(&cx, &s);
    let mut m = M { gstrings: Default::default(), u, s: &s, cx: &cx, r, catch_pcs, enables, failed: vec![], procs: 0, outside: Default::default(), inside: Default::default(), placed: Default::default(), texts: BTreeMap::new(), strs: Default::default(), caught: Default::default(), descs: Default::default(), locks: None };
    f(&mut m)
}

/// Which words of the frames around it a body uses (how many levels out, and
/// where), and the procedures that it names.
fn outer_words(p: &Proc) -> (BTreeSet<(u32, u32)>, BTreeSet<u32>) {
    let (mut out, mut procs): (BTreeSet<(u32, u32)>, BTreeSet<u32>) = Default::default();
    let mut f = |e: &X| e.count(&mut |e| match e {
        E::Loc { lvl: l @ 1.., wd, n, .. } => out.extend((*wd..wd + n).map(|w| (*l, w))),
        E::LA { lvl: l @ 1.., wd, .. } => { out.insert((*l, *wd)); }
        E::PDesc(e) => { procs.insert(*e); }
        _ => {}
    });
    for b in &p.b {
        for (_, s) in &b.s { for e in s.exprs() { f(e); } match s { S::Set(d, _) => f(d), S::Extract(ds, _) => for d in ds { if let Some(d) = &d.0 { f(d); } }, _ => {} } }
        for e in b.t.exprs() { f(e); }
    }
    (out, procs)
}

const MIXED: &str = "statements outside an ENABLE are mixed with those in it";
const TOO_WIDE: &str = "-- (an ENABLE here covers statements that it doesn't in the code)";

/// The words of a frame that code without symbols uses by address or in
/// pieces: first word, count, and whether every use is of the whole.
fn words_used(ps: &[&Proc], frame: bool) -> Vec<(u32, u32, bool)> {
    let mut v: BTreeSet<(u32, u32)> = BTreeSet::new();
    for p in ps {
        let deep = p.deep;
        let mut f = |e: &E| match e {
            E::Loc { lvl, wd, n, v: 0 } if frame && *lvl == deep => { v.insert((*wd, *n)); }
            E::LA { lvl, wd, v: 0 } if frame && *lvl == deep => { v.insert((*wd, 1)); }
            E::Glo { wd, n } if !frame => { v.insert((*wd, *n)); }
            E::GA { wd, .. } if !frame => { v.insert((*wd, 1)); }
            _ => {}
        };
        for b in &p.b {
            for (_, s) in &b.s { for e in s.exprs() { e.count(&mut f); } if let S::Set(d, _) = s { d.count(&mut f); } if let S::Extract(ds, _) = s { for (d, _, _) in ds { if let Some(d) = d { d.count(&mut f); } } } }
            for e in b.t.exprs() { e.count(&mut f); }
        }
    }
    let mut r: Vec<(u32, u32, bool)> = vec![];
    for (wd, n) in v {
        match r.last_mut() {
            Some(l) if wd < l.0 + l.1 => { if (wd, n) != (l.0, l.1) { *l = (l.0, (wd + n).max(l.0 + l.1) - l.0, l.0 == wd && l.1 == 1 && l.2); } }
            _ => r.push((wd, n, true)),
        }
    }
    if frame { filled(ps, &mut r); }
    r
}
/// Words that are read and nothing sets are of the record or array before
/// them whose address the procedure gives to something.
fn filled(ps: &[&Proc], r: &mut Vec<(u32, u32, bool)>) {
    let (mut given, mut set, mut read) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for p in ps {
        set.extend(p.reached.iter().copied().filter(|_| p.deep == 0));
        for b in &p.b {
            let mut see = |e: &X| e.count(&mut |e| match e { E::LA { lvl, wd, .. } if *lvl == p.deep => { given.insert(*wd); } E::Loc { lvl, wd, n, .. } if *lvl == p.deep => read.extend(*wd..wd + n), _ => {} });
            for (_, s) in &b.s { for e in s.exprs() { see(e); } }
            for e in b.t.exprs() { see(e); }
            for (_, s) in &b.s {
                let to: Vec<&X> = match s { S::Set(d, _) => vec![d], S::Extract(ds, _) => ds.iter().filter_map(|d| d.0.as_ref()).collect(), _ => vec![] };
                for d in to { d.count(&mut |e| match e { E::Loc { lvl, wd, n, .. } if *lvl == p.deep => set.extend(*wd..wd + n), E::LA { lvl, wd, .. } if *lvl == p.deep => { set.insert(*wd); } _ => {} }); }
            }
        }
    }
    let has = |s: &BTreeSet<u32>, g: &(u32, u32, bool)| s.range(g.0..g.0 + g.1).next().is_some();
    let mut i = 1;
    while i < r.len() {
        if has(&read, &r[i]) && !has(&set, &r[i]) && !has(&given, &r[i]) {
            // (one that is set between them is a variable of its own)
            let to = (0..i).rev().take_while(|&k| k + 1 == i || !has(&set, &r[k + 1])).find(|&k| has(&given, &r[k]));
            if let Some(k) = to {
                r[k] = (r[k].0, r[i].0 + r[i].1 - r[k].0, false);
                r.drain(k + 1..=i);
                i = k;
            }
        }
        i += 1;
    }
}

/// What went wrong is the first values of a new object.
fn new_values(e: &anyhow::Error) -> bool { let e = e.to_string(); e.contains("a new object") || e.contains("a sequence's first") }

pub fn catch_table(u: &Unit) -> (Vec<usize>, Vec<Enable>) {
    let w = |k: usize| lift::word(&u.code, k).unwrap_or(0) as usize;
    let at = w(3);
    if at < 8 || at % 2 != 0 || at >= u.code.len() { return (vec![], vec![]); }
    let mut k = at / 2;
    let n = w(k);
    if n == 0 || n > 4096 { return (vec![], vec![]); }
    let pcs: Vec<usize> = (0..n).map(|i| w(k + 1 + i)).collect();
    k += 1 + n;
    let mut en = vec![];
    let mut level = 0;
    loop {
        let c = w(k);
        k += 1;
        if c == 0 || c > 4096 { break; }
        let mut deeper = false;
        for _ in 0..c { let x = w(k + 2); en.push(Enable { catch: (x >> 1) as u32, lo: w(k), hi: w(k) + w(k + 1), level }); deeper |= x & 1 != 0; k += 3; }
        level += 1;
        if !deeper { break; }
    }
    (pcs, en)
}

/// A catch phrase that could not be read is a failure of its procedure.
type Phrases = BTreeMap<u32, Vec<A>>;

/// Strings of the frames around that are chosen after the frame's address:
/// `f[SELECT x FROM a => "one"L, ...]` in a catch phrase.
fn far_strings(p: &mut Proc, outer: &[Strings]) {
    if outer.iter().all(|l| l.is_empty()) { return; }
    fn go(e: &X, outer: &[Strings]) -> X {
        if let E::Bin { op: Op::Add, a, b, .. } = &**e {
            if let (E::LA { lvl, wd, .. }, E::K(k)) | (E::K(k), E::LA { lvl, wd, .. }) = (&**a, &**b) {
                if let Some(s) = (*lvl as usize).checked_sub(1).and_then(|l| outer.get(l)).and_then(|l| l.iter().find(|s| s.0 <= wd + *k as u32 && wd + (*k as u32) < s.0 + s.2)) { return x(E::Str { wd: s.1 + wd + *k as u32 - s.0, local: true }); }
            }
        }
        x(e.map(&mut |k| go(k, outer)))
    }
    for b in p.b.iter_mut() {
        for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(e, outer)); }
        b.t = b.t.map(&mut |e| go(e, outer));
    }
}

impl<'c, 'a> M<'c, 'a> {
    fn keep_lifted(&self, e: u32, p: &Proc, levels: &[Strings], first: u32, before: usize) {
        let cx = self.cx;
        let mine = |pc: &usize| p.start <= *pc && *pc <= p.end;
        let l = Lifted {
            p: p.clone(),
            levels: levels.to_vec(),
            tmps: cx.tmps.borrow().iter().filter(|t| *t.0 >= first).map(|(i, t)| (*i, t.clone())).collect(),
            next_tmp: cx.next_tmp.get(),
            chained: cx.chained.borrow().iter().copied().filter(mine).collect(),
            rows: cx.rows.borrow().iter().filter(|r| mine(r.0)).map(|(k, r)| (*k, r.clone())).collect(),
            nested: cx.nested.borrow().iter().map(|(k, e)| (*k, *e)).collect(),
            frame: cx.frame.borrow().clone(),
            shape: cx.shapes.borrow().get(&e).copied(),
            shared: super::ir::all_shared(),
            gstrings: self.gstrings.borrow()[before..].to_vec(),
        };
        self.u.kept.borrow_mut().lifted.insert((e, cx.apart.get()), Rc::new(l));
    }
    fn relift(&self, k: &Lifted) {
        let cx = self.cx;
        cx.tmps.borrow_mut().extend(k.tmps.iter().cloned());
        cx.next_tmp.set(cx.next_tmp.get().max(k.next_tmp));
        cx.chained.borrow_mut().extend(k.chained.iter().copied());
        cx.rows.borrow_mut().extend(k.rows.iter().cloned());
        cx.nested.borrow_mut().extend(k.nested.iter().copied());
        cx.frame.replace(k.frame.clone());
        if let (Kind::Proc(e), Some(s)) = (k.p.kind, k.shape) { cx.shapes.borrow_mut().insert(e, s); }
        super::ir::set_shared(k.shared.clone());
        self.gstrings.borrow_mut().extend(k.gstrings.iter().copied());
    }
    /// Lift a body and the catch phrases in it, inner ones first.  Returns
    /// its statements; jumps out of catch phrases to the levels around it
    /// are left as Leave with one level less.
    fn body(&self, kind: Kind, start: usize, b: u32, depth: u32, outer: &[Strings]) -> Result<(Vec<A>, Proc)> {
        if depth > 8 { bail!("catch phrases nested too deep") }
        if let Kind::Proc(e) = kind { *self.cx.way.borrow_mut() = self.u.ways.borrow().get(&e).cloned().unwrap_or_default(); self.cx.asked.borrow_mut().clear(); self.cx.entry.set(e); }
        // (a temporary more or less is another text of the same code)
        let keeps = self.cx.way.borrow().iter().any(|w| w.0 == super::ways::Kind::Kept);
        let known = match kind { Kind::Proc(e) if self.cx.sym.is_some() && !keeps => self.u.kept.borrow().lifted.get(&(e, self.cx.apart.get())).cloned(), _ => None };
        if let Some(k) = &known { self.relift(k); }
        let (first, before) = (self.cx.next_tmp.get(), self.gstrings.borrow().len());
        self.cx.depth.set(depth);
        let mut p = match &known { Some(k) => k.p.clone(), None => Lifter::lift(self.cx, kind, start, b, &[])? };
        let levels = match &known { Some(k) => k.levels.clone(), None => self.literals(&mut p, outer) };
        // its catch phrases
        let mut ks: BTreeSet<u32> = BTreeSet::new();
        let find = |p: &Proc, ks: &mut BTreeSet<u32>| {
            for b in &p.b {
                let mut f = |e: &X| e.count(&mut |e| { if let E::Call(c) = e { ks.extend(c.catch); } if let E::Inst { code, .. } = e { if code.len() == 3 && code[..2] == [0o370, 3] { ks.insert(code[2] as u32); } } });
                for (_, s) in &b.s { for e in s.exprs() { f(e); } }
                for e in b.t.exprs() { f(e); }
                for (_, s) in &b.s { if let S::Wait(_, Some(k)) = s { ks.insert(*k); } }
            }
        };
        find(&p, &mut ks);
        let mut en: Vec<&Enable> = self.enables.iter().filter(|e| p.start <= e.lo && e.hi <= p.end && e.lo < e.hi).collect();
        en.sort_by_key(|e| (e.level, e.lo));
        ks.extend(en.iter().map(|e| e.catch));
        let mut phrases: Phrases = Phrases::new();
        // (where one goes to can have more of them)
        while ks.iter().any(|k| !phrases.contains_key(k)) {
            for &k in &ks {
                if phrases.contains_key(&k) { continue; }
                let Some(&pc) = self.catch_pcs.get(k as usize) else { bail!("catch phrase {k} is not in the catch table") };
                let cb = lift::body_of(self.s, Kind::Catch(k));
                let (t, _) = self.body(Kind::Catch(k), pc, cb, depth + 1, &levels)?;
                phrases.insert(k, t);
            }
            // lifting them changed what the frame is taken to hold
            let mut extra: BTreeSet<usize> = BTreeSet::new();
            for t in phrases.values() { leaves(t, &mut |pc, l| if l == 1 { extra.insert(pc); }); }
            let extra: Vec<usize> = extra.into_iter().collect();
            self.cx.depth.set(depth);
            p = Lifter::lift(self.cx, kind, start, b, &extra)?;
            self.literals(&mut p, outer);
            find(&p, &mut ks);
        }
        // which words of the frame others use
        if self.cx.sym.is_none() {
            let ((mut out, procs), mut inner) = (outer_words(&p), BTreeSet::<(u32, u32)>::new());
            for &e in &procs { if self.cx.entry.get() != e { self.cx.namers.borrow_mut().entry(e).or_default().insert(self.cx.entry.get()); } }
            let mut all = self.cx.outer.borrow_mut();
            for k in ks.iter().map(|k| Kind::Catch(*k)).chain(procs.into_iter().map(Kind::Proc)) { if k != kind { inner.extend(all.get(&k).into_iter().flatten().map(|(l, w)| (l - 1, *w))); } }
            p.reached = inner.iter().filter(|i| i.0 == 0).map(|i| i.1).collect();
            out.extend(inner.into_iter().filter(|i| i.0 > 0));
            all.insert(kind, out);
        }
        // which blocks their jumps come from
        let mut to: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        if !ks.is_empty() {
            let at: HashMap<usize, usize> = p.b.iter().enumerate().rev().map(|(i, b)| (b.pc, i)).collect();
            for (k, t) in phrases.iter_mut() {
                let mut v = vec![];
                let mut bad = None;
                leaves(t, &mut |pc, l| if l == 1 { match at.get(&pc) { Some(&i) => if !v.contains(&i) { v.push(i) }, None => bad = Some(pc) } });
                if let Some(pc) = bad { bail!("a catch phrase goes to {pc:#x}") }
                arrive(t, &at);
                to.insert(*k, v);
            }
            for i in 0..p.b.len() {
                let mut mine: BTreeSet<u32> = BTreeSet::new();
                let one = Proc { b: vec![p.b[i].clone()], ..p.clone() };
                find(&one, &mut mine);
                let mut xs: BTreeSet<usize> = mine.iter().filter_map(|k| to.get(k)).flatten().copied().collect();
                let pcs: Vec<usize> = std::iter::once(p.b[i].pc).chain(p.b[i].s.iter().map(|s| s.0)).collect();
                for e in &en { if pcs.iter().any(|&pc| e.lo <= pc && pc < e.hi) { xs.extend(to[&e.catch].iter()); } }
                p.b[i].x = xs.into_iter().collect();
            }
        }
        p.deep = depth;
        if known.is_none() {
            super::opt::run(self.cx, &mut p)?;
            super::opt::reduce(&mut p);
            super::inl::calls(self.cx, &mut p);
            // (some are found through a variable that has their address)
            if self.cx.sym.is_none() { self.cx.outer.borrow_mut().entry(kind).or_default().extend(outer_words(&p).0); }
            far_strings(&mut p, outer);
            if let (Kind::Proc(e), true, true) = (kind, ks.is_empty() && !keeps, self.cx.sym.is_some()) { self.keep_lifted(e, &p, &levels, first, before); }
        }
        // (a call with a phrase can be in another block now)
        if !to.is_empty() {
            for i in 0..p.b.len() {
                let mut mine: BTreeSet<u32> = BTreeSet::new();
                find(&Proc { b: vec![p.b[i].clone()], ..p.clone() }, &mut mine);
                for t in mine.iter().filter_map(|k| to.get(k)).flatten() { if !p.b[i].x.contains(t) { p.b[i].x.push(*t); } }
                p.b[i].x.sort_unstable();
            }
        }
        let copies = if let Kind::Proc(_) = kind { super::copies::copies(&self.cx.way.borrow(), &mut p.b) } else { None };
        if let Kind::Catch(k) = kind { if p.unwinds { self.r.unwinds.borrow_mut().insert(k); } self.caught.borrow_mut().insert(k, p.clone()); }
        let extra = Extra { catches: phrases, enables: en.iter().map(|e| (e.catch, e.lo, e.hi)).collect(), results: lift::result_vars(self.s, b).into_iter().map(|f| f.sei).collect(), spill: Default::default(), bare: self.cx.sym.is_none(), way: self.cx.way.borrow().clone() };
        let mut t = tree::build(&p.b, &extra);
        // a loop that turned out not to be a FOR has its value in the variable
        for _ in 0..4 {
            let left: Vec<u32> = super::opt::round(&p).into_iter().filter(|&id| { let mut y = false; tree::each(&t, &mut |e| y |= e.uses_tmp(id) > 0); y }).collect();
            if left.is_empty() || !super::opt::settle(self.cx, &mut p, &left) { break; }
            t = tree::build(&p.b, &extra);
        }
        tree::chains(self.cx, &mut t);
        self.r.unpacked(&mut t);
        if let (Kind::Proc(e), false) = (kind, extra.way.is_empty()) {
            let mut n = 0;
            t = super::ways::apply(&extra.way, t, &extra.results, &self.r, &p.given, &mut n);
            if extra.way.last().is_none_or(|w| w.0 != super::ways::Kind::Kept) { self.u.places.borrow_mut().insert(e, copies.unwrap_or(n)); }
        }
        tree::taken(&mut t);
        tree::by_strings(&mut t, &|c| levels[0].iter().find(|s| s.1 <= c && c < s.1 + s.2).map_or((0, c), |s| (s.1, c)), &mut vec![]);
        // a string of a statement that is never done: `IF debug THEN Put["..."L]`
        tree::each(&t, &mut |e| { e.any(&mut |e| { if let E::Str { wd, local: true } = e { self.strs.borrow_mut().insert(*wd); } false }); });
        if let (Kind::Proc(_), true) = (kind, self.inner_of(b).is_empty()) {
            let strs = self.strs.borrow();
            let mut dead = vec![];
            for &(_, c, n) in &levels[0] {
                let mut k = c;
                while let (true, Some(t)) = (k < c + n, self.u.string(k as usize)) { if !strs.contains(&k) { dead.push(k); } k += 2 + (t.len() as u32).div_ceil(2); }
            }
            for wd in dead.into_iter().rev() {
                let is = E::Bin { op: Op::Ne, num: Num::Any, w: 1, a: x(E::Str { wd, local: true }), b: x(E::K(0)) };
                t.insert(0, A::If(x(E::AndIf(x(E::K(0)), x(is))), vec![], vec![]));
            }
        }
        tree::pair_locks(&mut t);
        if extra.spill.get() && self.cx.sym.is_none() { self.cx.wide.set(true); }
        else if extra.spill.get() && self.cx.lax.get() { self.cx.wide.set(true); }
        else if extra.spill.get() { bail!("{MIXED}") }
        if let (true, Kind::Proc(_), Some(_)) = (self.cx.sym.is_none(), kind, tree::unplaced(&t, &mut vec![])) { bail!("a catch phrase goes to a place inside what it is for") }
        // blocks with declarations; what procedures inside use is declared with them
        let mut hoist: HashSet<SEIndex> = self.hoisted(b).iter().map(|f| f.sei).collect();
        // (block, 0 when it has no procedures of its own)
        let mut sc: Vec<(usize, usize, Vec<Field>, u32)> = p.scope.blocks.iter().map(|b| (b.0, b.1, b.2.clone(), 0)).collect();
        if let Kind::Proc(_) = kind {
            self.placed.borrow_mut().clear();
            for (c, lo, hi) in lift::with_procs(self.s, b, start) {
                let fs: Vec<Field> = self.s.vars(self.s.st.bb_local_ctx(c)).into_iter().filter(|f| !f.name.is_empty()).collect();
                sc.retain(|b| !(b.0 == lo && b.1 == hi && b.2.iter().map(|f| f.sei).eq(fs.iter().map(|f| f.sei))));
                for f in &fs { hoist.remove(&f.sei); }
                sc.push((lo, hi, fs, c));
            }
        }
        sc.sort_by_key(|b| (std::cmp::Reverse(b.1 - b.0), b.0));
        let mut scopes = self.r.scopes.borrow_mut();
        for (lo, hi, fs, block) in sc {
            let ids: HashSet<SEIndex> = fs.iter().map(|f| f.sei).collect();
            let own: HashSet<u32> = if block == 0 { HashSet::new() } else { self.inner_of(b).into_iter().filter(|x| x.2 == block).map(|x| x.1).collect() };
            let inner = !own.is_empty();
            let k = scopes.len();
            // (and what a temporary has kept of one)
            let mut copies: HashSet<u32> = HashSet::new();
            if !p.keep.is_empty() { for (_, s) in p.b.iter().flat_map(|b| &b.s) { if let S::Set(d, v) = s { if let (E::Tmp { id, .. }, E::Loc { v, .. }) = (&**d, &**v) { if p.keep.contains(id) && ids.contains(v) { copies.insert(*id); } } } } }
            let uses = |a: &A| { let mut y = false; tree::each(std::slice::from_ref(a), &mut |e| y |= e.any(&mut |e| matches!(e, E::Loc { v, .. } | E::LA { v, .. } if ids.contains(v)) || matches!(e, E::Tmp { id, .. } if copies.contains(id)) || match e { E::PDesc(k) => own.contains(k), E::Call(c) => matches!(c.to, Callee::Entry(k) if own.contains(&k)), _ => false })); y };
            // it is of a catch phrase's code
            if !t.iter().any(&uses) { continue; }
            // a FOR's own variable needs no block
            let mut fs = fs;
            fs.retain(|f| !hoist.contains(&f.sei));
            fs.retain(|f| { let l = block == 0 && only_loop(&t, f.sei); if l { self.r.loop_vars.borrow_mut().insert(f.sei); } !l });
            if fs.is_empty() && block == 0 { continue; }
            // a name of something around it would hide that
            for f in &fs {
                // (procedures in the block are written already, with the name it has)
                if block != 0 && self.r.names.borrow().contains_key(&f.sei) { continue; }
                let own = &p.scope.levels[0];
                let wide = own.iter().filter(|o| o.2.sei == f.sei).map(|o| o.1.saturating_sub(o.0)).max().unwrap_or(0);
                if f.name.is_empty() || !own.iter().any(|o| o.2.sei != f.sei && o.2.name == f.name && o.1.saturating_sub(o.0) > wide) { continue; }
                let (lo, hi) = own.iter().filter(|o| o.2.sei == f.sei).fold((usize::MAX, 0), |r, o| (r.0.min(o.0), r.1.max(o.1)));
                // (those procedures know it by its own, that of one elsewhere hides nothing)
                if inner && !own.iter().any(|o| o.2.sei != f.sei && o.2.name == f.name && o.0 < hi && lo < o.1) { continue; }
                // (nor may the new name hide another new one)
                let given: HashSet<String> = { let names = self.r.names.borrow(); own.iter().filter(|o| o.2.sei != f.sei && o.0 < hi && lo < o.1).filter_map(|o| names.get(&o.2.sei).cloned()).collect() };
                let n = (2..).map(|k| format!("{}{k}", f.name)).find(|n| !given.contains(n) && !own.iter().any(|o| o.2.name == *n)).unwrap();
                self.r.names.borrow_mut().insert(f.sei, n);
            }
            // a block in the body of a loop, whose test is not in it
            let catch = matches!(kind, Kind::Catch(_));
            let deep = |a: &A| match a {
                A::Loop(h, _, b) => !uses(&tree::hollow(a)) && p.b.get(*h).is_some_and(|q| q.pc < lo || q.pc >= hi || q.pc == lo && matches!(b.first(), Some(A::S(_, S::Set(d, _))) if matches!(&**d, E::Loc { v, .. } if ids.contains(v)))),
                // (a condition with a call in the block's code is in the block)
                A::If(c, ..) if block != 0 && c.any(&mut |e| matches!(e, E::Call(c) if c.pc as usize > lo && (c.pc as usize) < hi)) => false,
                A::If(..) | A::Select(..) => !uses(&tree::hollow(a)),
                // (larger blocks come first)
                A::Scope(..) => true,
                A::Enable(..) => { let (a, b) = tree::span(a); a < lo || b >= hi }
                A::Block(_, _, x) => catch || !x.iter().any(&uses) && { let (a, b) = tree::span(a); a < lo || b >= hi },
                _ => false,
            };
            // (what ends where it begins is the statement before it)
            let within = |a: &A| { let (a, b) = tree::span(a); a <= b && a > lo && b <= hi };
            if tree::enclose(&mut t, &uses, &within, block != 0, &deep, &mut |b| A::Scope(k, b)) { scopes.push(fs); self.r.scope_at.borrow_mut().insert(k, (lo, hi)); if block != 0 { self.placed.borrow_mut().insert(block, k); } }
        }
        drop(scopes);
        // temporaries only used in such a block are its own
        inner_tmps(&outside(&t), &mut self.r.scope_tmps.borrow_mut());
        tree::pair_locks(&mut t);
        tree::select_calls(&mut t);
        // `Cursor.GetInfo[].type`: the first field in a word of what a call gives
        if self.u.syms.is_some() {
            fn put(cx: &Cx, e: &X) -> X {
                let e = x(e.map(&mut |k| put(cx, k)));
                let E::Bin { op: Op::Shift, a, b, .. } = &*e else { return e };
                let (true, E::K(by @ 0xFFF1..)) = (matches!(&**a, E::Call(_)) || matches!(&**a, E::Sub { e, n: 1, .. } if matches!(&**e, E::Call(_))), &**b) else { return e };
                let new = x(E::Bits { e: a.clone(), pos: 0, size: 16 - by.wrapping_neg() as u32 });
                if cx.place(&new, 0).is_some_and(|p| matches!(p.sel.last(), Some(super::place::Sel::Field(_)))) { new } else { e }
            }
            t = tree::map(&t, &mut |e| put(self.cx, e));
        }
        Ok((t, p))
    }

    /// Take out the copying of string literals to the frame, and put the
    /// literals where their addresses are.
    fn literals(&self, p: &mut Proc, outer: &[Strings]) -> Vec<Strings> {
        let u = self.u;
        // `@x + 8`, past the end of x: the frame's word there
        {
            let sc = &p.scope;
            let fold = |e: &X, pc: usize| -> X {
                fn go(e: &X, sc: &lift::Scope, pc: usize) -> X {
                    if let E::Bin { op: Op::Add, w: 1, a, b, .. } = &**e { if let (E::LA { lvl, wd, v }, E::K(k)) = (&**a, &**b) {
                        let to = wd + *k as u32;
                        let end = sc.levels.get(*lvl as usize).and_then(|l| l.iter().find(|f| f.2.sei == *v)).map_or(0, |f| (f.2.bit + f.2.bits).div_ceil(16));
                        if *k < 0x8000 && to >= end { return x(E::LA { lvl: *lvl, wd: to, v: sc.var(*lvl, to, pc).map_or(0, |f| f.sei) }); }
                    } }
                    x(e.map(&mut |k| go(k, sc, pc)))
                }
                go(e, sc, pc)
            };
            for b in p.b.iter_mut() {
                for (pc, s) in b.s.iter_mut() { let pc = *pc; *s = s.map(&mut |e| fold(e, pc)); }
                let pc = b.pc;
                b.t = b.t.map(&mut |e| fold(e, pc));
            }
        }
        let holds = |c: u32, n: u32| { let (mut k, end) = (c, c + n); while k < end { match u.string(k as usize) { Some(s) => k += 2 + (s.len() as u32).div_ceil(2), None => return false } } k == end };
        // (without symbols a record of zeros, or one with fields set later, is
        // no string)
        let bare = self.cx.sym.is_none();
        let reads = |c: u32, n: u32| {
            let (mut k, mut some) = (c, false);
            while k < c + n {
                let t = u.string(k as usize).unwrap_or_default();
                if !t.iter().all(|c| matches!(c, 8..=13 | 32..=126 | 160..)) { return false; }
                some |= !t.is_empty();
                k += 2 + (t.len() as u32).div_ceil(2);
            }
            some
        };
        let mut stores: Vec<(bool, u32, u32)> = vec![];
        if bare {
            let mut add = |d: &X| {
                let d = if let E::Bits { e, .. } | E::Sub { e, .. } = &**d { e } else { d };
                match &**d { E::Loc { lvl: 0, wd, n, .. } => stores.push((true, *wd, *n)), E::Glo { wd, n } => stores.push((false, *wd, *n)), _ => {} }
            };
            for (_, s) in p.b.iter().flat_map(|b| &b.s) { if let S::Set(d, _) = s { if let E::Cat(v) = &**d { v.iter().for_each(&mut add) } else { add(d) } } }
        }
        let still = |loc: bool, wd: u32, n: u32, c: u32| !bare || reads(c, n) && stores.iter().filter(|s| s.0 == loc && s.1 < wd + n && wd < s.1 + s.2).count() == 1;
        let (mut own, mut glob): (Strings, Strings) = (vec![], vec![]);
        for b in p.b.iter_mut() {
            b.s.retain(|(_, s)| match s {
                S::Set(d, v) => match (&**d, &**v) {
                    (E::Loc { lvl: 0, wd, n, v: 0 }, E::Code { wd: c, i: None, n: m }) if n == m && holds(*c, *n) && still(true, *wd, *n, *c) => { own.push((*wd, *c, *n)); false }
                    (E::Glo { wd, n }, E::Code { wd: c, i: None, n: m }) if n == m && holds(*c, *n) && still(false, *wd, *n, *c) && !self.cx.globals.iter().any(|g| g.bit < (wd + n) * 16 && wd * 16 < g.bit + g.bits.max(1)) => { glob.push((*wd, *c, *n)); false }
                    _ => true,
                },
                _ => true,
            });
        }
        // `s: STRING = [20]`: a body with its length and maximum stored
        let mut rooms: Vec<(u32, Option<u32>)> = vec![];
        for b in p.b.iter() { for (_, s) in &b.s { if let S::Set(d, v) = s {
            // (the compiler's own copy of the address is no variable)
            if self.cx.sym.is_some() && matches!(&**d, E::Tmp { .. } | E::Loc { v: 0, .. }) { continue; }
            let v = if let E::Lp(q) = &**v { q } else { v };
            if let E::LA { lvl: 0, wd, v: 0 } = &**v { rooms.push((*wd, None)); }
        } } }
        for b in p.b.iter_mut() {
            b.s.retain(|(_, s)| match s {
                S::Set(d, v) => match (&**d, &**v) { (E::Loc { lvl: 0, wd, n: 2, v: 0 }, E::KK(k)) if k & 0xFFFF == 0 && (*k != 0 || self.cx.sym.is_some()) => match rooms.iter_mut().find(|r| r.0 == *wd) { Some(r) => { r.1 = Some(k >> 16); false } None => true }, _ => true },
                _ => true,
            });
            for (_, s) in b.s.iter_mut() {
                if let S::Set(d, v) = s {
                    let (l, q) = if let E::Lp(q) = &**v { (true, q) } else { (false, &*v) };
                    if let E::LA { lvl: 0, wd, v: 0 } = &**q { if let Some(r) = rooms.iter().find(|r| r.0 == *wd).and_then(|r| r.1) { let e = x(E::Room(r)); *s = S::Set(d.clone(), if l { x(E::Lp(e)) } else { e }); } }
                }
            }
        }
        // `s: STRING = [20]`, a constant: its name stands for the address of the body
        if self.cx.sym.is_some() {
            let mut rooms: Vec<(u32, u32)> = vec![];
            for b in &p.b { for (_, s) in &b.s { if let S::Set(d, v) = s { if let E::Loc { lvl: 0, wd, n: 2, v: 0 } = &**d {
                let max = match &**v { E::KK(k) if k & 0xFFFF == 0 => k >> 16, E::Cat(w) => match &w[..] { [a, b] => match (&**a, &**b) { (E::K(0), E::K(m)) => *m as u32, _ => continue }, _ => continue }, _ => continue };
                rooms.push((*wd, max));
            } } } }
            let counted = |rooms: &[(u32, u32)], wd: u32| rooms.iter().filter(|r| r.0 == wd).count() == 1;
            let mut given = BTreeSet::new();
            { let mut see = |e: &X| e.count(&mut |e| if let E::LA { lvl: 0, wd, v: 0 } = e { given.insert(*wd); });
            for b in &p.b { for (_, s) in &b.s { for e in s.exprs() { see(e); } } for e in b.t.exprs() { see(e); } } }
            let all = rooms.clone();
            rooms.retain(|r| counted(&all, r.0) && given.contains(&r.0));
            if !rooms.is_empty() {
                let named: Vec<(u32, u32, X)> = rooms.iter().map(|&(wd, max)| { let t = self.cx.new_tmp(1, T_STRING); if let E::Tmp { id, .. } = &*t { self.cx.rooms.borrow_mut().insert(*id, max); } (wd, max, t) }).collect();
                fn go(e: &X, m: &[(u32, u32, X)]) -> X {
                    match &**e {
                        E::LA { lvl: 0, wd, v: 0 } => if let Some(r) = m.iter().find(|r| r.0 == *wd) { return r.2.clone(); },
                        E::Loc { lvl: 0, wd, n, v: 0 } => if let Some(r) = m.iter().find(|r| r.0 <= *wd && *wd < r.0 + 2 + r.1.div_ceil(2)) { return x(E::Mem { p: r.2.clone(), off: wd - r.0, n: *n }); },
                        _ => {}
                    }
                    x(e.map(&mut |k| go(k, m)))
                }
                for b in p.b.iter_mut() {
                    b.s.retain(|(_, s)| !matches!(s, S::Set(d, v) if matches!(&**d, E::Loc { lvl: 0, wd, n: 2, v: 0 } if named.iter().any(|r| r.0 == *wd)) && (matches!(&**v, E::KK(_)) || matches!(&**v, E::Cat(w) if w.iter().all(|w| matches!(**w, E::K(_)))))));
                    for (_, s) in b.s.iter_mut() { if let S::Set(d, v) = s { if matches!(&**d, E::Loc { .. }) { *s = S::Set(go(d, &named), v.clone()); } } *s = s.map(&mut |e| go(e, &named)); }
                    b.t = b.t.map(&mut |e| go(e, &named));
                }
            }
        }
        // the same in the global frame
        let mut rooms: Vec<(u32, u32)> = vec![];
        // (a variable that has its address)
        let named: BTreeSet<u32> = p.b.iter().flat_map(|b| &b.s).filter_map(|(_, s)| { let S::Set(_, v) = s else { return None }; let q = if let E::Lp(q) = &**v { q } else { v }; if let E::GA { wd, .. } = &**q { Some(*wd) } else { None } }).collect();
        for b in p.b.iter_mut() {
            b.s.retain(|(_, s)| match s {
                S::Set(d, v) => match (&**d, &**v) { (E::Glo { wd, n: 2 }, E::KK(k)) if k & 0xFFFF == 0 && *k != 0 && (self.cx.sym.is_some() || named.contains(wd)) && !self.cx.globals.iter().any(|g| g.bit < (wd + 2) * 16 && wd * 16 < g.bit + g.bits.max(1)) => { rooms.push((*wd, k >> 16)); false } _ => true },
                _ => true,
            });
        }
        if !rooms.is_empty() {
            for (_, s) in p.b.iter_mut().flat_map(|b| b.s.iter_mut()) {
                let S::Set(d, v) = s else { continue };
                let (l, q) = if let E::Lp(q) = &**v { (true, q) } else { (false, &*v) };
                let E::GA { wd, long } = &**q else { continue };
                if let Some(r) = rooms.iter().find(|r| r.0 == *wd) { let e = x(E::Room(r.1)); *s = S::Set(d.clone(), if l || *long { x(E::Lp(e)) } else { e }); }
            }
        }
        // a nested procedure's value: its descriptor in the frame
        super::opt::places(p);
        let mut descs: HashMap<u32, Option<X>> = HashMap::new();
        for b in p.b.iter() { for (_, s) in &b.s { if let S::Set(d, v) = s { if let E::Loc { lvl: 0, wd, n: 2, v: 0 } = &**d { let e = descs.entry(*wd).or_insert_with(|| matches!(&**v, E::PDesc(_)).then(|| v.clone())); if e.as_ref() != Some(v) { *e = None; } } } } }
        descs.retain(|_, v| v.is_some());
        let far: Vec<Rc<HashMap<u32, X>>> = self.descs_around(p.kind);
        let has = |e: &E| matches!(e, E::LA { lvl, wd, v: 0 } if *lvl > 0 && far.get(*lvl as usize - 1).is_some_and(|m| m.contains_key(wd)));
        let mut away = false;
        for b in p.b.iter() { for (_, s) in &b.s { for e in s.exprs() { away |= e.any(&mut |e| has(e)); } } for e in b.t.exprs() { away |= e.any(&mut |e| has(e)); } }
        descs.retain(|wd, _|  p.b.iter().any(|b| { let mut y = false; let mut f = |e: &X| y |= e.any(&mut |e| matches!(e, E::LA { lvl: 0, wd: w, v: 0 } if w == wd)); for (_, s) in &b.s { for e in s.exprs() { f(e); } } for e in b.t.exprs() { f(e); } y }));
        if !descs.is_empty() || away {
            type Far = [Rc<HashMap<u32, X>>];
            fn go(e: &X, m: &HashMap<u32, Option<X>>, far: &Far, bare: bool) -> X {
                let of = |q: &X| if let E::LA { lvl, wd, v: 0 } = &**q { if *lvl == 0 { m.get(wd).cloned().flatten() } else { far.get(*lvl as usize - 1).and_then(|m| m.get(wd)).map(|d| if let E::Loc { wd, n, v, .. } = &**d { x(E::Loc { lvl: *lvl, wd: *wd, n: *n, v: *v }) } else { d.clone() }) } } else { None };
                match &**e {
                    E::Cat(v) if v.len() == 2 && matches!(&*v[1], E::K(0)) => if let Some(d) = of(&v[0]) { return d; },
                    E::Cat(v) => {
                        let mut out = vec![];
                        let mut k = 0;
                        while k < v.len() { if let (Some(d), Some(E::K(0))) = (of(&v[k]), v.get(k + 1).map(|x| &**x)) { out.push(d); k += 2; } else { out.push(go(&v[k], m, far, bare)); k += 1; } }
                        return x(E::Cat(out));
                    }
                    // (an argument of two words, whose type isn't known)
                    E::Call(c) if bare => {
                        let mut args = vec![];
                        let mut k = 0;
                        while k < c.args.len() {
                            match (of(&c.args[k]), c.args.get(k + 1).map(|x| &**x)) {
                                (Some(d), Some(E::K(0))) if d.words() == 2 => { args.push(d); k += 2; }
                                _ => { args.push(go(&c.args[k], m, far, bare)); k += 1; }
                            }
                        }
                        let to = if let Callee::Value(p) = &c.to { Callee::Value(go(p, m, far, bare)) } else { c.to.clone() };
                        return x(E::Call(Rc::new(super::ir::Call { to, args, n: c.n, catch: c.catch, pc: c.pc })));
                    }
                    E::Lp(q) => if let Some(d) = of(q) { return if d.words() == 1 { x(E::Lp(d)) } else { d }; },
                    _ => if let Some(d) = of(e) { if !matches!(&*d, E::Loc { n: 2, .. }) { return d; } },
                }
                x(e.map(&mut |k| go(k, m, far, bare)))
            }
            for b in p.b.iter_mut() {
                b.s.retain(|(_, s)| !matches!(s, S::Set(d, v) if matches!(&**d, E::Loc { lvl: 0, wd, n: 2, v: 0 } if descs.get(wd).is_some_and(|x| x.as_ref() == Some(v)))));
                for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(e, &descs, &far, bare)); }
                b.t = b.t.map(&mut |e| go(e, &descs, &far, bare));
            }
        }
        if !glob.is_empty() { self.gstrings.borrow_mut().extend(glob); }
        let mut levels = vec![own];
        levels.extend(outer.iter().cloned());
        let g = self.gstrings.borrow();
        if g.is_empty() && levels.iter().all(|l| l.is_empty()) { return levels; }
        // the string there, and which word of it
        let find = |l: &Strings, wd: u32| l.iter().find(|s| s.0 <= wd && wd < s.0 + s.2).map(|s| {
            let (mut k, at) = (s.1, s.1 + wd - s.0);
            while let Some(t) = u.string(k as usize) { let n = 2 + (t.len() as u32).div_ceil(2); if at < k + n { return (k, at - k); } k += n; }
            (at, 0)
        });
        fn go(e: &X, f: &dyn Fn(&E) -> Option<E>) -> X { if let Some(r) = f(e) { return x(r); } if !e.any(&mut |k| f(k).is_some()) { return e.clone(); } x(e.map(&mut |k| go(k, f))) }
        // `string.text`, and `string.length` where the string is a constant
        let near = |(wd, k): (u32, u32), local: bool, long: bool| {
            let s = E::Str { wd, local };
            let s = if long { E::Lp(x(s)) } else { s };
            if k == 0 { s } else { E::Bin { op: Op::Add, num: Num::Any, w: if long { 2 } else { 1 }, a: x(s), b: x(E::K(k as u16)) } }
        };
        let own = |lvl: u32, wd: u32| levels.get(lvl as usize).and_then(|l| find(l, wd));
        let word = |(wd, off): (u32, u32), local: bool| E::Mem { p: x(E::Str { wd, local }), off, n: 1 };
        let f = |e: &E| -> Option<E> { match e {
            E::Lp(q) => if let E::LA { lvl, wd, v: 0 } = &**q { own(*lvl, *wd).map(|k| near(k, true, true)) } else { None },
            E::LA { lvl, wd, v: 0 } => own(*lvl, *wd).map(|k| near(k, true, false)),
            E::GA { wd, long } => find(&g, *wd).map(|k| near(k, false, *long)),
            E::Loc { lvl, wd, n: 1, v: 0 } => own(*lvl, *wd).filter(|k| k.1 == 0).map(|k| word(k, true)),
            E::Glo { wd, n: 1 } => find(&g, *wd).filter(|k| k.1 == 0).map(|k| word(k, false)),
            _ => None,
        } };
        for b in p.b.iter_mut() {
            for (_, s) in b.s.iter_mut() { *s = s.map(&mut |e| go(e, &f)); }
            b.t = b.t.map(&mut |e| go(e, &f));
        }
        levels
    }

    /// Keep what a procedure does, for comparing it with another compilation.
    fn flat(&mut self, e: u32, p: &Proc) {
        // (the same however it is written)
        let k = (e, self.cx.apart.get());
        let known = self.u.kept.borrow().flats.get(&k).cloned();
        if let Some(t) = known { self.r.catches.replace(HashMap::new()); self.texts.insert(e, t); return; }
        self.r.catches.replace(HashMap::new());
        let ops = self.cx.ops.borrow().clone();
        let mut t = self.r.flat(p);
        for c in self.caught.borrow().values() { t += "catch\n"; t += &self.r.flat(c); }
        self.cx.ops.replace(ops);
        if self.cx.sym.is_some() && !self.cx.way.borrow().iter().any(|w| w.0 == super::ways::Kind::Kept) { self.u.kept.borrow_mut().flats.insert(k, t.clone()); }
        self.texts.insert(e, t);
    }
    /// Variables of blocks that have procedures inside them.
    fn hoisted(&self, b: u32) -> Vec<Field> {
        if b == lift::NO_BODY { return vec![]; }
        lift::blocks_of(self.s, b).into_iter().filter(|&c| lift::has_inner(self.s, c)).flat_map(|c| self.s.vars(self.s.st.bb_local_ctx(c))).filter(|f| !f.name.is_empty()).collect()
    }
    /// Names for the variables of blocks that are declared with the
    /// procedure's own, where one of those has the name already.
    fn name_hoisted(&self, b: u32) {
        let hoisted = self.hoisted(b);
        if hoisted.is_empty() { return; }
        let mut taken: HashSet<String> = lift::arg_vars(self.s, b).into_iter().chain(self.s.vars(self.s.st.bb_local_ctx(b))).map(|f| f.name).collect();
        let all: HashSet<&String> = hoisted.iter().map(|f| &f.name).collect();
        for f in &hoisted {
            if taken.insert(f.name.clone()) { continue; }
            let n = (2..).map(|k| format!("{}{k}", f.name)).find(|n| !taken.contains(n) && !all.contains(n)).unwrap();
            taken.insert(n.clone());
            self.r.names.borrow_mut().insert(f.sei, n);
        }
    }
    /// Types and signals declared in a procedure.
    fn local_types(&self, c: u32, pad: &str) -> Vec<String> {
        let s = self.s;
        let st = s.st;
        let mut v = vec![];
        for id in s.ids(c) {
            let (n, t) = (s.id(id), st.id_type(id));
            if n.is_empty() { continue; }
            if s.is_type_id(id) { v.push(format!("{pad}{n}: TYPE = {}{};", s.type_text(st.id_info(id)), s.type_default_text(id))); }
            else if st.id_constant(id) && s.tag(t) == tc::TRANSFER && matches!(s.mode(t), xm::SIGNAL | xm::ERROR) && !st.id_extended(id) { v.push(format!("{pad}{n}: {} = CODE;", s.type_text(t))); }
        }
        v
    }
    /// The descriptors of nested procedures in the frames around a body.
    fn descs_around(&self, k: Kind) -> Vec<Rc<HashMap<u32, X>>> {
        let s = self.s;
        let mut v = vec![];
        let mut b = lift::body_of(s, k);
        while b != lift::NO_BODY && b != crate::mesac::symtab::ROOT_BTI && s.st.bb_nesting(b) != crate::mesac::symtab::body::OUTER {
            b = lift::outer(s, b);
            if b == crate::mesac::symtab::BT_NULL { break; }
            v.push(self.descs(b));
        }
        v
    }
    fn descs(&self, b: u32) -> Rc<HashMap<u32, X>> {
        if let Some(d) = self.descs.borrow().get(&b) { return d.clone(); }
        let s = self.s;
        let catch = s.st.bb_nesting(b) == crate::mesac::symtab::body::CATCH;
        let (kind, start) = if catch { let c = s.st.bb_catch_index(b); (Kind::Catch(c), self.catch_pcs.get(c as usize).copied()) } else { let e = s.st.bb_entry_index(b); (Kind::Proc(e), self.u.entries.get(e as usize).copied()) };
        let mut m = HashMap::new();
        if let Some(Ok(p)) = start.map(|start| Lifter::lift(self.cx, kind, start, b, &[])) {
            for b in &p.b { for (_, s) in &b.s { if let S::Set(d, v) = s { if let (E::Loc { lvl: 0, wd, n: 2, v: 0 }, E::PDesc(_)) = (&**d, &**v) { m.insert(*wd, v.clone()); }
                // a string's own storage, for the string
                let v = if let E::Lp(q) = &**v { q } else { v };
                if let (E::Loc { v: 1.., .. }, E::LA { lvl: 0, wd, v: 0 }) = (&**d, &**v) { m.insert(*wd, d.clone()); }
            } } }
        }
        let m = Rc::new(m);
        self.descs.borrow_mut().insert(b, m.clone());
        m
    }

    /// Results without a name that get their defaults at the start: what
    /// `RETURN` gives, with no variable for them.
    fn unnamed_defaults(&self, t: &mut Vec<A>) {
        let rs = self.r.results.borrow().clone();
        if rs.is_empty() || !rs.iter().all(|f| f.name.is_empty()) { return; }
        let mut given: Vec<X> = vec![];
        for f in &rs {
            let d = self.s.default_known(f.sei);
            match t.get(given.len()) {
                Some(A::S(_, S::Set(v, k))) if matches!(&**v, E::Tmp { .. }) && !d.is_empty() && (self.r.is_default(k, &self.r.expr(k, f.ty), f.sei, &d) || matches!(&**k, E::K(k) if self.s.default_const(f.sei) == Some(*k))) => given.push(v.clone()),
                _ => return,
            }
        }
        fn returns(v: &mut [A], given: &[X], n: &mut u32, go: bool) {
            for a in v { match a {
                A::Ret(_, r) if *r == given => { *n += 1; if go { r.clear(); } }
                A::If(_, a, b) | A::Block(_, a, b) => { returns(a, given, n, go); returns(b, given, n, go); }
                A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => returns(b, given, n, go),
                A::Select(_, arms, d) => { for a in arms { returns(&mut a.1, given, n, go); } returns(d, given, n, go); }
                _ => {}
            } }
        }
        let mut n = 0;
        returns(t, &given, &mut n, false);
        let mut uses = 0;
        tree::each(&t[given.len()..], &mut |e| e.count(&mut |e| if let E::Tmp { id, .. } = e { if given.iter().any(|g| matches!(&**g, E::Tmp { id: i, .. } if i == id)) { uses += 1; } }));
        if uses != n * given.len() as u32 { return; }
        returns(t, &given, &mut n, true);
        t.drain(..given.len());
    }

    /// What the lock of an INLINE ENTRY procedure is found with is its
    /// parameter: the procedure is given its value.
    fn lock_params(&self, v: &mut Vec<A>, all: &HashMap<u32, u32>) {
        let mut i = 0;
        while i < v.len() {
            super::ways::each_list(&mut v[i], &mut |b| self.lock_params(b, all));
            i += 1;
            if i < 2 { continue; }
            // (in a block of its own, too)
            fn taken(a: &A) -> Option<&X> { match a { A::S(_, S::Lock(l)) => Some(l), A::Scope(_, b) => taken(b.first()?), _ => None } }
            fn take(a: &mut A, e: &X) { match a { A::S(_, S::Lock(l)) => *l = e.clone(), A::Scope(_, b) => take(&mut b[0], e), _ => {} } }
            let (A::S(_, S::Set(d, e)), Some(l)) = (&v[i - 2], taken(&v[i - 1])) else { continue };
            let E::Loc { lvl: 0, v: var @ 1.., .. } = &**d else { continue };
            if d != l || super::render::uses_var(v, *var) != all.get(var).copied().unwrap_or(0) { continue; }
            fn stored(v: &[A], id: SEIndex) -> bool { v.iter().any(|a| matches!(a, A::S(_, S::Set(d, _)) if matches!(&**d, E::Loc { v, .. } if *v == id)) || { let (mut a, mut y) = (a.clone(), false); super::ways::each_list(&mut a, &mut |b| y |= stored(b, id)); y }) }
            if stored(&v[i - 1..], *var) || super::render::uses_var(&v[..i - 2], *var) > 0 { continue; }
            for fs in self.r.scopes.borrow_mut().iter_mut() { fs.retain(|f| f.sei != *var); }
            self.r.names.borrow_mut().insert(*var, self.locks.as_ref().filter(|l| !l.1.is_empty()).map_or(self.s.id(*var), |l| l.1.clone()));
            let e = e.clone();
            take(&mut v[i - 1], &e);
            v.remove(i - 2);
            i -= 1;
        }
    }
    /// The LOCKS clause for this lock of an ENTRY procedure.
    fn locks_clause(&self, l: &X) -> Option<(String, String, String)> {
        let mut v = 0;
        l.any(&mut |e| { if let E::Loc { lvl: 0, v: id, .. } = e { v = *id; } v != 0 });
        let l = if let E::Lp(q) = &**l { q.clone() } else { l.clone() };
        let x = self.r.expr(&mem(l, 0, 1), super::render::T_LOCK);
        if v != 0 { Some((x, self.s.id(v), self.s.type_text(self.s.st.id_type(v)))) } else { (x != "LOCK" && !x.contains("LOOPHOLE")).then(|| (x, String::new(), String::new())) }
    }
    /// The one lock that ENTRY procedures have here: none where the module is
    /// no monitor, and not known where the lock depends on an argument.
    fn module_lock(&self, own: bool) -> Option<String> {
        if own { return Some("LOCK".into()); }
        let s = self.s;
        let entries = || (0..self.u.entries.len()).filter(|&e| { let b = lift::body_of(s, Kind::Proc(e as u32)); b != lift::NO_BODY && s.st.bb_entry(b) });
        if self.u.lock.borrow().is_none() {
            let found = entries().find_map(|e| {
                let k = Kind::Proc(e as u32);
                let p = self.body(k, self.u.entries[e], lift::body_of(s, k), 0, &[]).ok()?.1;
                self.locks_clause(p.entry_lock.as_ref()?)
            });
            *self.u.lock.borrow_mut() = Some(found);
        }
        match self.u.lock.borrow().as_ref().unwrap() {
            Some((x, n, _)) => n.is_empty().then(|| x.clone()),
            None if entries().next().is_some() => None,
            None => Some(String::new()),
        }
    }
    /// The text of a procedure's body: declarations and statements.
    fn proc_text(&mut self, e: u32, ind: usize, nested: Vec<(u32, Vec<String>)>) -> Result<(Vec<String>, bool)> {
        let start = *self.u.entries.get(e as usize).ok_or_else(|| anyhow::anyhow!("no entry point"))?;
        let b = lift::body_of(self.s, Kind::Proc(e));
        self.caught.borrow_mut().clear();
        self.cx.variants.borrow_mut().clear();
        super::ir::set_shared(None);
        // (nothing of what was written before)
        self.r.results.replace(vec![]);
        self.r.own_results.replace(lift::result_vars(self.s, b).into_iter().map(|f| f.sei).collect());
        self.r.catches.replace(HashMap::new());
        self.r.trouble.borrow_mut().clear();
        let (t, p) = self.body(Kind::Proc(e), start, b, 0, &[])?;
        self.cx.variants.borrow_mut().clear();
        // procedures go in the blocks they are declared in
        let placed = std::mem::take(&mut *self.placed.borrow_mut());
        for &k in placed.values() { self.r.scope_procs.borrow_mut().entry(k).or_default(); }
        let mut rest = vec![];
        for (c, text) in nested {
            if let Some(&k) = placed.get(&c) { self.r.scope_procs.borrow_mut().entry(k).or_default().push((ind, text)); } else { rest.extend(text); }
        }
        let nested = rest;
        // the ENTRY or INTERNAL procedure this is or is in
        let mut top = b;
        let monitored = |b: u32| self.s.st.bb_entry(b) || self.s.st.bb_internal(b);
        while top != lift::NO_BODY && !monitored(top) && lift::outer(self.s, top) != crate::mesac::symtab::BT_NULL && self.s.st.bb_nesting(top) != crate::mesac::symtab::body::OUTER { top = lift::outer(self.s, top); }
        if top != lift::NO_BODY && !self.s.st.bb_entry(top) {
            let internal = self.s.st.bb_internal(top);
            let mut to = BTreeSet::new();
            let free = tree::unlocked(&t);
            // which calls are under a lock isn't known where one is left
            let left = tree::has_lock(&free);
            tree::each(&free, &mut |x| x.count(&mut |x| if let E::Call(c) = x { if let Callee::Entry(k) = c.to { to.insert(k); } }));
            if internal { self.inside.entry(self.s.st.bb_entry_index(top)).or_default().extend(to); } else if !left { self.outside.extend(to); }
        }
        self.flat(e, &p);
        self.r.trouble.borrow_mut().clear();
        let s = self.s;
        let ty = self.cx.procs.get(&e).map_or(0, |&i| s.st.id_type(i));
        self.r.results.replace(s.args(ty, true).unwrap_or_default().into_iter().map(|f| f).collect());
        self.r.own_results.replace(lift::result_vars(s, b).into_iter().map(|f| f.sei).collect());
        // the results and parameters as variables of the frame
        let mut locals = if b == lift::NO_BODY { vec![] } else { s.vars(s.st.bb_local_ctx(b)) };
        let within: HashSet<u32> = placed.keys().map(|&c| self.s.st.bb_local_ctx(c)).collect();
        locals.extend(self.hoisted(b).into_iter().filter(|f| !within.contains(&s.st.id_ctx(f.sei))));
        let mut t = t;
        if tree::has_lock(&t) { let all = super::own::mentions(&t); self.lock_params(&mut t, &all); tree::pair_locks(&mut t); }
        if self.cx.way.borrow().iter().any(|w| w.0 == super::ways::Kind::Own) || self.u.own.borrow().collect { super::own::calls(&self.r, &mut t, e, &super::lines::lines(s, Kind::Proc(e), start)); }
        if tree::has_lock(&t) { let all = super::own::mentions(&t); self.lock_params(&mut t, &all); }
        names(self, &t, &p, e);
        apart(&mut t);
        self.r.catches.replace(collect(&t));
        // words of the frame that the symbols have no name for
        let frame = { let mut ps: Vec<Proc> = self.caught.borrow().values().cloned().collect(); ps.push(p.clone()); words_used(&ps.iter().collect::<Vec<_>>(), true) };
        self.r.frame.replace(frame.clone());
        self.unnamed_defaults(&mut t);
        // a result's default is stored first
        let rs = self.r.results.borrow().clone();
        let mut k = 0;
        for f in rs.iter() {
            let d0 = s.default_known(f.sei);
            while let Some(A::S(_, S::Set(d, v))) = t.get(k) { if d0.is_empty() && super::render::var_of(d).is_some_and(|v| v == f.sei || s.id(v) == f.name) && self.r.by_type(d, v) { k += 1; } else { break; } }
            if d0.is_empty() { continue; }
            if let Some(A::S(_, S::Set(d, v))) = t.get(k) {
                if matches!(&**d, E::Loc { v, lvl: 0, .. } if *v == f.sei || s.id(*v) == f.name) && (self.r.is_default(v, &self.r.expr(v, f.ty), f.sei, &d0) || matches!(&**v, E::K(k) if s.default_const(f.sei) == Some(*k))) { k += 1; }
            }
        }
        // (inside an ENABLE too)
        t.drain(..k);
        locals.retain(|f| { let l = only_loop(&t, f.sei) && false; !l });
        let pad = "  ".repeat(ind);
        let mut out: Vec<String> = vec![];
        if b != lift::NO_BODY {
            out.extend(self.local_types(s.st.bb_local_ctx(b), &pad));
            for c in lift::blocks_of(s, b) { for l in self.local_types(s.st.bb_local_ctx(c), &pad) { if !out.contains(&l) { out.push(l); } } }
        }
        let types = out.len();
        if let (Some(l), true) = (p.entry_lock.as_ref().filter(|_| b != lift::NO_BODY && self.s.st.bb_entry(b)), self.locks.is_none()) {
            self.locks = self.locks_clause(l);
        }
        // (the first values are in an ENABLE of the whole procedure)
        let within = match &t[..] { [A::Enable(k, b), r @ ..] if matches!(r, [] | [A::Ret(..)]) && !self.r.names_any(&locals, &self.r.enable_text(*k, ind)) => Some((*k, [super::render::without_phrase(b), r].concat())), _ => None };
        let (decls, rest) = match &within { Some((_, b)) => self.r.with_inits(&locals, b), None => self.r.with_inits(&locals, &t) };
        out.extend(decls.into_iter().map(|d| format!("{pad}{d};")));
        out.extend(s.group(tmps(&outside(&t)).keys().filter(|id| !self.r.placed_tmp(**id)).map(|&id| (self.r.tmp(id), self.r.tmp_decl(id))).collect()).into_iter().map(|d| format!("{pad}{d};")));
        out.extend(nested);
        let mut enable = within.map(|w| w.0);
        // (first values before an ENABLE aren't in it)
        let before = enable.is_none() && rest.len() < t.len();
        let rest: Vec<A> = match &rest[..] { [A::Enable(k, b)] => { enable = Some(*k); b.to_vec() } [A::Enable(k, b), r @ A::Ret(..)] => { enable = Some(*k); let mut b = b.clone(); b.push(r.clone()); b } r => r.to_vec() };
        // (the RETURN at the end is asked for as the others are)
        let named = { let r = self.r.results.borrow(); !r.is_empty() && r.iter().all(|f| !f.name.is_empty()) };
        let mut rest = rest;
        let end = 0xffffff;
        if named && tree::falls(&rest) && self.cx.asks(super::ways::Kind::Named, &x(E::KK(end))) { rest.push(A::Ret(end as usize, vec![])); }
        // whether any of the variables declared so far are in `text`
        let uses = |out: &[String], text: &str| {
            let words: HashSet<&str> = text.split(|c: char| !c.is_alphanumeric()).collect();
            out.iter().any(|l| l.strip_prefix(&pad).filter(|l| !l.starts_with(' ')).and_then(|l| l.split_once(':')).is_some_and(|(n, _)| n.split(", ").any(|n| words.contains(n))))
        };
        // an ENABLE UNWIND => NULL that has nothing to do leaves no code
        let idle = enable.is_none() && b != lift::NO_BODY && s.st.bb_entry(b) && self.cx.asks(super::ways::Kind::Freed, &x(E::KK(end)));
        let body = if enable.is_none() && !idle { self.r.body(&rest, ind) } else { self.r.block(&rest, ind, true) };
        // (the words without a name that are left in the text)
        let decls: Vec<String> = words_decl("w", &frame).into_iter().filter(|d| { let n = d.split(':').next().unwrap(); body.iter().chain(&out).any(|l| has_word(l, n)) }).collect();
        for d in decls.into_iter().rev() { out.insert(types, format!("{pad}{d};")); }
        if b != lift::NO_BODY {
            // the constant tables declared here
            let ctxs: Vec<u32> = [b].into_iter().chain(lift::blocks_of(s, b)).map(|c| s.st.bb_local_ctx(c)).collect();
            let mut used = self.r.inner_used.borrow_mut();
            let mine: Vec<SEIndex> = used.keys().copied().filter(|&i| ctxs.contains(&s.st.id_ctx(i))).collect();
            for i in mine.into_iter().rev() { let d = used.remove(&i).unwrap(); out.insert(types, format!("{pad}{}: {d};", s.id(i))); }
        }
        // an ENABLE of the whole procedure is outside its declarations, and
        // so are its EXITS
        let exits = body.iter().position(|l| l.strip_prefix(&pad).is_some_and(|l| l.starts_with("EXITS"))).map_or(String::new(), |k| body[k..].join("\n"));
        let c = enable.map(|k| self.r.enable_text(k, ind)).or(idle.then(|| "UNWIND => NULL".into()));
        if before && enable.is_some() || uses(&out, c.as_deref().unwrap_or("")) || uses(&out, &exits) {
            out.push(match c { Some(c) => format!("{pad}BEGIN ENABLE {c};"), None => format!("{pad}BEGIN") });
            out.extend(body);
            out.push(format!("{pad}END;"));
            let bad = self.r.trouble.borrow().clone();
            if !bad.is_empty() { bail!("{}", bad.join("; ")) }
            return Ok((out, p.entry_lock.is_some()));
        }
        if let Some(c) = c { out.insert(0, format!("{pad}ENABLE {c};")); }
        out.extend(body);
        // (a type that is declared for the whole module after all)
        { let ops = self.cx.ops.borrow(); out.retain(|l| l.trim_start().split_once(": TYPE = ").is_none_or(|(n, d)| ops.get(n).is_none_or(|o| o.strip_prefix("TYPE = ") != d.strip_suffix(';')))); }
        let bad = self.r.trouble.borrow().clone();
        if !bad.is_empty() { bail!("{}", bad.join("; ")) }
        Ok((out, p.entry_lock.is_some()))
    }

    /// What `run` gives for entry `e` and the procedures `all` in it, or what
    /// it gave before where nothing that it depends on is different.
    fn once<T: Clone + 'static>(&mut self, e: u32, all: &[u32], run: &mut dyn FnMut(&mut Self) -> Option<T>) -> Option<T> {
        let u = self.u;
        let key = {
            let (ways, left, bare) = (u.ways.borrow(), u.left.borrow(), u.bare.borrow());
            let own: Vec<_> = all.iter().map(|k| (k, ways.get(k).filter(|w| !w.is_empty()), left.get(k), bare.contains(k))).filter(|k| k.1.is_some() || k.2.is_some() || k.3).collect();
            // (what its own INLINE procedures do)
            let known = u.own.borrow();
            let inlines = (known.collect || own.iter().any(|k| k.1.is_some_and(|w| w.iter().any(|w| w.0 == super::ways::Kind::Own)))).then(|| (known.collect, &known.defs));
            format!("{e} {own:?} {inlines:?} {} {:?} {:?} {:?} {:?}", self.r.locked.get(), self.cx.ops.borrow(), self.locks, self.gstrings.borrow(), self.r.inner_used.borrow().keys())
        };
        let known = if u.own.borrow().collect { None } else { u.kept.borrow().procs.get(&key).cloned() };
        if let Some(k) = known {
            self.s.used.borrow_mut().extend(k.used.iter().cloned());
            self.s.shares.borrow_mut().extend(k.shares.iter().cloned());
            self.cx.ops.replace(k.ops.clone());
            self.failed.extend(k.failed.iter().cloned());
            self.procs += k.procs;
            self.texts.extend(k.texts.clone());
            self.outside.extend(&k.outside);
            for (i, v) in &k.inside { self.inside.entry(*i).or_default().extend(v); }
            self.r.names.borrow_mut().extend(k.names.iter().cloned());
            self.r.inner_used.replace(k.inner_used.clone());
            self.r.locked_by.borrow_mut().extend(k.locked_by.iter().cloned());
            self.locks = k.locks.clone();
            self.r.locked.set(k.locked);
            self.gstrings.borrow_mut().extend(k.gstrings.iter().copied());
            self.cx.shapes.borrow_mut().extend(k.shapes.iter().copied());
            u.places.borrow_mut().extend(k.places.iter().copied());
            self.r.called.borrow_mut().extend(&k.called);
            return k.value.downcast_ref::<T>().cloned();
        }
        let (used, shares, texts, outside, inside) = (self.s.used.take(), self.s.shares.take(), std::mem::take(&mut self.texts), std::mem::take(&mut self.outside), std::mem::take(&mut self.inside));
        let (names, shapes) = (self.r.names.borrow().clone(), self.cx.shapes.borrow().clone());
        let (failed, procs, locked_by, gstrings) = (self.failed.len(), self.procs, self.r.locked_by.borrow().len(), self.gstrings.borrow().len());
        let called = self.r.called.take();
        let value = run(self);
        let mine = self.r.called.replace(called);
        self.r.called.borrow_mut().extend(&mine);
        let one = One {
            value: Rc::new(()),
            used: self.s.used.replace(used), shares: self.s.shares.replace(shares), ops: self.cx.ops.borrow().clone(),
            failed: self.failed[failed..].to_vec(), procs: self.procs - procs,
            texts: std::mem::replace(&mut self.texts, texts), outside: std::mem::replace(&mut self.outside, outside), inside: std::mem::replace(&mut self.inside, inside),
            names: self.r.names.borrow().iter().filter(|(i, n)| names.get(i) != Some(n)).map(|(i, n)| (*i, n.clone())).collect(),
            inner_used: self.r.inner_used.borrow().clone(), locked_by: self.r.locked_by.borrow()[locked_by..].to_vec(), locks: self.locks.clone(), locked: self.r.locked.get(),
            gstrings: self.gstrings.borrow()[gstrings..].to_vec(),
            shapes: self.cx.shapes.borrow().iter().filter(|(i, n)| shapes.get(i) != Some(n)).map(|(i, n)| (*i, *n)).collect(),
            called: mine,
            places: { let p = u.places.borrow(); all.iter().filter_map(|k| Some((*k, *p.get(k)?))).collect() },
        };
        self.s.used.borrow_mut().extend(one.used.iter().cloned());
        self.s.shares.borrow_mut().extend(one.shares.iter().cloned());
        self.texts.extend(one.texts.clone());
        self.outside.extend(&one.outside);
        for (i, v) in &one.inside { self.inside.entry(*i).or_default().extend(v); }
        if let Some(v) = &value { u.kept.borrow_mut().procs.insert(key, Rc::new(One { value: Rc::new(v.clone()), ..one })); }
        value
    }
    /// The procedures declared in procedure `e`, itself, and in those.
    fn all_in(&self, e: u32) -> Vec<u32> {
        let mut v = vec![e];
        let b = lift::body_of(self.s, Kind::Proc(e));
        if b == lift::NO_BODY { return v; }
        for (&k, _) in self.cx.procs.iter() {
            if k == e || k == 0 { continue; }
            let mut o = lift::body_of(self.s, Kind::Proc(k));
            while o != lift::NO_BODY && o != crate::mesac::symtab::ROOT_BTI && o != crate::mesac::symtab::BT_NULL { o = lift::outer(self.s, o); if o == b { v.push(k); break; } }
        }
        v
    }
    fn proc_decl(&mut self, id: SEIndex, e: u32, ind: usize) -> Vec<String> {
        let s = self.s;
        let pad = "  ".repeat(ind);
        let b = lift::body_of(s, Kind::Proc(e));
        let mut nested = vec![];
        if b != lift::NO_BODY { self.name_hoisted(b); for (i, k, c) in self.inner_of(b) { let t = self.proc_decl(i, k, ind + 1); nested.push((c, t)); } }
        if b != lift::NO_BODY {
            for c in lift::catches_of(s, b) {
                let v = self.inner(c).into_iter().map(|(i, k)| { let t = self.proc_decl(i, k, ind + 2); (self.r.names.borrow().get(&i).cloned().unwrap_or_else(|| s.id(i)), t) }).collect::<Vec<_>>();
                if !v.is_empty() { self.r.inside.borrow_mut().insert(s.st.bb_catch_index(c), v); let mut h: Vec<Field> = s.vars(s.st.bb_local_ctx(c)).into_iter().filter(|f| !f.name.is_empty()).collect(); h.extend(self.hoisted(c)); self.r.shared.borrow_mut().insert(s.st.bb_catch_index(c), h); }
            }
        }
        self.procs += 1;
        let mut r = self.proc_text(e, ind + 1, nested.clone());
        if matches!(&r, Err(e) if new_values(e)) { self.cx.apart.set(true); r = self.proc_text(e, ind + 1, nested.clone()); self.cx.apart.set(false); }
        // (better an ENABLE that covers too much than nothing)
        let mixed = matches!(&r, Err(e) if e.to_string() == MIXED);
        if mixed {
            self.cx.lax.set(true);
            self.cx.wide.set(false);
            r = self.proc_text(e, ind + 1, nested.clone());
            if matches!(&r, Err(e) if new_values(e)) { self.cx.apart.set(true); r = self.proc_text(e, ind + 1, nested.clone()); self.cx.apart.set(false); }
            self.cx.lax.set(false);
            if let (Ok((body, _)), true) = (&mut r, self.cx.wide.get()) { body.insert(0, format!("{pad}  {TOO_WIDE}")); }
        }
        // one that doesn't compile is there to read only
        let left = self.u.left.borrow().get(&e).cloned();
        let mut read = vec![];
        let set_aside = left.is_some();
        if set_aside && self.u.bare.borrow().contains(&e) {
            for n in nested.drain(..) { let n = n.1.iter().find_map(|l| Some(l.trim_start().split_once(": ")?.0.to_string()).filter(|n| !n.starts_with('-'))); self.failed.push((n.unwrap_or_default(), "it is in one that doesn't compile".into())); }
        }
        if let (Some(why), Ok(_)) = (left, &r) {
            if !nested.is_empty() { r = self.proc_text(e, ind + 1, vec![]); }
            if let Ok((body, _)) = &r { read = body.iter().flat_map(|l| l.split('\n')).map(|l| format!("{pad}  -- {}", l.strip_prefix(&pad).unwrap_or(l).replace("--", "- -"))).collect(); }
            r = Err(anyhow::anyhow!("{why}"));
        }
        let attr = if b == lift::NO_BODY { "" } else if s.st.bb_entry(b) { "ENTRY " } else if s.st.bb_internal(b) { "INTERNAL " } else { "" };
        let public = if s.st.id_public(id) && ind == 1 { "PUBLIC " } else { "" };
        let head = format!("{pad}{}: {public}{attr}{} = {{", self.r.names.borrow().get(&id).cloned().unwrap_or_else(|| s.id(id)), s.type_text(s.st.id_type(id)));
        let mut v = vec![];
        match r {
            Ok((body, _)) if body.is_empty() => v.push(format!("{head}}};")),
            Ok((body, _)) => { v.push(head); v.extend(body); v.push(format!("{pad}  }};")); }
            Err(why) => {
                self.failed.push((s.id(id), why.to_string()));
                v.push(format!("{pad}-- NOT DECOMPILED: {}: {why}", s.id(id)));
                v.push(head);
                // what the procedures inside it use
                if b != lift::NO_BODY && (!set_aside || !nested.is_empty()) {
                    let mut vars: Vec<Field> = s.vars(s.st.bb_local_ctx(b)).into_iter().filter(|f| !f.name.is_empty()).collect();
                    let mut ctxs = vec![s.st.bb_local_ctx(b)];
                    if !nested.is_empty() { ctxs.extend(lift::blocks_of(s, b).into_iter().map(|c| s.st.bb_local_ctx(c))); }
                    for &c in &ctxs[1..] { for f in s.vars(c) { if !f.name.is_empty() && !vars.iter().any(|v| self.r.id(v.sei) == self.r.id(f.sei)) { vars.push(f); } } }
                    for c in ctxs { for l in self.local_types(c, &format!("{pad}  ")) { if !v.contains(&l) { v.push(l); } } }
                    for d in self.r.with_inits(&vars, &[]).0 { v.push(format!("{pad}  {d};")); }
                }
                v.extend(nested.into_iter().flat_map(|n| n.1));
                v.extend(read);
                v.push(format!("{pad}  ERROR;"));
                v.push(format!("{pad}  }};"));
            }
        }
        v.push(String::new());
        v
    }
    /// The procedures declared in a body, in order.
    fn inner(&self, b: u32) -> Vec<(SEIndex, u32)> {
        let s = self.s;
        let mut v: Vec<(SEIndex, u32)> = self.cx.procs.iter().filter(|(&e, _)| e != 0).filter(|(&e, _)| { let k = lift::body_of(s, Kind::Proc(e)); k != lift::NO_BODY && k != b && lift::outer(s, k) == b }).map(|(&e, &i)| (i, e)).collect();
        v.sort();
        // procedures of the same name in different blocks
        let mut seen: HashMap<String, u32> = HashMap::new();
        for &(i, _) in &v { let n = seen.entry(s.id(i)).or_insert(0); *n += 1; if *n > 1 && b != crate::mesac::symtab::ROOT_BTI { self.r.names.borrow_mut().insert(i, format!("{}{n}", s.id(i))); } }
        v
    }

    /// The same with the block that each is declared in.
    fn inner_of(&self, b: u32) -> Vec<(SEIndex, u32, u32)> {
        self.inner(b).into_iter().map(|(i, e)| (i, e, lift::parent(self.s, lift::body_of(self.s, Kind::Proc(e))))).collect()
    }

    fn module(&mut self) -> Output {
        let s = self.s;
        let st = s.st;
        let mut out: Vec<String> = vec![];
        let root = lift::bodies(s).first().copied().unwrap_or(lift::NO_BODY);
        let ids = s.ids(s.outer_ctx());
        // constant tables, for references to the code
        let code: Vec<u16> = (0..self.u.code.len() / 2).filter_map(|w| lift::word(&self.u.code, w)).collect();
        for (id, w) in s.const_tables() {
            let mine = ids.contains(&id) || st.ctx_tag(st.id_ctx(id)) == crate::mesac::symtab::ctx_tag::INCLUDED;
            for (k, _) in code.windows(w.len()).enumerate().filter(|(_, c)| *c == w) {
                let mut m = self.r.consts.borrow_mut();
                if mine || !m.contains_key(&(k as u32)) { m.insert(k as u32, (id, st.id_type(id), w.len() as u32)); }
            }
            if !mine { self.r.inner_consts.borrow_mut().insert(id, w); }
        }
        if self.u.syms.is_some() {
            let l = self.module_lock(ids.iter().any(|&i| s.id(i) == "LOCK" && s.under(st.id_type(i)) == s.under(T_LOCK)));
            self.r.lock.replace(l);
        }
        let mut items: Vec<(SEIndex, Vec<String>)> = vec![];
        let entry: HashMap<SEIndex, u32> = self.cx.procs.iter().map(|(&e, &i)| (i, e)).collect();
        // the main body first: its first assignments belong to the declarations
        let vars: Vec<Field> = self.cx.globals.iter().filter(|g| ids.contains(&g.sei)).cloned().collect();
        let (mut main, mut inits, mut with) = (vec![], HashMap::new(), HashSet::new());
        self.procs += 1;
        let mut wrong = None;
        let body = self.once(0, &[0], &mut |m| {
            let mut body = m.main_body(&vars);
            if matches!(&body, Err(e) if new_values(e)) { m.cx.apart.set(true); body = m.main_body(&vars); m.cx.apart.set(false); }
            body.map_err(|e| wrong = Some(e)).ok()
        });
        let mut body = body.ok_or_else(|| wrong.unwrap());
        if let (Some(why), Ok(_)) = (self.u.left.borrow().get(&0), &body) { body = Err(anyhow::anyhow!("{why}")); }
        match body {
            Ok((m, i, w)) => { main = m; inits = i; with = w; }
            Err(e) => { self.failed.push((self.u.name.clone(), e.to_string())); main.push(format!("  -- NOT DECOMPILED: the main body: {e}")); }
        }
        // `A, B: ERROR = CODE`: signals declared together have one number
        for w in ids.windows(2) {
            let mine = |id: SEIndex| st.id_constant(id) && !s.is_type_id(id) && s.tag(st.id_type(id)) == tc::TRANSFER && matches!(s.mode(st.id_type(id)), xm::SIGNAL | xm::ERROR) && !st.id_extended(id);
            if mine(w[0]) && mine(w[1]) && st.id_public(w[0]) == st.id_public(w[1]) && s.type_text(st.id_type(w[0])) == s.type_text(st.id_type(w[1])) && st.id_value(w[1]) == st.id_value(w[0]) { with.insert(w[1]); }
        }
        for &id in &ids {
            let t = st.id_type(id);
            let name = s.id(id);
            if name.is_empty() { continue; }
            if with.contains(&id) && st.id_constant(id) {
                if let Some((_, l)) = items.last_mut() { if let Some((names, rest)) = l.last().and_then(|l| l.split_once(": ")) { let one = format!("{names}, {name}: {rest}"); l.pop(); l.push(one); continue; } }
            }
            let public = if st.id_public(id) { "PUBLIC " } else { "" };
            let lines = if s.is_type_id(id) {
                vec![format!("  {name}: {public}TYPE = {}{};", s.type_text(st.id_info(id)), s.type_default_text(id))]
            } else if let Some(&e) = entry.get(&id) {
                let all = self.all_in(e);
                self.once(e, &all, &mut |m| Some(m.proc_decl(id, e, 1))).unwrap()
            } else if st.id_constant(id) {
                self.constant(id, &name, public)
            } else {
                if s.under(t) == s.under(T_LOCK) && name == "LOCK" { continue; }
                if with.contains(&id) {
                    if let Some((_, l)) = items.last_mut() { if let Some((names, rest)) = l.last().and_then(|l| l.split_once(": ")) { let one = format!("{names}, {name}: {rest}"); l.pop(); l.push(one); continue; } }
                }
                let i = inits.get(&id).cloned().unwrap_or_default();
                let (sep, i) = match i.strip_prefix(" ← ") { // (without an L it would be a constant, not a variable)
                    Some(x) if st.id_immutable(id) => ("=", if x.starts_with('"') && x.ends_with('"') { format!("{x}L") } else { x.to_string() }), Some(x) => ("←", x.to_string()), None => ("", String::new()) };
                vec![if i.is_empty() { format!("  {name}: {public}{};", s.type_text(t)) } else { format!("  {name}: {public}{} {sep} {i};", s.type_text(t)) }]
            };
            items.push((id, lines));
        }
        // the INLINE procedures that are called
        let called = self.r.called.borrow().clone();
        let own = self.u.own.borrow();
        let defs: Vec<(u32, &super::own::Text)> = called.iter().filter_map(|id| Some((*id, own.defs.get(id)?))).collect();
        // (INTERNAL if they call one)
        let mut internal: Vec<String> = self.cx.procs.iter().filter(|(&e, _)| { let b = lift::body_of(s, Kind::Proc(e)); b != lift::NO_BODY && s.st.bb_internal(b) }).map(|(_, &id)| s.id(id)).collect();
        loop {
            let n = internal.len();
            for (id, d) in &defs { if d[0] != super::own::ENTRY && !internal.contains(&s.id(*id)) && d.iter().any(|l| internal.iter().any(|p| has_word(l, p))) { internal.push(s.id(*id)); } }
            if internal.len() == n { break; }
        }
        for (id, l) in items.iter_mut() {
            let Some((_, d)) = defs.iter().find(|d| d.0 == *id) else { continue };
            let entry = d[0] == super::own::ENTRY;
            let attr = if entry { "ENTRY " } else if internal.contains(&s.id(*id)) { "INTERNAL " } else { "" };
            *l = vec![format!("  {}: {}{attr}{} = INLINE {{", s.id(*id), if st.id_public(*id) { "PUBLIC " } else { "" }, s.type_text(st.id_type(*id)))];
            l.extend(d.iter().skip(entry as usize).cloned());
            l.extend(["    };".to_string(), String::new()]);
        }
        drop(own);
        // the heading, now that the names used are known
        let kind = if ids.iter().any(|&i| s.id(i) == "LOCK" && s.under(st.id_type(i)) == s.under(T_LOCK)) { "MONITOR" } else if root != lift::NO_BODY && (st.bb_monitored(root) || lift::bodies(s).iter().any(|&b| st.bb_nesting(b) != crate::mesac::symtab::body::CATCH && (st.bb_entry(b)))) { "MONITOR" } else { "PROGRAM" };
        out.push(format!("-- {}.mesa, decompiled from {} ({}) by mesatools", self.u.name, self.u.source, self.u.sym_source));
        if !self.u.source_file.is_empty() { out.push(format!("-- compiled from {}", self.u.source_file)); }
        for (n, w) in &self.failed { out.push(format!("-- NOT DECOMPILED: {n}: {w}")); }
        out.push(String::new());
        let mut dir: Vec<String> = s.ids(s.directory_ctx()).into_iter().filter(|&i| s.id(i) != self.u.name).map(|i| {
            let n = s.id(i);
            if s.tag(st.id_type(i)) != tc::DEFINITION { return n; }
            let c = st.def_ctx(s.under(st.id_type(i)));

            let (real, file) = if st.ctx_tag(c) == ctx_tag::INCLUDED { let m = st.ctx_module(c); (st.ht_name(st.md_module_id(m)), st.ht_name(st.md_file_id(m))) } else { (n.clone(), n.clone()) };
            let file = file.split('.').next().unwrap_or("").to_string();
            if !file.is_empty() && !file.eq_ignore_ascii_case(&real) { return format!("{n}: FROM \"{file}\""); }
            if real != n && !real.is_empty() { format!("{n}: TYPE {real}") } else { n }
        }).collect();
        let listed = dir.len();
        for u in s.used.borrow().iter().map(|u| s.before(u)).collect::<std::collections::BTreeSet<_>>().iter() { if !dir.iter().any(|d| d == u || d.starts_with(&format!("{u}:"))) { dir.push(match s.file_of(u) { Some(f) => format!("{u}: FROM \"{f}\""), None => u.clone() }); } }
        let mut more: Vec<String> = vec![];
        let mut imports: Vec<String> = vec![];
        for i in s.ids(s.import_ctx()) {
            let n = s.id(i);
            let c = { let u = s.under(st.id_type(i)); if u != 0 && st.cons_tag(u) == tc::DEFINITION { st.def_ctx(u) } else { 0 } };
            let real = if c != 0 && st.ctx_tag(c) == ctx_tag::IMPORTED { let ic = st.ctx_include_link(c); s.dir_name(ic).map(|n| s.before(&n)) } else if let Some((r, _)) = s.referent(st.id_type(i)) {
                // a program's frame
                let r = s.under(r);
                if r != 0 && st.cons_tag(r) == tc::RECORD { s.frame_module(st.rec_field_ctx(r)) } else { None }
            } else { None };
            let real = if real.is_none() && !dir.iter().any(|d| *d == n || d.starts_with(&format!("{n}:"))) { more.push(n.clone()); None } else { real };
            imports.push(match real { Some(r) if r != n => format!("{n}: {r}"), _ => n });
        }
        dir.extend(more);
        let top = out.len();
        let mut exports: Vec<String> = self.u.exports.iter().map(|e| s.before(&s.module_alias(&e.name))).collect();
        exports.dedup();
        // (by the name in the DIRECTORY, not that of the import)
        let mut shares: Vec<String> = s.shares.borrow().iter().map(|n| s.before(n)).map(|n| imports.iter().find_map(|i| i.strip_prefix(&format!("{n}: ")).map(str::to_string)).unwrap_or(n)).collect();
        shares.sort();
        shares.dedup();
        let args = { let t = if root != lift::NO_BODY { st.bb_io_type(root) } else { 0 }; if t != 0 { s.signature(t, 0) } else { String::new() } };
        let own = ids.iter().any(|&i| s.id(i) == "LOCK" && s.under(st.id_type(i)) == s.under(T_LOCK));
        let locks = if own { None } else { self.locks.clone() };
        match locks { Some((x, n, _)) if n.is_empty() => out.push(format!("{}: MONITOR{args} LOCKS {x}", self.u.name)), Some((x, n, t)) => out.push(format!("{}: MONITOR{args} LOCKS {x} USING {n}: {t}", self.u.name)), None => out.push(format!("{}: {kind}{args}", self.u.name)) }
        for (w, l) in [("IMPORTS", &imports), ("EXPORTS", &exports), ("SHARES", &shares)] { if !l.is_empty() { out.push(format!("  {w} {}", l.join(", "))); } }
        out.push("  = BEGIN".into());
        // modules whose names something here hides
        let opens: Vec<String> = s.opened.iter().filter(|(n, _)| s.used.borrow().contains(n) || imports.iter().any(|i| i == &s.before(n))).filter(|(n, _)| items.iter().flat_map(|i| &i.1).chain(&main).any(|l| has_word(l, n))).map(|(n, old)| format!("{n}: {old}")).collect();
        if !opens.is_empty() { out.push(format!("  OPEN {};", opens.join(", "))); }
        out.push(String::new());
        for (id, d) in self.r.inner_used.take() { self.cx.ops.borrow_mut().insert(s.id(id), d); }
        let ops = self.cx.ops.borrow();
        for (n, d) in ops.iter() { out.push(format!("  {n}: {d};")); }
        if !ops.is_empty() { out.push(String::new()); }
        // what the module's own code declares inside
        if root != lift::NO_BODY {
            let mut seen: BTreeSet<String> = ids.iter().map(|&i| s.id(i)).collect();
            for c in lift::all_blocks(s, root) { for l in self.local_types(st.bb_local_ctx(c), "  ") { if l.split(':').next().is_some_and(|n| seen.insert(n.trim().to_string())) { out.push(l); } } }
        }
        // words of the global frame that no symbol names
        for d in words_decl("g", &self.r.globs.borrow()) { if items.iter().flat_map(|i| &i.1).chain(&main).any(|l| has_word(l, d.split(':').next().unwrap())) { out.push(format!("  {d};")); } }
        let mut was_proc = false;
        for (_, l) in items { let p = l.len() > 1; if p && !was_proc && !out.last().is_some_and(|l| l.is_empty()) { out.push(String::new()); } was_proc = p; out.extend(l); }
        if !main.is_empty() { if !out.last().is_some_and(|l| l.is_empty()) { out.push(String::new()); } out.extend(main); }
        // (made for what is written another way now)
        loop {
            let n = out.len();
            for (name, d) in ops.iter() {
                let own = format!("  {name}: {d};");
                if let Some(i) = out.iter().position(|l| *l == own) { if !out.iter().enumerate().any(|(k, l)| k != i && has_word(l, name)) { out.remove(i); } }
            }
            if out.len() == n { break; }
        }
        out.dedup_by(|a, b| a.is_empty() && b.is_empty());
        // (of the others only those that the text names)
        let dir: Vec<String> = dir.into_iter().enumerate().filter(|(i, d)| *i < listed || out[top..].iter().any(|l| has_word(l, d.split(':').next().unwrap()))).map(|d| d.1).collect();
        if !dir.is_empty() { let n = dir.len(); out.splice(top..top, ["DIRECTORY".to_string()].into_iter().chain(dir.iter().enumerate().map(|(i, d)| format!("  {d}{}", if i + 1 == n { ";" } else { "," }))).chain([String::new()])); }
        out.push("  END.".into());
        // what the lock is reached by, for the ENTRY procedures made up
        if let (Some((x, n, t)), false) = (&self.locks, own) {
            if let Some(tail) = x.strip_prefix(n.as_str()).filter(|_| !n.is_empty()) {
                // (a catch phrase of several lines is one string so far)
                out = out.iter().flat_map(|l| l.split('\n').map(String::from)).collect();
                for (name, l) in self.r.locked_by.borrow().iter() {
                    let at = if tail == "^" { l.clone() } else { match l.strip_prefix('@').and_then(|l| l.strip_suffix(tail)) { Some(l) => l.to_string(), None => continue } };
                    for l in out.iter_mut() {
                        if [" = INLINE {", " RETURNS ["].iter().any(|w| l.trim_start().starts_with(&format!("{name}: ENTRY PROCEDURE{w}"))) { *l = l.replacen("PROCEDURE", &format!("PROCEDURE [{n}: {t}]"), 1); }
                        if l.trim_start().trim_start_matches("RETURN ") == format!("{name}[];") { *l = l.replacen("[]", &format!("[{at}]"), 1); }
                    }
                }
            }
        }
        // (so are the ones those call)
        let mut todo: Vec<u32> = self.outside.iter().copied().collect();
        while let Some(e) = todo.pop() { for &k in self.inside.get(&e).into_iter().flatten() { if self.outside.insert(k) { todo.push(k); } } }
        for &e in &self.outside {
            let Some(&id) = self.cx.procs.get(&e) else { continue };
            let head = format!("  {}: ", self.r.names.borrow().get(&id).cloned().unwrap_or_else(|| s.id(id)));
            for l in out.iter_mut().filter(|l| l.starts_with(&head)) { *l = l.replacen("INTERNAL PROC", "PROC", 1); }
        }
        Output { text: out.join("\n") + "\n", failed: std::mem::take(&mut self.failed), procs: self.procs, texts: std::mem::take(&mut self.texts), strings: self.gstrings.take() }
    }

    /// Take over what all the calls in the file say.
    fn told(&mut self) {
        let u = self.u;
        let all = u.calls.borrow();
        // (another module can have the same name)
        if let Some((_, shapes, outer)) = all.entries.get(&u.name).filter(|e| e.0 == u.entries) { self.cx.shapes.replace(shapes.clone()); self.cx.outer.replace(outer.clone()); }
        for (k, l) in u.links.iter().enumerate() {
            let own = l.item.filter(|_| l.entry).and_then(|i| all.entries.get(&l.module)?.1.get(&i).copied());
            let none = Default::default();
            let (given, used) = all.links.get(&u.link_key(k)).unwrap_or(&none);
            // (uses that disagree show a mistake about the call after one)
            let some: Vec<u32> = used.iter().copied().filter(|&n| n > 0).collect();
            let gives = own.map_or(if !some.is_empty() && some.iter().all(|n| *n == some[0]) { some[0] } else { 0 }, |o| o.1);
            self.cx.takes.borrow_mut().insert(k as u32, own.map_or_else(|| usual(given), |o| o.0));
            self.cx.gives.borrow_mut().insert(k as u32, gives);
        }
    }

    /// How many words each procedure takes and returns, which shows in the
    /// others' calls, for a module without symbols.  Its procedures, lifted.
    fn shapes(&mut self) -> Vec<Proc> {
        let u = self.u;
        let n = u.entries.len() as u32;
        let start = |e: u32| u.entries.get(e as usize).copied().filter(|&pc| pc != 0);
        let mut whole: Vec<Proc> = vec![];
        for _ in 0..6 {
            let mut more = false;
            // (what the calls in this module say, unless all of the file's do)
            if self.u.calls.borrow().links.is_empty() {
                let mut all: HashMap<u32, Vec<u32>> = HashMap::new();
                for (&(k, _), n) in self.cx.given.borrow().iter() { all.entry(k).or_default().push(*n); }
                let takes: HashMap<u32, u32> = all.iter().map(|(k, v)| (*k, usual(v))).collect();
                more = self.cx.takes.replace(takes.clone()) != takes;
            }
            let (was, outer) = (self.cx.shapes.borrow().clone(), self.cx.outer.borrow().clone());
            whole.clear();
            for e in 0..n { if let Some(pc) = start(e) { self.caught.borrow_mut().clear(); if let Ok((_, p)) = self.bare_code(e, pc) { whole.push(p); whole.extend(self.caught.borrow().values().cloned()); }
                // (one that can't be read may use any of them)
                else if self.cx.linked.borrow().contains(&e) { self.cx.outer.borrow_mut().entry(Kind::Proc(e)).or_insert_with(|| (0..256).map(|w| (1, w)).collect()); }
            } }
            if !more && *self.cx.shapes.borrow() == was && *self.cx.outer.borrow() == outer { break; }
        }
        whole
    }

    /// A module without symbols: its procedures as statements, with names made
    /// up for the variables, and without types.
    fn bare(&mut self) -> Output {
        let u = self.u;
        let n = u.entries.len() as u32;
        let start = |e: u32| u.entries.get(e as usize).copied().filter(|&pc| pc != 0);
        let whole = self.shapes();
        self.r.globs.replace(words_used(&whole.iter().collect::<Vec<_>>(), false));
        let mut procs: Vec<Vec<String>> = vec![];
        for e in 1..n {
            let Some(pc) = start(e) else { continue };
            self.procs += 1;
            let name = u.proc_name(e);
            self.cx.wide.set(false);
            let (args, body) = match self.bare_body(e, pc) { Ok(x) => x, Err(why) => { self.failed.push((name.clone(), why.to_string())); (String::new(), vec![format!("    -- NOT DECOMPILED: {why}"), "    ERROR;".into()]) } };
            let mut v = vec![format!("  {name}: PROCEDURE{args} = {{")];
            // whose the variables are that it finds through its static link
            let levels: BTreeSet<u32> = self.cx.outer.borrow().get(&Kind::Proc(e)).into_iter().flatten().map(|w| w.0).collect();
            let mut by = e;
            for l in 1..=levels.last().copied().unwrap_or(0) {
                let Some(p) = self.cx.parent(by) else { break };
                by = p;
                if levels.contains(&l) { v.push(format!("    -- ({}0 and so on are the variables v0 and so on of {})", "outer".repeat(l as usize), if p == 0 { u.name.clone() } else { u.proc_name(p) })); }
            }
            if self.cx.wide.get() { v.push(format!("    {TOO_WIDE}")); }
            v.extend(body);
            v.push("    };".into());
            v.push(String::new());
            procs.push(v);
        }
        self.procs += 1;
        let main = match start(0).map(|pc| self.bare_body(0, pc)) { Some(Ok((_, b))) => b, Some(Err(why)) => { self.failed.push((u.name.clone(), why.to_string())); vec![format!("  -- NOT DECOMPILED: the main body: {why}")] } None => vec!["  -- (the main body has no code here)".into()] };
        let mut out = vec![
            format!("-- {}.mesa, decompiled from {} ({}) by mesatools", u.name, u.source, u.sym_source),
            "-- Without symbols the names of variables and items are made up, and types are not known;".to_string(),
            "-- arithmetic and comparisons are unsigned unless a LOOPHOLE to INTEGER says otherwise.".to_string(),
        ];
        for (n, w) in &self.failed { out.push(format!("-- NOT DECOMPILED: {n}: {w}")); }
        // (the Packager takes out what nothing calls)
        let without: Vec<String> = (1..n).filter(|&e| start(e).is_none()).map(|e| u.proc_name(e)).collect();
        if !without.is_empty() { out.push(format!("-- (procedures without code here: {})", without.join(", "))); }
        out.push(String::new());
        if !u.imports.is_empty() { out.push("DIRECTORY".into()); out.push(format!("  {};", u.imports.join(",\n  "))); out.push(String::new()); }
        out.push(format!("{}: PROGRAM", u.name));
        if !u.imports.is_empty() { out.push(format!("  IMPORTS {}", u.imports.join(", "))); }
        let exports: Vec<String> = u.exports.iter().map(|e| e.name.clone()).collect();
        if !exports.is_empty() { out.push(format!("  EXPORTS {}", exports.join(", "))); }
        out.push("  = BEGIN".into());
        out.push(String::new());
        for (n, d) in self.cx.ops.borrow().iter() { out.push(format!("  {n}: {d};")); }
        let g = self.r.globs.borrow().clone();
        out.extend(words_decl("g", &g).into_iter().map(|d| format!("  {d};")));
        if !out.last().unwrap().is_empty() { out.push(String::new()); }
        out.extend(procs.into_iter().flatten());
        out.extend(main);
        out.push("  END.".into());
        Output { text: out.join("\n") + "\n", failed: std::mem::take(&mut self.failed), procs: self.procs, texts: std::mem::take(&mut self.texts), strings: self.gstrings.take() }
    }
    /// The code of a procedure without symbols, read with what the calls in
    /// other places say, or without where it can't be so.
    fn bare_code(&self, e: u32, pc: usize) -> Result<(Vec<A>, Proc)> {
        self.cx.plain.set(false);
        let first = self.body(Kind::Proc(e), pc, lift::NO_BODY, 0, &[]);
        if first.is_ok() { return first; }
        self.cx.plain.set(true);
        self.caught.borrow_mut().clear();
        let again = self.body(Kind::Proc(e), pc, lift::NO_BODY, 0, &[]);
        self.cx.plain.set(false);
        again
    }

    /// The parameters and results, and the statements.
    fn bare_body(&mut self, e: u32, pc: usize) -> Result<(String, Vec<String>)> {
        self.caught.borrow_mut().clear();
        self.cx.variants.borrow_mut().clear();
        super::ir::set_shared(None);
        let (mut t, p) = self.bare_code(e, pc)?;
        let mut ps: Vec<Proc> = self.caught.borrow().values().cloned().collect();
        ps.push(p.clone());
        let frame = words_used(&ps.iter().collect::<Vec<_>>(), true);
        self.r.frame.replace(frame.clone());
        let args: Vec<(u32, String)> = self.cx.tmps.borrow().iter().filter(|(_, t)| t.name.starts_with("arg")).map(|(id, t)| (*id, t.name.clone())).collect();
        self.flat(e, &p);
        for (id, n) in args { if let Some(t) = self.cx.tmps.borrow_mut().get_mut(&id) { t.name = n; } }
        self.r.trouble.borrow_mut().clear();
        self.r.results.replace(vec![]);
        if let Some(q) = self.cx.tmps.borrow_mut().get_mut(&p.param_tmp) { q.name = if p.params <= 1 { "arg0" } else { "args" }.into(); }
        names(self, &t, &p, e);
        apart(&mut t);
        self.r.catches.replace(collect(&t));
        let ind = if e == 0 { 1 } else { 2 };
        let pad = "  ".repeat(ind);
        let mut out: Vec<String> = words_decl("v", &frame).into_iter().map(|d| format!("{pad}{d};")).collect();
        let used = tmps(&outside(&t));
        let mine = |id: &u32| *id == p.param_tmp || self.cx.tmps.borrow().get(id).is_some_and(|t| t.name.starts_with("arg"));
        out.extend(self.s.group(used.keys().filter(|id| !self.r.placed_tmp(**id) && !mine(id)).map(|&id| (self.r.tmp(id), self.r.tmp_decl(id))).collect()).into_iter().map(|d| format!("{pad}{d};")));
        out.extend(self.r.body(&t, ind).iter().map(|l| uncast(l)));
        let bad = self.r.trouble.borrow().clone();
        if !bad.is_empty() { bail!("{}", bad.join("; ")) }
        let (n, r) = self.cx.shapes.borrow().get(&e).copied().unwrap_or((p.params, 0));
        // the parameters as the code takes them from the stack
        let mut args: Vec<(u32, u32)> = self.cx.tmps.borrow().iter().filter(|(id, _)| used.contains_key(id)).filter_map(|(_, t)| Some((t.name.strip_prefix("arg")?.parse().ok()?, t.n))).collect();
        args.sort();
        args.dedup();
        let raw = |n: u32| match n { 1 => "UNSPECIFIED".to_string(), 2 => "LONG UNSPECIFIED".into(), n => format!("ARRAY [0..{n}) OF UNSPECIFIED") };
        let mut head = String::new();
        if used.contains_key(&p.param_tmp) { head = format!(" [{}: {}]", self.r.tmp(p.param_tmp), raw(n)); } else if n > 0 {
            let (mut v, mut at) = (vec![], 0);
            for (o, k) in args { while at < o { v.push(format!("arg{at}: UNSPECIFIED")); at += 1; } if o == at { v.push(format!("arg{o}: {}", raw(k))); at += k; } }
            while at < n { v.push(format!("arg{at}: UNSPECIFIED")); at += 1; }
            head = format!(" [{}]", v.join(", "));
        }
        if r > 0 { head += &format!(" RETURNS [{}]", raw(r)); }
        Ok((head, out))
    }

    fn main_body(&mut self, vars: &[Field]) -> Result<(Vec<String>, HashMap<SEIndex, String>, HashSet<SEIndex>)> {
        let Some(&start) = self.u.entries.first() else { return Ok((vec![], HashMap::new(), HashSet::new())) };
        let b = lift::body_of(self.s, Kind::Proc(0));
        self.caught.borrow_mut().clear();
        self.cx.variants.borrow_mut().clear();
        super::ir::set_shared(None);
        let (mut t, p) = self.body(Kind::Proc(0), start, b, 0, &[])?;
        self.cx.variants.borrow_mut().clear();
        self.flat(0, &p);
        self.r.trouble.borrow_mut().clear();
        self.r.results.replace(vec![]);
        names(self, &t, &p, 0);
        apart(&mut t);
        self.r.catches.replace(collect(&t));
        let s = self.s;
        t.retain(|a| !matches!(a, A::S(_, S::Set(d, v)) if matches!((&**d, &**v), (E::Glo { wd, n: 1 }, E::K(0x8000)) if self.cx.globals.iter().any(|g| g.bit == wd * 16 && s.under(g.ty) == s.under(T_LOCK)))));
        // a CONDITION is set up where it is declared
        t.retain(|a| !matches!(a, A::S(_, S::Set(d, v)) if matches!((&**d, &**v), (E::Glo { wd, .. }, E::KK(_) | E::K(_)) if self.cx.globals.iter().any(|g| g.bit == wd * 16 && s.under(g.ty) == s.under(T_CONDITION)))));
        let mut sorted = vars.to_vec();
        sorted.sort_by_key(|f| s.ids(s.outer_ctx()).iter().position(|&i| i == f.sei));
        let (mut inits, n, with) = self.r.first_values(&sorted, &t);
        let mut rest = t.split_off(n);
        // a record that can't be left without a value has it where it is declared
        for f in vars.iter().filter(|f| s.tag(f.ty) == tc::RECORD && !self.r.voidable(f.ty)) {
            if inits.contains_key(&f.sei) { continue; }
            let at = rest.iter().position(|a| matches!(a, A::S(_, S::Set(d, x)) if matches!(&**x, E::Row { t, .. } if *t != 0 && *t != NO_TYPE)
                && matches!(&**d, E::Glo { wd, .. } if self.cx.globals.iter().any(|g| g.sei == f.sei && g.bit == wd * 16))));
            let Some(at) = at else { continue };
            let A::S(_, S::Set(_, x)) = rest.remove(at) else { continue };
            let v = self.r.val(&x, 0);
            let u = s.under(v.ty);
            let whole = if u != 0 && s.tag(u) == tc::RECORD && s.st.rec_linked(u) { s.st.rec_link_type(u) } else { v.ty };
            inits.insert(f.sei, format!(" ← {}{}", if v.s.starts_with('[') { s.type_text(whole) } else { String::new() }, v.s));
        }
        // a module's own code can't RETURN: it goes to its end
        if matches!(rest.last(), Some(A::Ret(..))) { rest.pop(); }
        if tree::no_returns(&mut rest, p.b.len()) { rest = vec![A::Block(p.b.len(), rest, vec![])]; }
        let rest = &rest[..];
        let mut out = vec![];
        out.extend(s.group(tmps(&outside(rest)).keys().filter(|id| !self.r.placed_tmp(**id)).map(|&id| (self.r.tmp(id), self.r.tmp_decl(id))).collect()).into_iter().map(|d| format!("  {d};")));
        out.extend(self.r.block(rest, 1, true));
        let bad = self.r.trouble.borrow().clone();
        if !bad.is_empty() { bail!("{}", bad.join("; ")) }
        Ok((out, inits, with))
    }

    fn constant(&self, id: SEIndex, name: &str, public: &str) -> Vec<String> {
        let s = self.s;
        let st = s.st;
        let t = st.id_type(id);
        let tt = s.type_text(t);
        if s.tag(t) == tc::TRANSFER {
            return match s.mode(t) {
                xm::SIGNAL | xm::ERROR if !st.id_extended(id) => vec![format!("  {name}: {public}{tt} = CODE;")],
                xm::PROC if !st.id_extended(id) => vec![format!("  -- {name}: {tt} (INLINE: its calls are expanded where they are)")],
                _ if st.id_extended(id) && st.find_extension(id).0 == ext_type::VALUE => match s.tree_text(st.find_extension(id).1, t, 0) { Some(x) if !x.is_empty() => vec![format!("  {name}: {public}{tt} = {x};")], _ => vec![format!("  -- {name}: {tt} (INLINE: its calls are expanded where they are)")] },
                _ => vec![format!("  -- {name}: {tt} (INLINE: its calls are expanded where they are)")],
            };
        }
        if s.tag(t) == tc::DEFINITION { return vec![]; }
        self.r.naming.set(false);
        let val = if let Some(w) = s.const_lit(id) { self.r.const_words(t, &w).or_else(|| self.r.raw_const(t, &w)) } else if st.id_extended(id) {
            let (k, x) = st.find_extension(id);
            if k == ext_type::VALUE { s.tree_text(x, t, 0).filter(|x| !x.is_empty()) } else { None }
        } else if s.words(t) == 1 { Some(self.r.const_words(t, &[st.id_value(id) as u16]).unwrap_or_else(|| s.const_text(t, st.id_value(id) as u16))) } else { None };
        self.r.naming.set(true);
        match val { Some(v) => vec![format!("  {name}: {public}{tt} = {v};")], None => vec![format!("  -- {name}: {tt} (its value is not in the symbols)")] }
    }
}

/// A line without the LOOPHOLEs to numbers, words and procedures, which say
/// nothing where no type is known.
fn uncast(l: &str) -> String {
    const NAME: &str = "LOOPHOLE[";
    let mut l = l.to_string();
    let mut from = 0;
    while let Some(k) = l[from..].find(NAME) {
        let a = from + k;
        let i = a + NAME.len();
        from = i;
        // to the bracket that closes it, and its last comma
        let (mut d, mut comma, mut end, mut open) = (0, None, None, false);
        let b = l.as_bytes();
        let mut j = i;
        while j < b.len() {
            match b[j] {
                b'"' => { j += 1; while j < b.len() && b[j] != b'"' { j += 1; } }
                b'\'' => j += 1,
                b'[' | b'(' | b'{' => d += 1,
                b']' if d == 0 => { end = Some(j); break; }
                b']' | b')' | b'}' => d -= 1,
                b',' if d == 0 => comma = Some(j),
                b' ' if d == 0 && comma.is_none() => open = true,
                _ => {}
            }
            j += 1;
        }
        let (Some(c), Some(e)) = (comma, end) else { continue };
        let t = l[c + 1..e].trim();
        if !matches!(t, "CARDINAL" | "UNSPECIFIED" | "LONG CARDINAL" | "LONG UNSPECIFIED") && !t.starts_with("PROCEDURE") { continue; }
        let alone = matches!(b.get(e + 1), None | Some(b']' | b',' | b';' | b')')) && (a == 0 || matches!(b[a - 1], b'[' | b'(') || l[..a].ends_with(", ") || l[..a].ends_with("← "));
        let x = &l[i..c];
        let x = if open && !alone { format!("({x})") } else { x.to_string() };
        l.replace_range(a..=e, &x);
        from = a;
    }
    l
}

fn words_decl(pre: &str, v: &[(u32, u32, bool)]) -> Vec<String> {
    v.iter().map(|&(wd, n, one)| format!("{pre}{wd}: {}", match n { 1 => "UNSPECIFIED".to_string(), 2 if one => "LONG UNSPECIFIED".into(), n => format!("ARRAY [0..{n}) OF UNSPECIFIED") })).collect()
}

/// Every Leave in statements.
fn leaves(t: &[A], f: &mut dyn FnMut(usize, u32)) {
    for a in t { match a {
        A::Leave(pc, l) => f(*pc, *l),
        A::If(_, a, b) | A::Block(_, a, b) => { leaves(a, f); leaves(b, f); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => leaves(b, f),
        A::Select(_, v, d) => { for a in v { leaves(&a.1, f); } leaves(d, f); }
        _ => {}
    } }
}
/// Leave one level out: a GO TO here when it arrives, else one level less.
fn arrive(t: &mut [A], at: &HashMap<usize, usize>) {
    for a in t { match a {
        A::Leave(pc, 1) => *a = A::Goto(at[pc]),
        A::Leave(_, l) => *l -= 1,
        A::If(_, a, b) | A::Block(_, a, b) => { arrive(a, at); arrive(b, at); }
        A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => arrive(b, at),
        A::Select(_, v, d) => { for a in v { arrive(&mut a.1, at); } arrive(d, at); }
        _ => {}
    } }
}
/// A catch phrase that is written in several places can go to other labels in
/// each: those that differ from the first get a number of their own (its
/// index in the low 16 bits).
fn apart(t: &mut Vec<A>) {
    fn go(t: &mut Vec<A>, seen: &mut HashMap<u32, Vec<Vec<A>>>) {
        let mut on: Vec<(u32, u32)> = vec![];
        for a in t.iter_mut() {
            match a {
                A::Catch(k, b) => {
                    go(b, seen);
                    let had = seen.entry(*k).or_default();
                    let i = had.iter().position(|h| h == b).unwrap_or_else(|| { had.push(b.clone()); had.len() - 1 }) as u32;
                    if i > 0 { on.push((*k, *k | i << 16)); *k |= i << 16; }
                    continue;
                }
                A::If(_, a, b) | A::Block(_, a, b) => { go(a, seen); go(b, seen); }
                A::Enable(k, b) => { go(b, seen); if let Some(A::Catch(c, _)) = b.first() { *k = *c; } }
                A::Loop(_, _, b) | A::Scope(_, b) => go(b, seen),
                A::Select(_, v, d) => { for a in v { go(&mut a.1, seen); } go(d, seen); }
                _ => {}
            }
            for (k, to) in on.drain(..) {
                fn swap(e: &X, k: u32, to: u32) -> X {
                    let y = x(e.map(&mut |e| swap(e, k, to)));
                    match &*y { E::Call(c) if c.catch == Some(k) => x(E::Call(Rc::new(super::ir::Call { catch: Some(to), ..(**c).clone() }))), _ => y }
                }
                // (its own expressions, not those of the statements in it)
                let parts: Vec<Vec<A>> = match a {
                    A::If(_, a, b) | A::Block(_, a, b) => vec![std::mem::take(a), std::mem::take(b)],
                    A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => vec![std::mem::take(b)],
                    A::Select(_, v, d) => v.iter_mut().map(|a| std::mem::take(&mut a.1)).collect::<Vec<_>>().into_iter().chain([std::mem::take(d)]).collect(),
                    _ => vec![],
                };
                *a = tree::map(std::slice::from_ref(a), &mut |e| swap(e, k, to)).remove(0);
                if let A::S(_, S::Wait(_, c)) = a { if *c == Some(k) { *c = Some(to); } }
                let mut parts = parts.into_iter();
                match a {
                    A::If(_, a, b) | A::Block(_, a, b) => { *a = parts.next().unwrap(); *b = parts.next().unwrap(); }
                    A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => *b = parts.next().unwrap(),
                    A::Select(_, v, d) => { for a in v { a.1 = parts.next().unwrap(); } *d = parts.next().unwrap(); }
                    _ => {}
                }
            }
        }
    }
    go(t, &mut HashMap::new());
}
/// The catch phrases in statements.
pub fn collect(t: &[A]) -> HashMap<u32, Vec<A>> {
    fn go(t: &[A], m: &mut HashMap<u32, Vec<A>>) {
        for a in t { match a {
            A::Catch(k, b) => { m.insert(*k, b.clone()); go(b, m); }
            A::If(_, a, b) | A::Block(_, a, b) => { go(a, m); go(b, m); }
            A::Loop(_, _, b) | A::Enable(_, b) | A::Scope(_, b) => go(b, m),
            A::Select(_, v, d) => { for a in v { go(&a.1, m); } go(d, m); }
            _ => {}
        } }
    }
    let mut m = HashMap::new();
    go(t, &mut m);
    m
}

/// Statements without the catch phrases in them.
pub fn outside(t: &[A]) -> Vec<A> {
    t.iter().filter(|a| !matches!(a, A::Catch(..))).map(|a| match a {
        A::If(c, a, b) => A::If(c.clone(), outside(a), outside(b)),
        A::Block(l, a, b) => A::Block(*l, outside(a), outside(b)),
        A::Loop(l, h, b) => A::Loop(*l, h.clone(), outside(b)),
        A::Enable(k, b) => A::Enable(*k, outside(b)),
        A::Scope(k, b) => A::Scope(*k, outside(b)),
        A::Select(e, arms, d) => A::Select(e.clone(), arms.iter().map(|a| (a.0.clone(), outside(&a.1))).collect(), outside(d)),
        a => a.clone(),
    }).collect()
}
/// The temporaries that belong to the blocks with declarations in `t`: those
/// that nothing around them uses, by block.
fn inner_tmps(t: &[A], to: &mut HashMap<usize, Vec<u32>>) {
    fn count(t: &[A]) -> HashMap<u32, u32> { let mut m = HashMap::new(); tree::each(t, &mut |e| e.count(&mut |e| if let E::Tmp { id, .. } = e { *m.entry(*id).or_insert(0) += 1; })); m }
    fn go(t: &[A], all: &HashMap<u32, u32>, to: &mut HashMap<usize, Vec<u32>>, taken: &mut HashSet<u32>) {
        for a in t { match a {
            A::Scope(k, b) => {
                go(b, all, to, taken);
                let mut v: Vec<u32> = count(b).into_iter().filter(|(id, n)| all.get(id) == Some(n) && !taken.contains(id)).map(|k| k.0).collect();
                v.sort();
                taken.extend(v.iter().copied());
                to.insert(*k, v);
            }
            A::If(_, a, b) | A::Block(_, a, b) => { go(a, all, to, taken); go(b, all, to, taken); }
            A::Loop(_, _, b) | A::Enable(_, b) => go(b, all, to, taken),
            A::Select(_, v, d) => { for a in v { go(&a.1, all, to, taken); } go(d, all, to, taken); }
            _ => {}
        } }
    }
    go(t, &count(t), to, &mut HashSet::new());
}

/// The temporaries statements use, in order.
pub fn tmps(t: &[A]) -> BTreeMap<u32, u32> {
    let mut m = BTreeMap::new();
    tree::each(t, &mut |e| e.count(&mut |e| if let E::Tmp { id, n } = e { m.insert(*id, *n); }));
    m
}

/// A variable whose only uses are in one FOR loop that sets it.
fn only_loop(t: &[A], id: SEIndex) -> bool {
    fn go(t: &[A], id: SEIndex, n: &mut u32) {
        for a in t { match a {
            A::Loop(_, h, b) => match h {
                Head::For { v, a: first, .. } | Head::Seq { v, a: first, .. } if matches!(&**v, E::Loc { lvl: 0, v, .. } if *v == id) && !first.any(&mut |e| matches!(e, E::Loc { v, .. } if *v == id)) => *n += uses_var(std::slice::from_ref(a), id),
                _ => go(b, id, n),
            },
            A::If(_, a, b) | A::Block(_, a, b) => { go(a, id, n); go(b, id, n); }
            A::Enable(_, b) | A::Scope(_, b) | A::Catch(_, b) => go(b, id, n),
            A::Select(_, v, d) => { for a in v { go(&a.1, id, n); } go(d, id, n); }
            _ => {}
        } }
    }
    let mut n = 0;
    go(t, id, &mut n);
    // (nothing may assign to it, as FREE does)
    let mut freed = false;
    tree::each(t, &mut |e| freed |= e.any(&mut |e| matches!(e, E::Call(c) if c.to == Callee::Sys(super::place::SYS_FREE) && matches!(&*c.args[1], E::Loc { v, .. } if *v == id))));
    fn set(t: &[A], id: SEIndex) -> bool {
        let is = |d: &X| matches!(&**d, E::Loc { v, .. } if *v == id);
        t.iter().any(|a| tree::has(a, &|a| match a { A::S(_, S::Set(d, _)) => is(d), A::S(_, S::Extract(ds, _)) => ds.iter().any(|d| d.0.as_ref().is_some_and(is)), _ => false }))
    }
    n > 0 && n == uses_var(t, id) && !freed && !set(t, id)
}

/// Names for temporaries, clear of the names in the module; parameters first.
fn names(m: &M, t: &[A], p: &Proc, e: u32) {
    let s = m.s;
    let ps = m.cx.procs.get(&e).and_then(|&i| s.args(s.st.id_type(i), false)).unwrap_or_default();
    let _ = (ps, p);
    let mut k = 1;
    let mut taken: HashSet<String> = s.ids(s.outer_ctx()).into_iter().map(|i| s.id(i)).collect();
    for l in &p.scope.levels { for f in l { taken.insert(f.2.name.clone()); } }
    let mut set = m.cx.tmps.borrow_mut();
    for (id, _) in tmps(t) {
        let Some(x) = set.get_mut(&id) else { continue };
        if m.cx.sym.is_none() && x.name.starts_with("arg") { continue; }
        while taken.contains(&format!("t{k}")) { k += 1; }
        x.name = format!("t{k}");
        k += 1;
    }
}
