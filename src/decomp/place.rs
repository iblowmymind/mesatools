//! What an expression is: its type, and the variable, fields and indices a
//! storage reference goes through.

use super::input::Unit;
use super::ir::*;
use super::sym::*;
use crate::mesac::symtab::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

/// One step from a base to a part of it.
#[derive(Clone, Debug, PartialEq)]
pub enum Sel {
    Field(String),
    /// The record seen as its variant `case` (an id of the union's cases).
    Variant(SEIndex),
    /// Element `i` + `k`.
    Index(Option<X>, i64),
    /// The words of an array descriptor.
    Base,
    Length,
}

#[derive(Clone, Debug)]
pub enum Root {
    Var(SEIndex),
    /// What a pointer expression points to.
    Ptr(X),
    /// `base[relative]`
    Rel(X, X),
    /// The described array of a descriptor.
    Desc(X),
    /// A part of a value (a call's result, say).
    Val(X),
}

#[derive(Clone, Debug)]
pub struct Place { pub root: Root, pub sel: Vec<Sel>, pub ty: Ty }

/// How a variable known by its frame words is declared.
#[derive(Clone, Debug)]
pub struct Tmp { pub ty: Ty, pub n: u32, pub name: String }

pub struct Cx<'a> {
    pub u: &'a Unit,
    pub sym: Option<&'a Sym<'a>>,
    pub tmps: RefCell<HashMap<u32, Tmp>>,
    pub next_tmp: Cell<u32>,
    /// Those that are constants for room in the frame (`s: STRING = [20]`): the room.
    pub rooms: RefCell<HashMap<u32, u32>>,
    /// The first frame word of those that are variables of the frame.
    pub tmp_at: RefCell<HashMap<u32, u32>>,
    /// Where the ENABLEs begin and end.
    pub edges: RefCell<Vec<usize>>,
    /// Entry index to the procedure's id.
    pub procs: BTreeMap<u32, SEIndex>,
    /// Argument and result words of procedures without symbols.
    pub shapes: RefCell<HashMap<u32, (u32, u32)>>,
    /// Argument words of the calls through each link, without symbols.
    pub takes: RefCell<HashMap<u32, u32>>,
    /// The words on the stack at each of those calls.
    pub given: RefCell<HashMap<(u32, usize), u32>>,
    /// Leave out what other calls say about the results of one, where that
    /// makes no sense.
    pub plain: Cell<bool>,
    /// How many words of its results the code after each of these calls uses,
    /// by the link and where it is; and how many are known to come.
    pub used: RefCell<HashMap<(u32, usize), u32>>,
    pub gives: RefCell<HashMap<u32, u32>>,
    /// Which procedures name each one.
    pub namers: RefCell<HashMap<u32, std::collections::BTreeSet<u32>>>,
    /// Those that keep the frame of the procedure that they are in.
    pub linked: RefCell<std::collections::BTreeSet<u32>>,
    /// An ENABLE of the text covers statements that it doesn't in the code
    /// (modules without symbols).
    pub wide: Cell<bool>,
    /// Whether such an ENABLE will do for a procedure with symbols too, which
    /// can't be written without.
    pub lax: Cell<bool>,
    /// Whether the module's code has the instructions of the Dicentra.
    pub dicentra: Cell<bool>,
    /// How many levels out the procedure is from the catch phrase at hand.
    pub depth: Cell<u32>,
    /// Words of the frames around it that a body uses (levels out, word), with
    /// those of its catch phrases and the procedures that it names.
    pub outer: RefCell<HashMap<super::lift::Kind, std::collections::BTreeSet<(u32, u32)>>>,
    /// Entry point number to the signal it is.
    pub signals: BTreeMap<u32, SEIndex>,
    /// Global variables.
    pub globals: Vec<Field>,
    /// Variant known for a pointer or variable, by its text: (name in the
    /// arm, case).
    pub variants: RefCell<Vec<(String, String, SEIndex)>>,
    /// The place looked for is a byte that the code has an index for.
    byte: Cell<bool>,
    /// Machine instructions the text uses as procedures: name to declaration.
    pub ops: RefCell<BTreeMap<String, String>>,
    /// Variables of the current procedure's frame, by level.
    pub frame: RefCell<Vec<Vec<Field>>>,
    /// Stores of a value that the statement before has just stored.
    pub chained: RefCell<HashSet<usize>>,
    /// Stores through pointers that stay on the stack, by pc.
    pub rows: RefCell<HashMap<usize, super::rows::Row>>,
    /// Whether a new object's first values are stored one by one, as they make
    /// no constructor.
    pub apart: Cell<bool>,
    /// How to write the procedure at hand (ways.rs).
    pub way: RefCell<super::ways::Way>,
    /// The places of the last kind of change in it, as they are written; and the procedure.
    pub asked: RefCell<Vec<X>>,
    pub entry: Cell<u32>,
    /// Procedures with a descriptor in a frame: body and word to entry.
    pub nested: RefCell<HashMap<(u32, u32), u32>>,
    /// The type of a catch phrase's signal, while in its arm.
    pub msg: Cell<Ty>,
    /// INLINE procedures of other modules that it calls.
    pub inlines: Vec<super::inl::Inline>,
    /// INLINE procedures that only change a type.
    pub casts: Vec<super::inl::Cast>,
}

fn dyn_ok(v: &[(X, u32)]) -> bool { v.is_empty() }

impl<'a> Cx<'a> {
    /// Whether the procedure's way says to write `at` like this.
    pub fn asks(&self, k: super::ways::Kind, at: &X) -> bool {
        let way = self.way.borrow();
        if way.contains(&(k, 0)) && way.last().is_none_or(|w| w.0 != k) { return true; }
        if !way.iter().any(|w| w.0 == k) { return false; }
        let mut seen = self.asked.borrow_mut();
        let n = seen.iter().position(|x| x == at).unwrap_or_else(|| { seen.push(at.clone()); seen.len() - 1 }) as u16 + 1;
        if way.last().is_some_and(|w| w.0 == k) { self.u.places.borrow_mut().insert(self.entry.get(), seen.len() as u16); }
        way.contains(&(k, 0)) || way.contains(&(k, n))
    }
    pub fn new(u: &'a Unit, sym: Option<&'a Sym<'a>>) -> Cx<'a> {
        let (mut procs, mut signals, mut globals) = (BTreeMap::new(), BTreeMap::new(), vec![]);
        if let Some(s) = sym {
            for b in super::lift::bodies(s) {
                if s.st.bb_kind(b) != body::CALLABLE || s.st.bb_inline(b) || s.st.bb_nesting(b) == body::CATCH { continue; }
                let id = s.st.bb_id(b);
                if id != 0 { procs.insert(s.st.bb_entry_index(b), id); }
            }
            let mut signal = |id: SEIndex| {
                if s.st.id_constant(id) && !s.is_type_id(id) && s.tag(s.st.id_type(id)) == tc::TRANSFER && matches!(s.mode(s.st.id_type(id)), xm::SIGNAL | xm::ERROR) && !s.st.id_extended(id) { signals.insert(s.st.id_value(id) & 0xFF, id); }
            };
            for b in super::lift::bodies(s) { if b != ROOT_BTI { for id in s.ids(s.st.bb_local_ctx(b)) { signal(id); } } }
            for id in s.ids(s.outer_ctx()) { signal(id); }
            globals = s.vars(s.outer_ctx());
            if let Some(b) = super::lift::bodies(s).first() {
                let t = s.st.bb_io_type(*b);
                for o in [false, true] { if let Some(a) = s.args(t, o) { for f in a { let r = s.vars(s.st.id_ctx(f.sei)); for v in r { if !globals.iter().any(|g: &Field| g.sei == v.sei) { globals.push(v); } } } } }
            }
        }
        Cx { u, sym, tmps: Default::default(), next_tmp: Cell::new(1), rooms: Default::default(), tmp_at: Default::default(), edges: Default::default(), procs, shapes: Default::default(), takes: Default::default(), given: Default::default(), plain: Cell::new(false), used: Default::default(), gives: Default::default(), outer: Default::default(), namers: Default::default(), linked: Default::default(), wide: Cell::new(false), lax: Cell::new(false), dicentra: Cell::new(false), depth: Default::default(), nested: Default::default(), signals, globals, variants: Default::default(), byte: Default::default(), ops: Default::default(), frame: Default::default(), chained: Default::default(), rows: Default::default(), apart: Cell::new(false), way: Default::default(), asked: Default::default(), entry: Cell::new(0), msg: Cell::new(0), inlines: vec![], casts: vec![] }
    }
    /// The procedure that nested procedure `e` is in, without symbols: the
    /// one that makes its descriptor.
    pub fn parent(&self, e: u32) -> Option<u32> {
        if !self.linked.borrow().contains(&e) { return None; }
        self.namers.borrow().get(&e)?.iter().copied().find(|&p| p != e)
    }
    /// How many frames there are around the body at hand, without symbols.
    pub fn around(&self) -> u32 {
        let (mut n, mut e) = (self.depth.get(), self.entry.get());
        while let Some(p) = self.parent(e) { n += 1; e = p; if n > 20 { break; } }
        n
    }
    pub fn new_tmp(&self, n: u32, ty: Ty) -> X {
        let id = self.next_tmp.get();
        self.next_tmp.set(id + 1);
        self.tmps.borrow_mut().insert(id, Tmp { ty, n, name: String::new() });
        x(E::Tmp { id, n })
    }
    pub fn tmp_ty(&self, id: u32) -> Ty { self.tmps.borrow().get(&id).map_or(0, |t| t.ty) }
    fn s(&self) -> Option<&'a Sym<'a>> { self.sym }

    /// The type of the procedure a call goes to.
    pub fn callee_type(&self, c: &Callee) -> Ty {
        let Some(s) = self.s() else { return 0 };
        match c {
            Callee::Entry(e) => self.procs.get(e).map_or(0, |&id| s.st.id_type(id)),
            Callee::Link(n) => s.link_id(*n as usize).map_or(0, |id| s.st.id_type(id)),
            Callee::Value(v) => {
                let t = self.ty(v);
                // (which variant it is in isn't known yet while the code is read)
                let vague = self.variants.borrow().is_empty() && self.place(v, 0).is_some_and(|p| p.sel.iter().any(|x| matches!(x, Sel::Variant(_))));
                match self.alone(t) { Some(_) if vague => 0, Some(f) => f.ty, None => t }
            }
            Callee::Own(id) => s.st.id_type(*id),
            Callee::Sys(_) | Callee::Inline(_) => 0,
        }
    }
    /// The procedure that is all there is in a record.
    pub fn alone(&self, t: Ty) -> Option<Field> {
        let s = self.s()?;
        if s.tag(t) != tc::RECORD { return None; }
        match &s.fields(t)[..] { [f] if s.tag(f.ty) == tc::TRANSFER && !f.name.is_empty() => Some(f.clone()), _ => None }
    }

    /// The type of a value (0 when unknown).
    pub fn ty(&self, e: &E) -> Ty {
        let Some(s) = self.s() else { return 0 };
        match e {
            E::K(_) | E::KK(_) | E::Cat(_) | E::All(..) | E::Fill(..) | E::CodeAddr(_) | E::Code { .. } | E::MsgPtr => 0,
            E::Loc { .. } | E::Glo { .. } | E::Mem { .. } | E::Bits { .. } | E::Byte { .. } | E::Elem { .. } => self.place(e, 0).map_or(0, |p| p.ty),
            E::Lp(a) if matches!(&**a, E::Str { .. } | E::Room(_)) => s.long_string,
            E::LA { .. } | E::GA { .. } | E::Lp(_) => 0,
            E::Row { t, .. } => if *t == NO_TYPE { 0 } else { *t },
            E::Lint(_) => 0,
            E::Str { .. } | E::Room(_) => T_STRING,
            E::Link(n) => s.link_id(*n as usize).map_or(0, |i| s.st.id_type(i)),
            E::PDesc(e) => self.procs.get(e).map_or(0, |&i| s.st.id_type(i)),
            E::SDesc(e) => self.signals.get(e).map_or(0, |&i| s.st.id_type(i)),
            E::Sem(a) => s.range_root(self.ty(a)),
            E::Neg(a) => self.ty(a),
            E::Not(_) | E::AndIf(..) | E::OrIf(..) => T_BOOL,
            E::Bin { op, .. } if op.is_rel() => T_BOOL,
            E::Bin { op, num, w, a, b } => {
                if *num == Num::Real { return T_REAL; }
                let (p, q) = (self.ty(a), self.ty(b));
                match op {
                    Op::Add | Op::Sub => {
                        if s.referent(p).is_some() { return if *op == Op::Sub && s.referent(q).is_some() { 0 } else { p }; }
                        if s.referent(q).is_some() { return q; }
                        if s.is_char(p) { return if *op == Op::Sub && s.is_char(q) { T_INT } else { T_CHAR }; }
                        if s.is_char(q) { return T_CHAR; }
                        self.num_ty(p, q, a, b, *w)
                    }
                    Op::Mul | Op::Div | Op::Mod => self.num_ty(p, q, a, b, *w),
                    Op::Xor if *w == 1 && s.is_bool(p) && matches!(&**b, E::K(1)) => T_BOOL,
                    _ => if *w == 1 { T_UNSPEC } else { 0 },
                }
            }
            E::MulL(..) => 0,
            E::LDiv { .. } => T_CARD,
            E::Sub { e: v, off, n } => self.place(e, 0).map_or_else(|| { let _ = (v, off, n); 0 }, |p| p.ty),
            E::Call(c) => self.result_ty(c),
            E::Tmp { id, .. } => self.tmp_ty(*id),
            E::Cond { a, b, .. } if matches!((&**a, &**b), (E::K(0), E::K(1)) | (E::K(1), E::K(0))) => super::sym::T_BOOL,
            E::Cond { a, b, .. } => { let t = if is_error(a) { 0 } else { self.ty(a) }; if t != 0 { t } else { self.ty(b) } }
            E::Case { arms, other, .. } => arms.iter().map(|a| self.ty(&a.1)).find(|&t| t != 0).unwrap_or_else(|| self.ty(other)),
            E::Set(d, _) => self.ty(d),
            E::Inst { code, n, .. } => match (code.first(), n) {
                (Some(0o370), 2) if (0o100..0o104).contains(&code[1]) || code[1] == 0o106 || code[1] == 0o116 || code[1] == 0o112 || code[1] == 0o117 => T_REAL,
                (Some(0o370), 1) if code[1] == 3 || code[1] == 0o50 || code[1] == 0o51 => T_BOOL,
                (_, 1) => T_UNSPEC,
                _ => 0,
            },
        }
    }
    /// The type of `a op b`: INTEGER if an operand may be negative.
    fn num_ty(&self, p: Ty, q: Ty, a: &E, b: &E, w: u32) -> Ty {
        let s = self.s().unwrap();
        if w == 2 {
            for (t, _) in [(p, a), (q, b)] { if t != 0 && s.is_num(t) && s.words(t) == 2 { return t; } }
            return 0;
        }
        if p != 0 && s.is_num(p) && s.is_signed(p) { return T_INT; }
        if q != 0 && s.is_num(q) && s.is_signed(q) { return T_INT; }
        if p != 0 && s.is_num(p) { return if s.is_nat(p) && (s.is_nat(q) || matches!(b, E::K(_))) { T_INT } else { T_CARD }; }
        if q != 0 && s.is_num(q) { return if matches!(a, E::K(_)) && s.is_nat(q) { T_INT } else { T_CARD }; }
        T_UNSPEC
    }
    /// What `NARROW[p]` points to, and the type of such a pointer (0 if the
    /// module has none).
    pub fn narrowed(&self, c: &Call) -> Option<(SEIndex, Ty)> {
        let (s, [p, tag, at, size]) = (self.s()?, &c.args[..]) else { return None };
        let (E::K(tag), E::K(at), E::K(size)) = (&**tag, &**at, &**size) else { return None };
        let (r, _) = s.referent(self.ty(p))?;
        let un = s.union_of(r)?;
        let t = s.st.union_tag_sei(un);
        let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(t));
        if a.wd * 16 + a.bd != *at as u32 || s.st.id_info(t) != *size as u32 { return None; }
        let v = s.case_for(un, *tag as u32)?;
        Some((v, s.pointer_to(v, p.words() == 2)))
    }
    pub fn result_ty(&self, c: &Call) -> Ty {
        let Some(s) = self.s() else { return 0 };
        match &c.to {
            Callee::Inline(k) => self.inlines.get(*k as usize).filter(|i| i.results.len() == 1).map_or(0, |i| i.results[0].ty),
            Callee::Sys(k) => match *k {
                0o41 | 0o40 => c.args.last().map_or(0, |d| self.one_result(self.ty(d))),
                SYS_NEW => c.args.get(2).map_or(0, |_| 0),
                SYS_NARROW => self.narrowed(c).map_or(0, |n| if n.1 != 0 { n.1 } else { self.ty(&c.args[0]) }),
                _ => 0,
            },
            Callee::Value(v) if matches!(&**v, E::Call(j) if j.to == Callee::Sys(0o53)) => {
                if let E::Call(j) = &**v { j.args.first().map_or(0, |p| self.one_result(self.ty(p))) } else { 0 }
            }
            to => { let t = self.callee_type(to); let _ = s; self.one_result(t) }
        }
    }
    /// Numbers of offset subranges in arithmetic, as what they stand for.
    pub fn un(&self, e: &X) -> X {
        match &**e {
            E::K(_) | E::KK(_) | E::Sem(_) => return e.clone(),
            E::Bin { op, num, w, a, b } if *num != Num::Real && *w <= 2 => return lin(*op, *num, *w, self.un(a), self.un(b)),
            E::MulL(a, b) => return x(E::MulL(self.un(a), self.un(b))),
            E::Neg(a) => return x(E::Neg(self.un(a))),
            E::Lint(a) => return x(E::Lint(self.un(a))),
            E::Cat(v) if v.len() == 2 && matches!(&*v[1], E::K(0)) => return x(E::Cat(vec![self.un(&v[0]), v[1].clone()])),
            _ => {}
        }
        if e.words() != 1 { return e.clone(); }
        match self.s().map_or(0, |s| s.origin(self.ty(e))) { 0 => e.clone(), o => x(E::Bin { op: Op::Add, num: Num::Any, w: 1, a: x(E::Sem(e.clone())), b: x(E::K(o.wrapping_neg())) }) }
    }
    /// Whether arithmetic in `e` takes a number of an offset subrange as it is.
    pub fn off(&self, e: &E) -> bool {
        let Some(s) = self.s() else { return false };
        let leaf = |a: &X| match &**a { E::Bin { .. } | E::MulL(..) | E::Neg(_) | E::Lint(_) | E::Cat(_) => self.off(a), E::K(_) | E::Sem(_) => false, a => a.words() == 1 && s.origin(self.ty(a)) != 0 };
        match e {
            E::Bin { num, w, a, b, .. } => *num != Num::Real && *w <= 2 && (leaf(a) || leaf(b)),
            E::MulL(a, b) => leaf(a) || leaf(b),
            E::Neg(a) | E::Lint(a) => leaf(a),
            E::Cat(v) => v.len() == 2 && matches!(&*v[1], E::K(0)) && leaf(&v[0]),
            _ => false,
        }
    }

    fn one_result(&self, t: Ty) -> Ty {
        let s = self.s().unwrap();
        match s.args(t, true) { Some(v) if v.len() == 1 => v[0].ty, _ => { let u = s.under(t); if u != 0 && s.st.cons_tag(u) == tc::TRANSFER { s.st.xfer_type_out(u) } else { 0 } } }
    }

    // ------------------------------------------------------ places

    /// The terms of an address: constant, scaled indices, and the rest.
    pub fn terms(&self, p: &X, scale: u32, k: &mut i64, out: &mut Vec<(X, u32)>) {
        match &**p {
            E::K(v) => *k += (*v as i16 as i64) * scale as i64,
            E::KK(v) => *k += (*v as i32 as i64) * scale as i64,
            E::Bin { op: Op::Add, a, b, num, .. } if *num != Num::Real => { self.terms(a, scale, k, out); self.terms(b, scale, k, out); }
            E::Bin { op: Op::Sub, a, b, .. } if matches!(&**b, E::K(_)) => { self.terms(a, scale, k, out); if let E::K(v) = &**b { *k -= (*v as i16 as i64) * scale as i64; } }
            E::Bin { op: Op::Mul, a, b, .. } if matches!(&**b, E::K(v) if *v < 4096) => { if let E::K(v) = &**b { self.terms(a, scale * *v as u32, k, out); } }
            E::Bin { op: Op::Shift, a, b, .. } if matches!(&**b, E::K(v) if *v < 12) => { if let E::K(v) = &**b { self.terms(a, scale << *v, k, out); } }
            E::MulL(a, b) if matches!(&**b, E::K(v) if *v < 4096) => { if let E::K(v) = &**b { self.terms(a, scale * *v as u32, k, out); } }
            E::Lp(q) if scale == 1 && matches!(&**q, E::Bin { op: Op::Add, .. } | E::LA { .. } | E::GA { .. }) => self.terms(q, scale, k, out),
            E::Cat(v) if v.len() == 2 && v[0].words() == 1 && matches!(&*v[1], E::K(0)) => { let q = &v[0]; if self.s().is_some_and(|s| s.is_rel(self.ty(q))) || scale > 1 { out.push((q.clone(), scale)) } else { out.push((p.clone(), scale)) } }
            _ => out.push((p.clone(), scale)),
        }
    }

    /// The bits that `d`, the operand of RLFS or WLFS, says are wanted from `p`,
    /// as an element of a packed array.
    pub fn elem(&self, p: &X, d: &X) -> Option<E> {
        let (mut k, mut ts) = (0, vec![]);
        self.terms(d, 1, &mut k, &mut ts);
        let [(i, sc)] = &ts[..] else { return None };
        if k < 0 || sc % 16 != 0 { return None; }
        let (by, at, size) = (sc / 16, k as u32 / 16, k as u32 % 16 + 1);
        if at % by + size > by { return None; }
        // `p + i / n`, and there element `i MOD n`
        let per = 16 / by.clamp(1, 16);
        if let (E::Bin { op: r @ (Op::And | Op::Mod), a: i, b: m, .. }, E::Bin { op: Op::Add, w: 2, a: p, b: q, .. }) = (&**i, &**p) {
            let q = match &**q { E::Cat(v) if v.len() == 2 && matches!(&*v[1], E::K(0)) => &v[0], E::Lp(q) | E::Lint(q) => q, _ => q };
            let same = match &**q {
                E::Bin { op: Op::Div, a: j, b, .. } => i == j && matches!(&**b, E::K(n) if *n as u32 == per),
                E::Bin { op: Op::Shift, a: j, b, .. } => i == j && matches!(&**b, E::K(n) if (*n as i16) < 0 && 1 << -(*n as i16) == per as i32),
                _ => false,
            };
            if same && matches!(&**m, E::K(n) if *n as u32 + (*r == Op::And) as u32 == per) {
                let e = E::Elem { p: p.clone(), i: i.clone(), by, at, size, wide: true };
                // (what a made-up variable stands for can still come in)
                if matches!(&**i, E::Tmp { .. }) || self.place(&e, 0).is_some() { return Some(e); }
            }
        }
        Some(E::Elem { p: p.clone(), i: i.clone(), by, at, size, wide: false }).filter(|e| self.place(e, 0).is_some())
    }
    /// The path to the storage `e` names.  `want` helps choose between a
    /// record and its only field.
    pub fn place(&self, e: &E, want: Ty) -> Option<Place> {
        let s = self.s()?;
        let (e, bpos, bsize) = match e { E::Bits { e, pos, size } => (&**e, *pos, Some(*size)), e => (e, 0, None) };
        let bits = |n: u32| bsize.unwrap_or(n * 16);
        match e {
            E::Loc { v, wd, n, lvl } => {
                let id = if *v != 0 { *v } else { return None };
                let _ = lvl;
                self.var_place(id, *wd as i64 * 16 + bpos as i64, bits(*n), &[], want)
            }
            E::Glo { wd, n } => {
                let at = *wd as i64 * 16 + bpos as i64;
                let g = self.globals.iter().find(|g| (g.bit as i64) <= at && at + (bits(*n) as i64) <= (g.bit + g.bits.max(1)) as i64)?;
                self.var_place(g.sei, at, bits(*n), &[], want)
            }
            E::Mem { p, off, n } => self.mem_place(p, *off as i64 * 16 + bpos as i64, bits(*n), vec![], want),
            E::Byte { p, i, off } => {
                let mut k = *off as i64 * 8;
                let d = self.byte_index(i, &mut k);
                self.byte.set(true);
                let r = self.mem_place(p, k, 8, d, want);
                self.byte.set(false);
                r
            }
            E::Elem { p, i, by, at, size, .. } => {
                let (mut k, mut ts) = (0, vec![]);
                self.terms(i, 1, &mut k, &mut ts);
                let (i, k) = if let ([(j, 1)], true) = (&ts[..], k != 0) { (j, k) } else { (i, 0) };
                self.mem_place(p, *at as i64 + k * *by as i64, *size, vec![(i.clone(), *by)], want)
            }
            E::Sub { e: v, off, n } => {
                let t = self.ty(v);
                if t == 0 { return None; }
                let c = self.inside(t, *off as i64 * 16 + bpos as i64, bits(*n), &[], want)?;
                Some(Place { root: Root::Val(v.clone()), sel: c.0, ty: c.1 })
            }
            E::Tmp { .. } | E::Call(_) => {
                let t = self.ty(e);
                let c = self.inside(t, bpos as i64, bits(e.words()), &[], want)?;
                Some(Place { root: Root::Val(Rc::new(e.clone())), sel: c.0, ty: c.1 })
            }
            _ => None,
        }
        .filter(|p| s.under(p.ty) != 0)
    }
    fn byte_index(&self, i: &X, k: &mut i64) -> Vec<(X, u32)> {
        match &**i {
            E::K(v) => { *k += *v as i64 * 8; vec![] }
            E::Bin { op: Op::Add, a, b, .. } if matches!(&**b, E::K(_)) => { if let E::K(v) = &**b { *k += *v as i16 as i64 * 8; } vec![(a.clone(), 8)] }
            _ => vec![(i.clone(), 8)],
        }
    }

    fn var_place(&self, id: SEIndex, at: i64, bits: u32, d: &[(X, u32)], want: Ty) -> Option<Place> {
        let s = self.s()?;
        let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(id));
        let start = (a.wd * 16 + a.bd) as i64;
        let t = s.st.id_type(id);
        let vb = s.st.id_info(id);
        // a value narrower than a word sits at the right of its variable
        let c = if d.is_empty() && at == start && bits == 16 && vb <= 16 { (vec![], t) } else { self.inside_var(t, at - start, bits, vb, d, want)? };
        Some(Place { root: Root::Var(id), sel: c.0, ty: c.1 })
    }
    fn inside_var(&self, t: Ty, at: i64, bits: u32, vb: u32, d: &[(X, u32)], want: Ty) -> Option<(Vec<Sel>, Ty)> {
        let s = self.s()?;
        let tb = s.bits(t);
        let at = if vb == 16 && tb < 16 && bits < 16 { at - (16 - tb) as i64 } else { at };
        self.inside(t, at, bits, d, want)
    }

    fn mem_place(&self, p: &X, at: i64, bits: u32, extra: Vec<(X, u32)>, want: Ty) -> Option<Place> {
        let s = self.s()?;
        // (a long copy to or from what is short: `r ← p^`)
        let p = match &**p { E::Lp(q) if bits > 32 && s.referent(s.bare(self.ty(q))).is_some() => q, _ => p };
        let (mut k, mut ts) = (0i64, vec![]);
        self.terms(p, 1, &mut k, &mut ts);
        let at = at + k * 16;
        // choose the term that is the base
        let mut order: Vec<usize> = (0..ts.len()).filter(|&i| ts[i].1 == 1).collect();
        order.sort_by_key(|&i| match &*ts[i].0 { E::LA { .. } | E::GA { .. } => 0, _ => 1 });
        for bi in order {
            let (b, _) = &ts[bi];
            let mut d: Vec<(X, u32)> = ts.iter().enumerate().filter(|(i, _)| *i != bi).map(|(_, (e, sc))| (e.clone(), sc * 16)).collect();
            d.extend(extra.iter().cloned());
            match &**b {
                E::LA { lvl, wd, v } => {
                    let at = at + *wd as i64 * 16;
                    if *v != 0 { if let Some(p) = self.var_place(*v, at, bits, &d, want) { return Some(p); } }
                    let fs = self.frame.borrow().get(*lvl as usize).cloned().unwrap_or_default();
                    for f in fs { if let Some(p) = self.var_place(f.sei, at, bits, &d, want) { return Some(p); } }
                    continue;
                }
                E::GA { wd, .. } => {
                    let at = at + *wd as i64 * 16;
                    let mut all: Vec<&super::sym::Field> = self.globals.iter().collect();
                    // (`a[i][j - 1]` can be in the variable before)
                    if d.len() > 1 { all.sort_by_key(|g| (g.bit as i64 - at).abs()); }
                    for near in if d.len() > 1 { vec![false] } else { vec![true, false] } {
                        for g in all.iter() {
                            if d.len() < 2 && near != ((g.bit as i64) <= at && at < (g.bit + g.bits.max(1)) as i64) { continue; }
                            if let Some(p) = self.var_place(g.sei, at, bits, &d, want) { return Some(p); }
                        }
                    }
                    continue;
                }
                E::Link(n) => {
                    let id = s.link_id(*n as usize)?;
                    let t = super::render::var_type(s, id);
                    // (what is in a variable that holds a procedure)
                    if s.tag(t) == tc::TRANSFER { if d.is_empty() && at == 0 && bits == s.words(t) * 16 { return Some(Place { root: Root::Var(id), sel: vec![], ty: t }); } continue; }
                    let c = if d.is_empty() && at == 0 && bits == 16 && s.bits(t) <= 16 { (vec![], t) } else { self.inside(t, at, bits, &d, want)? };
                    return Some(Place { root: Root::Var(id), sel: c.0, ty: c.1 });
                }
                _ => {}
            }
            let t = s.bare(self.ty(b));
            if t == 0 { continue; }
            if let Some((r, _)) = s.referent(t) {
                // base[relative]
                if let Some(ri) = d.iter().position(|(e, sc)| *sc == 16 && s.is_rel(self.ty(e))) {
                    let (re, _) = d.remove(ri);
                    let ot = s.range_root(s.st.rel_offset_type(s.range_root(self.ty(&re))));
                    if let Some((r, _)) = s.referent(ot) {
                        if let Some(c) = self.inside_ptr(r, at, bits, &d, want) { return Some(Place { root: Root::Rel(b.clone(), re), sel: c.0, ty: c.1 }); }
                    }
                    continue;
                }
                if let Some(c) = self.inside_ptr(r, at, bits, &d, want) { return Some(Place { root: Root::Ptr(b.clone()), sel: c.0, ty: c.1 }); }
            } else if s.tag(t) == tc::ANY { continue; }
            // a descriptor's base word(s): `d[i]`
            if let Some(pl) = self.place(b, 0) {
                if pl.sel.last() == Some(&Sel::Base) {
                    let dty = self.desc_of(&pl)?;
                    if let Some(c) = self.inside(dty, at, bits, &d, want) {
                        let mut q = pl.clone();
                        q.sel.pop();
                        return Some(Place { root: Root::Desc(Rc::new(self.place_expr(&q, b))), sel: c.0, ty: c.1 });
                    }
                }
            }
        }
        None
    }
    fn inside_ptr(&self, r: Ty, at: i64, bits: u32, d: &[(X, u32)], want: Ty) -> Option<(Vec<Sel>, Ty)> {
        let s = self.s()?;
        if d.is_empty() && at == 0 && bits == 16 && !self.ends_open(r) && s.bits(r) <= 16 && s.words(r) == 1 && !(want != 0 && s.tag(r) == tc::RECORD && s.assignable(want, self.only_field(r))) { return Some((vec![], r)); }
        // a value narrower than a word sits at the right of it
        let tb = s.bits(r);
        let at = if d.is_empty() && bits < 16 && tb < 16 && tb > 0 && s.words(r) == 1 && !self.ends_open(r) { at - (16 - tb) as i64 } else { at };
        self.inside(r, at, bits, d, want)
    }
    /// A record that ends in a sequence: it is never moved as a whole.
    fn ends_open(&self, r: Ty) -> bool { self.s().is_some_and(|s| s.tag(r) == tc::RECORD && !s.is_string_body(r) && s.fields(r).last().is_some_and(|f| s.tag(f.ty) == tc::SEQUENCE)) }
    fn only_field(&self, r: Ty) -> Ty { let f = self.s().map(|s| s.fields(r)).unwrap_or_default(); if f.len() == 1 { f[0].ty } else { 0 } }
    /// The array a descriptor place describes.
    fn desc_of(&self, p: &Place) -> Option<Ty> { let s = self.s()?; s.descriptor(p.ty).map(|(a, _)| a).or_else(|| { let r = s.referent(p.ty)?; Some(r.0) }) }
    /// The descriptor whose base word(s) `b` is, as a value.
    fn place_expr(&self, _p: &Place, b: &X) -> E {
        match &**b {
            E::Loc { lvl, wd, n, v } => E::Loc { lvl: *lvl, wd: *wd, n: n + 1, v: *v },
            E::Glo { wd, n } => E::Glo { wd: *wd, n: n + 1 },
            E::Mem { p, off, n } => E::Mem { p: p.clone(), off: *off, n: n + 1 },
            E::Sub { e, off, n } => sub_e(e.clone(), *off, n + 1),
            e => e.clone(),
        }
    }

    /// Whether the last array on the way `sel` into a `t` is a packed one.
    fn packed(&self, t: Ty, sel: &[Sel]) -> bool {
        let Some(s) = self.s() else { return false };
        let (mut t, mut p) = (t, false);
        for k in sel {
            t = match k {
                Sel::Field(n) => match s.fields(t).into_iter().find(|f| f.name == *n) { Some(f) => f.ty, None => return false },
                Sel::Variant(c) => *c,
                Sel::Index(..) => {
                    let u = s.under(t);
                    if u == 0 { return false; }
                    match s.st.cons_tag(u) {
                        tc::ARRAY => { p = s.st.arr_packed(u); s.st.arr_component_type(u) }
                        tc::SEQUENCE => { p = s.st.seq_packed(u); s.st.seq_component_type(u) }
                        _ => return false,
                    }
                }
                _ => return false,
            };
        }
        p
    }

    /// The part of a `t` that is `bits` bits at bit `at`, with scaled indices.
    pub fn inside(&self, t: Ty, at: i64, bits: u32, d: &[(X, u32)], want: Ty) -> Option<(Vec<Sel>, Ty)> {
        let mut all = Vec::new();
        self.find(t, at, bits, d, &mut vec![], &mut all, 0);
        let s = self.s()?;
        // the variant that the arm of a SELECT around it is for
        let known = |c: &(Vec<Sel>, Ty)| c.0.iter().filter(|k| matches!(k, Sel::Variant(c) if self.variants.borrow().iter().any(|v| v.2 == *c))).count();
        let most = all.iter().map(known).max().unwrap_or(0);
        if most > 0 { all.retain(|c| known(c) == most); }
        // a field, where the code for an element of a packed array would be
        // `LI k; RS`, with k from the array's start
        if d.is_empty() && all.len() > 1 {
            let not = |c: &(Vec<Sel>, Ty)| matches!(c.0.last(), Some(Sel::Index(None, k)) if !(self.byte.get() && *k < 2)) && self.packed(t, &c.0);
            if !all.iter().all(not) { all.retain(|c| !not(c)); }
        }
        if want != 0 {
            if let Some(i) = all.iter().position(|c| c.1 == want || s.same(c.1, want)) { return Some(all.swap_remove(i)); }
            if let Some(i) = all.iter().position(|c| s.assignable(want, c.1)) { return Some(all.swap_remove(i)); }
        }
        if all.is_empty() { None } else { Some(all.swap_remove(0)) }
    }

    fn find(&self, t: Ty, at: i64, bits: u32, d: &[(X, u32)], path: &mut Vec<Sel>, out: &mut Vec<(Vec<Sel>, Ty)>, depth: u32) {
        let Some(s) = self.s() else { return };
        let u = s.under(t);
        if u == 0 || depth > 12 || out.len() > 24 { return; }
        let size = s.bits(t);
        if dyn_ok(d) {
            if at == 0 && !self.ends_open(t) && (bits == size || bits % 16 == 0 && size % 16 != 0 && bits == s.words(t) * 16) { out.push((path.clone(), t)); }
            // a small record in a whole word is at the word's right
        }
        match s.st.cons_tag(u) {
            tc::RECORD => {
                if s.is_string_body(u) && !d.is_empty() || s.is_string_body(u) && at >= 32 {
                    let i = (at - 32).div_euclid(8);
                    if bits != 8 || d.len() > 1 || d.first().is_some_and(|x| x.1 != 8) { return; }
                    path.push(Sel::Index(d.first().map(|x| x.0.clone()), i));
                    out.push((path.clone(), T_CHAR));
                    path.pop();
                    return;
                }
                let fs = s.fields(t);
                // the first field of less than a word is taken with the unused bits before it
                if let (true, true, Some(f)) = (at < 0 && at >= size as i64 - 16, dyn_ok(d), fs.first()) {
                    if f.bit == 0 && at + bits as i64 == f.bits as i64 { return self.find(t, 0, f.bits, d, path, out, depth); }
                }
                for (near, turn) in [(true, false), (true, true), (false, false)] {
                    if (!near || turn) && (dyn_ok(d) || !out.is_empty()) { break; }
                    for f in &fs {
                        // (`a[i]` of an array whose first index isn't 0, and i counts)
                        if turn {
                            if s.tag(f.ty) != tc::ARRAY || f.name.is_empty() { continue; }
                            let a = s.under(f.ty);
                            let by = s.st.bits_per_element(s.st.arr_component_type(a), s.st.arr_packed(a)) as i64;
                            let at = at + s.origin(s.st.arr_index_type(a)) as i16 as i64 * by;
                            if !d.iter().any(|d| d.1 as i64 == by) || at < f.bit as i64 || at >= (f.bit + f.bits) as i64 { continue; }
                            path.push(Sel::Field(f.name.clone()));
                            self.find(f.ty, at - s.origin(s.st.arr_index_type(a)) as i16 as i64 * by - f.bit as i64, bits, d, path, out, depth + 1);
                            path.pop();
                            continue;
                        }
                        let (lo, hi) = (f.bit as i64, (f.bit + f.bits) as i64);
                        let open = matches!(s.tag(f.ty), tc::UNION | tc::SEQUENCE) || f.bits == 0;
                        let within = if dyn_ok(d) { lo <= at && (at + bits as i64 <= hi || open) } else { lo <= at && (at < hi || open) };
                        if within != near { continue; }
                        if !near && at + 16 * 64 < lo || !near && at > hi { continue; }
                        if s.tag(f.ty) == tc::UNION { self.find_union(s.under(f.ty), lo, at, bits, d, path, out, depth); continue; }
                        if s.tag(f.ty) == tc::SEQUENCE {
                            let q = s.under(f.ty);
                            let tag = s.st.seq_tag_sei(q);
                            if s.st.seq_controlled(q) && dyn_ok(d) {
                                let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                                let b = (a.wd * 16 + a.bd) as i64;
                                if b == at && s.st.id_info(tag) == bits { path.push(Sel::Field(s.id(tag))); out.push((path.clone(), s.st.id_type(tag))); path.pop(); continue; }
                            }
                            // elements start at the word after the tag, or at the field
                            let start = if s.st.seq_controlled(q) { let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag)); ((a.wd * 16 + a.bd + s.st.id_info(tag)) as i64 + 15) / 16 * 16 } else { lo };
                            path.push(Sel::Field(f.name.clone()));
                            self.find_elem(s.st.seq_component_type(q), s.st.seq_packed(q), s.st.id_type(tag), true, at - start, bits, d, path, out, depth);
                            path.pop();
                            continue;
                        }
                        if !f.name.is_empty() { path.push(Sel::Field(f.name.clone())); }
                        // a field that fills up its word
                        if dyn_ok(d) && at == lo && bits == f.bits && bits < 16 && (s.bits(f.ty) < bits || s.is_rel(f.ty) && s.bits(f.ty) != bits) { out.push((path.clone(), f.ty)); }
                        // a record narrower than its field is at the right of it
                        let pad = if f.bits <= 16 && s.tag(f.ty) == tc::RECORD && !self.ends_open(f.ty) { f.bits.saturating_sub(s.bits(f.ty)) as i64 } else { 0 };
                        if pad > 0 && bits < f.bits { self.find(f.ty, at - lo - pad, bits, d, path, out, depth + 1); } else { self.find(f.ty, at - lo, bits, d, path, out, depth + 1); }
                        if !f.name.is_empty() { path.pop(); }
                    }
                }
            }
            tc::ARRAY => self.find_elem(s.st.arr_component_type(u), s.st.arr_packed(u), s.st.arr_index_type(u), false, at, bits, d, path, out, depth),
            tc::ARRAYDESC | tc::LONG if s.descriptor(t).is_some() && dyn_ok(d) => {
                let n = if s.descriptor(t).unwrap().1 { 32 } else { 16 };
                if at == 0 && bits == n { path.push(Sel::Base); out.push((path.clone(), t)); path.pop(); }
                if at == n as i64 && bits == 16 { path.push(Sel::Length); out.push((path.clone(), T_CARD)); path.pop(); }
            }
            _ => {}
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn find_union(&self, un: Ty, lo: i64, at: i64, bits: u32, d: &[(X, u32)], path: &mut Vec<Sel>, out: &mut Vec<(Vec<Sel>, Ty)>, depth: u32) {
        let s = self.s().unwrap();
        let _ = lo;
        if s.st.union_controlled(un) && dyn_ok(d) {
            let tag = s.st.union_tag_sei(un);
            let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
            if (a.wd * 16 + a.bd) as i64 == at && s.st.id_info(tag) == bits { path.push(Sel::Field(s.id(tag))); out.push((path.clone(), s.st.id_type(tag))); path.pop(); return; }
        }
        // (the variant that a SELECT is about first: there is a limit to how many we try)
        let mut cases = s.ids(s.st.union_case_ctx(un));
        cases.sort_by_key(|c| !self.variants.borrow().iter().any(|v| v.2 == *c));
        for c in cases {
            let r = s.under(c);
            if r == 0 || s.st.cons_tag(r) != tc::RECORD { continue; }
            path.push(Sel::Variant(c));
            for f in s.vars(s.st.rec_field_ctx(r)) {
                let (l, h) = (f.bit as i64, (f.bit + f.bits) as i64);
                let ft = s.tag(f.ty);
                if ft == tc::UNION { if l <= at { self.find_union(s.under(f.ty), l, at, bits, d, path, out, depth + 1); } continue; }
                let open = ft == tc::SEQUENCE;
                // (`a[i - 1]`, and an array said to have no elements)
                let near = !dyn_ok(d) && out.is_empty() && at < l && at + 64 > l && ft == tc::ARRAY;
                if !near && !(l <= at && (at + bits as i64 <= h || open || !dyn_ok(d) && (at < h || h == l))) { continue; }
                if open {
                    let q = s.under(f.ty);
                    let tag = s.st.seq_tag_sei(q);
                    let a = crate::mesac::symops::BitAddress::from_unspec(s.st.id_value(tag));
                    if s.st.seq_controlled(q) && dyn_ok(d) && (a.wd * 16 + a.bd) as i64 == at && s.st.id_info(tag) == bits { path.push(Sel::Field(s.id(tag))); out.push((path.clone(), s.st.id_type(tag))); path.pop(); continue; }
                    let start = if s.st.seq_controlled(q) { ((a.wd * 16 + a.bd + s.st.id_info(tag)) as i64 + 15) / 16 * 16 } else { l };
                    path.push(Sel::Field(f.name.clone()));
                    self.find_elem(s.st.seq_component_type(q), s.st.seq_packed(q), s.st.id_type(tag), true, at - start, bits, d, path, out, depth);
                    path.pop();
                    continue;
                }
                path.push(Sel::Field(f.name.clone()));
                if dyn_ok(d) && at == l && bits == f.bits && bits < 16 && (s.bits(f.ty) < bits || s.is_rel(f.ty) && s.bits(f.ty) != bits) { out.push((path.clone(), f.ty)); }
                self.find(f.ty, at - l, bits, d, path, out, depth + 1);
                path.pop();
            }
            path.pop();
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn find_elem(&self, ct: Ty, packed: bool, it: Ty, open: bool, at: i64, bits: u32, d: &[(X, u32)], path: &mut Vec<Sel>, out: &mut Vec<(Vec<Sel>, Ty)>, depth: u32) {
        let s = self.s().unwrap();
        let eb = s.st.bits_per_element(ct, packed) as i64;
        if eb == 0 { return; }
        let iu = s.under(it);
        let lo = if iu != 0 && s.st.cons_tag(iu) == tc::SUBRANGE { s.st.sub_origin(iu) as u16 as i16 as i64 } else { 0 };
        let n = s.st.cardinality(it) as i64;
        let n = if n == 0 { 65536 } else { n };
        let pad = if packed && eb < 16 { 0 } else { eb - s.bits(ct) as i64 };
        let mut go = |i: Option<X>, k: i64, rest: i64, d2: &[(X, u32)]| {
            path.push(Sel::Index(i, k));
            // an element narrower than its words is at the right of the word
            if d2.is_empty() && rest == 0 && bits as i64 == eb { out.push((path.clone(), ct)); }
            else if pad > 0 && pad < 16 && (bits as i64) < eb { self.find(ct, rest - pad, bits, d2, path, out, depth + 1); }
            else { self.find(ct, rest, bits, d2, path, out, depth + 1); }
            path.pop();
        };
        if d.is_empty() {
            let i = at.div_euclid(eb);
            if i < 0 || i >= n && !open { return; }
            go(None, i + lo, at.rem_euclid(eb), &[]);
            return;
        }
        for (j, (e, sc)) in d.iter().enumerate() {
            if *sc as i64 != eb { continue; }
            let rest: Vec<(X, u32)> = d.iter().enumerate().filter(|(q, _)| *q != j).map(|(_, v)| v.clone()).collect();
            // the word before an element is of the next element's `[j - 1]`
            let (i, r) = (at.div_euclid(eb), at.rem_euclid(eb));
            if !rest.is_empty() && r > 0 && r == eb - 16 { go(Some(e.clone()), i + 1 + lo, r - eb, &rest); } else { go(Some(e.clone()), i + lo, r, &rest); }
            return;
        }
        // the index of an inner array
        if d.iter().all(|(_, sc)| (*sc as i64) < eb) { let i = at.div_euclid(eb); if i >= 0 && i < n { go(None, i + lo, at.rem_euclid(eb), d); } }
    }
}

/// Zone operations, as system calls of our own: NEW (zone, size, stores) and FREE (zone, pointer).
pub const SYS_NEW: u32 = 0x100;
pub const SYS_FREE: u32 = 0x101;
/// A call of a procedure that has no code: the Packager took it out.
pub const SYS_GONE: u32 = 0x1ff;
/// `NARROW[p]`: the pointer, the value of the tag, and the bits the tag is at.
pub const SYS_NARROW: u32 = 0x102;
/// A constant that is worked out only after INLINE procedures are put in:
/// the size of something, or an address.
pub const SYS_LATE: u32 = 0x103;
