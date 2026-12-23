//! Statements that several paths share, copied to each of them.
//!
//! The compiler keeps one copy of the statements that two paths end with, and
//! has the other path jump to it.  `x; UNTIL c DO a; x ENDLOOP` so becomes
//! `DO x; IF c THEN EXIT; a ENDLOOP`, and `IF c THEN {a; x; RETURN}; b; x` an
//! IF with x behind it.  How often the source says x is seen from where the
//! compiler puts the variables and links in it.  Here x gets its copies back,
//! in the blocks from which the statements are made (see ways.rs).

use super::ir::*;
use super::lift::rpo;
use super::opt::preds;
use super::tree::step;
use super::ways::{Kind, Sites, Way, COUNT};

/// Statements in a copy.
const MOST: usize = 7;

/// Change the blocks in the ways `way` says; how many places there were for
/// the last of them, if it is one of these.
pub fn copies(way: &Way, b: &mut Vec<Block>) -> Option<u16> {
    let mut n = None;
    let told = way.iter().rposition(|w| w.1 & COUNT != 0).unwrap_or(way.len().saturating_sub(1));
    for (i, &(k, at)) in way.iter().enumerate() {
        let new = match k {
            Kind::Primed | Kind::Copied | Kind::Both => {
                let mut s = Sites::new(at);
                if k == Kind::Both { primed(b, &mut Sites::new(0)); }
                if k == Kind::Primed { primed(b, &mut s) } else { copied(b, &mut s) }
                Some(s.seen())
            }
            _ => None,
        };
        if i == told { n = new; }
    }
    n
}

fn order(b: &[Block]) -> (Vec<usize>, Vec<usize>) {
    let succ: Vec<Vec<usize>> = b.iter().map(|k| { let mut v = k.t.succs(); v.extend(&k.x); v }).collect();
    let order = rpo(&succ, &[0]);
    let mut pos = vec![usize::MAX; b.len()];
    for (i, &k) in order.iter().enumerate() { pos[k] = i; }
    (order, pos)
}

fn plain(k: &Block) -> bool { k.s.iter().all(|s| !matches!(s.1, S::Lock(_) | S::Unlock(_) | S::Wait(..))) }
/// `i ← i + 1`, of a FOR.
fn steps(k: &Block) -> bool { k.s.iter().any(|(_, s)| matches!(s, S::Set(d, e) if step(e).is_some_and(|e| e.0 == *d))) }

/// Copies of the blocks `run`, the last of which goes where that does, for `from`.
fn copy(b: &mut Vec<Block>, run: &[usize], from: usize) {
    let n = b.len();
    for (i, &k) in run.iter().enumerate() {
        let mut c = b[k].clone();
        if i + 1 < run.len() { c.t = T::Jump(n + i + 1); }
        b.push(c);
    }
    let first = run[0];
    b[from].t.retarget(&mut |t| if t == first { n } else { t });
}

/// `x; UNTIL c DO a; x ENDLOOP` for `DO x; IF c THEN EXIT; a ENDLOOP`.
fn primed(b: &mut Vec<Block>, s: &mut Sites) {
    let (order, pos) = order(b);
    let pr = preds(b);
    for &h in &order {
        let (out, back): (Vec<usize>, Vec<usize>) = pr[h].iter().partition(|&&q| pos[q] < pos[h]);
        let [q] = out[..] else { continue };
        if back.is_empty() || b[q].x.contains(&h) { continue; }
        let mut run = vec![];
        let (mut k, mut n) = (h, 0);
        while let (T::Jump(t), true) = (&b[k].t, plain(&b[k])) {
            n += b[k].s.len();
            run.push(k);
            if n > MOST || run.contains(t) { run.clear(); break; }
            k = *t;
        }
        // (up to the loop's test)
        if n == 0 || run.is_empty() || !matches!(b[k].t, T::If(..) | T::Switch(..)) || run.iter().any(|&k| steps(&b[k])) || !s.here() { continue; }
        copy(b, &run, q);
    }
}

/// `x; LOOP` and `x; RETURN` for a jump to where the loop or the procedure
/// ends with x.
fn copied(b: &mut Vec<Block>, s: &mut Sites) {
    let (order, pos) = order(b);
    let pr = preds(b);
    let mut to: Vec<(usize, Vec<usize>)> = vec![];
    for &h in &order {
        if pr[h].len() < 2 { continue; }
        let mut run = vec![];
        let (mut k, mut n) = (h, 0);
        let ends = loop {
            if !plain(&b[k]) || steps(&b[k]) { break false; }
            n += b[k].s.len();
            run.push(k);
            if n > MOST || run.len() > 2 * MOST { break false; }
            match &b[k].t {
                T::Jump(t) if pos[*t] <= pos[k] => break true,
                T::Jump(t) => k = *t,
                T::Ret(_) => break true,
                _ => break false,
            }
        };
        if !ends || n == 0 || !s.here() { continue; }
        // the path whose code is before it keeps it
        let own = pr[h].iter().copied().filter(|&q| matches!(b[q].t, T::Jump(_)) && b[q].pc < b[h].pc).max_by_key(|&q| b[q].pc).unwrap_or(pr[h][0]);
        for &q in &pr[h] { if q != own && !b[q].x.contains(&h) { to.push((q, run.clone())); } }
    }
    for (q, run) in to { copy(b, &run, q); }
}
