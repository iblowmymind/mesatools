//! `decompile --archive-test`: decompile the archive's modules, compile the
//! result with the interfaces and switches of the original, and compare the
//! code of each procedure.

use super::{emit, input, lift, like};
use crate::bcd::Bcd;
use crate::disasm::{decode, full_len};
use crate::harness::{self, Index};
use crate::mesac::symtab::*;
use crate::words::to_words;
use anyhow::Result;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[derive(Default, Clone)]
struct Tally { modules: usize, whole: usize, compiled: usize, same_module: usize, procs: usize, written: usize, same: usize, named: usize, slots: usize, again: usize, tried: usize }

/// What the test says of one module.
struct Report { t: Tally, lines: Vec<String>, name: String,
    /// How like its source each procedure is, in thousandths.
    like: Vec<usize> }

pub struct Side { code: Vec<u8>, pub procs: BTreeMap<String, (usize, usize)>, entries: BTreeMap<usize, String>, pub names: BTreeMap<String, u32>,
    /// Globals: first word, words, name.
    globals: Vec<(u32, u32, String)>, links: BTreeMap<u32, String>, imports: Vec<(String, u32)>, pub first: Vec<String>, signals: BTreeMap<u32, String>,
    strings: emit::Strings,
    /// By where a procedure starts: its catch phrases, and what the ENABLEs
    /// in it cover (from, to, catch phrase, level).
    catches: BTreeMap<usize, Vec<(usize, usize)>>, enables: BTreeMap<usize, Vec<(usize, usize, usize, usize)>>,
    /// The first of its catch phrases.
    phrase: BTreeMap<usize, usize> }

impl Side {
    /// What the global word `n` is of: a variable by its name, a string
    /// literal by what it says.
    fn global(&self, n: u32) -> String {
        if let Some(g) = self.globals.iter().find(|g| g.0 <= n && n < g.0 + g.1.max(1)) { return format!("{}+{}", g.2, n - g.0); }
        let Some(&(at, wd, count)) = self.strings.iter().find(|s| s.0 <= n && n < s.0 + s.2) else { return format!("?{n}") };
        let word = |k: u32| lift::word(&self.code, (wd + k) as usize).unwrap_or(0);
        // the string that word is in: its text may be meant, not all of it
        let (mut k, to) = (0, n - at);
        let long = |k: u32| (2 + (word(k + 1) as u32).div_ceil(2)).min(count - k);
        while k + long(k) <= to { k += long(k); }
        format!("[{}]{}", (k..k + long(k)).map(|k| format!("{:x}", word(k))).collect::<Vec<_>>().join(" "), if to > k { format!("+{}", to - k) } else { String::new() })
    }
}

/// How far the places of links and globals are from the original's, and how
/// many procedures have other bytes for it. (`ours` is what was compiled
/// last.)
pub fn misplaced(theirs: &Side, ours: &Side) -> usize {
    let other = theirs.procs.iter().filter(|(p, &at)| ours.procs.get(*p).is_none_or(|&us| listing(theirs, at) != listing(ours, us))).count();
    // the order in which the text comes to the imports says which way around
    // some of it is
    let order_of = |a: &Side, b: &Side| a.first.iter().filter(|n| b.first.contains(n)).cloned().collect::<Vec<_>>();
    let other = other + super::ways::apart(&order_of(theirs, ours), &order_of(ours, theirs), 400);
    match MENTIONS.with(|m| miscounted(theirs, ours, &m.borrow())) {
        Some((off, _, which)) => 2 * off + 2 * which.iter().filter(|w| w.0 == "?").map(|w| w.1 as usize).sum::<usize>() + other,
        None => super::ways::apart(&order(theirs), &order(ours), 400) + other,
    }
}

/// The links and globals in the order of their places.
fn order(s: &Side) -> Vec<String> {
    let mut g: Vec<_> = s.globals.iter().map(|g| (g.0, &g.2)).collect();
    g.sort();
    s.links.values().map(|l| format!("link {l}")).chain(g.into_iter().map(|g| g.1.clone())).collect()
}

/// How often each procedure uses the links and globals that are out of
/// order, by entry index.
pub fn concerned(theirs: &Side, ours: &Side) -> std::collections::HashMap<u32, usize> {
    let (a, b) = (order(theirs), order(ours));
    // the longest run of them that is in order
    let mut t = vec![vec![0u16; b.len() + 1]; a.len() + 1];
    for i in (0..a.len()).rev() { for j in (0..b.len()).rev() { t[i][j] = if a[i] == b[j] { t[i + 1][j + 1] + 1 } else { t[i + 1][j].max(t[i][j + 1]) }; } }
    let (mut i, mut j) = (0, 0);
    let mut moved = std::collections::HashSet::new();
    while i < a.len() && j < b.len() {
        if a[i] == b[j] { i += 1; j += 1; } else if t[i + 1][j] >= t[i][j + 1] { moved.insert(a[i].trim_start_matches("link ")); i += 1; } else { moved.insert(b[j].trim_start_matches("link ")); j += 1; }
    }
    ours.procs.iter().filter_map(|(p, &at)| {
        let n = meaning(ours, at, false).iter().filter(|l| l.split_once(' ').is_some_and(|(_, w)| moved.contains(w.split('+').next().unwrap_or(w)))).count();
        Some((*ours.names.get(p)?, n))
    }).collect()
}

pub fn side(bytes: &[u8]) -> Option<Side> {
    let b = Bcd::parse(&to_words(bytes)).ok()?;
    let (_, u) = input::from_bcd(&b, "", &[], None).into_iter().next()?;
    let u = u.ok()?;
    let st = u.syms.as_ref()?;
    let s = super::sym::Sym::new(st);
    let (mut procs, mut entries, mut names) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for k in lift::bodies(&s) {
        if st.bb_kind(k) != body::CALLABLE || st.bb_inline(k) || st.bb_nesting(k) == body::CATCH { continue; }
        let e = st.bb_entry_index(k);
        let start = *u.entries.get(e as usize)?;
        let mut n = s.id(st.bb_id(k));
        if e == 0 { n = "(main body)".into(); }
        while procs.contains_key(&n) { n.push('\''); }
        entries.insert(start, n.clone());
        names.insert(n.clone(), e);
        procs.insert(n, (start, start + st.bb_bytes(k) as usize));
    }
    // catch phrases, with the procedure that they are in
    let (pcs, covers) = emit::catch_table(&u);
    let (mut catches, mut enables, mut phrase): (BTreeMap<usize, Vec<(usize, usize)>>, BTreeMap<usize, Vec<_>>, BTreeMap<usize, usize>) = Default::default();
    let mut phrases: Vec<(usize, u32)> = lift::bodies(&s).into_iter().filter(|&k| st.bb_kind(k) == body::CALLABLE && !st.bb_inline(k) && st.bb_nesting(k) == body::CATCH).map(|k| (st.bb_catch_index(k) as usize, k)).collect();
    phrases.sort();
    for (c, k) in phrases {
        let mut b = k;
        while b != lift::NO_BODY && st.bb_nesting(b) == body::CATCH { b = lift::outer(&s, b); }
        if b == lift::NO_BODY { continue; }
        let (Some(&start), Some(&at)) = (u.entries.get(st.bb_entry_index(b) as usize), pcs.get(c)) else { continue };
        if at == 0 { continue; }
        phrase.entry(start).or_insert(c);
        catches.entry(start).or_default().push((at, at + st.bb_bytes(k) as usize));
    }
    for (&start, &first) in &phrase {
        let Some(own) = procs.values().find(|p| p.0 == start) else { continue };
        for (i, part) in std::iter::once(own).chain(&catches[&start]).enumerate() {
            for e in covers.iter().filter(|e| part.0 <= e.lo && e.lo < part.1) { enables.entry(start).or_default().push((e.lo - part.0, e.hi - part.0, (e.catch as usize).wrapping_sub(first), e.level | i << 8)); }
        }
    }
    let cx = super::place::Cx::new(&u, Some(&s));
    let globals = cx.globals.iter().map(|g| (g.bit / 16, g.bits.div_ceil(16), g.name.clone())).collect();
    let signals = cx.signals.iter().map(|(&k, &i)| (k, s.id(i))).collect();
    let links = (0..256).filter_map(|n| s.link_id(n).map(|i| (n as u32, s.id(i)))).collect();
    let imports = (0..256).filter_map(|n| s.link_id(n)).map(|i| st.mentioned(i)).collect();
    Some(Side { strings: vec![], globals, links, imports, first: s.import_order(), signals, code: u.code.clone(), procs, entries, names, catches, enables, phrase })
}

/// The instructions of a procedure, free of where the procedure is: its jumps
/// are relative, calls name what they call, and constants in the code are
/// what they hold.
fn listing(s: &Side, p: (usize, usize)) -> Vec<String> {
    let mut v = plain(s, p);
    for e in s.enables.get(&p.0).into_iter().flatten() { v.push(format!("ENABLE {e:?}")); }
    for c in s.catches.get(&p.0).into_iter().flatten() { v.push("catch phrase".into()); v.extend(leaves(s, p.0, *c, plain(s, (c.0 - 1, c.1)).into_iter().skip(1).collect(), false)); }
    v
}

/// Where a catch phrase goes to, `LI pc; LI 3; RET`, as a place in the
/// procedure that has it: how far in it, or how many instructions.
fn leaves(s: &Side, own: usize, c: (usize, usize), v: Vec<String>, count: bool) -> Vec<String> {
    let to = |pc: usize| -> Option<String> {
        let within = |p: &&(usize, usize)| p.0 <= pc && pc < p.1;
        let (of, from) = match s.procs.iter().find(|p| within(&p.1)) {
            Some((n, p)) => (n.clone(), p.0 + 1),
            None => (String::from("phrase"), s.catches.values().flatten().find(within)?.0),
        };
        let mut at = from;
        let mut n = 0;
        while at < pc { at += full_len(&s.code, at).max(1); n += 1; }
        Some(format!("{of} {}", if count { n } else { pc - from }))
    };
    // the constants of the phrase in the order that they come
    let (mut pc, mut k) = (c.0, vec![]);
    while pc < c.1.min(s.code.len()) { let i = decode(&s.code, pc); if let Some(c) = lift::konst(&i) { k.push(c as usize); } else if count && matches!(&*i.name, "JEP" | "JNEP" | "JEBB" | "JNEBB") { k.push(0); } pc += full_len(&s.code, pc).max(1); }
    let mut k = k.into_iter();
    let known: Vec<Option<usize>> = v.iter().map(|t| if t.starts_with("LI") && !t.starts_with("LID") || t.starts_with("CODE") { k.next() } else { None }).collect();
    (0..v.len()).map(|i| match (known[i], v.get(i + 1), v.get(i + 2)) {
        (Some(pc), Some(b), Some(c)) if matches!(b.trim_end(), "LI3" | "LI 3") && c.trim_end() == "RET" => to(pc).map_or(v[i].clone(), |t| format!("LEAVE to {t}")),
        // (on to the phrase of an ENABLE around it)
        (Some(k), Some(b), Some(c)) if matches!(b.trim_end(), "LI2" | "LI 2") && c.trim_end() == "RET" => format!("ON to {}", k.wrapping_sub(s.phrase.get(&own).copied().unwrap_or(0))),
        _ => v[i].clone(),
    }).collect()
}

/// The same without its catch phrases.
fn plain(s: &Side, p: (usize, usize)) -> Vec<String> {
    let mut v = vec![format!("fsi {}", s.code.get(p.0).copied().unwrap_or(0))];
    let first = s.phrase.get(&p.0).copied();
    let mut pc = p.0 + 1;
    // (a procedure's descriptor says where its code is, as a call of it does)
    let known = meanings(s, p, false, false);
    let constants: BTreeMap<usize, String> = known.iter().enumerate().filter(|(k, m)| m.1.starts_with("CODE") || m.1.starts_with("LI or DESC") && *k > 0 && known[k - 1].1 == "GA frame").map(|m| m.1.clone()).collect();
    while pc < p.1.min(s.code.len()) {
        let i = decode(&s.code, pc);
        let ops = &i.operands;
        let w = if ops.len() == 2 { (ops[0] as usize) << 8 | ops[1] as usize } else { 0 };
        let t = match i.name.as_str() {
            "LFC" => format!("LFC {}", s.entries.get(&w).cloned().unwrap_or_else(|| "?".into())),
            "DESC" if s.entries.contains_key(&w) => format!("DESC {}", s.entries[&w]),
            "CATCH" if first.is_some_and(|f| ops[0] as usize >= f) => format!("CATCH {}", ops[0] as usize - first.unwrap()),
            "RCFS" | "BLTC" | "BLTCL" | "CATCH" | "CAW" | "JIB" | "JIW" => i.name.clone(),
            "LIW" => constants.get(&pc).cloned().unwrap_or_else(|| format!("LIW {w:x}")),
            _ => format!("{} {}", i.name, ops.iter().map(|b| format!("{b:x}")).collect::<Vec<_>>().join(" ")),
        };
        v.push(t);
        pc += full_len(&s.code, pc).max(1);
    }
    v
}

fn one(index: &Index, path: &Path, work: &Path, show: bool) -> Report {
    let name = path.file_stem().unwrap().to_string_lossy().into_owned();
    let mut r = Report { t: Tally::default(), lines: vec![], name: name.clone(), like: vec![] };
    let Ok(bytes) = std::fs::read(path) else { return r };
    let n = match harness::needs(&bytes) { Ok(n) => n, Err(e) => { r.lines.push(format!("SKIPPED {e:#}")); return r } };
    let Some(mut theirs) = side(&bytes) else { return r };
    let _ = std::fs::remove_dir_all(work);
    let missing = harness::search_dir(index, &n.files, work).unwrap_or_else(|e| vec![e.to_string()]);
    if !missing.is_empty() { let _ = std::fs::remove_dir_all(work); r.lines.push(format!("SKIPPED missing {}", missing.join(", "))); return r; }
    let Ok(b) = Bcd::parse(&to_words(&bytes)) else { return r };
    let Some((_, Ok(u))) = input::from_bcd(&b, &path.display().to_string(), &[], None).into_iter().next() else { return r };
    let u = input::Unit { search: vec![work.to_path_buf()], ..u };
    r.t.modules = 1;
    let opts = crate::mesac::Options {
        switches: n.switches.clone(), search: vec![work.to_path_buf()], source_name: n.source.0.clone(),
        object_name: n.object_name.clone(), source_version: n.source.1, object_version: n.object, compiler: n.compiler, ..Default::default()
    };
    let compile = |t: Vec<u8>| object(within(t, opts.clone(), 20));
    let once = std::env::var_os("DECOMP_ONCE").is_some();
    let out = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| if once { emit::module(&u) } else { super::ways::module(&u, &bytes, &compile) })) { Ok(o) => o, Err(p) => { r.lines.push(format!("PANIC decompiling: {}", harness::panic_text(&*p))); r.t.procs = theirs.procs.len(); return r; } };
    if let Some(d) = std::env::var_os("DECOMP_KEEP") { let _ = std::fs::write(Path::new(&d).join(format!("{name}.mesa")), &out.text); }
    if let Ok(src) = std::fs::read(path.with_extension("mesa")) {
        let (a, b) = (like::tokens(&String::from_utf8_lossy(&src)), like::tokens(&out.text));
        let (p, q) = (like::procs(&a), like::procs(&b));
        for (n, &(s, e)) in &p {
            if out.failed.iter().any(|f| f.0 == *n) || e - s > 8000 { continue; }
            if let Some(&(s2, e2)) = q.get(n) { let k = like::alike(&a[s..e], &b[s2..e2]); if show { r.lines.push(format!("LIKE {n} {k}")); } r.like.push(k); }
        }
        // how often the source and ours name the imports and globals
        if std::env::var_os("DECOMP_PLACES").is_some() {
            let count = |text: Vec<u8>| { MENTIONS.with(|m| m.borrow_mut().clear()); let _ = compile(text); MENTIONS.with(|m| m.borrow().iter().map(|m| (m.1.clone(), m.2 as i64)).collect::<BTreeMap<_, _>>()) };
            let locals = || LOCALS.with(|l| { let mut m: BTreeMap<String, Vec<(String, u32)>> = BTreeMap::new(); let mut last = String::new(); for (n, v) in l.borrow().iter() { if !n.is_empty() { last = n.clone(); } m.entry(last.clone()).or_default().extend(v.iter().cloned()); } m });
            let theirs = count(src);
            let theirs_in = locals();
            let ours = count(source_bytes(&out.text));
            let ours_in = locals();
            for (p, a) in &theirs_in {
                let Some(b) = ours_in.get(p) else { continue };
                let (mut x, mut y) = (a.clone(), b.clone());
                x.sort(); y.sort();
                if x == y && a != b { r.lines.push(format!("FRAME {p} [order {a:?} / {b:?}")); }
                if x != y { r.lines.push(format!("FRAME {p} {:?} / {:?}", x.iter().filter(|v| !y.contains(v)).collect::<Vec<_>>(), y.iter().filter(|v| !x.contains(v)).collect::<Vec<_>>())); }
            }
            let off: Vec<_> = theirs.iter().filter_map(|(n, c)| Some((n, c - ours.get(n).unwrap_or(&0))).filter(|x| x.1 != 0)).collect();
            r.lines.push(format!("COUNTS {} {:?}", theirs.len(), off));
        }
    }
    r.t.procs = theirs.procs.len();
    r.t.written = r.t.procs - out.failed.len().min(r.t.procs);
    if out.failed.is_empty() { r.t.whole = 1; }
    for (p, w) in &out.failed { r.lines.push(format!("NOT WRITTEN {p}: {w}")); }
    let text = source_bytes(&out.text);
    let Some(c) = within(text, opts, 120) else { r.lines.push("PANIC compiling: no end after two minutes".into()); let _ = std::fs::remove_dir_all(work); return r };
    let obj = match c {
        Ok(Ok(o)) => match o.object { Some(b) => b, None => {
            let l: Vec<&str> = o.log.lines().filter(|l| !l.trim().is_empty()).collect();
            r.lines.push(format!("ERRORS {}", o.errors));
            for x in l.iter().take(if show { 400 } else { 60 }) { r.lines.push(format!("| {x}")); }
            return r;
        } },
        Ok(Err(e)) => { r.lines.push(format!("ERRORS {e:#}")); return r; }
        Err(p) => { r.lines.push(format!("PANIC compiling: {}", harness::panic_text(&*p))); return r; }
    };
    r.t.compiled = 1;
    let Some(mut ours) = side(&obj) else { r.lines.push("our object is unreadable".into()); return r };
    // what our object decompiles to: the same statements and jumps, or not
    let twice = Bcd::parse(&to_words(&obj)).ok().and_then(|b| input::from_bcd(&b, "", &[], None).into_iter().next()).and_then(|u| u.1.ok()).map(|u| input::Unit { search: vec![work.to_path_buf()], again: true, ..u })
        .and_then(|u| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| emit::module(&u))).ok());
    let _ = std::fs::remove_dir_all(work);
    if let (Some(d), Some(t)) = (std::env::var_os("DECOMP_KEEP"), &twice) { let _ = std::fs::write(Path::new(&d).join(format!("{name}.again")), &t.text); let _ = std::fs::write(Path::new(&d).join(format!("{name}.bcd")), &obj); }
    theirs.strings = out.strings.clone();
    if let Some(t) = &twice { ours.strings = t.strings.clone(); }
    let failed: Vec<&String> = out.failed.iter().map(|f| &f.0).collect();
    for (p, &at) in &theirs.procs {
        if failed.iter().any(|f| *f == p) || p == "(main body)" && failed.iter().any(|f| f.eq_ignore_ascii_case(&u.name)) { continue; }
        let Some(&us) = ours.procs.get(p) else { r.lines.push(format!("MISSING {p}")); continue };
        r.t.tried += 1;
        let (a, b) = (listing(&theirs, at), listing(&ours, us));
        if a == b { r.t.same += 1; continue; }
        // the same but for where globals, links and constants are, or
        // variables in the frame too
        let named = meaning(&theirs, at, false) == meaning(&ours, us, false);
        let (a, b) = if named { (a, b) } else { (meaning(&theirs, at, true), meaning(&ours, us, true)) };
        let shape = named || a == b;
        if named { r.t.named += 1; } else if shape { r.t.slots += 1; }
        if shape {
            if show || std::env::var_os("DECOMP_PLACES").is_some() {
                let (l, m) = (listing(&theirs, at), listing(&ours, us));
                let k = l.iter().zip(&m).position(|(x, y)| x != y).unwrap_or(l.len().min(m.len()));
                let part = |v: &[String]| v[k.min(v.len())..(k + 3).min(v.len())].join("; ");
                r.lines.push(format!("PLACES {p}{}: theirs {} / ours {}", if named { "" } else { " (frame)" }, part(&l), part(&m)));
            }
            continue;
        }
        let again = matches!((theirs.names.get(p).and_then(|e| out.texts.get(e)), ours.names.get(p).and_then(|e| twice.as_ref()?.texts.get(e))), (Some(x), Some(y)) if x == y);
        if again && !shape { r.t.again += 1; }
        if let (false, false, Some(d)) = (again, shape, std::env::var_os("DECOMP_KEEP")) {
            let t = |t: Option<&String>| t.cloned().unwrap_or_default();
            let _ = std::fs::write(Path::new(&d).join(format!("{name}.{p}.1")), t(theirs.names.get(p).and_then(|e| out.texts.get(e))));
            let _ = std::fs::write(Path::new(&d).join(format!("{name}.{p}.2")), t(ours.names.get(p).and_then(|e| twice.as_ref()?.texts.get(e))));
        }
        // a jump over code of another length says less than that code does
        let jump = |x: &str, y: &str| x.starts_with('J') && x.split(' ').next() == y.split(' ').next();
        // (nor does one too long for a test: a test around a jump)
        let near = |v: &[String]| -> Vec<String> {
            let mut o: Vec<String> = vec![];
            let mut i = 0;
            while i < v.len() {
                const NOT: [(&str, &str); 6] = [("JZ", "JNZ"), ("JE", "JNE"), ("JL", "JGE"), ("JG", "JLE"), ("JUL", "JUGE"), ("JUG", "JULE")];
                let around = v[i].strip_suffix(" 2").and_then(|j| NOT.iter().find_map(|&(p, q)| if j == p { Some(q) } else if j == q { Some(p) } else { None }));
                match (around, v.get(i + 1).and_then(|j| j.strip_prefix("J "))) {
                    (Some(j), Some(to)) => { o.push(format!("{j} {to}")); i += 2; }
                    _ => { o.push(v[i].clone()); i += 1; }
                }
            }
            o
        };
        let first = |a: &[String], b: &[String]| a.iter().zip(b).position(|(x, y)| x != y && !jump(x, y));
        let (p2, q2) = (near(&a), near(&b));
        let (a, b) = if first(&p2, &q2).is_some() || p2.len() != q2.len() { (p2, q2) } else { (a, b) };
        let k = a.iter().zip(&b).position(|(x, y)| x != y && !jump(x, y)).unwrap_or(a.len().min(b.len()));
        let part = |v: &[String]| v[k.min(v.len())..(k + 6).min(v.len())].join("; ");
        // calls that one of them doesn't have at all
        let calls = |v: &[String]| -> BTreeSet<String> { v.iter().filter(|i| i.starts_with("EFC ") || i.starts_with("LFC ") || i.starts_with("KFCB ") || i.as_str().trim() == "SFC").cloned().collect() };
        let (x, y) = (calls(&a), calls(&b));
        if x != y { r.lines.push(format!("CALLS {p}: only theirs {:?}, only ours {:?}", x.difference(&y).collect::<Vec<_>>(), y.difference(&x).collect::<Vec<_>>())); }
        r.lines.push(format!("DIFFERS{} {p} at {k} of {}/{}: theirs {} / ours {}", if again { " (same statements)" } else { "" }, a.len(), b.len(), part(&a), part(&b)));
    }
    if r.t.same == r.t.procs && theirs.code == ours.code { r.t.same_module = 1; }
    r
}

pub type Compiled = std::thread::Result<anyhow::Result<crate::mesac::Outcome>>;
/// Compile, for so many seconds at most: a table too long for its jumps keeps
/// the compiler going forever.
pub fn within(text: Vec<u8>, opts: crate::mesac::Options, secs: u64) -> Option<Compiled> {
    let (tx, rx) = std::sync::mpsc::channel();
    let _ = std::thread::Builder::new().stack_size(64 << 20).spawn(move || {
        let c = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::mesac::compile(&text, &opts)));
        let _ = tx.send(c);
    });
    rx.recv_timeout(std::time::Duration::from_secs(secs)).ok()
}

thread_local! {
    /// How often the text compiled last names its imports and globals.
    pub static LOCALS: std::cell::RefCell<Vec<(String, Vec<(String, u32)>)>> = const { std::cell::RefCell::new(vec![]) };
    pub static MENTIONS: std::cell::RefCell<Vec<(u32, String, u32)>> = const { std::cell::RefCell::new(vec![]) };
}

/// The imports and the globals a text names, in the order the compiler gives
/// them their places in for how often each is named (`counts`). `first`: one
/// global of a word goes into global 0 by itself.
fn placed(mentions: &[(u32, String, u32)], counts: &[u32], first: bool) -> Vec<usize> {
    let mut out = vec![];
    let sorted = |mut v: Vec<usize>| {
        // (the compiler's own sort, which moves equal ones about)
        let mut h = v.len();
        loop {
            h /= 2;
            for j in h..v.len() {
                let t = v[j];
                let mut i = j as i64 - h as i64;
                while i >= 0 && counts[t] > counts[v[i as usize]] { v[i as usize + h] = v[i as usize]; i -= h as i64; if h == 0 { break; } }
                v[(i + h as i64) as usize] = t;
            }
            if h <= 1 { return v; }
        }
    };
    let (imports, globals): (Vec<usize>, Vec<usize>) = (0..mentions.len()).partition(|&k| mentions[k].0 < 2);
    let imports = sorted(imports);
    out.extend(imports.iter().copied().filter(|&k| mentions[k].0 == 0));
    out.extend(imports.iter().copied().filter(|&k| mentions[k].0 == 1));
    let mut left = sorted(globals);
    let words = |k: usize| mentions[k].0 - 2;
    if first { if let Some(i) = left.iter().position(|&k| words(k) <= 1) { out.push(left.remove(i)); } }
    while !left.is_empty() {
        // narrower ones named more often together go before a wide one
        let i = (0..left.len()).find(|&i| {
            let (mut n, mut at) = (0, 0);
            for &k in &left[i + 1..] {
                if at >= words(left[i]) || at + words(k) > words(left[i]) { break; }
                at += words(k);
                n += counts[k];
            }
            n <= counts[left[i]]
        }).unwrap_or(0);
        out.push(left.remove(i));
    }
    out
}

/// How many times too often or too seldom a text names its imports and
/// globals for the order they have in `theirs`; and which. None if the
/// places in `ours` aren't what the counts say.
pub fn miscounted(theirs: &Side, ours: &Side, mentions: &[(u32, String, u32)]) -> Option<(usize, usize, Vec<(String, i32)>)> {
    let line = |s: &Side| -> Vec<String> {
        let mut g: Vec<_> = s.globals.iter().map(|g| (g.0, &g.2)).collect();
        g.sort();
        s.imports.iter().map(|i| i.0.clone()).chain(g.into_iter().map(|g| g.1.clone())).collect()
    };
    let (theirs, ours) = (line(theirs), line(ours));
    let counts: Vec<u32> = mentions.iter().map(|m| m.2).collect();
    // where each is to be
    let mut taken = vec![false; theirs.len()];
    let goal: Vec<Option<usize>> = mentions.iter().map(|m| {
        let k = theirs.iter().enumerate().position(|(k, n)| !taken[k] && *n == m.1)?;
        taken[k] = true;
        Some(k)
    }).collect();
    let names = |v: &[usize]| v.iter().map(|&k| mentions[k].1.clone()).collect::<Vec<_>>();
    let known: std::collections::HashSet<&String> = ours.iter().collect();
    let held = |v: Vec<String>| v.into_iter().filter(|n| known.contains(n)).collect::<Vec<_>>();
    let first = [false, true].into_iter().find(|&f| held(names(&placed(mentions, &counts, f))) == ours)?;
    // how many pairs are the wrong way around
    let wrong = |c: &[u32]| -> usize {
        let mut seen: Vec<usize> = vec![];
        placed(mentions, c, first).into_iter().filter_map(|k| goal[k]).map(|k| { let at = seen.partition_point(|&s| s < k); seen.insert(at, k); seen.len() - 1 - at }).sum()
    };
    // which are in one
    let amiss = |c: &[u32]| -> Vec<usize> {
        let v: Vec<(usize, usize)> = placed(mentions, c, first).into_iter().filter_map(|k| Some((goal[k]?, k))).collect();
        let mut top = 0;
        let mut low: Vec<usize> = vec![usize::MAX; v.len() + 1];
        for i in (0..v.len()).rev() { low[i] = low[i + 1].min(v[i].0); }
        v.iter().enumerate().filter_map(|(i, x)| { let bad = i > 0 && top > x.0 || low[i + 1] < x.0; top = top.max(x.0); bad.then_some(x.1) }).collect()
    };
    let (mut c, mut off) = (counts.clone(), 0);
    let mut now = wrong(&c);
    let at_first = now;
    let mut steps = 0;
    while now > 0 && steps < 24 {
        steps += 1;
        let mut best: Option<(f64, usize, u32, usize)> = None;
        for k in amiss(&c) {
            let was = c[k];
            for d in [-1i64, 1, -2, 2, -3, 3, -5, 5, -9, 9, -20, 20] {
                let n = was as i64 + d;
                if n < 1 { continue; }
                c[k] = n as u32;
                let w = wrong(&c);
                if w < now {
                    let gain = (now - w) as f64 / d.unsigned_abs() as f64;
                    if best.is_none_or(|b| gain > b.0) { best = Some((gain, k, n as u32, w)); }
                }
            }
            c[k] = was;
        }
        let Some((_, k, n, w)) = best else { break };
        (c[k], now) = (n, w);
    }
    let mut which = vec![];
    for k in 0..c.len() { let d = c[k] as i64 - counts[k] as i64; if d != 0 { off += d.unsigned_abs() as usize; which.push((mentions[k].1.clone(), d as i32)); } }
    if now > 0 { which.push(("?".into(), now as i32)); }
    Some((off, at_first, which))
}

/// The object compiled, or what the compiler said.
pub fn object(c: Option<Compiled>) -> std::result::Result<Vec<u8>, String> {
    let c = c.map(|c| c.map(|c| c.map(|mut o| { MENTIONS.with(|m| m.replace(std::mem::take(&mut o.mentions))); LOCALS.with(|m| m.replace(std::mem::take(&mut o.locals))); o })));
    match c { Some(Ok(Ok(o))) => o.object.ok_or(o.log), Some(Ok(Err(e))) => Err(format!("{e:#}")), _ => Err(String::new()) }
}

/// The text as the compiler reads it: CR line ends and `_` for the arrow.
pub fn source_bytes(t: &str) -> Vec<u8> { t.replace('←', "_").replace('\n', "\r").into_bytes() }

/// Test the BCDs under `target`, or those a file lists.
pub fn run(target: &Path) -> Result<String> {
    let root = std::env::var_os("MESA_ARCHIVE").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(harness::ARCHIVE));
    let index = Index::build(&root);
    let mut files: Vec<PathBuf> = if target.extension().is_some_and(|e| e == "txt") {
        std::fs::read_to_string(target)?.lines().map(|l| std::env::split_paths(&root).map(|r| r.join(l.trim())).find(|p| p.exists()).unwrap_or_else(|| root.join(l.trim()))).collect()
    } else if target.is_dir() { harness::sources(target).into_iter().filter_map(|s| s.1).collect() } else { vec![target.to_path_buf()] };
    files.dedup();
    let show = files.len() == 1;
    let next = AtomicUsize::new(0);
    let all: Mutex<Vec<(usize, Report)>> = Mutex::new(vec![]);
    let hook = std::panic::take_hook();
    if std::env::var_os("MESAC_PANICS").is_none() { std::panic::set_hook(Box::new(|_| {})); }
    let n = std::thread::available_parallelism().map_or(2, |n| n.get()).min(files.len().max(1));
    std::thread::scope(|sc| {
        for k in 0..n {
            let (next, all, files, index) = (&next, &all, &files, &index);
            let _ = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, move || {
                let work = std::env::temp_dir().join(format!("decomp-check-{}-{k}", std::process::id()));
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(f) = files.get(i) else { break };
                    let log = std::env::var_os("DECOMP_LOG").is_some();
                    if log { eprintln!("start {i} {}", f.display()); }
                    let r = one(index, f, &work, show);
                    if log { eprintln!("done {i}"); }
                    all.lock().unwrap().push((i, r));
                }
            });
        }
    });
    std::panic::set_hook(hook);
    let mut all = all.into_inner().unwrap();
    all.sort_by_key(|a| a.0);
    let mut o = String::new();
    let mut t = Tally::default();
    let mut scores: Vec<usize> = vec![];
    let mut skipped = 0;
    for (i, r) in &all {
        let a = &r.t;
        t.modules += a.modules; t.whole += a.whole; t.compiled += a.compiled; t.same_module += a.same_module; t.procs += a.procs; t.written += a.written; t.same += a.same; t.named += a.named; t.slots += a.slots; t.again += a.again; t.tried += a.tried;
        if a.modules == 0 { for l in &r.lines { skipped += 1; writeln!(o, "{} ({}): {l}", r.name, files[*i].display())?; } continue; }
        scores.extend(&r.like);
        writeln!(o, "{} ({}): {}/{} procedures the same{}", r.name, files[*i].strip_prefix(&root).unwrap_or(&files[*i]).display(), a.same, a.procs, if a.same_module == 1 { ", code identical" } else if a.compiled == 0 { ", NOT COMPILED" } else { "" })?;
        for l in &r.lines { writeln!(o, "  {l}")?; }
    }
    writeln!(o, "{} modules: {} written whole, {} compile, {} with identical code; {} procedures: {} written, {} compiled again: {} to the same instructions, {} to the same with globals, links or constants elsewhere, {} with variables elsewhere in the frame too, {} to others with the same statements",
        t.modules, t.whole, t.compiled, t.same_module, t.procs, t.written, t.tried, t.same, t.named, t.slots, t.again)?;
    if skipped > 0 { writeln!(o, "{skipped} skipped")?; }
    if !scores.is_empty() {
        scores.sort();
        let n = scores.len();
        writeln!(o, "against the sources, {n} procedures: {}% of the tokens the same in the middle one, {}% on average; {} at least 90%, {} at least 75%, {} under 50%",
            scores[n / 2] / 10, scores.iter().sum::<usize>() / n / 10, scores.iter().filter(|&&s| s >= 900).count(), scores.iter().filter(|&&s| s >= 750).count(), scores.iter().filter(|&&s| s < 500).count())?;
    }
    Ok(o)
}

/// The instructions of a procedure by what they refer to: globals, links,
/// procedures and constants by name or content whatever their place, short
/// and long forms of an instruction alike, jumps by the instruction they go
/// to.  With `slots` the words of the frame are numbered as they first come.
pub fn meaning(s: &Side, p: (usize, usize), slots: bool) -> Vec<String> {
    let mut v: Vec<(usize, String)> = meanings(s, p, slots, false);
    let own = v.len();
    let mut from = vec![0];
    for c in s.catches.get(&p.0).into_iter().flatten() {
        v.push((c.0, "catch phrase".into()));
        from.push(v.len());
        let (at, text): (Vec<usize>, Vec<String>) = meanings(s, (c.0 - 1, c.1), slots, true).into_iter().skip(usize::from(!slots)).unzip();
        v.extend(at.into_iter().zip(leaves(s, p.0, *c, text, true)));
    }
    let starts: Vec<usize> = std::iter::once(p.0).chain(s.catches.get(&p.0).into_iter().flatten().map(|c| c.0)).collect();
    // what each ENABLE covers, by instructions
    let covers: Vec<String> = s.enables.get(&p.0).into_iter().flatten().map(|&(lo, hi, c, level)| {
        let part = level >> 8;
        let end = if part == 0 { own } else { from.get(part + 1).map_or(v.len(), |&n| n - 1) };
        let at = |pc: usize| v[from[part]..end].partition_point(|x| x.0 < starts[part] + pc);
        format!("ENABLE {}..{} {c} {level}", at(lo), at(hi))
    }).collect();
    let mut v: Vec<String> = v.into_iter().map(|x| x.1).collect();
    v.splice(own..own, covers);
    v
}

/// The same, each with the instruction it is of.
fn meanings(s: &Side, p: (usize, usize), slots: bool, catch: bool) -> Vec<(usize, String)> {
    let end = p.1.min(s.code.len());
    let mut v: Vec<(usize, String)> = if slots { vec![] } else { vec![(p.0, format!("fsi {}", s.code.get(p.0).copied().unwrap_or(0)))] };
    let mut seen: Vec<u32> = vec![];
    let mut slot = |n: u32| if slots { seen.iter().position(|&x| x == n).unwrap_or_else(|| { seen.push(n); seen.len() - 1 }) as u32 } else { n };
    // (the link to the procedure's own frame)
    if catch { slot(3); }
    let mut pc = p.0 + 1;
    // what the stack holds of constants, for the block transfers from the code
    let mut last: Vec<(usize, u32)> = vec![];
    let mut targets: Vec<(usize, usize)> = vec![];
    while pc < end {
        let i = decode(&s.code, pc);
        let ops = &i.operands;
        let len = full_len(&s.code, pc).max(1);
        let (base, k) = lift::split(&i.name);
        let w = if ops.len() == 2 { (ops[0] as u32) << 8 | ops[1] as u32 } else { 0 };
        let n = k.unwrap_or(match ops.len() { 1 => ops[0] as u32, 2 => w, _ => 0 });
        let f = if k.is_none() && base.len() > 1 && !ops.is_empty() { base.strip_suffix('B').or_else(|| base.strip_suffix('W')).unwrap_or(base) } else { base };
        let (hi, lo) = ops.first().map_or((0, 0), |&b| (b as u32 >> 4, b as u32 & 15));
        let first = v.len();
        // (the link goes in the first word)
        if base == "LKB" { slot(0); }
        let mut new: Vec<(usize, String)> = vec![];
        let mut put = |t: String| new.push((pc, t));
        let global = |n: u32| s.global(n);
        let link = |n: u32| s.links.get(&n).cloned().unwrap_or_else(|| format!("?{n}"));
        if let Some(c) = lift::konst(&i) { last.push((first, c as u32)); v.push((pc, match s.entries.get(&(c as usize)) { Some(e) if c > 255 && v.last().is_some_and(|l| l.1.starts_with("GA ")) => format!("LI or DESC {e}"), _ => format!("LI {c:x}") })); pc += len; continue; }
        if let Some(t) = lift::jump_target(&i) {
            targets.push((first + usize::from(matches!(base, "JEP" | "JNEP" | "JEBB" | "JNEBB")), t));
            match base {
                "JEP" | "JNEP" => { put(format!("LI {hi:x}")); put(if base == "JEP" { "JE" } else { "JNE" }.into()); }
                "JEBB" | "JNEBB" => { put(format!("LI {:x}", ops[0])); put(if base == "JEBB" { "JE" } else { "JNE" }.into()); }
                _ => put(if base == "JB" || base == "JW" { "J".into() } else { f.to_string() }),
            }
            v.extend(new);
            pc += len;
            continue;
        }
        match (base, f) {
            (_, "LL" | "SL" | "PL" | "LA") => put(format!("{f} {}", slot(n))),
            (_, "LLD" | "SLD" | "PLD") => { let a = slot(n); let b = slot(n + 1); put(format!("{f} {a} {b}")); }
            (_, "LG" | "LGD" | "SG" | "SGD" | "GA" | "LGA") => put(format!("{f} {}", global(n))),
            (_, "LLK" | "RKI" | "RKDI" | "EFC") | ("LKB", _) if base != "LKB" => put(format!("{f} {}", link(n))),
            ("LFC", _) => put(format!("LFC {}", s.entries.get(&(w as usize)).cloned().unwrap_or_else(|| "?".into()))),
            ("DESC", _) => put(format!("DESC {}", s.entries.get(&(w as usize)).filter(|e| *e != "(main body)").or_else(|| s.signals.get(&w)).cloned().unwrap_or_else(|| format!("?{w}")))),
            ("RLI" | "RLDI", _) if ops.is_empty() => { let a = slot(n / 10); put(format!("LL {a}")); put(format!("{} {}", if base == "RLI" { "R" } else { "RD" }, n % 10)); }
            ("RLIP" | "WLIP" | "RLIPF" | "RLDIP", _) => { let a = slot(hi); put(format!("LL {a}")); put(format!("{} {lo}{}", match base { "RLIP" => "R", "WLIP" => "W", "RLDIP" => "RD", _ => "RF" }, if base == "RLIPF" { format!(" {:x}", ops[1]) } else { String::new() })); }
            ("RLILP" | "WLILP" | "RLILPF" | "RLDILP" | "WLDILP", _) => { let (a, b) = (slot(hi), slot(hi + 1)); put(format!("LLD {a} {b}")); put(format!("{} {lo}{}", match base { "RLILP" => "RL", "WLILP" => "WL", "RLDILP" => "RDL", "WLDILP" => "WDL", _ => "RLF" }, if base == "RLILPF" { format!(" {:x}", ops[1]) } else { String::new() })); }
            ("RGIP", _) => { put(format!("LG {}", global(hi))); put(format!("R {lo}")); }
            ("RGILP", _) => { put(format!("LGD {}", global(hi))); put(format!("RL {lo}")); }
            ("BLTC" | "BLTCL" | "BLEC" | "BLECL", _) => {
                // the source and the count, before where it goes
                let pair = (1..last.len()).rev().map(|k| (last[k - 1], last[k])).find(|(a, c)| c.0 == a.0 + 1 && c.1 > 0 && ((a.1 + c.1) as usize) * 2 <= s.code.len());
                if let Some(((a, wd), (_, m))) = pair.filter(|p| p.0.0 + 16 > v.len()) {
                    let words: Vec<String> = (wd..wd + m.min(64)).filter_map(|k| lift::word(&s.code, k as usize)).map(|k| format!("{k:x}")).collect();
                    v[a].1 = format!("CODE [{}]", words.join(" "));
                }
                put(base.to_string());
            }
            ("CATCH" | "RCFS" | "CAW" | "JIB" | "JIW", _) => put(base.to_string()),
            ("R" | "RL" | "RD" | "RDL" | "W" | "WL" | "WD" | "WDL" | "PS" | "PSL" | "PSD" | "PSDL", _) => put(format!("{base} {n}")),
            (_, "R" | "RL" | "RD" | "RDL" | "W" | "WL" | "WD" | "WDL" | "PS" | "PSL" | "PSD" | "PSDL") => put(format!("{f} {n}")),
            // a constant of several words in the code
            ("RC/L", _) => {
                if let Some(&(a, wd)) = last.iter().rev().find(|l| l.0 + 8 > v.len() && v.get(l.0 + 1).is_some_and(|t| t.1 == "ADD ")) {
                    if v[a].1.starts_with("LI") { v[a].1 = format!("CODE {:x}", lift::word(&s.code, wd as usize + n as usize).unwrap_or(0)); }
                }
                put(format!("{} {}", i.name, n));
            }
            // through the first word of the frame: a word of the frame around
            ("AL0IB", _) => { let a = slot(0); put(format!("LL {a}")); put(format!("ADDSB {:x}", ops[0])); }
            _ => put(format!("{} {}", i.name, ops.iter().map(|b| format!("{b:x}")).collect::<Vec<_>>().join(" "))),
        }
        v.extend(new);
        pc += len;
    }
    // jumps by how many instructions on they go
    for (k, t) in targets { let to = v.partition_point(|x| x.0 < t); v[k].1 += &format!(" {}", to as i64 - k as i64); }
    let (at, mut v): (Vec<usize>, Vec<String>) = v.into_iter().unzip();
    // the address of word 1 is only the frame's, marked, in a procedure's descriptor
    let frame = format!("GA {}", s.globals.iter().find(|g| g.0 <= 1 && 1 < g.0 + g.1.max(1)).map_or("?1".into(), |g| format!("{}+{}", g.2, 1 - g.0)));
    for k in 1..v.len() { if v[k].starts_with("LI or DESC") && v[k - 1] == frame { v[k - 1] = "GA frame".into(); } }
    // the words of the frame around it that a nested procedure uses
    if slots && (catch || v.first().is_some_and(|t| t.starts_with("LKB"))) {
        if !catch { v[0] = "LKB".into(); }
        let mut seen: Vec<String> = vec![];
        for k in 1..v.len() {
            if v[k - 1] != "LL 0" { continue; }
            let Some((op, n)) = v[k].split_once(' ').filter(|t| matches!(t.0, "R" | "RD" | "W" | "WD" | "PS" | "PSD" | "ADDSB")) else { continue };
            let i = seen.iter().position(|x| x == n).unwrap_or_else(|| { seen.push(n.to_string()); seen.len() - 1 });
            v[k] = format!("{op} outer {i}");
        }
    }
    at.into_iter().zip(v).collect()
}
