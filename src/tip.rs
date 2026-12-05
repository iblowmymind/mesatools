//! TIP tables (Tajo's Terminal Interface Package): `mesatools tip`
//! compiles a .TIP source into the .TIPC form TIPTableWriter writes, and
//! `mesatools untip` turns a .TIPC back into TIP source.
//!
//! The compiler follows TIPTableBuilder.mesa (Tajo 15): the source is
//! first run through GPM (Strachey's General Purpose Macrogenerator, as
//! Tajo's GPMImpl implements it: [DEF,name,(body)], [name,args], ~n), then
//! parsed into the same term lists the builder makes.  The compiled
//! syntax is documented at the end of TIPTable.mesa.

use crate::keys::{key_code, key_name};
use anyhow::{anyhow, bail, Result};
use std::fmt::Write as _;

pub const VERSION: u8 = b'2';

// ------------------------------------------------------------------ model

#[derive(Clone, Debug, PartialEq)]
pub enum Res { Atom(String), Char, Int(i32), Str(Vec<u8>), Coords, Time, Keys }

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    KeyTrigger(u8, bool),     // key, up
    Mouse, Enter, Exit,
    Timeout(bool, u16),       // lt (BEFORE), msecs
    KeyEnable(u8, bool),
    KeyEnableList(Vec<(u8, bool)>),
    Pred(String),
    Char, Coords, Keys, Time, // the result-variable terms
    Nested(Vec<Choice>),
    Result(Vec<Res>),
}
pub type Choice = Vec<Term>;

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Small(Vec<Choice>),
    Fast { mouse: Choice, up: Vec<(u8, Choice)>, down: Vec<(u8, Choice)>, time: Choice, enter: Choice, exit: Choice },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Table {
    pub opaque: bool,
    pub mouse_all: bool,
    pub key_option: u8, // N, P, D
    pub ignore_up: bool, pub ignore_down: bool, pub ignore_move: bool,
    pub body: Body,
}

// ------------------------------------------------------------------ TIPC writer

pub fn write(t: &Table) -> Vec<u8> {
    let mut o = b"TIPTABLE".to_vec();
    o.push(VERSION);
    let flag = |b: bool| if b { b'T' } else { b'F' };
    o.push(flag(t.opaque));
    o.push(if t.mouse_all { b'A' } else { b'M' });
    o.push(t.key_option);
    o.push(flag(t.ignore_up)); o.push(flag(t.ignore_down)); o.push(flag(t.ignore_move));
    match &t.body {
        Body::Small(all) => { o.push(b'S'); series(&mut o, all); }
        Body::Fast { mouse, up, down, time, enter, exit } => {
            o.push(b'F');
            choice(&mut o, mouse);
            for (tag, arr) in [(b'U', up), (b'D', down)] {
                o.push(tag); o.push(b'(');
                for (k, c) in arr { if !c.is_empty() { o.push(b'('); o.push(*k); choice(&mut o, c); o.push(b')'); } }
                o.push(b')');
            }
            choice(&mut o, time); choice(&mut o, enter); choice(&mut o, exit);
        }
    }
    o
}
fn series(o: &mut Vec<u8>, cs: &[Choice]) { o.push(b'('); for c in cs { choice(o, c); } o.push(b')'); }
fn choice(o: &mut Vec<u8>, c: &Choice) { o.push(b'('); for t in c { term(o, t); } o.push(b')'); }
fn text(o: &mut Vec<u8>, s: &[u8]) { o.push(s.len().min(255) as u8); o.extend_from_slice(&s[..s.len().min(255)]); }
fn ud(up: bool) -> u8 { if up { b'U' } else { b'D' } }
fn term(o: &mut Vec<u8>, t: &Term) {
    match t {
        Term::KeyTrigger(k, up) => { o.push(b'1'); o.push(*k); o.push(ud(*up)); }
        Term::Mouse => o.push(b'2'),
        Term::Enter => o.push(b'a'),
        Term::Exit => o.push(b'b'),
        Term::Timeout(lt, ms) => { o.push(b'3'); o.push(if *lt { b'L' } else { b'G' }); o.push((ms >> 8) as u8); o.push(*ms as u8); }
        Term::KeyEnable(k, up) => { o.push(b'4'); o.push(*k); o.push(ud(*up)); }
        Term::KeyEnableList(l) => { o.push(b'c'); o.push(b'('); for (k, up) in l { o.push(b'4'); o.push(*k); o.push(ud(*up)); } o.push(b')'); }
        Term::Pred(p) => { o.push(b'5'); text(o, p.as_bytes()); }
        Term::Char => o.push(b'6'),
        Term::Coords => o.push(b'7'),
        Term::Nested(s) => { o.push(b'8'); series(o, s); }
        Term::Result(rs) => {
            o.push(b'9'); o.push(b'(');
            for r in rs {
                match r {
                    Res::Atom(a) => { o.push(b'1'); text(o, a.as_bytes()); }
                    Res::Char => o.push(b'2'),
                    Res::Int(i) => { let v = *i as u32; o.extend_from_slice(&[b'3', (v >> 8) as u8, v as u8, (v >> 24) as u8, (v >> 16) as u8]); }
                    Res::Str(s) => { o.push(b'4'); text(o, s); }
                    Res::Coords => o.push(b'5'),
                    Res::Time => o.push(b'6'),
                    Res::Keys => o.push(b'7'),
                }
            }
            o.push(b')');
        }
        Term::Time => o.push(b'0'),
        Term::Keys => o.push(b'k'),
    }
}

// ------------------------------------------------------------------ TIPC reader

struct Rd<'a> { b: &'a [u8], i: usize }
impl Rd<'_> {
    fn byte(&mut self) -> Result<u8> { let c = *self.b.get(self.i).ok_or_else(|| anyhow!("unexpected end of table"))?; self.i += 1; Ok(c) }
    fn expect(&mut self, c: u8) -> Result<()> {
        let at = self.i; let x = self.byte()?;
        if x != c { bail!("byte {at}: expected '{}', found {:#04x}", c as char, x); } Ok(())
    }
    fn flag(&mut self) -> Result<bool> { match self.byte()? { b'T' => Ok(true), b'F' => Ok(false), x => bail!("byte {}: bad flag {x:#04x}", self.i - 1) } }
    fn peek(&self) -> Option<u8> { self.b.get(self.i).copied() }
    fn text(&mut self) -> Result<Vec<u8>> { let n = self.byte()? as usize; let s = self.b.get(self.i..self.i + n).ok_or_else(|| anyhow!("text runs past the end"))?.to_vec(); self.i += n; Ok(s) }
    fn updown(&mut self) -> Result<bool> { match self.byte()? { b'U' => Ok(true), b'D' => Ok(false), x => bail!("byte {}: expected U or D, found {x:#04x}", self.i - 1) } }
    fn series(&mut self) -> Result<Vec<Choice>> {
        self.expect(b'(')?; let mut v = Vec::new();
        while self.peek() != Some(b')') { v.push(self.choice()?); }
        self.i += 1; Ok(v)
    }
    fn choice(&mut self) -> Result<Choice> {
        self.expect(b'(')?; let mut v = Vec::new();
        while self.peek() != Some(b')') { v.push(self.term()?); }
        self.i += 1; Ok(v)
    }
    fn term(&mut self) -> Result<Term> {
        let at = self.i;
        Ok(match self.byte()? {
            b'1' => { let k = self.byte()?; Term::KeyTrigger(k, self.updown()?) }
            b'2' => Term::Mouse,
            b'a' => Term::Enter,
            b'b' => Term::Exit,
            b'3' => { let lt = match self.byte()? { b'L' => true, b'G' => false, x => bail!("byte {}: bad timeout flavor {x:#04x}", self.i - 1) }; let h = self.byte()? as u16; Term::Timeout(lt, h << 8 | self.byte()? as u16) }
            b'4' => { let k = self.byte()?; Term::KeyEnable(k, self.updown()?) }
            b'c' => {
                self.expect(b'(')?; let mut l = Vec::new();
                while self.peek() != Some(b')') { self.expect(b'4')?; let k = self.byte()?; l.push((k, self.updown()?)); }
                self.i += 1; Term::KeyEnableList(l)
            }
            b'5' => Term::Pred(String::from_utf8_lossy(&self.text()?).into_owned()),
            b'6' => Term::Char,
            b'7' => Term::Coords,
            b'8' => Term::Nested(self.series()?),
            b'9' => {
                self.expect(b'(')?; let mut rs = Vec::new();
                while self.peek() != Some(b')') {
                    rs.push(match self.byte()? {
                        b'1' => Res::Atom(String::from_utf8_lossy(&self.text()?).into_owned()),
                        b'2' => Res::Char,
                        b'3' => { let b: Vec<u32> = (0..4).map(|_| self.byte().map(|x| x as u32)).collect::<Result<_>>()?; Res::Int((b[0] << 8 | b[1] | b[2] << 24 | b[3] << 16) as i32) }
                        b'4' => Res::Str(self.text()?),
                        b'5' => Res::Coords,
                        b'6' => Res::Time,
                        b'7' => Res::Keys,
                        x => bail!("byte {}: unknown result kind {x:#04x}", self.i - 1),
                    });
                }
                self.i += 1; Term::Result(rs)
            }
            b'0' => Term::Time,
            b'k' => Term::Keys,
            x => bail!("byte {at}: unknown term kind {x:#04x}"),
        })
    }
}

pub fn read(b: &[u8]) -> Result<Table> {
    if !b.starts_with(b"TIPTABLE") { bail!("not a compiled TIP table (no TIPTABLE header)"); }
    let mut r = Rd { b, i: 8 };
    let v = r.byte()?;
    if v != VERSION { bail!("TIP table version '{}' (this reads version '{}')", v as char, VERSION as char); }
    let opaque = r.flag()?;
    let mouse_all = match r.byte()? { b'A' => true, b'M' => false, x => bail!("bad mouse option {x:#04x}") };
    let key_option = r.byte()?;
    if !b"NPD".contains(&key_option) { bail!("bad key option {key_option:#04x}"); }
    let (ignore_up, ignore_down, ignore_move) = (r.flag()?, r.flag()?, r.flag()?);
    let body = match r.byte()? {
        b'S' => Body::Small(r.series()?),
        b'F' => {
            let mouse = r.choice()?;
            let arr = |tag: u8, r: &mut Rd| -> Result<Vec<(u8, Choice)>> {
                r.expect(tag)?; r.expect(b'(')?; let mut v = Vec::new();
                while r.peek() != Some(b')') { r.expect(b'(')?; let k = r.byte()?; let c = r.choice()?; r.expect(b')')?; v.push((k, c)); }
                r.i += 1; Ok(v)
            };
            let up = arr(b'U', &mut r)?;
            let down = arr(b'D', &mut r)?;
            Body::Fast { mouse, up, down, time: r.choice()?, enter: r.choice()?, exit: r.choice()? }
        }
        x => bail!("bad table variant {x:#04x}"),
    };
    Ok(Table { opaque, mouse_all, key_option, ignore_up, ignore_down, ignore_move, body })
}

// ------------------------------------------------------------------ decompiler

fn kn(k: u8) -> String { key_name(k).map(String::from).unwrap_or_else(|| format!("Key{k}")) }
fn kud(k: u8, up: bool) -> String { format!("{} {}", kn(k), if up { "Up" } else { "Down" }) }

fn tip_string(s: &[u8]) -> String {
    let mut o = String::from("\"");
    for &c in s {
        match c {
            b'"' => o.push_str("\\\""), b'\\' => o.push_str("\\\\"),
            b'\r' => o.push_str("\\n"), b'\t' => o.push_str("\\t"), 8 => o.push_str("\\b"), 12 => o.push_str("\\f"), 10 => o.push_str("\\l"),
            0x20..=0x7E => o.push(c as char),
            _ => { let _ = write!(o, "\\{:03o}", c); }
        }
    }
    o.push('"');
    o
}

fn res_text(r: &Res) -> String {
    match r {
        Res::Atom(a) => a.clone(), Res::Char => "CHAR".into(), Res::Int(i) => i.to_string(), Res::Str(s) => tip_string(s),
        Res::Coords => "COORDS".into(), Res::Time => "TIME".into(), Res::Keys => "KEYS".into(),
    }
}

fn is_trigger(t: &Term) -> bool { matches!(t, Term::KeyTrigger(..) | Term::Mouse | Term::Enter | Term::Exit | Term::Timeout(..)) }
fn is_enable(t: &Term) -> bool { matches!(t, Term::KeyEnable(..) | Term::KeyEnableList(..) | Term::Pred(_)) }

/// Render a trigger term (with its timeout) at `ts[i..]`; returns the next index.
fn trigger_text(ts: &[Term], mut i: usize, o: &mut String) -> usize {
    let timeout = if let Term::Timeout(lt, ms) = ts[i] { i += 1; Some((lt, ms)) } else { None };
    match ts.get(i) {
        Some(Term::KeyTrigger(k, up)) => o.push_str(&kud(*k, *up)),
        Some(Term::Mouse) => o.push_str("MOUSE"),
        Some(Term::Enter) => o.push_str("ENTER"),
        Some(Term::Exit) => o.push_str("EXIT"),
        _ => o.push_str("?"),
    }
    if let Some((lt, ms)) = timeout { let _ = write!(o, " {} {ms}", if lt { "BEFORE" } else { "AFTER" }); }
    i + 1
}

fn enable_text(t: &Term) -> String {
    match t {
        Term::KeyEnable(k, up) => kud(*k, *up),
        Term::KeyEnableList(l) => l.iter().map(|(k, up)| kud(*k, *up)).collect::<Vec<_>>().join(" | "),
        Term::Pred(p) => p.clone(),
        _ => "?".into(),
    }
}

/// The part of a choice after its trigger or enable: AND .., WHILE .., => statement.
fn expression_text(ts: &[Term], i: usize, ind: usize, o: &mut String) {
    match ts.get(i) {
        Some(t) if is_trigger(t) => { o.push_str(" AND "); let j = trigger_text(ts, i, o); expression_text(ts, j, ind, o); }
        Some(t) if is_enable(t) => { o.push_str(" WHILE "); o.push_str(&enable_text(t)); expression_text(ts, i + 1, ind, o); }
        _ => { o.push_str(" => "); statement_text(&ts[i.min(ts.len())..], ind, o); }
    }
}

fn statement_text(ts: &[Term], ind: usize, o: &mut String) {
    if let Some(Term::Nested(series)) = ts.first() {
        let enable = series.first().and_then(|c| c.first()).map(is_enable).unwrap_or(false);
        let _ = write!(o, "SELECT {} FROM", if enable { "ENABLE" } else { "TRIGGER" });
        series_text(series, enable, ind + 2, o);
        return;
    }
    let rs: Vec<String> = ts.iter().filter_map(|t| if let Term::Result(rs) = t { Some(rs.iter().map(res_text).collect::<Vec<_>>()) } else { None }).flatten().collect();
    o.push_str(&rs.join(", "));
}

fn series_text(cs: &[Choice], enable: bool, ind: usize, o: &mut String) {
    let pad = " ".repeat(ind);
    let mut ended = false;
    for c in cs {
        let _ = write!(o, "\n{pad}");
        match c.first() {
            Some(t) if !enable && is_trigger(t) => { let j = trigger_text(c, 0, o); expression_text(c, j, ind, o); o.push(';'); }
            Some(t) if enable && is_enable(t) => { o.push_str(&enable_text(t)); expression_text(c, 1, ind, o); o.push(';'); }
            _ => { o.push_str("ENDCASE => "); statement_text(c, ind, o); ended = true; }
        }
    }
    if !ended { let _ = write!(o, "\n{pad}ENDCASE"); }
}

pub fn decompile(t: &Table, source: &str) -> String {
    let mut o = String::new();
    let _ = writeln!(o, "-- {source}: decompiled by mesatools untip (macros and comments are not recorded in a .TIPC)");
    let mut opts = Vec::new();
    if matches!(t.body, Body::Fast { .. }) { opts.push("Fast"); }
    match t.key_option { b'P' => opts.push("PrintKeys"), b'D' => opts.push("DefaultKeys"), _ => {} }
    if t.mouse_all { opts.push("FastMouse"); }
    if t.opaque { let _ = writeln!(o, "-- compiled opaque (mesatools tip --opaque)"); }
    if !opts.is_empty() { let _ = writeln!(o, "OPTIONS {};", opts.join(", ")); }
    let choices: Vec<Choice> = match &t.body {
        Body::Small(all) => all.clone(),
        Body::Fast { mouse, up, down, time, enter, exit } => {
            let mut v = Vec::new();
            let with = |first: Vec<Term>, rest: &Choice| { let mut c = first; c.extend(rest.iter().cloned()); c };
            if !mouse.is_empty() { v.push(with(vec![Term::Mouse], mouse)); }
            for (k, c) in up { v.push(with(vec![Term::KeyTrigger(*k, true)], c)); }
            for (k, c) in down { v.push(with(vec![Term::KeyTrigger(*k, false)], c)); }
            if !time.is_empty() { let _ = writeln!(o, "-- (the table's time entry is not expressible in TIP source and was dropped)"); }
            if !enter.is_empty() { v.push(with(vec![Term::Enter], enter)); }
            if !exit.is_empty() { v.push(with(vec![Term::Exit], exit)); }
            v
        }
    };
    o.push_str("\nSELECT TRIGGER FROM");
    series_text(&choices, false, 2, &mut o);
    o.push_str(".\n");
    o
}

// ------------------------------------------------------------------ GPM

const MAX_INDEX: i32 = 0o7777;
const MARK: i32 = 0o377;
const EOI: i32 = 0;

/// Expand GPM macros exactly as Tajo's GPMImpl does.
pub fn gpm(input: &[u8]) -> Result<Vec<u8>> {
    let mut st = vec![0i32; 5000];
    let init: [i32; 21] = [MAX_INDEX, 4, 'D' as i32, 'E' as i32, 'F' as i32, -1, 0, 4, 'V' as i32, 'A' as i32, 'L' as i32, -2, 6, 7,
        'U' as i32, 'P' as i32, 'D' as i32, 'A' as i32, 'T' as i32, 'E' as i32, -3];
    st[..21].copy_from_slice(&init);
    let (mut s, mut e, mut h, mut p, mut f, mut c) = (21usize, 12usize, 0usize, 0usize, 0usize, 0usize);
    let mut w: usize;
    let mut q = 1usize;
    let mut a: i32;
    let mut inp = 0usize;
    let mut out = Vec::new();
    let pos = |inp: usize| format!("at input byte {inp}");

    macro_rules! next_ch { () => {{
        if c == 0 { a = if inp < input.len() { inp += 1; input[inp - 1] as i32 } else { EOI }; }
        else { a = st[c]; c += 1; }
    }}; }
    macro_rules! load { () => {{
        if h == 0 { out.push(a as u8); } else { if s >= st.len() { st.resize(st.len() * 2, 0); } st[s] = a; s += 1; }
    }}; }
    macro_rules! find { ($x:expr) => {{
        let mut ptr = e;
        w = $x;
        loop {
            let len = st[w] as usize;
            if (0..len).all(|r| st[w + r] == st[ptr + r + 1]) { w = ptr + 1 + len; break; }
            ptr = st[ptr] as usize;
            if ptr as i32 == MAX_INDEX {
                let name: String = (1..st[$x] as usize).map(|r| (st[$x + r] as u8) as char).collect();
                bail!("GPM: undefined macro name {name:?} {}", pos(inp));
            }
        }
    }}; }
    macro_rules! end_fn { () => {{
        if f > p { bail!("GPM: terminator in argument list {} (a missing ']' or quote?)", pos(inp)); }
        let mut y = s;
        st[s] = e as i32;
        let len = st[p - 1] as usize;
        while st[y] as usize >= p - 1 + len { let next = st[y] as usize; st[y] = (next - len) as i32; y = next; }
        w = st[y] as usize;
        while w > p - 1 { w = st[w] as usize; }
        st[y] = w as i32;
        e = st[s] as usize;
        if h != 0 { if h > p { h -= len; } else { st[h] -= len as i32; } }
        c = st[p + 1] as usize;
        s -= len;
        let mut y = p - 1;
        w = p - 1 + len;
        p = st[p] as usize;
        while y != s { st[y] = st[w]; y += 1; w += 1; }
    }}; }

    loop {
        if s + 8 >= st.len() { st.resize(st.len() * 2, 0); }
        let mut flag = false;
        next_ch!();
        if a == '(' as i32 { q += 1; flag = true; }
        else if a == '[' as i32 {
            st[s] = h as i32; st[s + 1] = f as i32; st[s + 2] = 0; st[s + 3] = 0;
            h = s + 3; f = s + 1; s += 4;
            continue;
        } else if a == ',' as i32 && h != 0 {
            st[h] = (s - h) as i32 - st[h];
            st[s] = 0; h = s; s += 1;
            continue;
        } else if a == ']' as i32 && h != 0 {
            let oldstf1 = st[f - 1] as usize;
            let oldstf = st[f] as usize;
            st[h] = (s - h) as i32;
            st[s] = MARK;
            st[f - 1] = (s - f + 2) as i32;
            st[f] = p as i32;
            st[f + 1] = c as i32;
            p = f; h = oldstf1; f = oldstf; s += 1;
            if h != 0 { st[h] += st[p - 1]; }
            find!(p + 2);
            if st[w] < 0 {
                match -st[w] {
                    1 => { // DEF
                        if h != 0 { st[h] = st[h] - st[p - 1] + 6; }
                        st[p - 1] = 6; st[p + 5] = e as i32; e = p + 5;
                    }
                    2 => { // VAL
                        find!(p + 6);
                        while st[w + 1] != MARK { a = st[w + 1]; w += 1; load!(); }
                    }
                    _ => { // UPDATE
                        find!(p + 9);
                        let y = p + 9 + st[p + 9] as usize;
                        if st[y] > st[w] { bail!("GPM: UPDATE argument too long {}", pos(inp)); }
                        for r in 1..=st[y] as usize { st[w + r] = st[y + r]; }
                    }
                }
                end_fn!();
                continue;
            }
            c = w + 1;
            continue;
        } else if a == '~' as i32 && p != 0 {
            next_ch!();
            if !(('0' as i32)..=('9' as i32)).contains(&a) { bail!("GPM: bad argument number after ~ {}", pos(inp)); }
            w = p + 2;
            let mut null = false;
            for _ in 0..(a - '0' as i32) { w += st[w] as usize; if st[w] == MARK { null = true; break; } }
            if null || st[w] == MARK { continue; }
            for r in 1..st[w] as usize { a = st[w + r]; load!(); }
            continue;
        } else if a == MARK { end_fn!(); continue; }
        else if a == EOI && c == 0 {
            if h != 0 { bail!("GPM: end of input inside a macro call"); }
            return Ok(out);
        }
        // copy literals
        loop {
            if flag { flag = false; } else { load!(); if q == 1 { break; } }
            next_ch!();
            if a == '(' as i32 { q += 1; continue; }
            if a == EOI && c == 0 { bail!("GPM: end of input inside a quoted string"); }
            if a != ')' as i32 { continue; }
            q -= 1;
            if q == 1 { break; }
        }
    }
}

// ------------------------------------------------------------------ TIP source parser

#[derive(Clone, Debug, PartialEq)]
enum Tok { Word(String), Num(u32), Str(Vec<u8>), Semi, Comma, Greater, Dot, Bar, Arrow, LCurly, RCurly, Illegal(u8), End }

struct Lexer { b: Vec<u8>, i: usize }
impl Lexer {
    fn new(src: &[u8]) -> Lexer {
        // comments: "--" to end of line or to the next "--"
        let mut b = Vec::with_capacity(src.len());
        let mut i = 0;
        while i < src.len() {
            if src[i] == b'-' && src.get(i + 1) == Some(&b'-') {
                i += 2;
                while i < src.len() {
                    if src[i] == b'\r' || src[i] == b'\n' { i += 1; break; }
                    if src[i] == b'-' { i += 1; if i < src.len() && (src[i] == b'-' || src[i] == b'\r' || src[i] == b'\n') { i += 1; break; } continue; }
                    i += 1;
                }
                b.push(b' ');
                continue;
            }
            b.push(src[i]);
            i += 1;
        }
        Lexer { b, i: 0 }
    }
    fn next(&mut self) -> Result<(Tok, usize)> {
        while self.i < self.b.len() && (self.b[self.i] as char).is_ascii_whitespace() { self.i += 1; }
        let at = self.i;
        let Some(&ch) = self.b.get(self.i) else { return Ok((Tok::End, at)) };
        self.i += 1;
        let t = match ch {
            b'0'..=b'9' => {
                let mut n: u32 = (ch - b'0') as u32;
                while let Some(d @ b'0'..=b'9') = self.b.get(self.i).copied() { n = n * 10 + (d - b'0') as u32; self.i += 1; }
                Tok::Num(n)
            }
            b'a'..=b'z' | b'A'..=b'Z' => {
                let mut s = String::from(ch as char);
                while let Some(d) = self.b.get(self.i).copied() { if d.is_ascii_alphanumeric() { s.push(d as char); self.i += 1; } else { break; } }
                Tok::Word(s)
            }
            b'"' => {
                let mut s = Vec::new();
                loop {
                    let Some(&c) = self.b.get(self.i) else { bail!("unterminated string at byte {at}") };
                    self.i += 1;
                    if c == b'"' { break; }
                    if c == b'\\' {
                        let e = *self.b.get(self.i).ok_or_else(|| anyhow!("bad escape at byte {}", self.i))?;
                        self.i += 1;
                        s.push(match e {
                            b'n' | b'N' | b'r' | b'R' => b'\r', b't' | b'T' => b'\t', b'b' | b'B' => 8, b'f' | b'F' => 12, b'l' | b'L' => 10,
                            b'\\' | b'\'' | b'"' => e,
                            b'0'..=b'3' => {
                                let d1 = *self.b.get(self.i).unwrap_or(&0); let d2 = *self.b.get(self.i + 1).unwrap_or(&0);
                                if !(b'0'..=b'7').contains(&d1) || !(b'0'..=b'7').contains(&d2) { bail!("illegal character following \\ in string at byte {}", self.i); }
                                self.i += 2;
                                (e - b'0') * 64 + (d1 - b'0') * 8 + (d2 - b'0')
                            }
                            _ => bail!("illegal character following \\ in string at byte {}", self.i - 1),
                        });
                        continue;
                    }
                    s.push(c);
                }
                Tok::Str(s)
            }
            b';' => Tok::Semi, b',' => Tok::Comma, b'>' => Tok::Greater, b'.' => Tok::Dot, b'|' => Tok::Bar,
            b'{' => Tok::LCurly, b'}' => Tok::RCurly,
            b'=' if self.b.get(self.i) == Some(&b'>') => { self.i += 1; Tok::Arrow }
            c => Tok::Illegal(c),
        };
        Ok((t, at))
    }
}

const RESERVED: [&str; 26] = ["OPTIONS", "Small", "Fast", "FastMouse", "SlowMouse", "PrintKeys", "DefaultKeys", "Opaque", "SELECT", "TRIGGER",
    "ENABLE", "FROM", "ENDCASE", "END", "WHILE", "AND", "Up", "Down", "MOUSE", "AFTER", "BEFORE", "CHAR", "COORDS", "TIME", "ENTER", "EXIT"];

struct Parser { lx: Lexer, tok: Tok, at: usize, fast: bool, fast_mouse: bool, key_option: u8 }

impl Parser {
    fn scan(&mut self) -> Result<()> { let (t, at) = self.lx.next()?; self.tok = t; self.at = at; Ok(()) }
    fn err<T>(&self, msg: &str) -> Result<T> {
        let line = self.lx.b[..self.at.min(self.lx.b.len())].iter().filter(|&&c| c == b'\r' || c == b'\n').count() + 1;
        bail!("{msg} at line {line} of the macro-expanded source (found {:?})", self.tok)
    }
    fn is(&self, w: &str) -> bool { matches!(&self.tok, Tok::Word(x) if x == w) }
    fn reserved(&self) -> bool { matches!(&self.tok, Tok::Word(x) if RESERVED.contains(&x.as_str()) || x == "KEYS") }
    fn key(&self) -> Option<u8> { if let Tok::Word(x) = &self.tok { if !RESERVED.contains(&x.as_str()) { return key_code(x); } } None }

    fn options(&mut self) -> Result<()> {
        self.scan()?;
        loop {
            match &self.tok {
                Tok::Word(w) => match w.as_str() {
                    "Fast" => self.fast = true, "Small" => self.fast = false,
                    "DefaultKeys" => self.key_option = b'D', "PrintKeys" => self.key_option = b'P',
                    "FastMouse" => self.fast_mouse = true, "SlowMouse" => self.fast_mouse = false,
                    _ => return self.err("illegal option"),
                },
                _ => return self.err("illegal option"),
            }
            self.scan()?;
            match self.tok { Tok::Semi => break, Tok::Comma => {}, _ => return self.err("; expected") }
            self.scan()?;
        }
        self.scan()
    }

    fn trigger_series(&mut self) -> Result<Vec<Choice>> { self.series(false) }
    fn series(&mut self, enable: bool) -> Result<Vec<Choice>> {
        if !self.is("FROM") { return self.err(if enable { "FROM expected" } else { "FROM expected" }); }
        self.scan()?;
        let mut v = Vec::new();
        loop {
            if self.is("ENDCASE") { self.scan()?; if let Some(c) = self.final_choice()? { v.push(c); } return Ok(v); }
            let c = if enable { self.enable_choice()? } else { self.trigger_choice()? };
            v.push(c);
            match self.tok {
                Tok::Semi => { self.scan()?; }
                _ if self.is("ENDCASE") => {}
                _ => return self.err("ENDCASE or ; expected"),
            }
        }
    }
    fn final_choice(&mut self) -> Result<Option<Choice>> {
        if self.tok == Tok::Arrow { self.scan()?; Ok(Some(self.statement()?)) } else { Ok(None) }
    }
    fn trigger_choice(&mut self) -> Result<Choice> { let mut t = self.trigger_term()?; t.extend(self.expression()?); Ok(t) }
    fn enable_choice(&mut self) -> Result<Choice> { let mut t = vec![self.enable_term()?]; t.extend(self.expression()?); Ok(t) }
    fn trigger_term(&mut self) -> Result<Vec<Term>> {
        let t = if let Some(k) = self.key() { let (k, up) = self.keystate(k)?; Term::KeyTrigger(k, up) }
            else if self.is("MOUSE") { self.scan()?; Term::Mouse }
            else if self.is("ENTER") { self.scan()?; Term::Enter }
            else if self.is("EXIT") { self.scan()?; Term::Exit }
            else { return self.err("KeyIdent, MOUSE, ENTER or EXIT expected") };
        if self.is("BEFORE") || self.is("AFTER") {
            let lt = self.is("BEFORE");
            self.scan()?;
            let Tok::Num(n) = self.tok else { return self.err("Number expected") };
            self.scan()?;
            return Ok(vec![Term::Timeout(lt, n as u16), t]);
        }
        Ok(vec![t])
    }
    fn keystate(&mut self, k: u8) -> Result<(u8, bool)> {
        self.scan()?;
        if self.is("Up") { self.scan()?; Ok((k, true)) } else if self.is("Down") { self.scan()?; Ok((k, false)) } else { self.err("Up or Down expected") }
    }
    fn enable_term(&mut self) -> Result<Term> {
        if let Some(k) = self.key() {
            let mut l = vec![self.keystate(k)?];
            while self.tok == Tok::Bar {
                self.scan()?;
                let Some(k) = self.key() else { return self.err("Key or Ident expected") };
                l.push(self.keystate(k)?);
            }
            return Ok(if l.len() == 1 { Term::KeyEnable(l[0].0, l[0].1) } else { Term::KeyEnableList(l) });
        }
        if let Tok::Word(w) = &self.tok { if !self.reserved() { let w = w.clone(); self.scan()?; return Ok(Term::Pred(w)); } }
        self.err("Key or Ident expected")
    }
    fn expression(&mut self) -> Result<Vec<Term>> {
        if self.is("AND") { self.scan()?; return self.trigger_choice(); }
        if self.is("WHILE") { self.scan()?; return self.enable_choice(); }
        if self.tok == Tok::Arrow { self.scan()?; return self.statement(); }
        self.err("AND, WHILE, => expected")
    }
    fn statement(&mut self) -> Result<Vec<Term>> {
        if self.is("SELECT") {
            self.scan()?;
            if self.is("TRIGGER") { self.scan()?; return Ok(vec![Term::Nested(self.series(false)?)]); }
            if self.is("ENABLE") { self.scan()?; return Ok(vec![Term::Nested(self.series(true)?)]); }
            return self.err("TRIGGER or ENABLE expected");
        }
        let (results, mut chain) = self.results()?;
        store(&results, &mut chain)?;
        Ok(chain)
    }
    /// Results ::= ResultItem | ResultItem , Results | ResultItem Expression | { ResultItem* }
    fn results(&mut self) -> Result<(Vec<Res>, Vec<Term>)> {
        if self.tok == Tok::LCurly {
            self.scan()?;
            let mut list = Vec::new(); let mut chain = Vec::new();
            loop {
                let (r, t) = self.result_item()?;
                list.push(r); chain.extend(t);
                if self.tok == Tok::RCurly { self.scan()?; chain.push(Term::Result(Vec::new())); return Ok((list, chain)); }
            }
        }
        let (r, t) = self.result_item()?;
        let mut list = vec![r]; let mut chain: Vec<Term> = t.into_iter().collect();
        if self.tok == Tok::Comma {
            self.scan()?;
            let (l2, c2) = self.results()?;
            list.extend(l2); chain.extend(c2);
        } else if self.is("AND") || self.is("WHILE") || self.tok == Tok::Arrow {
            chain.extend(self.expression()?);
        } else {
            chain.push(Term::Result(Vec::new()));
        }
        Ok((list, chain))
    }
    fn result_item(&mut self) -> Result<(Res, Option<Term>)> {
        let r = match &self.tok {
            Tok::Word(w) if w == "CHAR" => (Res::Char, Some(Term::Char)),
            Tok::Word(w) if w == "COORDS" => (Res::Coords, Some(Term::Coords)),
            Tok::Word(w) if w == "KEYS" => (Res::Keys, Some(Term::Keys)),
            Tok::Word(w) if w == "TIME" => (Res::Time, Some(Term::Time)),
            Tok::Word(w) => (Res::Atom(w.clone()), None),
            Tok::Num(n) => (Res::Int(*n as i32), None),
            Tok::Str(s) => (Res::Str(s.clone()), None),
            _ => return self.err("error in Action"),
        };
        self.scan()?;
        Ok(r)
    }
}

/// Store: give every result leaf of `tree` the list `results`.
fn store(results: &[Res], tree: &mut [Term]) -> Result<()> {
    for t in tree.iter_mut() {
        match t {
            Term::Nested(series) => for c in series.iter_mut() { store(results, c)?; },
            Term::Result(l) => {
                if !l.is_empty() { bail!("sorry, results only at leaves implemented"); }
                *l = results.to_vec();
            }
            _ => {}
        }
    }
    Ok(())
}

/// Compile TIP source text (bytes, CR or LF line ends) into a table.
pub fn compile(src: &[u8], opaque: bool) -> Result<Table> {
    let expanded = gpm(src)?;
    let mut p = Parser { lx: Lexer::new(&expanded), tok: Tok::End, at: 0, fast: false, fast_mouse: false, key_option: b'N' };
    p.scan()?;
    if p.is("OPTIONS") { p.options()?; }
    if !p.is("SELECT") { return p.err("OPTIONS or SELECT expected"); }
    p.scan()?;
    if !p.is("TRIGGER") { return p.err("TRIGGER expected"); }
    p.scan()?;
    let series = p.trigger_series()?;
    if p.tok != Tok::Dot { return p.err("'.' expected"); }

    let (mut iu, mut id, mut im) = (true, true, true);
    let body = if p.fast {
        let (mut mouse, mut enter, mut exit) = (Vec::new(), Vec::new(), Vec::new());
        let mut up: Vec<(u8, Choice)> = Vec::new();
        let mut down: Vec<(u8, Choice)> = Vec::new();
        for c in &series {
            let rest = c[1..].to_vec();
            match c.first() {
                Some(Term::KeyTrigger(k, true)) => { iu = false; if up.iter().any(|x| x.0 == *k) { bail!("{} Up entry must not occur more than once in table", kn(*k)); } up.push((*k, rest)); }
                Some(Term::KeyTrigger(k, false)) => { id = false; if down.iter().any(|x| x.0 == *k) { bail!("{} Down entry must not occur more than once in table", kn(*k)); } down.push((*k, rest)); }
                Some(Term::Mouse) => { im = false; if !mouse.is_empty() { bail!("MOUSE/ENTER/EXIT entries must not occur more than once in table"); } mouse = rest; }
                Some(Term::Enter) => { im = false; if !enter.is_empty() { bail!("MOUSE/ENTER/EXIT entries must not occur more than once in table"); } enter = rest; }
                Some(Term::Exit) => { im = false; if !exit.is_empty() { bail!("MOUSE/ENTER/EXIT entries must not occur more than once in table"); } exit = rest; }
                Some(Term::Timeout(..)) => bail!("a timeout is not allowed on a top-level trigger of a Fast table"),
                _ => {}
            }
        }
        up.sort_by_key(|x| x.0);
        down.sort_by_key(|x| x.0);
        Body::Fast { mouse, up, down, time: Vec::new(), enter, exit }
    } else {
        for c in &series {
            match c.first() {
                Some(Term::KeyTrigger(_, true)) => iu = false,
                Some(Term::KeyTrigger(_, false)) => id = false,
                Some(Term::Mouse | Term::Enter | Term::Exit) => im = false,
                Some(Term::Timeout(..)) => bail!("a timeout is not allowed on a top-level trigger"),
                _ => {}
            }
        }
        Body::Small(series)
    };
    Ok(Table { opaque: opaque && p.key_option == b'N', mouse_all: p.fast_mouse, key_option: p.key_option, ignore_up: iu, ignore_down: id, ignore_move: im, body })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gpm_def_and_call() {
        let src = b"[DEF,Twice,(~1 ~1)][Twice,ab] (q,uoted)";
        assert_eq!(gpm(src).unwrap(), b"ab ab q,uoted".to_vec());
    }

    #[test]
    fn compile_write_read_decompile() {
        let src = b"[DEF,T,(200)]\nSELECT TRIGGER FROM\n  MOUSE => COORDS, Track;\n  Point Down => SELECT TRIGGER FROM\n    Adjust Down BEFORE [T] => Chord;\n    ENDCASE => Point;\n  ENDCASE.\n";
        let t = compile(src, false).unwrap();
        let bytes = write(&t);
        assert!(bytes.starts_with(b"TIPTABLE2FMNTFFS"));
        let back = read(&bytes).unwrap();
        assert_eq!(back, t);
        let again = compile(decompile(&back, "x").as_bytes(), false).unwrap();
        assert_eq!(write(&again), bytes);
    }
}
