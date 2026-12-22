//! `assemble`: turns a listing written by `disassemble` back into
//! PrincOps 4.0 code and puts it into the BCD the listing was made from.
//!
//! A listing holds every byte of a module's code (or, for packaged code,
//! every byte the flow analysis reached): one line per instruction, with
//! its pc, its bytes, its mnemonic and its operands, and hex lines for
//! data.  It does not hold the module's links, entry vector, frame size or
//! symbols, so `assemble` patches the code of an existing BCD instead of
//! writing a new one.  That BCD is either given next to the listing, or
//! rebuilt from the listing itself, unless it is a `--code-only` one: a full
//! listing ends with the rest of the file, in `--=` lines (see
//! `full_section`).
//!
//! Each line is put at the pc it is listed at; nothing is relocated.  The
//! mnemonic and operands are what count: the raw byte column is only used
//! to check that the listing was made from this BCD.  A byte no line
//! covers keeps the BCD's value.  Lines may run past the end of a module's
//! code into the unused rest of its code segment, which makes the code
//! longer (a patch area).

use crate::bcd::*;
use crate::disasm::module_code;
use crate::opcodes::{ESC, MOP};
use crate::words::*;
use anyhow::{bail, Result};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use std::sync::OnceLock;

// ------------------------------------------------------------------ opcodes

/// An instruction's opcode: a main opcode, ESC alpha (2 bytes) or ESCL
/// alpha (3 bytes, one operand), as `disasm::decode` names them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op { Main(u8), Esc(u8), EscL(u8) }

const ESC_OP: u8 = 0o370;
const ESCL_OP: u8 = 0o371;

impl Op {
    /// Instruction length in bytes (the disassembler's: an undefined main
    /// opcode is one byte).
    pub fn len(self) -> usize {
        match self {
            Op::Main(o) => (MOP[o as usize].1 as usize).max(1),
            Op::Esc(_) => 2,
            Op::EscL(_) => 3,
        }
    }
    fn prefix(self) -> Vec<u8> {
        match self {
            Op::Main(o) => vec![o],
            Op::Esc(a) => vec![ESC_OP, a],
            Op::EscL(a) => vec![ESCL_OP, a],
        }
    }
    fn operand_count(self) -> usize { self.len() - self.prefix().len() }
    /// The name `disasm::decode` prints.
    pub fn name(self) -> String {
        match self {
            Op::Main(o) => { let n = MOP[o as usize].0; if n.is_empty() { format!("?{o:o}") } else { n.to_string() } }
            Op::Esc(a) => esc_name(a),
            Op::EscL(a) => format!("{}/L", esc_name(a)),
        }
    }
}

fn esc_name(a: u8) -> String {
    let n = ESC[a as usize].0;
    if n.is_empty() { format!("ESC{a:o}B") } else { n.to_string() }
}

fn names() -> &'static HashMap<String, Op> {
    static T: OnceLock<HashMap<String, Op>> = OnceLock::new();
    T.get_or_init(|| {
        let mut m = HashMap::new();
        for o in 0..=255u8 {
            if o == ESC_OP || o == ESCL_OP { continue; }
            if !MOP[o as usize].0.is_empty() { m.insert(MOP[o as usize].0.to_ascii_uppercase(), Op::Main(o)); }
        }
        for a in 0..=255u8 {
            let n = ESC[a as usize].0;
            if !n.is_empty() {
                m.insert(n.to_ascii_uppercase(), Op::Esc(a));
                m.insert(format!("{}/L", n.to_ascii_uppercase()), Op::EscL(a));
            }
        }
        m
    })
}

/// The opcode a mnemonic names: a name from the opcode tables (any case),
/// `?NNN` (an undefined main opcode, octal), `ESCNNNB` (an ESC alpha,
/// octal), or either ESC form with `/L` for ESCL.
pub fn lookup(name: &str) -> Option<Op> {
    let up = name.to_ascii_uppercase();
    if let Some(&op) = names().get(&up) { return Some(op); }
    if let Some(o) = up.strip_prefix('?') {
        return u8::from_str_radix(o, 8).ok().filter(|&o| MOP[o as usize].0.is_empty()).map(Op::Main);
    }
    let (body, long) = match up.strip_suffix("/L") { Some(b) => (b, true), None => (up.as_str(), false) };
    let a = body.strip_prefix("ESC")?.strip_suffix('B')?;
    let a = u8::from_str_radix(a, 8).ok()?;
    Some(if long { Op::EscL(a) } else { Op::Esc(a) })
}

// ------------------------------------------------------------------ operands

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    /// A number.
    Num(i64),
    /// A jump target pc (`-> 0x1a`).
    Target(i64),
}

/// A number: decimal (octal in an octal listing), `0x` hex, `0o` octal,
/// Mesa's `B` suffix for octal and `D` for decimal, with an optional sign.
pub fn parse_number(s: &str, octal: bool) -> Option<i64> {
    let (neg, s) = match s.strip_prefix('-') { Some(r) => (true, r), None => (false, s.strip_prefix('+').unwrap_or(s)) };
    if s.is_empty() { return None; }
    let v = if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i64::from_str_radix(h, 16).ok()?
    } else if let Some(o) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        i64::from_str_radix(o, 8).ok()?
    } else if let Some(o) = s.strip_suffix('B').or_else(|| s.strip_suffix('b')) {
        i64::from_str_radix(o, 8).ok()?
    } else if let Some(d) = s.strip_suffix('D').or_else(|| s.strip_suffix('d')) {
        d.parse().ok()?
    } else {
        i64::from_str_radix(s, if octal { 8 } else { 10 }).ok()?
    };
    Some(if neg { -v } else { v })
}

/// Operand tokens: numbers, and `->` followed by a pc (hex by default, as
/// the listing prints pcs).
pub fn parse_operands(tokens: &[&str], octal: bool) -> Result<Vec<Operand>> {
    let mut out = Vec::new();
    let mut i = 0;
    let pc = |s: &str| -> Option<i64> {
        if s.starts_with("0x") || s.starts_with("0X") || s.ends_with('B') || s.ends_with('D') { parse_number(s, false) }
        else { i64::from_str_radix(s, 16).ok() }
    };
    while i < tokens.len() {
        let t = tokens[i];
        if let Some(rest) = t.strip_prefix("->") {
            let s = if rest.is_empty() { i += 1; tokens.get(i).copied().unwrap_or("") } else { rest };
            match pc(s) { Some(v) => out.push(Operand::Target(v)), None => bail!("bad jump target {s:?}") }
        } else {
            match parse_number(t, octal) { Some(v) => out.push(Operand::Num(v)), None => bail!("bad operand {t:?}") }
        }
        i += 1;
    }
    Ok(out)
}

fn byte(v: i64, what: &str) -> Result<u8> {
    if (-128..=255).contains(&v) { Ok(v as u8) } else { bail!("{what} {v} does not fit in a byte") }
}

/// Encode one instruction at `pc`.
pub fn encode(op: Op, operands: &[Operand], pc: usize) -> Result<Vec<u8>> {
    let name = op.name();
    let n = op.operand_count();
    let mut out = op.prefix();
    let targets: Vec<i64> = operands.iter().filter_map(|o| if let Operand::Target(t) = o { Some(*t) } else { None }).collect();
    let nums: Vec<i64> = operands.iter().filter_map(|o| if let Operand::Num(v) = o { Some(*v) } else { None }).collect();
    if targets.len() > 1 { bail!("{name} has more than one jump target"); }
    if let Some(&t) = targets.first() {
        let d = t - pc as i64;
        let fixed = match name.as_str() {
            "J2" | "J3" | "J4" | "J5" | "J6" | "J7" | "J8" => Some(name[1..].parse::<i64>().unwrap()),
            "JZ3" | "JNZ3" => Some(3),
            "JZ4" | "JNZ4" => Some(4),
            _ => None,
        };
        if let Some(k) = fixed {
            if d != k { bail!("{name} jumps {k} bytes, but {t:#x} is {d} bytes from {pc:#x}"); }
            if !nums.is_empty() { bail!("{name} takes no operands"); }
            return Ok(out);
        }
        match name.as_str() {
            "JEP" | "JNEP" => {
                let [v] = nums[..] else { bail!("{name} wants a value and a target: {name} v -> pc") };
                if !(0..16).contains(&v) { bail!("{name} compares with 0..15, not {v}"); }
                if !(4..20).contains(&d) { bail!("{name} jumps 4..19 bytes forward, but {t:#x} is {d} bytes from {pc:#x}"); }
                out.push((v as u8) << 4 | (d - 4) as u8);
            }
            "JEBB" | "JNEBB" => {
                let [v] = nums[..] else { bail!("{name} wants a value and a target: {name} v -> pc") };
                out.push(byte(v, "value")?);
                if !(-128..128).contains(&d) { bail!("{t:#x} is {d} bytes from {pc:#x}, too far for {name}"); }
                out.push(d as i8 as u8);
            }
            "JW" => {
                if !nums.is_empty() { bail!("JW takes only a target"); }
                if !(-32768..32768).contains(&d) { bail!("{t:#x} is {d} bytes from {pc:#x}, too far for JW"); }
                out.extend((d as i16).to_be_bytes());
            }
            _ if name.starts_with('J') && name.ends_with('B') && name != "JIB" && n == 1 => {
                if !nums.is_empty() { bail!("{name} takes only a target"); }
                if !(-128..128).contains(&d) { bail!("{t:#x} is {d} bytes from {pc:#x}, too far for {name} (use JW)"); }
                out.push(d as i8 as u8);
            }
            _ => bail!("{name} is not a jump"),
        }
        return Ok(out);
    }
    if nums.len() == n {
        for (k, &v) in nums.iter().enumerate() { out.push(byte(v, &format!("operand {}", k + 1))?); }
    } else if n == 2 && nums.len() == 1 {
        let v = nums[0];
        if !(-32768..=65535).contains(&v) { bail!("{name}'s operand {v} does not fit in a word"); }
        out.extend((v as u16).to_be_bytes());
    } else {
        bail!("{name} takes {n} operand byte{}, not {}", if n == 1 { "" } else { "s" }, nums.len());
    }
    Ok(out)
}

// ------------------------------------------------------------------ listings

/// One line of a listing that puts bytes at a pc.
#[derive(Clone, Debug)]
pub struct Line {
    pub lineno: usize,
    pub pc: usize,
    pub bytes: Vec<u8>,
    /// For an instruction, the listing's raw byte column (if present).
    pub raw: Option<Vec<u8>>,
    pub instruction: bool,
}

/// One module's part of a listing.
#[derive(Clone, Debug, Default)]
pub struct ModuleListing {
    pub name: String,
    pub lineno: usize,
    /// "N bytes" from the `-- code:` line (None for packaged code).
    pub length: Option<usize>,
    pub octal: bool,
    pub lines: Vec<Line>,
    /// (pc, length) of the runs the listing left out ("... not reached").
    pub gaps: Vec<(usize, usize)>,
}

fn hex2(s: &str) -> Option<u8> {
    if s.len() == 2 { u8::from_str_radix(s, 16).ok() } else { None }
}

/// The module name in a module's first line, `-- Name  (where its symbols came from)`.
fn header_name(line: &str) -> Option<String> {
    let s = line.trim().strip_prefix("--")?.trim_start();
    let name = s.split("  (").next()?.trim();
    if name.is_empty() || name.contains(' ') { None } else { Some(name.to_string()) }
}

/// Split one pc line's text (after the colon) into its bytes.
fn parse_pc_line(rest: &str, pc: usize, octal: bool) -> Result<(Vec<u8>, Option<Vec<u8>>, bool)> {
    // data: hex bytes, then the |text| column
    if let Some((hex, _)) = rest.split_once('|') {
        let toks: Vec<&str> = hex.split_whitespace().collect();
        if !toks.is_empty() {
            if let Some(b) = toks.iter().map(|t| hex2(t)).collect::<Option<Vec<u8>>>() {
                return Ok((b, None, false));
            }
        }
    }
    let code = rest.split(';').next().unwrap_or("").replace(',', " ");
    let toks: Vec<&str> = code.split_whitespace().collect();
    if toks.is_empty() { bail!("no instruction"); }
    // The raw column is up to 3 hex bytes before the mnemonic.  Some ESC
    // names look like hex bytes, so prefer the split whose raw bytes are
    // the instruction's length and start with its opcode; failing that
    // (the mnemonic was edited), the longest raw column.
    let mut best: Option<(usize, Op)> = None;
    for k in 0..toks.len().min(4) {
        if toks[..k].iter().any(|t| hex2(t).is_none()) { break; }
        if let Some(op) = lookup(toks[k]) {
            let raw: Vec<u8> = toks[..k].iter().map(|t| hex2(t).unwrap()).collect();
            if op.len() == k && raw.starts_with(&op.prefix()) { best = Some((k, op)); break; }
            best = Some((k, op));
        }
    }
    let Some((k, op)) = best else { bail!("unknown instruction {:?}", toks.iter().find(|t| hex2(t).is_none()).unwrap_or(&toks[0])) };
    let raw = if k > 0 { Some(toks[..k].iter().map(|t| hex2(t).unwrap()).collect()) } else { None };
    let ops = parse_operands(&toks[k + 1..], octal)?;
    let bytes = encode(op, &ops, pc)?;
    Ok((bytes, raw, true))
}

/// Parse a listing.  Errors name the listing line.
pub fn parse_listing(text: &str, file: &str, force_octal: bool) -> Result<Vec<ModuleListing>> {
    let mut mods: Vec<ModuleListing> = Vec::new();
    let mut errors = Vec::new();
    let mut prev_comment: Option<(usize, String)> = None;
    for (i, line) in text.lines().enumerate() {
        let lineno = i + 1;
        let t = line.trim();
        if t.is_empty() { continue; }
        if let Some(c) = t.strip_prefix("--") {
            let c = c.trim();
            if let Some(rest) = c.strip_prefix("code:") {
                let Some(name) = prev_comment.as_ref().and_then(|(_, l)| header_name(l)) else {
                    errors.push(format!("{file}:{lineno}: a \"-- code:\" line without the module name line above it"));
                    continue;
                };
                let length = rest.trim().split_whitespace().next().and_then(|n| n.parse().ok())
                    .filter(|_| rest.trim().split_whitespace().nth(1) == Some("bytes"));
                mods.push(ModuleListing { name, lineno, length, octal: force_octal, ..Default::default() });
            } else if c == "operands in octal" {
                if let Some(m) = mods.last_mut() { m.octal = true; }
            }
            prev_comment = Some((lineno, t.to_string()));
            continue;
        }
        prev_comment = None;
        if let Some(rest) = t.strip_prefix("...") {
            // "... 0xN bytes not reached ..."
            let n = rest.split_whitespace().next().and_then(|s| parse_number(s, false));
            if let (Some(m), Some(n)) = (mods.last_mut(), n) {
                let at = m.lines.last().map(|l| l.pc + l.bytes.len()).unwrap_or(0);
                m.gaps.push((at, n as usize));
            }
            continue;
        }
        let Some((pc, rest)) = t.split_once(':') else { continue };
        let Ok(pc) = usize::from_str_radix(pc.trim(), 16) else { continue }; // a label line
        let Some(m) = mods.last_mut() else {
            errors.push(format!("{file}:{lineno}: code before the first module's \"-- code:\" line"));
            continue;
        };
        match parse_pc_line(rest, pc, m.octal) {
            Ok((bytes, raw, instruction)) => m.lines.push(Line { lineno, pc, bytes, raw, instruction }),
            Err(e) => errors.push(format!("{file}:{lineno}: {e}")),
        }
    }
    if !errors.is_empty() { bail!("{}", errors.join("\n")); }
    Ok(mods)
}

// ------------------------------------------------------------------ full listings

/// The marker of a full listing's object file lines.  They are comments to
/// anything else that reads listings.
const OBJ: &str = "--=";
const WORDS_PER_LINE: usize = 8;
/// Runs of a word at least this long are written `word*count`.
const MIN_RUN: usize = 8;

/// CRC-32 (IEEE) of a file's bytes, to tell an unedited full listing.
fn crc32(words: &[u16]) -> u32 {
    let mut c = !0u32;
    for b in to_bytes(words) {
        c ^= b as u32;
        for _ in 0..8 { c = if c & 1 != 0 { c >> 1 ^ 0xEDB8_8320 } else { c >> 1 }; }
    }
    !c
}

/// The BCD module each module listing belongs to: by name, and where several
/// modules have the name, in order.
fn match_modules(b: &Bcd, mods: &[ModuleListing]) -> Vec<Option<Module>> {
    let bcd_mods: Vec<Module> = b.modules().into_iter().filter(|m| module_code(b, m).is_ok()).collect();
    let mut seen: HashMap<&str, usize> = HashMap::new();
    mods.iter().map(|ml| {
        let k = seen.entry(&ml.name).or_insert(0);
        *k += 1;
        let named: Vec<&Module> = bcd_mods.iter().filter(|m| b.name(m.name) == ml.name).collect();
        named.get(*k - 1).or(named.first()).map(|m| (*m).clone())
    }).collect()
}

/// The byte offset in the BCD's file of a module's pc 0.
fn code_start(b: &Bcd, m: &Module) -> Option<usize> {
    let sg = b.segment(m.sgi)?;
    if sg.file != FT_SELF || sg.base == 0 { return None; }
    Some(((sg.base as usize - 1) * WORDS_PER_PAGE + m.code_offset as usize) * 2)
}

/// What starts at each word of a BCD's file, for the headings of `full_section`.
fn regions(b: &Bcd) -> BTreeMap<usize, String> {
    let mut r = BTreeMap::new();
    for sg in b.segments() {
        if sg.file != FT_SELF || sg.base == 0 { continue; }
        let class = match sg.class { SegClass::Code => "code", SegClass::Symbols => "symbols", SegClass::AcMap => "ac map", SegClass::Other => "other" };
        r.insert((sg.base as usize - 1) * WORDS_PER_PAGE, format!("segment {} ({class})", sg.off));
    }
    const NAMES: [&str; 16] = ["names", "configurations", "modules", "imports", "exports", "entry vectors", "segments", "files",
        "spaces", "name table", "types", "type map", "frame packs", "links", "atoms", "atom pointers"];
    for (t, name) in TABLES.iter().zip(NAMES) {
        let (o, l) = b.table(*t);
        if l != 0 { r.insert(o as usize, format!("table: {name}")); }
    }
    r.insert(0, "header".into());
    r
}

/// The part `disassemble` adds to `listing` (unless `--code-only`): every word of the BCD's
/// file the listing's own lines don't give, so the listing alone rebuilds
/// the BCD.  The first line gives the file's length and CRC; the others are
/// `--= OFFSET: words`, all in hex, a repeated word as `word*count`, with
/// `--= heading` lines between them.
pub fn full_section(b: &Bcd, listing: &str) -> Result<String> {
    let mods = parse_listing(listing, "listing", false)?;
    let mut have = vec![false; b.file.len() * 2];
    for (ml, m) in mods.iter().zip(match_modules(b, &mods)) {
        let Some(start) = m.and_then(|m| code_start(b, &m)) else { continue };
        for l in &ml.lines {
            for (k, &v) in l.bytes.iter().enumerate() {
                let at = start + l.pc + k;
                if at < have.len() && byte_at(&b.file, at) == v { have[at] = true; }
            }
        }
    }
    let missing = |i: usize| !(have[2 * i] && have[2 * i + 1]);
    let regions = regions(b);
    let mut out = String::new();
    let _ = writeln!(out, "-- The rest of the BCD: with it, `assemble` needs only this listing.");
    let _ = writeln!(out, "{OBJ} object file: {} words, crc {:08x}", b.file.len(), crc32(&b.file));
    let mut heading: Option<usize> = None;
    let mut i = 0;
    while i < b.file.len() {
        if !missing(i) { i += 1; continue; }
        let (&at, name) = regions.range(..=i).next_back().unwrap();
        if heading != Some(at) {
            let _ = writeln!(out, "{OBJ} {name}");
            heading = Some(at);
        }
        let limit = regions.range(i + 1..).next().map_or(b.file.len(), |(&n, _)| n.min(b.file.len()));
        let _ = write!(out, "{OBJ} {i:05x}:");
        let mut tokens = 0;
        while tokens < WORDS_PER_LINE && i < limit && missing(i) {
            let v = b.file[i];
            let run = (i..limit).take_while(|&j| missing(j) && b.file[j] == v).count();
            if run >= MIN_RUN { let _ = write!(out, " {v:04x}*{run}"); i += run; }
            else { let _ = write!(out, " {v:04x}"); i += 1; }
            tokens += 1;
        }
        out.push('\n');
    }
    Ok(out)
}

/// A BCD rebuilt from a full listing.
pub struct Embedded {
    pub bcd: Bcd,
    crc: u32,
}

impl Embedded {
    /// Whether `file` is, word for word, the BCD the listing was made from.
    pub fn is_original(&self, file: &[u16]) -> bool { crc32(file) == self.crc }
}

/// Rebuild the BCD a full listing was made from (None for a plain listing).
/// The code comes from the raw byte column where a line has one, so that
/// `assemble_into` sees an edited instruction as a change to this BCD.
pub fn embedded_bcd(text: &str, file: &str, octal: bool) -> Result<Option<Embedded>> {
    let mut words: Vec<Option<u16>> = Vec::new();
    let mut crc = None;
    for (i, line) in text.lines().enumerate() {
        let Some(rest) = line.trim().strip_prefix(OBJ) else { continue };
        let rest = rest.trim();
        let bad = |what: &str| anyhow::anyhow!("{file}:{}: {what}", i + 1);
        if let Some(h) = rest.strip_prefix("object file:") {
            if crc.is_some() { return Err(bad("a second object file")); }
            let t: Vec<&str> = h.split_whitespace().collect();
            let [n, "words,", "crc", c] = t[..] else { return Err(bad("bad object file line")) };
            let n: usize = n.parse().map_err(|_| bad("bad object file length"))?;
            // a BCD's segments start at a 16-bit page number and have at most 255 pages
            if n > (0x10000 + 0x100) * WORDS_PER_PAGE { return Err(bad("the object file is too long for a BCD")); }
            crc = Some(u32::from_str_radix(c, 16).map_err(|_| bad("bad object file crc"))?);
            words = vec![None; n];
            continue;
        }
        let Some((at, data)) = rest.split_once(':') else { continue };
        let Ok(mut at) = usize::from_str_radix(at, 16) else { continue }; // a heading
        if crc.is_none() { return Err(bad("object file words before the \"--= object file:\" line")); }
        for t in data.split_whitespace() {
            let (v, n) = t.split_once('*').unwrap_or((t, "1"));
            let (Ok(v), Ok(n)) = (u16::from_str_radix(v, 16), n.parse::<usize>()) else { return Err(bad(&format!("bad word {t:?}"))) };
            if n > words.len().saturating_sub(at) { return Err(bad("words past the end of the object file")); }
            for w in &mut words[at..at + n] {
                if w.replace(v).is_some() { return Err(bad(&format!("word {at:#x} is given twice"))); }
                at += 1;
            }
        }
    }
    let Some(crc) = crc else { return Ok(None) };

    // the tables are all in the object file lines; with them, find each module's code
    let flat: Vec<u16> = words.iter().map(|w| w.unwrap_or(0)).collect();
    let mut b = Bcd::parse(&flat).map_err(|e| anyhow::anyhow!("{file}: the object file lines: {e}"))?;
    let mods = parse_listing(text, file, octal)?;
    let mut bytes: Vec<Option<u8>> = words.iter().flat_map(|w| [w.map(|w| (w >> 8) as u8), w.map(|w| w as u8)]).collect();
    let starts: Vec<Option<usize>> = match_modules(&b, &mods).iter().map(|m| m.as_ref().and_then(|m| code_start(&b, m))).collect();
    let put = |bytes: &mut Vec<Option<u8>>, at: usize, data: &[u8]| {
        for (k, &v) in data.iter().enumerate() {
            if let Some(x) = bytes.get_mut(at + k) { x.get_or_insert(v); }
        }
    };
    for (ml, start) in mods.iter().zip(&starts) {
        let Some(start) = start else { continue };
        for l in &ml.lines { if let Some(raw) = &l.raw { put(&mut bytes, start + l.pc, raw); } }
    }
    for (ml, start) in mods.iter().zip(&starts) {
        let Some(start) = start else { continue };
        for l in &ml.lines { put(&mut bytes, start + l.pc, &l.bytes); }
    }
    if let Some(hole) = bytes.iter().position(|x| x.is_none()) {
        let n = bytes.iter().filter(|x| x.is_none()).count();
        let near = mods.iter().zip(&starts).filter_map(|(ml, s)| s.filter(|&s| s <= hole).map(|s| (s, ml)))
            .max_by_key(|x| x.0).map(|(s, ml)| format!(" (pc {:#x} of {})", hole - s, ml.name)).unwrap_or_default();
        bail!("{file}: {n} byte{} missing from the listing, from byte {hole:#x}{near}: \
            a line was deleted. Put it back, write NOOPs there, or give the original BCD", if n == 1 { " is" } else { "s are" });
    }
    let bytes: Vec<u8> = bytes.into_iter().flatten().collect();
    b = Bcd::parse(&to_words(&bytes))?;
    Ok(Some(Embedded { bcd: b, crc }))
}

// ------------------------------------------------------------------ assembling

pub struct Options {
    /// Only this module of the listing.
    pub module: Option<String>,
    /// Plain operands are octal (as `disassemble --octal` writes them).
    pub octal: bool,
    /// Assemble even when the listing's raw bytes say it was made from
    /// another BCD.
    pub force: bool,
}

/// A module's code with the listing's lines put in.
struct Image {
    bytes: Vec<u8>,
    /// Listing line that wrote each byte (0: none).
    from: Vec<usize>,
    end: usize,
}

fn place(m: &ModuleListing, file: &str, base: Vec<u8>, limit: usize) -> Result<Image> {
    let mut img = Image { from: vec![0; base.len()], bytes: base, end: 0 };
    let mut errors = Vec::new();
    for l in &m.lines {
        let end = l.pc + l.bytes.len();
        if end > limit {
            errors.push(format!("{file}:{}: pc {:#x}..{end:#x} is past the end of {}'s code segment ({limit:#x} bytes)", l.lineno, l.pc, m.name));
            continue;
        }
        if img.bytes.len() < end { img.bytes.resize(end, 0); img.from.resize(end, 0); }
        for (k, &b) in l.bytes.iter().enumerate() {
            let at = l.pc + k;
            if img.from[at] != 0 {
                errors.push(format!("{file}:{}: byte {at:#x} is also written by line {}", l.lineno, img.from[at]));
                break;
            }
            img.bytes[at] = b;
            img.from[at] = l.lineno;
        }
        img.end = img.end.max(end);
    }
    if !errors.is_empty() { bail!("{}", errors.join("\n")); }
    Ok(img)
}

/// Raw columns that match neither the BCD's bytes nor the line's own
/// instruction: (line, pc).
fn raw_mismatches(m: &ModuleListing, orig: &[u8]) -> Vec<(usize, usize)> {
    m.lines.iter().filter(|l| l.instruction).filter_map(|l| {
        let raw = l.raw.as_ref()?;
        let at = orig.get(l.pc..l.pc + raw.len());
        if at == Some(&raw[..]) || *raw == l.bytes { None } else { Some((l.lineno, l.pc)) }
    }).collect()
}

fn edited(m: &ModuleListing) -> usize {
    m.lines.iter().filter(|l| l.instruction && l.raw.as_ref().is_some_and(|r| *r != l.bytes)).count()
}

fn selected<'a>(mods: &'a [ModuleListing], want: &Option<String>) -> Result<Vec<&'a ModuleListing>> {
    let v: Vec<&ModuleListing> = mods.iter().filter(|m| want.as_ref().map_or(true, |w| w.eq_ignore_ascii_case(&m.name))).collect();
    if v.is_empty() {
        match want {
            Some(w) => bail!("the listing has no module {w}"),
            None => bail!("the listing has no module code (no \"-- code:\" line)"),
        }
    }
    Ok(v)
}

fn list_pcs(pcs: &[usize]) -> String {
    let mut s = String::new();
    for (k, pc) in pcs.iter().take(8).enumerate() { let _ = write!(s, "{}{pc:#x}", if k == 0 { "" } else { ", " }); }
    if pcs.len() > 8 { let _ = write!(s, " and {} more", pcs.len() - 8); }
    s
}

pub struct Assembled {
    /// The new BCD file.
    pub file: Vec<u16>,
    pub report: String,
    /// Bytes changed, over all modules.
    pub changed: usize,
}

/// Put the listing's code into a copy of `b`'s file.
pub fn assemble_into(b: &Bcd, text: &str, listing_name: &str, opts: &Options) -> Result<Assembled> {
    let mods = parse_listing(text, listing_name, opts.octal)?;
    let matched = match_modules(b, &mods);
    let mods_sel = selected(&mods, &opts.module)?;
    let mut file = b.file.clone();
    let mut report = String::new();
    let bcd_mods = b.modules();
    let (mt, _) = b.table(T::Mt);
    // absolute byte -> (value, module, line): two modules sharing packaged
    // code must not change the same byte differently
    let mut writes: BTreeMap<usize, (u8, String, usize)> = BTreeMap::new();
    let mut total = 0;
    for ml in mods_sel {
        let own = mods.iter().position(|x| std::ptr::eq(x, ml)).and_then(|k| matched[k].as_ref());
        let Some(m) = own
            .or_else(|| bcd_mods.iter().find(|m| b.name(m.name) == ml.name))
            .or_else(|| bcd_mods.iter().find(|m| b.name(m.name).eq_ignore_ascii_case(&ml.name))) else {
            bail!("{listing_name}:{}: this BCD has no module {}", ml.lineno, ml.name);
        };
        let code = module_code(b, m)?;
        let sg = b.segment(m.sgi).unwrap();
        let nbytes = (code.seg.len() - code.base.min(code.seg.len())) * 2;
        let packed = code.length == 0 || code.length as usize > nbytes;
        let length = if packed { nbytes } else { code.length as usize };
        let orig = bytes_from(code.seg, code.base * 2, nbytes);
        let mism = raw_mismatches(ml, &orig);
        let n_inst = ml.lines.iter().filter(|l| l.instruction && l.raw.is_some()).count();
        let mut warn = String::new();
        if !packed && ml.length.is_some_and(|n| n != length) {
            if !opts.force {
                bail!("{listing_name}:{}: the listing has {} bytes of code for {}, this BCD {length}: it was made from another version (--force assembles anyway)",
                    ml.lineno, ml.length.unwrap(), ml.name);
            }
            let _ = writeln!(warn, "  the listing has {} bytes of code, this BCD {length}", ml.length.unwrap());
        }
        if !mism.is_empty() {
            if !opts.force && mism.len() * 10 > n_inst && mism.len() >= 4 {
                bail!("{listing_name}: the raw bytes of {} of {n_inst} instructions of {} differ from this BCD's code: the listing was made from another BCD (--force assembles anyway)",
                    mism.len(), ml.name);
            }
            let pcs: Vec<usize> = mism.iter().map(|x| x.1).collect();
            let _ = writeln!(warn, "  raw bytes differ from this BCD and from the instruction at pc {} (the mnemonic was used)", list_pcs(&pcs));
        }
        let img = place(ml, listing_name, orig.clone(), nbytes)?;
        let new_len = length.max(img.end);
        if !packed && new_len > length {
            // the patch area must not run into another module's code
            for o in bcd_mods.iter().filter(|o| o.sgi == m.sgi && o.off != m.off) {
                let start = o.code_offset as usize * 2;
                let mine = code.base * 2;
                if start >= mine + length && start < mine + new_len {
                    bail!("{}: code up to pc {new_len:#x} runs into {}'s code at pc {:#x}", ml.name, b.name(o.name), start - mine);
                }
            }
            file[mt as usize + m.off as usize + 5] = new_len as u16;
        }
        let seg_start = (sg.base as usize - 1) * WORDS_PER_PAGE + code.base;
        let mut changed = Vec::new();
        for i in 0..img.bytes.len() {
            if img.bytes[i] == orig[i] { continue; }
            let at = seg_start * 2 + i;
            if let Some((v, who, line)) = writes.get(&at) {
                if *v != img.bytes[i] {
                    bail!("{listing_name}:{}: {} changes byte {i:#x} to {:#04x}, but line {line} ({who}) changes it to {v:#04x}", img.from[i], ml.name, img.bytes[i]);
                }
                continue;
            }
            writes.insert(at, (img.bytes[i], ml.name.clone(), img.from[i]));
            changed.push(i);
        }
        total += changed.len();
        let _ = write!(report, "{}: {} lines, {} bytes{}", ml.name, ml.lines.len(),
            if packed { format!("{nbytes} (packaged)") } else { length.to_string() },
            if new_len > length && !packed { format!(" -> {new_len}") } else { String::new() });
        if changed.is_empty() {
            let _ = writeln!(report, ", unchanged");
        } else {
            let _ = writeln!(report, ", {} byte{} changed at pc {}", changed.len(), if changed.len() == 1 { "" } else { "s" }, list_pcs(&changed));
        }
        let e = edited(ml);
        if e > 0 { let _ = writeln!(report, "  {e} instruction{} differ from their raw bytes (edited)", if e == 1 { "" } else { "s" }); }
        report.push_str(&warn);
    }
    for (at, (v, _, _)) in &writes {
        let w = &mut file[at / 2];
        *w = if at % 2 == 0 { (*w & 0x00FF) | (*v as u16) << 8 } else { (*w & 0xFF00) | *v as u16 };
    }
    Ok(Assembled { file, report, changed: total })
}

/// Assemble one module's code bytes alone, from pc 0 to its last byte.
/// With `b`, bytes the listing leaves out come from the BCD; without it,
/// the listing must cover every byte.
pub fn assemble_raw(b: Option<&Bcd>, text: &str, listing_name: &str, opts: &Options) -> Result<(Vec<u8>, String)> {
    let mods = parse_listing(text, listing_name, opts.octal)?;
    let mods = selected(&mods, &opts.module)?;
    if mods.len() > 1 {
        bail!("the listing has {} modules; choose one with --module", mods.len());
    }
    let ml = mods[0];
    match b {
        Some(b) => {
            let a = assemble_into(b, text, listing_name, &Options { module: Some(ml.name.clone()), octal: opts.octal, force: opts.force })?;
            let nb = Bcd::parse(&a.file)?;
            let m = nb.modules().into_iter().find(|m| nb.name(m.name).eq_ignore_ascii_case(&ml.name)).unwrap();
            let code = module_code(&nb, &m)?;
            let nbytes = (code.seg.len() - code.base.min(code.seg.len())) * 2;
            let len = if code.length == 0 || code.length as usize > nbytes { nbytes } else { code.length as usize };
            Ok((bytes_from(code.seg, code.base * 2, len), a.report))
        }
        None => {
            let img = place(ml, listing_name, Vec::new(), usize::MAX)?;
            let holes: Vec<usize> = (0..img.end).filter(|&i| img.from[i] == 0).collect();
            if !holes.is_empty() {
                bail!("{}: the listing leaves {} bytes out (from pc {:#x}); give the BCD it was made from", ml.name, holes.len(), holes[0]);
            }
            let e = edited(ml);
            let mut r = format!("{}: {} lines, {} bytes\n", ml.name, ml.lines.len(), img.end);
            if e > 0 { let _ = writeln!(r, "  {e} instruction{} differ from their raw bytes (edited)", if e == 1 { "" } else { "s" }); }
            Ok((img.bytes, r))
        }
    }
}

// ------------------------------------------------------------------ archive test

/// Assemble a full listing with no BCD at hand.
fn rebuild(text: &str, name: &str) -> Result<Vec<u16>> {
    let Some(e) = embedded_bcd(text, name, false)? else { bail!("{name} is not a full listing") };
    if parse_listing(text, name, false)?.is_empty() { return Ok(e.bcd.file); }
    Ok(assemble_into(&e.bcd, text, name, &Options { module: None, octal: false, force: false })?.file)
}

/// Disassemble every BCD under `dir` and assemble each listing back into
/// its BCD (in decimal and in octal); the result must be the original file
/// word for word.
pub fn archive_test(dir: &std::path::Path) -> Result<String> {
    use crate::disasm;
    let mut files = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() { stack.push(p); }
            else if p.extension().is_some_and(|x| x.eq_ignore_ascii_case("bcd")) { files.push(p); }
        }
    }
    if dir.is_file() { files.push(dir.to_path_buf()); }
    files.sort();
    let (mut n_bcds, mut n_mods, mut n_packed, mut n_ok_bcds, mut n_insts) = (0, 0, 0, 0, 0usize);
    let (mut n_alone, mut n_alone_ok) = (0, 0);
    let (mut n_full, mut n_full_ok) = (0, 0);
    let mut failures = String::new();
    for p in &files {
        let Ok(bytes) = std::fs::read(p) else { continue };
        let words = to_words(&bytes);
        let Ok(b) = Bcd::parse(&words) else { continue };
        // a full listing alone rebuilds the whole BCD, code or not
        for octal in [false, true] {
            let Ok(text) = disasm::disassemble(&b, &[], &disasm::Options { octal, module: None }) else { break };
            n_full += 1;
            match full_section(&b, &text).and_then(|s| rebuild(&(text + &s), &p.display().to_string())) {
                Ok(f) if f == words => n_full_ok += 1,
                Ok(_) => { let _ = writeln!(failures, "{}: the full listing gives another BCD", p.display()); }
                Err(e) => { let _ = writeln!(failures, "{}: the full listing: {e}", p.display()); }
            }
        }
        let with_code: Vec<Module> = b.modules().into_iter().filter(|m| module_code(&b, m).is_ok()).collect();
        if with_code.is_empty() { continue; }
        n_bcds += 1;
        n_mods += with_code.len();
        n_packed += with_code.iter().filter(|m| {
            let c = module_code(&b, m).unwrap();
            c.length == 0 || c.length as usize > (c.seg.len() - c.base.min(c.seg.len())) * 2
        }).count();
        let mut ok = true;
        for octal in [false, true] {
            let text = match disasm::disassemble(&b, &[], &disasm::Options { octal, module: None }) {
                Ok(t) => t,
                Err(e) => { let _ = writeln!(failures, "{}: disassemble: {e}", p.display()); ok = false; break; }
            };
            if !octal { n_insts += text.lines().filter(|l| l.len() > 22 && l.as_bytes().get(7) == Some(&b':') && !l.contains('|')).count(); }
            let r = assemble_into(&b, &text, &p.display().to_string(), &Options { module: None, octal: false, force: false });
            match r {
                Ok(a) if a.file == words => {}
                Ok(a) => {
                    let first = a.file.iter().zip(&words).position(|(x, y)| x != y).unwrap_or(0);
                    let _ = writeln!(failures, "{}{}: differs from word {first:#x}", p.display(), if octal { " (octal)" } else { "" });
                    ok = false;
                }
                Err(e) => { let _ = writeln!(failures, "{}{}: {e}", p.display(), if octal { " (octal)" } else { "" }); ok = false; }
            }
            if !ok { break; }
        }
        if ok {
            n_ok_bcds += 1;
            // the listing alone (no BCD) rebuilds each unpackaged module's code
            let text = disasm::disassemble(&b, &[], &disasm::Options { octal: false, module: None }).unwrap_or_default();
            for m in &with_code {
                let c = module_code(&b, m).unwrap();
                let nbytes = (c.seg.len() - c.base.min(c.seg.len())) * 2;
                if c.length == 0 || c.length > nbytes { continue; }
                let name = b.name(m.name);
                if with_code.iter().filter(|o| b.name(o.name) == name).count() > 1 { continue; }
                n_alone += 1;
                let o = Options { module: Some(name.clone()), octal: false, force: false };
                match assemble_raw(None, &text, "listing", &o) {
                    Ok((bytes, _)) if bytes == bytes_from(c.seg, c.base * 2, c.length) => n_alone_ok += 1,
                    Ok(_) => { let _ = writeln!(failures, "{} {name}: the listing alone gives other bytes", p.display()); }
                    Err(e) => { let _ = writeln!(failures, "{} {name}: the listing alone: {e}", p.display()); }
                }
            }
        }
    }
    Ok(format!("{failures}{n_ok_bcds} of {n_bcds} BCDs with code ({n_mods} modules, {n_packed} of them packaged, about {n_insts} instructions) \
        assemble back to the original word for word, in decimal and in octal\n\
        {n_alone_ok} of {n_alone} unpackaged modules' code is rebuilt byte for byte from the listing alone\n\
        {n_full_ok} of {n_full} full listings (decimal and octal, of every BCD with modules) rebuild their BCD word for word, without it\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mnemonics() {
        assert_eq!(lookup("LIB"), Some(Op::Main(MOP.iter().position(|x| x.0 == "LIB").unwrap() as u8)));
        assert_eq!(lookup("lib"), lookup("LIB"));
        assert_eq!(lookup("?76"), Some(Op::Main(0o76)));
        assert_eq!(lookup("?1"), None); // LL0 is defined
        assert_eq!(lookup("ESC"), None);
        assert_eq!(lookup("00"), Some(Op::Esc(0)));
        assert_eq!(lookup("00/L"), Some(Op::EscL(0)));
        let free = ESC.iter().position(|x| x.0.is_empty()).unwrap() as u8;
        assert_eq!(lookup(&format!("ESC{free:o}B")), Some(Op::Esc(free)));
        assert_eq!(lookup(&format!("ESC{free:o}B/L")), Some(Op::EscL(free)));
        for o in 0..=255u8 {
            if o == ESC_OP || o == ESCL_OP { continue; }
            assert_eq!(lookup(&Op::Main(o).name()), Some(Op::Main(o)), "{o:o}");
            assert_eq!(lookup(&Op::Esc(o).name()), Some(Op::Esc(o)));
            assert_eq!(lookup(&Op::EscL(o).name()), Some(Op::EscL(o)));
        }
    }

    #[test]
    fn numbers() {
        assert_eq!(parse_number("12", false), Some(12));
        assert_eq!(parse_number("12", true), Some(10));
        assert_eq!(parse_number("17B", false), Some(15));
        assert_eq!(parse_number("17D", true), Some(17));
        assert_eq!(parse_number("0x1F", true), Some(31));
        assert_eq!(parse_number("-3", false), Some(-3));
        assert_eq!(parse_number("9", true), None);
    }

    /// Every instruction the disassembler can decode encodes back to the same bytes.
    #[test]
    fn decode_encode() {
        use crate::disasm::decode;
        for op in 0..=255u8 {
            for a in [0u8, 1, 0x7F, 0x80, 0xFE, 0xFF] {
                for c in [0u8, 0x05, 0x80, 0xFF] {
                    let code = [op, a, c];
                    let i = decode(&code, 0);
                    if i.len != Op::len(lookup(&i.name).unwrap()) { continue; }
                    let toks: Vec<String> = i.operands.iter().map(|x| x.to_string()).collect();
                    let toks: Vec<&str> = toks.iter().map(|s| s.as_str()).collect();
                    let ops = parse_operands(&toks, false).unwrap();
                    let enc = encode(lookup(&i.name).unwrap(), &ops, 0).unwrap();
                    assert_eq!(enc, code[..i.len], "{}", i.name);
                    let toks: Vec<String> = i.operands.iter().map(|x| format!("{x:o}")).collect();
                    let toks: Vec<&str> = toks.iter().map(|s| s.as_str()).collect();
                    let enc = encode(lookup(&i.name).unwrap(), &parse_operands(&toks, true).unwrap(), 0).unwrap();
                    assert_eq!(enc, code[..i.len], "{} (octal)", i.name);
                }
            }
        }
    }

    #[test]
    fn jumps() {
        let e = |s: &str, pc: usize| -> Result<Vec<u8>> {
            let t: Vec<&str> = s.split_whitespace().collect();
            encode(lookup(t[0]).unwrap(), &parse_operands(&t[1..], false)?, pc)
        };
        let op = |n: &str| match lookup(n).unwrap() { Op::Main(o) => o, _ => unreachable!() };
        assert_eq!(e("JB -> 0x10", 0x20).unwrap(), vec![op("JB"), 0xF0]);
        assert_eq!(e("JB ->0x30", 0x20).unwrap(), vec![op("JB"), 0x10]);
        assert_eq!(e("JW -> 0x1000", 0x20).unwrap(), vec![op("JW"), 0x0F, 0xE0]);
        assert_eq!(e("J4 -> 0x24", 0x20).unwrap(), vec![op("J4")]);
        assert!(e("J4 -> 0x25", 0x20).is_err());
        assert_eq!(e("JEP 3 -> 0x26", 0x20).unwrap(), vec![op("JEP"), 0x32]);
        assert_eq!(e("JEBB 7 -> 0x1e", 0x20).unwrap(), vec![op("JEBB"), 7, 0xFE]);
        assert!(e("JB -> 0x200", 0x20).is_err());
        assert!(e("LIB -> 0x20", 0x20).is_err());
        assert_eq!(e("LIW 0x1234", 0).unwrap(), vec![op("LIW"), 0x12, 0x34]);
        assert_eq!(e("LIW 18 52", 0).unwrap(), vec![op("LIW"), 0x12, 0x34]);
        assert!(e("LIB 256", 0).is_err());
        assert!(e("LIB", 0).is_err());
    }

    #[test]
    fn listing_lines() {
        let lib = match lookup("LIB").unwrap() { Op::Main(o) => o, _ => unreachable!() };
        let text = format!("-- Foo  (no symbols)\n-- code: 6 bytes at word 0x0 of segment 0; global fsi 0, 0 code links, main body pc 0x0, catch code pc 0x0\n\
            -- frame size 3 words; 0 entries; 0 links\n\nentry 0: MAIN   (fsi 3)   (pc 0x8)\n\
            \x20     0: 00 00 00 00                                      |....|\n\
            \x20     4: {lib:02x} 05        LIB     5         ; a note | with a bar\n\
            \x20     6: f8 00        00\n\
            \x20     8: LIB 0x7\n");
        let m = parse_listing(&text, "t", false).unwrap();
        assert_eq!(m.len(), 1);
        assert_eq!(m[0].name, "Foo");
        assert_eq!(m[0].length, Some(6));
        let l = &m[0].lines;
        assert_eq!(l.len(), 4);
        assert_eq!((l[0].pc, l[0].bytes.clone(), l[0].instruction), (0, vec![0, 0, 0, 0], false));
        assert_eq!((l[1].pc, l[1].bytes.clone(), l[1].raw.clone()), (4, vec![lib, 5], Some(vec![lib, 5])));
        assert_eq!((l[2].bytes.clone(), l[2].raw.clone()), (vec![0xf8, 0], Some(vec![0xf8, 0])));
        assert_eq!((l[3].pc, l[3].bytes.clone(), l[3].raw.clone()), (8, vec![lib, 7], None));
        let (bytes, _) = assemble_raw(None, &text, "t", &Options { module: None, octal: false, force: false }).unwrap();
        assert_eq!(bytes, vec![0, 0, 0, 0, lib, 5, 0xf8, 0, lib, 7]);
        // an overlap
        let bad = format!("{text}\x20     9: LIB 1\n");
        assert!(assemble_raw(None, &bad, "t", &Options { module: None, octal: false, force: false }).is_err());
    }

    /// A BCD with symbols and strings, from our own compiler.
    fn compiled() -> Bcd {
        let src = b"Test: PROGRAM = BEGIN\r  x: INTEGER _ 3;\r  c: LONG CARDINAL _ 12345678;\r\
            P: PROC [a: CARDINAL] RETURNS [CARDINAL] = {IF a = 7 THEN RETURN [99]; RETURN [a+1]};\rEND.\r";
        let r = crate::mesac::compile(src, &crate::mesac::Options { source_name: "Test.mesa".into(), object_name: "Test.bcd".into(), ..Default::default() }).unwrap();
        assert_eq!(r.errors, 0, "{}", r.log);
        Bcd::parse(&to_words(&r.object.unwrap())).unwrap()
    }

    fn full(b: &Bcd, octal: bool) -> String {
        let text = crate::disasm::disassemble(b, &[], &crate::disasm::Options { octal, module: None }).unwrap();
        let s = full_section(b, &text).unwrap();
        text + &s
    }

    #[test]
    fn full_listing() {
        let b = compiled();
        for octal in [false, true] {
            let text = full(&b, octal);
            assert!(rebuild(&text, "t").unwrap() == b.file);
            let e = embedded_bcd(&text, "t", false).unwrap().unwrap();
            assert!(e.is_original(&e.bcd.file));
        }
        let text = full(&b, false);
        // still a listing for its BCD
        let o = Options { module: None, octal: false, force: false };
        assert!(assemble_into(&b, &text, "t", &o).unwrap().file == b.file);
        // an edited instruction changes that byte alone
        let line = text.lines().find(|l| l.contains(" LIB ") && l.contains("63")).unwrap();
        let edited = text.replacen(line, &line.replacen("99", "98", 1), 1);
        let f = rebuild(&edited, "t").unwrap();
        assert!(!embedded_bcd(&edited, "t", false).unwrap().unwrap().is_original(&f));
        let (x, y) = (to_bytes(&b.file), to_bytes(&f));
        let diff: Vec<(u8, u8)> = x.into_iter().zip(y).filter(|(p, q)| p != q).collect();
        assert_eq!(diff, vec![(99, 98)]);
        // a deleted line is missed, not made up
        let err = rebuild(&text.replacen(&format!("{line}\n"), "", 1), "t").unwrap_err().to_string();
        assert!(err.contains("missing from the listing") && err.contains("of Test"), "{err}");
        // damaged object file lines
        let last = text.lines().last().unwrap();
        assert!(rebuild(&format!("{text}{last}\n"), "t").is_err());
        assert!(rebuild(&text.replace("--= object file:", "--= object:"), "t").is_err());
        // a plain listing has none
        let plain = crate::disasm::disassemble(&b, &[], &crate::disasm::Options { octal: false, module: None }).unwrap();
        assert!(embedded_bcd(&plain, "t", false).unwrap().is_none());
    }

    /// Round trip and an edit, on archive modules (skipped without the archive).
    #[test]
    fn archive_modules() {
        let root = std::path::Path::new(crate::harness::ARCHIVE);
        let p = root.join("AMesa/14.0/AddressTranslation/Private/AddressTranslationImpl.bcd");
        if !p.exists() { return; }
        let b = Bcd::read(&p).unwrap();
        let text = crate::disasm::disassemble(&b, &[], &crate::disasm::Options { octal: false, module: None }).unwrap();
        let o = Options { module: None, octal: false, force: false };
        let a = assemble_into(&b, &text, "AT", &o).unwrap();
        assert!(a.file == b.file);
        assert_eq!(a.changed, 0);
        // change the first LIB's operand
        let line = text.lines().find(|l| l.contains(" LIB ")).unwrap();
        let pc = usize::from_str_radix(line.trim().split(':').next().unwrap(), 16).unwrap();
        let (head, _) = line.split_once(" LIB ").unwrap();
        let edited = text.replacen(line, &format!("{head} LIB 99"), 1);
        let a = assemble_into(&b, &edited, "AT", &o).unwrap();
        assert_eq!(a.changed, 1);
        let nb = Bcd::parse(&a.file).unwrap();
        let m = nb.modules().into_iter().next().unwrap();
        let c = module_code(&nb, &m).unwrap();
        assert_eq!(byte_at(c.seg, c.base * 2 + pc + 1), 99);
        // a listing of another version of the module is refused
        let shifted = text.replacen(&format!("-- code: {} bytes", m.code_length), &format!("-- code: {} bytes", m.code_length + 2), 1);
        assert!(assemble_into(&b, &shifted, "AT", &o).is_err());
        assert!(assemble_into(&b, &shifted, "AT", &Options { force: true, ..o }).is_ok());
    }
}
