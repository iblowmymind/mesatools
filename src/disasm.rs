//! PrincOps 4.0 disassembler for BCD code segments.
//!
//! A code segment starts at the module's code base with a 4-word prefix
//! (global frame size index and link count, flags, main body pc, catch
//! code pc).  Procedures start at the byte pcs of the entry vector
//! (BCD entry table); the byte at each entry pc is the procedure's frame
//! size index and its code follows.  EFCn/EFCB/LLKB/RKIB/RKDIB n use
//! control link n, which is entry L-1-n of the module's link fragment.

use crate::bcd::*;
use crate::info::link_name;
use crate::opcodes::{ESC, MOP};
use crate::symbols::SymbolTable;
use crate::words::*;
use anyhow::{bail, Result};
use std::collections::BTreeMap;
use std::fmt::Write;

pub struct Options {
    pub octal: bool,
    pub module: Option<String>,
}

pub struct Inst {
    pub pc: usize,
    pub len: usize,
    pub name: String,
    pub operands: Vec<u8>,
    pub note: String,
}

fn sbyte(b: u8) -> i32 { b as i8 as i32 }

/// Decode one instruction at `pc` (a byte offset in `code`).
pub fn decode(code: &[u8], pc: usize) -> Inst {
    let op = code[pc];
    let (name, len) = if op == 0o370 || op == 0o371 {
        let a = code.get(pc + 1).copied().unwrap_or(0);
        let n = ESC[a as usize].0;
        let n = if n.is_empty() { format!("ESC{a:o}B") } else { n.to_string() };
        (if op == 0o371 { format!("{n}/L") } else { n }, if op == 0o370 { 2 } else { 3 })
    } else {
        let (n, l) = MOP[op as usize];
        if n.is_empty() { (format!("?{op:o}"), 1) } else { (n.to_string(), l.max(1) as usize) }
    };
    let skip = if op == 0o370 || op == 0o371 { 2 } else { 1 };
    let end = (pc + len).min(code.len());
    let operands = code[(pc + skip).min(end)..end].to_vec();
    let mut note = String::new();
    let rel = |d: i32| -> String { format!("-> {:#x}", pc as i64 + d as i64) };
    match (name.as_str(), operands.as_slice()) {
        ("J2", _) | ("J3", _) | ("J4", _) | ("J5", _) | ("J6", _) | ("J7", _) | ("J8", _) => {
            note = rel(name[1..].parse::<i32>().unwrap_or(0));
        }
        ("JZ3", _) | ("JNZ3", _) => note = rel(3),
        ("JZ4", _) | ("JNZ4", _) => note = rel(4),
        ("JEP", [b]) | ("JNEP", [b]) => note = format!("if {} {}", b >> 4, rel((b & 15) as i32 + 4)),
        ("JEBB", [v, d]) | ("JNEBB", [v, d]) => note = format!("if {} {}", v, rel(sbyte(*d))),
        ("JW", [h, l]) => note = rel(((*h as u16) << 8 | *l as u16) as i16 as i32),
        (n, [d]) if n.starts_with('J') && n.ends_with('B') && n != "JIB" => note = rel(sbyte(*d)),
        ("LIW", [h, l]) | ("LFC", [h, l]) | ("JIW", [h, l]) | ("JIB", [h, l]) => note = format!("{:#x}", (*h as u16) << 8 | *l as u16),
        ("LINB", [b]) => note = format!("{}", -256 + *b as i32),
        ("LIHB", [b]) => note = format!("{:#x}", (*b as u16) << 8),
        _ => {}
    }
    Inst { pc, len: end - pc, name, operands, note }
}

/// The full length of the instruction at `pc`, even where `code` ends
/// before it does (`decode` clips it there).
pub fn full_len(code: &[u8], pc: usize) -> usize {
    match code.get(pc).copied().unwrap_or(0) {
        0o370 => 2,
        0o371 => 3,
        op => (MOP[op as usize].1 as usize).max(1),
    }
}

/// The link index an instruction uses, if any.
fn link_operand(i: &Inst) -> Option<usize> {
    let n = i.name.as_str();
    if let Some(k) = n.strip_prefix("EFC") {
        if let Ok(k) = k.parse::<usize>() { return Some(k); }
    }
    match (n, i.operands.as_slice()) {
        ("EFCB", [b]) | ("LLKB", [b]) | ("RKIB", [b]) | ("RKDIB", [b]) => Some(*b as usize),
        _ => None,
    }
}

pub struct ModuleCode<'a> {
    /// Words of the code segment.
    pub seg: &'a [u16],
    /// Word offset of the code base in `seg`.
    pub base: usize,
    /// Code length in bytes.
    pub length: usize,
}

/// Find a module's code in the BCD's own file.
pub fn module_code<'a>(b: &'a Bcd, m: &Module) -> Result<ModuleCode<'a>> {
    let sg = match b.segment(m.sgi) {
        Some(s) => s,
        None => bail!("{} has no code segment", b.name(m.name)),
    };
    let seg = match b.segment_words(&sg) {
        Some(w) => w,
        None => bail!("the code of {} is in file {}, not in this BCD", b.name(m.name), b.file_name(sg.file)),
    };
    Ok(ModuleCode { seg, base: m.code_offset as usize, length: m.code_length as usize })
}

/// A file given with --symbols.
pub struct SymSource { pub name: String, pub words: Vec<u16>, pub bcd: Option<Bcd> }

fn proc_names(b: &Bcd, m: &Module, syms: &[SymSource]) -> (BTreeMap<u16, String>, String) {
    let name = b.name(m.name);
    if let Ok(st) = SymbolTable::for_module(b, m) {
        return (st.entry_names(), "own symbol segment".into());
    }
    let stamp = if m.file == FT_SELF || m.file == FT_NULL { Some(b.version()) } else { b.file(m.file).map(|f| f.version) };
    if let Some(stamp) = stamp {
        if let Some(st) = SymbolTable::find_by_stamp(&b.file, stamp) {
            return (st.entry_names(), "symbols in this file".into());
        }
        for s in syms {
            if let Some(st) = SymbolTable::find_by_stamp(&s.words, stamp) {
                return (st.entry_names(), format!("symbols from {}", s.name));
            }
        }
    }
    for s in syms.iter().filter_map(|s| s.bcd.as_ref()) {
        for sm in s.modules() {
            if s.name(sm.name) == name {
                match SymbolTable::for_module(s, &sm) {
                    Ok(st) => return (st.entry_names(), format!("symbols from {}", s.file_name(s.source_file()))),
                    Err(e) => return (BTreeMap::new(), format!("symbols unreadable: {e}")),
                }
            }
        }
    }
    (BTreeMap::new(), "no symbols".into())
}

pub fn disassemble(b: &Bcd, syms: &[SymSource], opts: &Options) -> Result<String> {
    let mut out = String::new();
    let mut any = false;
    for m in b.modules() {
        let name = b.name(m.name);
        if let Some(want) = &opts.module {
            if !want.eq_ignore_ascii_case(&name) { continue; }
        }
        any = true;
        match module_code(b, &m) {
            Ok(code) => {
                let (names, src) = proc_names(b, &m, syms);
                disassemble_module(&mut out, b, &m, &code, &names, &src, opts);
            }
            Err(e) => { let _ = writeln!(out, "-- {name}: {e}\n"); }
        }
    }
    if !any {
        bail!("no module {:?} in this BCD", opts.module.clone().unwrap_or_default());
    }
    Ok(out)
}

/// What the flow analysis knows about each byte of a module's code.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ByteKind { Unknown, InstStart, InstRest, Table }

const RET: u8 = 0o357;
const UNCOND: [&str; 9] = ["J2", "J3", "J4", "J5", "J6", "J7", "J8", "JB", "JW"];

/// Control-flow successors of an instruction (jump targets; fall-through
/// is handled by the caller).  Returns (targets, falls_through).
fn successors(ins: &Inst, code: &[u8], limit: Option<u16>, tables: &mut Vec<(usize, usize, bool)>) -> (Vec<usize>, bool) {
    let pc = ins.pc as i64;
    let n = ins.name.as_str();
    let ops = ins.operands.as_slice();
    let t = |d: i64| -> Vec<usize> { if pc + d >= 0 { vec![(pc + d) as usize] } else { vec![] } };
    if code[ins.pc] == RET { return (vec![], false); }
    match (n, ops) {
        ("J2", _) | ("J3", _) | ("J4", _) | ("J5", _) | ("J6", _) | ("J7", _) | ("J8", _) => (t(n[1..].parse::<i64>().unwrap_or(0)), false),
        ("JB", [d]) => (t(*d as i8 as i64), false),
        ("JW", [h, l]) => (t(((*h as u16) << 8 | *l as u16) as i16 as i64), false),
        ("JZ3", _) | ("JNZ3", _) => (t(3), true),
        ("JZ4", _) | ("JNZ4", _) => (t(4), true),
        ("JEP", [b]) | ("JNEP", [b]) => (t((b & 15) as i64 + 4), true),
        ("JEBB", [_, d]) | ("JNEBB", [_, d]) => (t(*d as i8 as i64), true),
        ("JIB", [h, l]) | ("JIW", [h, l]) => {
            let base = ((*h as usize) << 8 | *l as usize) * 2;
            let wide = n == "JIW";
            let mut v = Vec::new();
            if let Some(count) = limit {
                let size = if wide { 2 } else { 1 };
                for k in 0..count as usize {
                    let at = base + k * size;
                    if at + size > code.len() { break; }
                    let d = if wide { ((code[at] as u16) << 8 | code[at + 1] as u16) as i16 as i64 } else { code[at] as i64 };
                    v.extend(t(d));
                }
                tables.push((base, count as usize * size, wide));
            }
            (v, true)
        }
        (n, [d]) if n.starts_with('J') && n.ends_with('B') => (t(*d as i8 as i64), true),
        _ => (vec![], true),
    }
}

/// Where a catch phrase goes on in its procedure (GO TO, EXIT, CONTINUE...):
/// it returns the place and a 3, `LIW pc; LI3; RET`, with perhaps a jump to
/// what phrases share.
fn resumes(ins: &Inst, bytes: &[u8]) -> Option<usize> {
    let ("LIW", [h, l]) = (ins.name.as_str(), ins.operands.as_slice()) else { return None };
    let to = (*h as usize) << 8 | *l as usize;
    let mut pc = ins.pc + ins.len;
    for _ in 0..4 {
        if pc + full_len(bytes, pc) > bytes.len() { return None; }
        let i = decode(bytes, pc);
        if i.name == "LI3" { return Some(to).filter(|&t| bytes.get(pc + 1) == Some(&RET) && t >= 8 && t < bytes.len()); }
        let (t, falls) = successors(&i, bytes, None, &mut vec![]);
        pc = *t.first().filter(|_| !falls)?;
    }
    None
}

/// A constant an instruction pushes, for the limit of a following JIB/JIW.
fn pushed_constant(ins: &Inst) -> Option<u16> {
    let n = ins.name.as_str();
    if let Some(k) = n.strip_prefix("LI") {
        if let Ok(v) = k.parse::<u16>() { return Some(v); }
    }
    match (n, ins.operands.as_slice()) {
        ("LIB", [b]) => Some(*b as u16),
        ("LIW", [h, l]) => Some((*h as u16) << 8 | *l as u16),
        _ => None,
    }
}

/// Whether an instruction raises an ERROR, which doesn't return: what follows
/// can be another procedure.
fn error(ins: &Inst) -> bool { ins.name == "KFCB" && matches!(ins.operands[..], [0o43..=0o46]) }

/// Whether a procedure can start at `at`: the index of its frame's size, then
/// instructions that all lead to more of them or to the procedure's end.
pub fn sound(bytes: &[u8], at: usize) -> bool {
    if at < 8 || at + 1 >= bytes.len() || bytes[at] >= 32 { return false; }
    let (mut work, mut seen, mut tables) = (vec![at + 1], std::collections::HashSet::new(), Vec::new());
    while let Some(start) = work.pop() {
        let (mut pc, mut last) = (start, None);
        while seen.len() < 4000 && seen.insert(pc) {
            if pc >= bytes.len() { return false; }
            let ins = decode(bytes, pc);
            // (an instruction that there isn't has a number for a name, and
            // tables have zeros)
            if ins.len == 0 || bytes[pc] == 0 || pc + full_len(bytes, pc) > bytes.len() || ins.name.starts_with(|c: char| c.is_ascii_digit()) { return false; }
            let (targets, falls) = successors(&ins, bytes, last, &mut tables);
            work.extend(targets);
            last = pushed_constant(&ins);
            if !falls || error(&ins) { break; }
            pc += ins.len;
        }
    }
    true
}

/// The procedures that the entry vector doesn't have, but the code leads to:
/// by descriptors made in it (`DESC`, or `GA1` and the pc), and with `calls`
/// also by its local calls.  `bytes` is the module's code.
pub fn undeclared(bytes: &[u8], entries: &[usize], calls: bool) -> Vec<usize> {
    let word = |at: usize| if at + 1 < bytes.len() { (bytes[at] as usize) << 8 | bytes[at + 1] as usize } else { 0 };
    // (where, and whether a catch phrase is there)
    let mut work: Vec<(usize, bool)> = entries.iter().map(|e| (e + 1, false)).collect();
    let catch = word(6) & !1;
    if catch != 0 { work.extend((1..=word(catch).min(1024)).map(|k| (word(catch + 2 * k), true))); }
    let (mut seen, mut found, mut tables) = (vec![false; bytes.len()], Vec::new(), Vec::new());
    let mut called = std::collections::HashSet::new();
    let mut after = std::collections::HashSet::new();
    while let Some((start, phrase)) = work.pop() {
        let (mut pc, mut last, mut frame) = (start, None, false);
        while pc < bytes.len() && !seen[pc] {
            let ins = decode(bytes, pc);
            if ins.len == 0 || pc + full_len(bytes, pc) > bytes.len() { break; }
            seen[pc] = true;
            if error(&ins) { after.insert(pc + ins.len); }
            let (targets, falls) = successors(&ins, bytes, last, &mut tables);
            work.extend(targets.into_iter().map(|t| (t, phrase)));
            if phrase { work.extend(resumes(&ins, bytes).map(|t| (t, false))); }
            last = pushed_constant(&ins);
            let there = match (ins.name.as_str(), ins.operands.as_slice()) {
                ("DESC", [h, l]) => Some((*h as usize) << 8 | *l as usize),
                // (a call says enough)
                ("LFC", [h, l]) if calls => {
                    let to = (*h as usize) << 8 | *l as usize;
                    if to >= 8 && to + 1 < bytes.len() && bytes[to] < 32 && !entries.contains(&to) && !found.contains(&to) {
                        found.push(to);
                        called.insert(to);
                        work.push((to + 1, false));
                    }
                    None
                }
                _ => last.map(usize::from).filter(|_| frame),
            };
            if let Some(to) = there { if !entries.contains(&to) && !found.contains(&to) && sound(bytes, to) { found.push(to); work.push((to + 1, false)); } }
            frame = ins.name == "GA1";
            if !falls { break; }
            pc += ins.len;
        }
    }
    // (a number after the address of a global, not a pc: code runs through
    // it.  It also runs from a call that doesn't return into the procedure
    // that comes next)
    found.retain(|&pc| !seen[pc] || (called.contains(&pc) || after.contains(&pc)) && sound(bytes, pc));
    found.sort_unstable();
    found
}

/// What a module's listing is made of.
pub struct Source<'a> {
    pub name: String,
    /// Where the names of the procedures are from.
    pub names_from: &'a str,
    pub names: &'a BTreeMap<u16, String>,
    pub code: &'a ModuleCode<'a>,
    /// Which segment the code is in.
    pub segment: String,
    pub framesize: Option<u16>,
    /// The pcs of its procedures; the first is the main body.
    pub entries: Vec<u16>,
    /// What each link is, by the number that instructions use.
    pub links: Vec<String>,
}

pub fn disassemble_module(out: &mut String, b: &Bcd, m: &Module, code: &ModuleCode, names: &BTreeMap<u16, String>, src: &str, opts: &Options) {
    let links = b.links(m.links).iter().rev().map(|l| link_name(b, *l)).collect();
    write_listing(out, &Source {
        name: b.name(m.name), names_from: src, names, code, segment: format!("segment {}", m.sgi),
        framesize: Some(m.framesize), entries: b.entries(m.entries).to_vec(), links,
    }, opts);
}

pub fn write_listing(out: &mut String, m: &Source, opts: &Options) {
    let Source { name, names_from, names, code, segment, entries, links, .. } = m;
    let nbytes = (code.seg.len() - code.base.min(code.seg.len())) * 2;
    // Bound, packaged code has no length: the Packager may have moved the
    // module's procedures anywhere after its prefix in the segment, and
    // the segment holds other modules' code too.
    let packed = code.length == 0 || code.length > nbytes;
    let length = if packed { nbytes } else { code.length };
    let bytes = bytes_from(code.seg, code.base * 2, length);
    let w = |i: usize| -> u16 { code.seg.get(code.base + i).copied().unwrap_or(0) };
    let (w0, w1, main_pc, catch_pc) = (w(0), w(1), w(2), w(3));
    let _ = writeln!(out, "-- {name}  ({names_from})");
    let _ = writeln!(out, "-- code: {} at word {:#x} of {segment}; global fsi {}, {} code links, main body pc {:#x}, catch code pc {:#x}{}",
        if packed { "packaged (length not recorded)".to_string() } else { format!("{length} bytes") }, code.base, w0 >> 8, w0 & 0xFF, main_pc, catch_pc, if w1 & 0x8000 != 0 { ", stops" } else { "" });
    let size = m.framesize.map_or(String::new(), |n| format!("frame size {n} words; "));
    let _ = writeln!(out, "-- {size}{} entries; {} links", entries.len(), links.len());
    if opts.octal { let _ = writeln!(out, "-- operands in octal"); }
    if !links.is_empty() {
        let _ = writeln!(out, "-- links (as used by EFCn/EFCB/LLKB/RKIB):");
        for (k, l) in links.iter().enumerate() { let _ = writeln!(out, "--   {k:3}: {l}"); }
    }

    let mut kind = vec![ByteKind::Unknown; length];
    let mut labels: BTreeMap<usize, String> = BTreeMap::new();
    let mut data_notes: BTreeMap<usize, (usize, String)> = BTreeMap::new(); // start -> (len, note)
    let mut work: Vec<(usize, bool)> = Vec::new();
    for k in 0..8.min(length) { kind[k] = ByteKind::Table; }
    data_notes.insert(0, (8.min(length), "code segment prefix".into()));
    for (k, &pc) in entries.iter().enumerate() {
        let pc = pc as usize;
        let n = names.get(&(k as u16)).cloned().unwrap_or_else(|| if k == 0 { "MAIN".into() } else { format!("entry{k}") });
        if pc < length {
            labels.entry(pc).or_insert(format!("entry {k}: {n}   (fsi {})", bytes[pc]));
            kind[pc] = ByteKind::Table;
            work.push((pc + 1, false));
        }
    }
    for pc in undeclared(&bytes, &entries.iter().map(|&e| e as usize).collect::<Vec<_>>(), true) {
        labels.entry(pc).or_insert(format!("procedure {pc:#x}   (fsi {})", bytes[pc]));
        kind[pc] = ByteKind::Table;
        work.push((pc + 1, false));
    }
    // catch entry vector and enable tables
    if catch_pc != 0 && (catch_pc as usize) + 2 <= length {
        let cev = catch_pc as usize & !1;
        let word = |at: usize| -> usize { if at + 1 < length { (bytes[at] as usize) << 8 | bytes[at + 1] as usize } else { 0 } };
        let count = word(cev).min(1024);
        let mut at = cev + 2;
        let mut pcs = Vec::new();
        for _ in 0..count { pcs.push(word(at)); at += 2; }
        let mut desc = format!("catch entry vector: {count} entries");
        for (i, &p) in pcs.iter().enumerate() {
            let _ = write!(desc, "{}{i}->{p:#x}", if i == 0 { ": " } else { ", " });
            if p < length {
                labels.entry(p).or_insert(format!("catch {i}"));
                work.push((p, true));
            }
        }
        // enable tables: count, then (start, length, index|alsoNested) triples, possibly several levels
        let et_start = at;
        let mut levels = 0;
        while at + 2 <= length && levels < 16 {
            let n = word(at);
            if n == 0 || n > 512 || at + 2 + n * 6 > length { break; }
            at += 2 + n * 6;
            levels += 1;
        }
        for k in cev..at.min(length) { kind[k] = ByteKind::Table; }
        data_notes.insert(cev, (et_start - cev, desc));
        if at > et_start { data_notes.insert(et_start, (at - et_start, format!("enable tables ({levels} levels)"))); }
    }
    // flow analysis
    let mut tables: Vec<(usize, usize, bool)> = Vec::new();
    let mut blocks: Vec<(usize, usize)> = Vec::new();
    while let Some((start, phrase)) = work.pop() {
        let mut pc = start;
        let mut last_const: Option<u16> = None;
        // (the constants that the last instructions push)
        let mut pushed = [None; 10];
        while pc < length && kind[pc] == ByteKind::Unknown {
            let ins = decode(&bytes, pc);
            // an instruction cut off by the end of the code is data
            if ins.len == 0 || pc + full_len(&bytes, pc) > length { break; }
            if (pc + 1..pc + ins.len).any(|i| kind[i] != ByteKind::Unknown) { break; }
            kind[pc] = ByteKind::InstStart;
            for i in pc + 1..pc + ins.len { kind[i] = ByteKind::InstRest; }
            let (targets, falls) = successors(&ins, &bytes, last_const, &mut tables);
            for t in targets {
                if t < length && kind[t] == ByteKind::Unknown { work.push((t, phrase)); }
            }
            if phrase { work.extend(resumes(&ins, &bytes).map(|t| (t, false))); }
            // constants of the code that are copied (where, how many words, and
            // what it takes to say where to), or read out of a table, whose
            // size nothing says
            match ins.name.as_str() {
                "BLTC" | "BLTCL" | "BLEC" | "BLECL" => {
                    let was = blocks.len();
                    for p in pushed.windows(2) { if let [Some(wd), Some(n)] = p { blocks.push((*wd as usize * 2, *n as usize * 2)); } }
                    if blocks.len() == was { for wd in pushed.iter().flatten().filter(|&&wd| wd > 255) { blocks.push((*wd as usize * 2, 512)); } }
                }
                "RC" | "RC/L" => for wd in pushed.iter().flatten() { blocks.push(((*wd as usize + ins.operands.first().map_or(0, |&o| o as usize)) * 2, 32)); },
                _ => {}
            }
            last_const = pushed_constant(&ins);
            pushed.rotate_left(1);
            pushed[9] = last_const;
            if !falls { break; }
            pc += ins.len;
        }
        for (base, len, wide) in tables.drain(..) {
            for k in base..(base + len).min(length) { if kind[k] == ByteKind::Unknown { kind[k] = ByteKind::Table; } }
            data_notes.insert(base, (len, format!("{} jump table, {} entries", if wide { "JIW" } else { "JIB" }, if wide { len / 2 } else { len })));
        }
    }

    for (from, n) in blocks { for k in from.max(8)..(from + n).min(length) { if kind[k] == ByteKind::Unknown { kind[k] = ByteKind::Table; } } }

    // render
    let mut pc = 0;
    while pc < length {
        if let Some(l) = labels.get(&pc) {
            let _ = writeln!(out, "\n{l}   (pc {pc:#x})");
        }
        if kind[pc] == ByteKind::InstStart {
            let ins = decode(&bytes, pc);
            let mut note = ins.note.clone();
            if let Some(k) = link_operand(&ins) {
                if let Some(l) = links.get(k) { note = l.clone(); }
            }
            let raw: Vec<String> = bytes[pc..pc + ins.len].iter().map(|x| format!("{x:02x}")).collect();
            let ops: Vec<String> = ins.operands.iter().map(|x| if opts.octal { format!("{x:o}") } else { format!("{x}") }).collect();
            let _ = writeln!(out, "  {:5x}: {:<12} {:<7} {:<9}{}", pc, raw.join(" "), ins.name, ops.join(" "),
                if note.is_empty() { String::new() } else { format!(" ; {note}") });
            pc += ins.len;
            continue;
        }
        // a run of data up to the next instruction or label
        let mut end = pc + 1;
        while end < length && kind[end] != ByteKind::InstStart && !labels.contains_key(&end) && !data_notes.contains_key(&end) { end += 1; }
        if let Some(&(n, _)) = data_notes.get(&pc) {
            if n > 0 && kind[pc] == ByteKind::Table && pc + n < end && (pc + n..end).all(|k| kind[k] != ByteKind::Table) { end = pc + n; }
        }
        if packed { while let Some(at) = (pc + 1..end).find(|&k| (kind[k] == ByteKind::Table) != (kind[pc] == ByteKind::Table)) { end = at; } }
        if packed && end - pc > 64 && kind[pc] == ByteKind::Unknown && !data_notes.contains_key(&pc) {
            if end < length { let _ = writeln!(out, "  ... {:#x} bytes not reached from this module's entries (other modules' code, or data)", end - pc); }
            pc = end;
            continue;
        }
        if let Some((_, note)) = data_notes.get(&pc) {
            let _ = writeln!(out, "  -- {note}");
        }
        dump_data(out, &bytes, pc, end);
        pc = end;
    }
    let _ = writeln!(out);
}

fn dump_data(out: &mut String, bytes: &[u8], from: usize, to: usize) {
    let mut i = from;
    while i < to {
        let n = (to - i).min(16);
        let hex: Vec<String> = bytes[i..i + n].iter().map(|x| format!("{x:02x}")).collect();
        let text: String = bytes[i..i + n].iter().map(|&c| if (0x20..0x7f).contains(&c) { c as char } else { '.' }).collect();
        let _ = writeln!(out, "  {:5x}: {:<48} |{}|", i, hex.join(" "), text);
        i += n;
    }
}
