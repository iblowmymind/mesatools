//! Sword's commands, shared by the command line (one command per run),
//! the JSON line mode and the TUI.  Each command returns its result both
//! as text and as JSON.

use super::syms::{self, Fmt, ModSyms, SymPath};
use super::world::{self, oct, parse_num, reason, Frame, ModInfo, World, BRK};
use anyhow::{anyhow, bail, Result};
use serde_json::{json, Value};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::rc::Rc;
use std::time::Duration;

pub struct Reply { pub text: String, pub json: Value }

impl Reply {
    fn new(text: String, json: Value) -> Reply { Reply { text, json } }
}

pub struct Session {
    pub w: World,
    pub syms: SymPath,
    /// Process context for `stack` with no argument.
    pub process: Option<u16>,
    pub breaks_changed: bool,
    pub resumed: bool,
}

pub const HELP: &str = "\
Sword commands (numbers: 123B octal, 0x7B hex, 123 decimal; MODULE may be Config.Module):
  status                       target, swap reason, current process and frame
  processes [all]              process state blocks (ps)
  stack [PSB | frame LF] [vars] frames of a process (default: the current one)
  frame LF                     one local frame with its variables
  globals MODULE               a module's global frame and variables
  modules [PATTERN]            loaded modules (find PATTERN: the same)
  configs                      loaded configurations (BCDs)
  procs MODULE                 a module's procedures (entry vector)
  read ADDR [N]                N words of virtual memory (octal)
  ascii ADDR [N]               N bytes as text
  write ADDR WORD...           change memory (live: written back before proceed)
  dis MODULE[.PROC] | dis MODULE PC [N] | dis frame LF
                               disassemble a procedure, from a pc, or at a frame's pc
  break MODULE.PROC[+OFF] | break MODULE PC
  clear MODULE.PROC[+OFF] | clear MODULE PC | clear all
  breaks                       breakpoints set by this Sword
  proceed                      resume the debuggee (go)
  kill | quit                  resume with swap reason kill / quit
  boot                         boot the debuggee (remote destruct)
  wait [SECONDS]               wait for the debuggee to call the debugger again
  flush                        write changed memory back now
  save FILE                    write a changed image (offline targets)
  help";

fn words_hex(ws: &[u16]) -> String { ws.iter().map(|w| format!("{w:06o}")).collect::<Vec<_>>().join(" ") }

impl Session {
    pub fn new(w: World, syms: SymPath) -> Session { Session { w, syms, process: None, breaks_changed: false, resumed: false } }

    pub fn exec_line(&mut self, line: &str) -> Result<Reply> {
        let words: Vec<String> = line.split_whitespace().map(|s| s.to_string()).collect();
        self.exec(&words)
    }

    pub fn exec(&mut self, a: &[String]) -> Result<Reply> {
        let Some(cmd) = a.first() else { return Ok(Reply::new(String::new(), Value::Null)) };
        let rest = &a[1..];
        let arg = |i: usize| rest.get(i).map(|s| s.as_str());
        let c = cmd.to_ascii_lowercase();
        if self.resumed {
            match c.as_str() {
                "help" | "?" | "wait" | "interrupt" => {}
                "status" | "esv" => return Ok(Reply::new(format!("{}\nrunning: `wait` for it to call the debugger again\n", self.w.t.describe()), json!({ "target": self.w.t.describe(), "running": true }))),
                _ => bail!("the debuggee is running: `wait` for it to call the debugger again"),
            }
        }
        match c.as_str() {
            "help" | "?" => Ok(Reply::new(HELP.to_string(), json!({ "help": HELP }))),
            "status" | "esv" => self.status(),
            "processes" | "ps" | "list" => self.processes(arg(0) == Some("all")),
            "stack" | "bt" => self.stack(rest),
            "frame" => self.frame_cmd(parse_num(arg(0).ok_or_else(|| anyhow!("frame LF"))?)? as u16),
            "globals" => self.globals(arg(0).ok_or_else(|| anyhow!("globals MODULE"))?),
            "modules" | "find" => self.modules(arg(0)),
            "configs" => self.configs(),
            "procs" | "procedures" => self.procs(arg(0).ok_or_else(|| anyhow!("procs MODULE"))?),
            "read" | "octal" => self.read(arg(0).ok_or_else(|| anyhow!("read ADDR [N]"))?, arg(1)),
            "ascii" => self.ascii(arg(0).ok_or_else(|| anyhow!("ascii ADDR [N]"))?, arg(1)),
            "write" => self.write(rest),
            "dis" | "disassemble" => self.dis(rest),
            "break" | "b" => self.brk(rest),
            "clear" => self.clear(rest),
            "breaks" => self.breaks(),
            "proceed" | "go" | "continue" => self.resume(reason::PROCEED),
            "kill" => self.resume(reason::KILL),
            "quit" => self.resume(reason::QUIT),
            "boot" => self.boot(),
            "wait" | "interrupt" => self.wait(arg(0)),
            "flush" => { let n = self.w.flush()?; Ok(Reply::new(format!("{n} pages written back"), json!({ "pages": n }))) }
            "save" => {
                let p = PathBuf::from(arg(0).ok_or_else(|| anyhow!("save FILE"))?);
                self.w.flush()?;
                self.w.t.save(&p)?;
                Ok(Reply::new(format!("wrote {}", p.display()), json!({ "file": p.display().to_string() })))
            }
            other => bail!("unknown command {other:?} (try help)"),
        }
    }

    // ------------------------------------------------------- helpers

    fn mod_syms(&mut self, m: &ModInfo) -> Option<Rc<ModSyms>> {
        let (b, mm) = self.w.module_bcd(m).ok()?;
        self.syms.for_module(&b, &mm)
    }

    fn proc_name(&mut self, m: &ModInfo, entry: usize) -> String {
        if let Some(s) = self.mod_syms(m) {
            if let Some(n) = s.names.get(&(entry as u16)) { return n.clone(); }
        }
        if entry == 0 { "MAIN".into() } else { format!("entry{entry}") }
    }

    fn frame_names(&mut self, f: &mut Frame) {
        if let (Some(m), Some((e, _))) = (f.module.clone(), f.entry) { f.proc_name = Some(self.proc_name(&m, e)); }
    }

    fn frame_json(&self, f: &Frame) -> Value {
        json!({
            "lf": f.lf, "address": f.va, "fsi": f.fsi, "return_link": f.return_link, "gfh": f.gfh, "pc": f.pc,
            "module": f.module.as_ref().map(|m| m.name.clone()), "config": f.module.as_ref().map(|m| m.config.clone()),
            "gf": f.module.as_ref().map(|m| m.gf), "codebase": f.module.as_ref().map(|m| m.codebase),
            "procedure": f.proc_name, "entry": f.entry.map(|e| e.0), "entry_pc": f.entry.map(|e| e.1),
        })
    }

    fn frame_line(&self, f: &Frame) -> String {
        let m = f.module.as_ref().map(|m| m.name.clone()).unwrap_or_else(|| format!("gfh {}", oct(f.gfh as u32)));
        let p = f.proc_name.clone().unwrap_or_else(|| "?".into());
        let off = f.entry.map(|(_, e)| format!(" ({}+{})", p, oct(f.pc.wrapping_sub(e) as u32))).unwrap_or_default();
        format!("{m}.{p}, L: {}, PC: {}{off}", oct(f.lf as u32), oct(f.pc as u32))
    }

    /// Variables of a frame (locals) or a global frame (globals).
    fn vars(&mut self, m: &ModInfo, base: u32, entry: Option<usize>) -> Result<(Vec<(String, Value)>, String)> {
        let Some(ms) = self.mod_syms(m) else { return Ok((vec![], format!("no symbols for {} (add its .bcd or .symbols directory with -I)", m.name))) };
        let vars = match entry {
            Some(e) => match syms::proc_body(&ms.st, e as u16) { Some(b) => syms::proc_vars(&ms.st, b), None => vec![] },
            None => syms::global_vars(&ms.st),
        };
        let fmt = Fmt { st: &ms.st, mds: self.w.mds() };
        let mut out = Vec::new();
        for v in vars {
            let n = (v.ba.bd + v.bits).div_ceil(16) as usize;
            let addr = base + v.ba.wd;
            let ws: Vec<u16> = match (0..n as u32).map(|k| self.w.try_read(addr + k).ok().flatten()).collect::<Option<Vec<u16>>>() {
                Some(ws) => ws,
                None => { out.push((format!("{}: (not mapped)", v.name), json!({ "name": v.name, "address": addr, "error": "not mapped" }))); continue }
            };
            let w = &mut self.w;
            let mut mem = |a: u32| w.try_read(a).ok().flatten();
            let (s, j) = fmt.value(v.typ, &ws, v.ba.bd, v.bits, &mut mem, 0);
            let tn = fmt.type_name(v.typ);
            out.push((format!("{}: {} = {s}", v.name, tn), json!({ "name": v.name, "type": tn, "address": addr, "bit": v.ba.bd, "bits": v.bits, "value": j, "text": s })));
        }
        Ok((out, format!("symbols from {}", ms.source)))
    }

    /// MODULE.PROC[+OFF] or MODULE PC -> (module, pc, procedure name).
    fn code_loc(&mut self, a: &[String]) -> Result<(ModInfo, u16, String)> {
        let spec = a.first().ok_or_else(|| anyhow!("give MODULE.PROC or MODULE PC"))?;
        if let Some(pc) = a.get(1) {
            let m = self.w.module(spec)?;
            let pc = parse_num(pc)? as u16;
            let es = self.w.entries(&m)?;
            let name = world::entry_for_pc(&es, pc).map(|(e, _)| self.proc_name(&m, e)).unwrap_or_else(|| "?".into());
            return Ok((m, pc, name));
        }
        let (body, off) = match spec.split_once('+') { Some((b, o)) => (b, parse_num(o)? as u16), None => (spec.as_str(), 0) };
        let (mname, pname) = body.rsplit_once('.').ok_or_else(|| anyhow!("{spec:?}: give MODULE.PROC or MODULE PC"))?;
        let m = match self.w.module(mname) { Ok(m) => m, Err(e) => { if mname.contains('.') { self.w.module(mname)? } else { return Err(e) } } };
        let es = self.w.entries(&m)?;
        let mut idx = None;
        if let Some(n) = pname.strip_prefix("entry").and_then(|n| n.parse::<usize>().ok()) { idx = Some(n); }
        if idx.is_none() {
            if let Some(ms) = self.mod_syms(&m) {
                idx = ms.names.iter().find(|(_, n)| n.eq_ignore_ascii_case(pname)).map(|(&e, _)| e as usize);
            } else {
                bail!("no symbols for {}: use {}.entryN or {} PC", m.name, m.name, m.name);
            }
        }
        let e = idx.ok_or_else(|| anyhow!("{} has no procedure {pname:?}", m.name))?;
        let epc = *es.get(e).ok_or_else(|| anyhow!("{} has {} entries", m.name, es.len()))?;
        Ok((m, epc + 1 + off, pname.to_string()))
    }

    // ------------------------------------------------------- commands

    fn status(&mut self) -> Result<Reply> {
        let mut t = format!("{}\n", self.w.t.describe());
        let mut j = json!({ "target": self.w.t.describe(), "live": self.w.t.live() });
        for n in self.w.notes.drain(..) { let _ = writeln!(t, "note: {n}"); }
        let Some(e) = self.w.esv.clone() else {
            let _ = writeln!(t, "no external state vector: the world never called a debugger (a fresh boot file)");
            if let Some(ls) = self.w.load_state_va() { let _ = writeln!(t, "load state at {}", oct(ls)); j["load_state"] = json!(ls); }
            return Ok(Reply::new(t, j));
        };
        let _ = writeln!(t, "ESV at {} version {}; MDS {}; load state {}, map log {}, patch table {}",
            oct(e.va), e.version(), oct(e.mds() as u32), oct(e.load_state()), oct(e.map_log()), oct(e.patch_table()));
        let _ = writeln!(t, "swap reason: {}", e.reason_name());
        let mut detail = json!({});
        match e.reason() {
            reason::BREAKPOINT => { let _ = writeln!(t, "  breakpoint; instruction byte receptacle {}", oct(e.arg(0) as u32)); detail = json!({ "receptacle": e.arg(0) }); }
            reason::STORAGE_FAULT => {
                let kind = if e.arg(0) == 0 { "address fault" } else { "write protect fault" };
                let _ = writeln!(t, "  {kind}, faulted process {}", oct(e.arg(1) as u32));
                detail = json!({ "fault": kind, "process": e.arg(1) });
            }
            reason::UNCAUGHT_SIGNAL => {
                let kind = if e.arg(0) == 0 { "signal" } else { "error" };
                let (gfh, idx) = (e.arg(2), e.arg(3));
                let who = self.w.module_by_gfh(gfh & !3).ok().flatten().map(|m| m.name).unwrap_or_else(|| format!("gfh {}", oct(gfh as u32)));
                let _ = writeln!(t, "  uncaught {kind} {who}#{idx}, args {}", oct(e.arg(1) as u32));
                detail = json!({ "kind": kind, "module": who, "index": idx, "args": e.arg(1) });
            }
            reason::CALL_DEBUGGER => {
                let s = self.long_string(e.arg_long(0));
                let _ = writeln!(t, "  message: {s:?}");
                detail = json!({ "message": s });
            }
            reason::BUG => { let _ = writeln!(t, "  bug type {}", e.arg(0)); detail = json!({ "bug": e.arg(0) }); }
            _ => {}
        }
        j["esv"] = json!({ "address": e.va, "version": e.version(), "mds": e.mds(), "load_state": e.load_state(), "map_log": e.map_log(), "patch_table": e.patch_table(), "reason": e.reason_name(), "detail": detail, "process": e.process(), "frame": e.lframe() });
        let _ = writeln!(t, "process {}, frame {}", oct(e.process() as u32), oct(e.lframe() as u32));
        if e.lframe() != 0 {
            match self.w.frame(e.lframe()) {
                Ok(mut f) => { self.frame_names(&mut f); let _ = writeln!(t, "  {}", self.frame_line(&f)); j["frame"] = self.frame_json(&f); }
                Err(err) => { let _ = writeln!(t, "  frame: {err}"); }
            }
        }
        if !self.w.breaks.is_empty() { let _ = writeln!(t, "{} breakpoints set", self.w.breaks.len()); }
        Ok(Reply::new(t, j))
    }

    fn long_string(&mut self, va: u32) -> String {
        if va == 0 { return String::new(); }
        let Ok(len) = self.w.read(va) else { return "?".into() };
        self.w.read_bytes(va + 2, (len as usize).min(400)).map(|b| b.iter().map(|&c| if (32..127).contains(&c) { c as char } else { '?' }).collect()).unwrap_or_else(|_| "?".into())
    }

    fn processes(&mut self, all: bool) -> Result<Reply> {
        let ps = self.w.processes(all)?;
        let mut t = String::new();
        let mut arr = Vec::new();
        if ps.is_empty() { t.push_str("no processes (the PDA is empty: a fresh boot file?)\n"); }
        for p in &ps {
            let mut line = format!("PSB {:>5}  pri {}  {:<11} frame {:>7}", oct(p.psb as u32), p.priority, p.status, oct(p.frame as u32));
            let mut jf = Value::Null;
            if p.frame != 0 && p.state != "dead" {
                if let Ok(mut f) = self.w.frame(p.frame) {
                    self.frame_names(&mut f);
                    line.push_str(&format!("  {}", self.frame_line(&f)));
                    jf = self.frame_json(&f);
                }
            }
            t.push_str(&line);
            t.push('\n');
            arr.push(json!({ "psb": p.psb, "priority": p.priority, "state": p.state, "status": p.status, "detached": p.detached, "abort": p.abort, "permanent": p.permanent, "preempted": p.preempted, "frame": p.frame, "timeout": p.timeout, "top": jf }));
        }
        Ok(Reply::new(t, json!({ "processes": arr })))
    }

    fn stack(&mut self, a: &[String]) -> Result<Reply> {
        let vars = a.iter().any(|s| s == "vars");
        let a: Vec<&String> = a.iter().filter(|s| *s != "vars").collect();
        let lf = if a.first().map(|s| s.as_str()) == Some("frame") {
            parse_num(a.get(1).ok_or_else(|| anyhow!("stack frame LF"))?)? as u16
        } else {
            let psb = match a.first() { Some(s) => Some(parse_num(s)? as u16), None => self.process.or(self.w.esv.as_ref().map(|e| e.process())) };
            match psb {
                Some(p) => self.w.processes(true)?.into_iter().find(|x| x.psb == p).map(|x| x.frame).ok_or_else(|| anyhow!("no process {}", oct(p as u32)))?,
                None => bail!("no current process: give a PSB (see processes) or `stack frame LF`"),
            }
        };
        let mut frames = self.w.stack(lf, 64)?;
        let mut t = String::new();
        let mut arr = Vec::new();
        for (k, f) in frames.iter_mut().enumerate() {
            self.frame_names(f);
            let _ = writeln!(t, "{k:>3}  {}", self.frame_line(f));
            let mut jf = self.frame_json(f);
            if vars {
                if let Some(m) = f.module.clone() {
                    let (vs, _) = self.vars(&m, f.va, f.entry.map(|e| e.0))?;
                    for (s, _) in &vs { let _ = writeln!(t, "       {s}"); }
                    jf["variables"] = Value::Array(vs.into_iter().map(|x| x.1).collect());
                }
            }
            arr.push(jf);
        }
        for n in self.w.notes.drain(..) { let _ = writeln!(t, "note: {n}"); }
        Ok(Reply::new(t, json!({ "frames": arr })))
    }

    fn frame_cmd(&mut self, lf: u16) -> Result<Reply> {
        let mut f = self.w.frame(lf)?;
        self.frame_names(&mut f);
        let mut t = format!("{}\n", self.frame_line(&f));
        let mut j = self.frame_json(&f);
        let _ = writeln!(t, "  return link {}, global link {}, fsi {}", oct(f.return_link as u32), oct(f.gfh as u32), f.fsi);
        if let Some(m) = f.module.clone() {
            let (vs, src) = self.vars(&m, f.va, f.entry.map(|e| e.0))?;
            let _ = writeln!(t, "  ({src})");
            for (s, _) in &vs { let _ = writeln!(t, "  {s}"); }
            j["variables"] = Value::Array(vs.into_iter().map(|x| x.1).collect());
        }
        Ok(Reply::new(t, j))
    }

    fn globals(&mut self, name: &str) -> Result<Reply> {
        let m = self.w.module(name)?;
        let mut t = format!("{} (config {}): global frame {}, gfh {}, code base {}{}\n", m.name, m.config, oct(m.gf), oct(m.gfh as u32), oct(m.codebase), if m.started { "" } else { ", not started" });
        let (vs, src) = self.vars(&m, m.gf, None)?;
        let _ = writeln!(t, "  ({src})");
        for (s, _) in &vs { let _ = writeln!(t, "  {s}"); }
        Ok(Reply::new(t, json!({ "module": m.name, "config": m.config, "gf": m.gf, "gfh": m.gfh, "codebase": m.codebase, "started": m.started, "variables": vs.into_iter().map(|x| x.1).collect::<Vec<_>>() })))
    }

    fn modules(&mut self, pat: Option<&str>) -> Result<Reply> {
        let ms: Vec<ModInfo> = match pat { Some(p) => self.w.find_modules(p)?, None => self.w.modules()?.to_vec() };
        let mut t = String::new();
        let mut arr = Vec::new();
        for m in &ms {
            let _ = writeln!(t, "{:<28} {:<20} gfh {:>7}  gf {:>9}  code {:>9}{}", m.name, m.config, oct(m.gfh as u32), oct(m.gf), oct(m.codebase), if m.started { "" } else { "  (not started)" });
            arr.push(json!({ "name": m.name, "config": m.config, "gfh": m.gfh, "gf": m.gf, "codebase": m.codebase, "started": m.started, "bcd": m.bcd }));
        }
        let _ = writeln!(t, "{} modules", ms.len());
        Ok(Reply::new(t, json!({ "modules": arr })))
    }

    fn procs(&mut self, name: &str) -> Result<Reply> {
        let m = self.w.module(name)?;
        let es = self.w.entries(&m)?;
        let (b, mm) = self.w.module_bcd(&m)?;
        let mut t = format!("{}: {} entries, code {} bytes{}\n", m.name, es.len(), mm.code_length, if mm.code_length == 0 { " (packaged)" } else { "" });
        let _ = b;
        let mut arr = Vec::new();
        for (e, &pc) in es.iter().enumerate() {
            let n = self.proc_name(&m, e);
            let _ = writeln!(t, "{e:>4}  {:<32} pc {}", n, oct(pc as u32));
            arr.push(json!({ "entry": e, "name": n, "pc": pc }));
        }
        Ok(Reply::new(t, json!({ "module": m.name, "procedures": arr })))
    }

    fn configs(&mut self) -> Result<Reply> {
        let bs = self.w.loaded_bcds()?;
        let mut t = String::new();
        let mut arr = Vec::new();
        for b in bs.iter() {
            let _ = writeln!(t, "{:>3} {:<28} at {:>9}, {} pages{}", b.index, b.name, oct(b.base), b.pages, if b.exports { ", exports" } else { "" });
            arr.push(json!({ "index": b.index, "name": b.name, "base": b.base, "pages": b.pages, "exports": b.exports }));
        }
        Ok(Reply::new(t, json!({ "configs": arr })))
    }

    fn read(&mut self, a: &str, n: Option<&str>) -> Result<Reply> {
        let va = parse_num(a)?;
        let n = n.map(parse_num).transpose()?.unwrap_or(8).min(4096) as usize;
        let ws = self.w.read_words(va, n)?;
        let mut t = String::new();
        for (k, c) in ws.chunks(8).enumerate() { let _ = writeln!(t, "{:>9}: {}", oct(va + 8 * k as u32), words_hex(c)); }
        Ok(Reply::new(t, json!({ "address": va, "words": ws })))
    }

    fn ascii(&mut self, a: &str, n: Option<&str>) -> Result<Reply> {
        let va = parse_num(a)?;
        let n = n.map(parse_num).transpose()?.unwrap_or(64).min(8192) as usize;
        let b = self.w.read_bytes(va, n)?;
        let s: String = b.iter().map(|&c| if (32..127).contains(&c) { c as char } else { '.' }).collect();
        Ok(Reply::new(format!("{}: {s}\n", oct(va)), json!({ "address": va, "text": s })))
    }

    fn write(&mut self, a: &[String]) -> Result<Reply> {
        let va = parse_num(a.first().ok_or_else(|| anyhow!("write ADDR WORD..."))?)?;
        if a.len() < 2 { bail!("write ADDR WORD..."); }
        let mut old = Vec::new();
        for (k, s) in a[1..].iter().enumerate() {
            let v = parse_num(s)?;
            if v > 0xFFFF { bail!("{s} is more than a word"); }
            old.push(self.w.read(va + k as u32)?);
            self.w.write(va + k as u32, v as u16)?;
        }
        let note = if self.w.t.live() { "(written back before the debuggee runs; `flush` writes now)" } else { "(in memory; `save FILE` writes the image)" };
        Ok(Reply::new(format!("{}: was {}, now {} {note}\n", oct(va), words_hex(&old), a[1..].join(" ")), json!({ "address": va, "old": old, "count": a.len() - 1 })))
    }

    fn dis(&mut self, a: &[String]) -> Result<Reply> {
        let usage = || anyhow!("dis MODULE[.PROC] | dis MODULE PC [N] | dis frame LF");
        // (module, ranges [from, to), max instructions per range, pc to mark)
        let (m, ranges, count, mark): (ModInfo, Vec<(usize, usize)>, usize, Option<u16>) = if a.first().map(|s| s.as_str()) == Some("frame") {
            let lf = parse_num(a.get(1).ok_or_else(usage)?)? as u16;
            let f = self.w.frame(lf)?;
            let m = f.module.clone().ok_or_else(|| anyhow!("frame {} belongs to no known module", oct(lf as u32)))?;
            let r = self.proc_range(&m, f.lookup_pc)?;
            (m, vec![r], usize::MAX, Some(f.pc))
        } else if a.len() >= 2 {
            let (m, pc, _) = self.code_loc(&a[..2])?;
            let n = a.get(2).map(|s| parse_num(s)).transpose()?.unwrap_or(20) as usize;
            (m, vec![(pc as usize, pc as usize + 4 * n + 4)], n, Some(pc))
        } else {
            let spec = a.first().ok_or_else(usage)?;
            if !spec.contains('.') || self.w.find_modules(spec).map(|v| v.len() == 1).unwrap_or(false) {
                let m = self.w.module(spec)?;
                let mut es = self.w.entries(&m)?;
                es.sort();
                es.dedup();
                let mut rs = Vec::new();
                for &e in &es { rs.push(self.proc_range(&m, e)?); }
                (m, rs, usize::MAX, None)
            } else {
                let (m, pc, _) = self.code_loc(a)?;
                let r = self.proc_range(&m, pc)?;
                (m, vec![r], usize::MAX, None)
            }
        };
        let es = self.w.entries(&m)?;
        let bpcs: Vec<(u16, u8)> = self.w.breaks.iter().filter(|b| b.codebase == m.codebase).map(|b| (b.pc, b.old)).collect();
        let mut names = std::collections::BTreeMap::new();
        for e in 0..es.len() { names.insert(es[e], self.proc_name(&m, e)); }
        let mut t = format!("{} (code base {})\n", m.name, oct(m.codebase));
        let mut arr = Vec::new();
        for (from, to) in ranges {
            let mut code = self.w.code(&m, from, to)?;
            // show the instructions, not our BRKs
            for &(pc, old) in &bpcs { if let Some(c) = code.get_mut(pc as usize) { if *c == BRK { *c = old; } } }
            let end = to.min(code.len());
            let mut pc = from;
            let mut n = 0;
            let mut noops = 0;
            while pc < end && n < count {
                // a procedure of packaged code ends where padding starts
                if count == usize::MAX && noops >= 4 { let _ = writeln!(t, "           ..."); break; }
                if let Some(name) = names.get(&(pc as u16)) {
                    let _ = writeln!(t, "{name}:  (entry pc {}, fsi {})", oct(pc as u32), code[pc]);
                    pc += 1;
                    continue;
                }
                let i = crate::disasm::decode(&code, pc);
                noops = if i.name == "NOOP" { noops + 1 } else { 0 };
                let note = octal_note(&i.note);
                let here = if mark == Some(pc as u16) { "=>" } else { "  " };
                let bp = bpcs.iter().any(|b| b.0 as usize == pc);
                let ops: Vec<String> = i.operands.iter().map(|b| format!("{b}")).collect();
                let _ = writeln!(t, "{here}{}{:>7}  {:<10} {:<10} {}", if bp { "*" } else { " " }, oct(pc as u32), i.name, ops.join(","), note);
                arr.push(json!({ "pc": pc, "name": i.name, "operands": i.operands, "note": note, "break": bp, "current": here == "=>" }));
                pc += i.len.max(1);
                n += 1;
            }
            if end < to && to != usize::MAX && end < from + 1 { let _ = writeln!(t, "  (code at {} is not mapped)", oct(from as u32)); }
        }
        Ok(Reply::new(t, json!({ "module": m.name, "codebase": m.codebase, "instructions": arr })))
    }

    /// [entry pc, end) of the procedure holding `pc`: to the next entry, the
    /// code's end, or at most 4096 bytes.
    fn proc_range(&mut self, m: &ModInfo, pc: u16) -> Result<(usize, usize)> {
        let es = self.w.entries(m)?;
        let start = world::entry_for_pc(&es, pc).map(|e| e.1).unwrap_or(8) as usize;
        let mut end = es.iter().map(|&e| e as usize).filter(|&e| e > start).min().unwrap_or(usize::MAX);
        if let Some(len) = self.w.code_length(m)? { end = end.min(len); }
        Ok((start, end.min(start + 4096)))
    }

    fn brk(&mut self, a: &[String]) -> Result<Reply> {
        if a.is_empty() { return self.breaks(); }
        let (m, pc, name) = self.code_loc(a)?;
        let b = self.w.set_break(&m, pc, &name)?;
        self.breaks_changed = true;
        let t = format!("break at {}.{} pc {} (code base {}; replaced byte {})\n", b.module, b.proc_name, oct(pc as u32), oct(b.codebase), oct(b.old as u32));
        Ok(Reply::new(t, json!({ "module": b.module, "procedure": b.proc_name, "pc": pc, "codebase": b.codebase, "old": b.old })))
    }

    fn clear(&mut self, a: &[String]) -> Result<Reply> {
        if a.first().map(|s| s.as_str()) == Some("all") {
            let all: Vec<(u32, u16)> = self.w.breaks.iter().map(|b| (b.codebase, b.pc)).collect();
            for (cb, pc) in &all { self.w.clear_break(*cb, *pc)?; }
            self.breaks_changed = true;
            return Ok(Reply::new(format!("{} breakpoints cleared\n", all.len()), json!({ "cleared": all.len() })));
        }
        let (m, pc, _) = self.code_loc(a)?;
        let b = self.w.clear_break(m.codebase, pc)?;
        self.breaks_changed = true;
        Ok(Reply::new(format!("cleared break at {}.{} pc {}\n", b.module, b.proc_name, oct(pc as u32)), json!({ "module": b.module, "procedure": b.proc_name, "pc": pc })))
    }

    fn breaks(&mut self) -> Result<Reply> {
        let mut t = String::new();
        let mut arr = Vec::new();
        for b in &self.w.breaks {
            let _ = writeln!(t, "{}.{} pc {} (code base {})", b.module, b.proc_name, oct(b.pc as u32), oct(b.codebase));
            arr.push(json!({ "module": b.module, "procedure": b.proc_name, "pc": b.pc, "codebase": b.codebase, "old": b.old }));
        }
        if arr.is_empty() { t.push_str("no breakpoints\n"); }
        Ok(Reply::new(t, json!({ "breaks": arr })))
    }

    fn resume(&mut self, r: u16) -> Result<Reply> {
        let n = self.w.dirty_pages();
        self.w.resume(r)?;
        self.resumed = true;
        let what = world::REASONS[r as usize];
        Ok(Reply::new(format!("{what}: {n} changed pages written back; the debuggee is running (wait for it to call the debugger again)\n"), json!({ "resumed": what, "pages_written": n })))
    }

    fn boot(&mut self) -> Result<Reply> {
        self.w.t.boot()?;
        self.resumed = true;
        Ok(Reply::new("the debuggee is booting\n".into(), json!({ "booted": true })))
    }

    fn wait(&mut self, secs: Option<&str>) -> Result<Reply> {
        let s = secs.map(parse_num).transpose()?.unwrap_or(60);
        let got = self.w.t.wait(Duration::from_secs(s as u64))?;
        if got {
            self.w.reset()?;
            self.resumed = false;
            let st = self.status()?;
            Ok(Reply::new(format!("the debuggee called the debugger\n{}", st.text), json!({ "called": true, "status": st.json })))
        } else {
            Ok(Reply::new(format!("no call from the debuggee within {s} s (press its interrupt key, or wait longer)\n"), json!({ "called": false })))
        }
    }
}


/// The disassembler's notes with hex numbers in Mesa octal, like the pcs.
fn octal_note(s: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find("0x") {
        out.push_str(&rest[..i]);
        let h: String = rest[i + 2..].chars().take_while(|c| c.is_ascii_hexdigit()).collect();
        match u32::from_str_radix(&h, 16) {
            Ok(v) => out.push_str(&oct(v)),
            Err(_) => out.push_str("0x"),
        }
        rest = &rest[i + 2 + h.len()..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn notes_in_octal() {
        assert_eq!(super::octal_note("if 1 -> 0x12"), "if 1 -> 22B");
        assert_eq!(super::octal_note("0x6cd1"), "66321B");
    }
}
