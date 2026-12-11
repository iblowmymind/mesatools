//! `mesatools sword`: a debugger for Pilot worlds, after Xerox's Sword
//! (CoPilot's successor in Mesa 14).
//!
//! Targets: a live machine through the teledebug protocol (XNS packet
//! exchange on socket 48) over Dodo's NetHub or a real interface (pcap or
//! Npcap), or a memory image on disk (a boot file or an outload file).
//! Interfaces: one command per run (text, or JSON with --json); a JSON
//! line mode (--json and no command: one command per input line, one JSON
//! object per output line); a text line mode when stdin is not a terminal;
//! and an interactive TUI on a terminal.

pub mod cmds;
pub mod net;
pub mod syms;
pub mod target;
pub mod teledebug;
pub mod tui;
pub mod world;
pub mod xns;
#[cfg(test)]
mod tests;

use anyhow::{anyhow, bail, Context, Result};
use cmds::{Reply, Session};
use serde_json::{json, Value};
use std::io::{BufRead, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;
use world::World;

#[derive(clap::Args)]
#[command(after_help = "TARGET is a boot or outload file, nethub[:HOST[:PORT]] (Dodo's NetHub, default localhost:3333) \
or pcap[:DEVICE] (a real Ethernet interface through libpcap/Npcap).\n\
Special targets: `serve IMAGE` makes an image a teledebuggee on the network (for trying Sword without a machine); \
`hub [PORT]` runs a minimal NetHub.\n\n\
With a COMMAND, run it and exit; with --json and no COMMAND, read one command per line from stdin and answer \
one JSON object per line; otherwise a TUI on a terminal (or text lines). `help` lists the commands.")]
pub struct SwordArgs {
    /// The world to debug: IMAGE file, nethub[:HOST[:PORT]] or pcap[:DEVICE]
    pub target: String,
    /// A Sword command and its arguments (see `help`)
    pub command: Vec<String>,
    /// The debuggee's host number (02-60-8C-12-34-56, 0x..., or octal ...B); default: the first that sends a mayday
    #[arg(long)]
    pub host: Option<String>,
    /// The debuggee's network number (default 0: this network)
    #[arg(long, default_value = "0")]
    pub net: String,
    /// Our host number on the network (default 02-00-5E-00-5D-05)
    #[arg(long)]
    pub me: Option<String>,
    /// Seconds to wait for a mayday when no --host is given (a debuggee broadcasts every 30 s)
    #[arg(long, default_value_t = 35)]
    pub wait: u64,
    /// Directories or files (.bcd, .symbols) to find modules' symbols in (repeatable)
    #[arg(short = 'I', long = "symbols")]
    pub symbols: Vec<PathBuf>,
    /// File that keeps breakpoints and the exchange ID between runs
    /// (live targets; default: one per debuggee in the temporary directory)
    #[arg(long)]
    pub state: Option<PathBuf>,
    /// Image targets: write the changed image here at the end
    #[arg(long)]
    pub save: Option<PathBuf>,
    /// JSON output (one object; or JSON lines with no command)
    #[arg(long)]
    pub json: bool,
    /// Print every teledebug packet on stderr
    #[arg(long)]
    pub trace: bool,
    /// Text line mode even on a terminal (no TUI)
    #[arg(long)]
    pub lines: bool,
}

fn open_net(spec: &str) -> Result<Box<dyn net::NetDevice>> {
    let lower = spec.to_ascii_lowercase();
    if lower == "nethub" || lower.starts_with("nethub:") {
        let rest = spec.get(7..).unwrap_or("");
        Ok(Box::new(net::NetHub::connect(if rest.is_empty() { "localhost:3333" } else { rest })?))
    } else if lower == "pcap" || lower.starts_with("pcap:") {
        let dev = spec.get(5..).filter(|d| !d.is_empty());
        net::open_pcap(dev)
    } else {
        bail!("{spec:?} is not nethub[:HOST[:PORT]] or pcap[:DEVICE]")
    }
}

fn is_net(spec: &str) -> bool {
    let l = spec.to_ascii_lowercase();
    l == "nethub" || l.starts_with("nethub:") || l == "pcap" || l.starts_with("pcap:")
}

fn default_state(host: u64) -> PathBuf {
    std::env::temp_dir().join(format!("mesatools-sword-{:012x}.json", host))
}

struct Opened { session: Session, state: Option<PathBuf> }

fn open(a: &SwordArgs) -> Result<Opened> {
    let syms = syms::SymPath::new(if a.symbols.is_empty() { vec![PathBuf::from(".")] } else { a.symbols.clone() });
    if is_net(&a.target) {
        let dev = open_net(&a.target)?;
        let me = xns::parse_host(a.me.as_deref().unwrap_or("02-00-5E-00-5D-05"))?;
        let host = a.host.as_deref().map(xns::parse_host).transpose()?;
        let netn = world::parse_num(&a.net)?;
        let state_guess = a.state.clone().or_else(|| host.map(default_state));
        let saved = state_guess.as_deref().and_then(read_state);
        let first_id = saved.as_ref().and_then(|s| s["exchange_id"].as_u64()).map(|v| v as u32);
        let last = std::env::temp_dir().join("mesatools-sword-last-host");
        let hint = std::fs::read_to_string(&last).ok().and_then(|h| xns::parse_host(h.trim()).ok()).filter(|&h| h != 0);
        let mut t = target::RemoteTarget::connect(dev, me, host, hint, netn, Duration::from_secs(a.wait), first_id).map_err(|e| {
            match std::fs::read_to_string(&last) {
                // a debuggee stops broadcasting once a debugger has talked to it
                Ok(h) if host.is_none() => anyhow!("{e:#}\nthe last debuggee was --host {}", h.trim()),
                _ => e,
            }
        })?;
        if a.trace { t.client.trace = Some(Box::new(|s: &str| eprintln!("{s}"))); }
        let peer = t.client.peer.map(|p| p.host).unwrap_or(0);
        let _ = std::fs::write(&last, xns::fmt_host(peer));
        let state = a.state.clone().unwrap_or_else(|| default_state(peer));
        let saved = if state_guess.as_deref() == Some(state.as_path()) { saved } else { read_state(&state) };
        let mut w = World::new(Box::new(t))?;
        let mut stale = false;
        if let Some(s) = saved {
            restore_breaks(&mut w, &s);
            for b in w.drop_stale_breaks() {
                eprintln!("forgot the breakpoint at {}.{} (pc {}): its code no longer holds BRK, so the machine booted or reloaded it",
                    b.module, b.proc_name, world::oct(b.pc as u32));
                stale = true;
            }
        }
        let mut session = Session::new(w, syms);
        session.breaks_changed = stale;
        Ok(Opened { session, state: Some(state) })
    } else {
        let path = Path::new(&a.target);
        if !path.exists() { bail!("{}: no such file (TARGET is an image file, nethub[:HOST[:PORT]] or pcap[:DEVICE])", path.display()); }
        let t = target::ImageTarget::open(path)?;
        let mut w = World::new(Box::new(t))?;
        if let Some(s) = a.state.as_deref().and_then(read_state) { restore_breaks(&mut w, &s); }
        Ok(Opened { session: Session::new(w, syms), state: a.state.clone() })
    }
}

fn read_state(p: &Path) -> Option<Value> { serde_json::from_slice(&std::fs::read(p).ok()?).ok() }

fn restore_breaks(w: &mut World, s: &Value) {
    for b in s["breaks"].as_array().into_iter().flatten() {
        let (Some(cb), Some(pc), Some(old)) = (b["codebase"].as_u64(), b["pc"].as_u64(), b["old"].as_u64()) else { continue };
        w.breaks.push(world::Break {
            codebase: cb as u32, pc: pc as u16, old: old as u8,
            module: b["module"].as_str().unwrap_or("?").to_string(), proc_name: b["procedure"].as_str().unwrap_or("?").to_string(),
        });
    }
}

fn save_state(s: &Session, p: &Path) -> Result<()> {
    let breaks: Vec<Value> = s.w.breaks.iter().map(|b| json!({ "codebase": b.codebase, "pc": b.pc, "old": b.old, "module": b.module, "procedure": b.proc_name })).collect();
    let v = json!({ "target": s.w.t.describe(), "exchange_id": s.w.t.exchange_id(), "breaks": breaks });
    std::fs::write(p, serde_json::to_vec_pretty(&v)?).with_context(|| format!("writing {}", p.display()))
}

/// End of a session: write changed memory back (live), keep the state, save an image.
fn finish(o: &mut Opened, a: &SwordArgs) -> Result<Vec<String>> {
    let mut notes = Vec::new();
    let s = &mut o.session;
    if s.w.t.live() && !s.resumed {
        let n = s.w.flush()?;
        if n > 0 { notes.push(format!("{n} changed pages written to the debuggee")); }
    }
    if let Some(p) = &o.state {
        if s.w.t.live() || s.breaks_changed { save_state(s, p)?; }
    }
    if let Some(p) = &a.save {
        s.w.flush()?;
        s.w.t.save(p)?;
        notes.push(format!("wrote {}", p.display()));
    } else if !s.w.t.live() && s.w.dirty_pages() > 0 {
        notes.push("changes to the image were not saved (use --save FILE or the save command)".into());
    }
    Ok(notes)
}

pub fn run(a: SwordArgs) -> Result<()> {
    match a.target.as_str() {
        "serve" => return serve(&a),
        "hub" => {
            let port = a.command.first().map(|p| p.parse::<u16>()).transpose()?.unwrap_or(3333);
            let l = std::net::TcpListener::bind(("0.0.0.0", port))?;
            eprintln!("NetHub on port {port}");
            net::run_hub(l);
            return Ok(());
        }
        _ => {}
    }
    let mut o = open(&a)?;
    if !a.command.is_empty() {
        let r = o.session.exec(&a.command);
        let notes = finish(&mut o, &a)?;
        match r {
            Ok(r) => {
                if a.json { put(&format!("{}\n", serde_json::to_string_pretty(&with_notes(r.json, &notes))?)); }
                else {
                    put(&r.text);
                    if !r.text.ends_with('\n') && !r.text.is_empty() { put("\n"); }
                    for n in notes { eprintln!("{n}"); }
                }
                Ok(())
            }
            Err(e) => {
                if a.json { println!("{}", json!({ "ok": false, "error": format!("{e:#}") })); std::process::exit(1); }
                Err(e)
            }
        }
    } else if a.json || a.lines || !std::io::stdin().is_terminal() || !std::io::stdout().is_terminal() {
        line_mode(&mut o.session, a.json)?;
        for n in finish(&mut o, &a)? { eprintln!("{n}"); }
        Ok(())
    } else {
        tui::run(&mut o.session)?;
        for n in finish(&mut o, &a)? { eprintln!("{n}"); }
        Ok(())
    }
}

/// Write to stdout; a closed pipe (| head) ends the program quietly.
fn put(s: &str) {
    let mut o = std::io::stdout().lock();
    if o.write_all(s.as_bytes()).and_then(|_| o.flush()).is_err() { std::process::exit(0); }
}

fn with_notes(mut v: Value, notes: &[String]) -> Value {
    if !notes.is_empty() {
        if let Value::Object(m) = &mut v { m.insert("notes".into(), json!(notes)); }
    }
    v
}

/// One command per line.  JSON: a line is a command as text or as
/// {"cmd": "stack", "args": ["12B"]} (or ["stack", "12B"]); every answer is
/// {"ok": true, "result": ...} or {"ok": false, "error": "..."}.
pub fn line_mode(s: &mut Session, json_out: bool) -> Result<()> {
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    if !json_out { writeln!(out, "Sword on {} (help lists the commands)", s.w.t.describe())?; }
    for line in stdin.lock().lines() {
        let line = line?;
        let t = line.trim();
        if t.is_empty() { continue; }
        let words: Result<Vec<String>> = if t.starts_with('{') || t.starts_with('[') { parse_json_command(t) } else { Ok(t.split_whitespace().map(String::from).collect()) };
        if matches!(words.as_ref().map(|w| w.first().map(|x| x.as_str())), Ok(Some("exit") | Some("q"))) { break; }
        let r: Result<Reply> = words.and_then(|w| s.exec(&w));
        if json_out {
            let v = match r { Ok(r) => json!({ "ok": true, "result": r.json }), Err(e) => json!({ "ok": false, "error": format!("{e:#}") }) };
            writeln!(out, "{}", serde_json::to_string(&v)?)?;
        } else {
            match r { Ok(r) => write!(out, "{}", r.text)?, Err(e) => writeln!(out, "error: {e:#}")? }
        }
        out.flush()?;
    }
    Ok(())
}

pub fn parse_json_command(t: &str) -> Result<Vec<String>> {
    let v: Value = serde_json::from_str(t)?;
    let s = |x: &Value| match x { Value::String(s) => s.clone(), other => other.to_string() };
    match v {
        Value::Array(a) => Ok(a.iter().map(s).collect()),
        Value::Object(m) => {
            let mut w = vec![m.get("cmd").or_else(|| m.get("command")).map(s).ok_or_else(|| anyhow!("missing \"cmd\""))?];
            if let Some(Value::Array(a)) = m.get("args") { w.extend(a.iter().map(s)); }
            Ok(w)
        }
        _ => bail!("a command is text, an array or an object"),
    }
}

/// `sword serve IMAGE`: answer teledebug requests for an image, like a
/// Pilot machine that called the debugger.
fn serve(a: &SwordArgs) -> Result<()> {
    let image = a.command.first().ok_or_else(|| anyhow!("sword serve IMAGE [--host H] [--net-device nethub:...]"))?;
    let mut t = target::ImageTarget::open(Path::new(image))?;
    t.writes_allowed = true;
    let host = xns::parse_host(a.host.as_deref().unwrap_or("02-00-5E-00-5D-01"))?;
    let via = a.command.get(1).cloned().unwrap_or_else(|| "nethub".into());
    let mut dev = open_net(&via)?;
    eprintln!("serving {image} as debuggee {} on {}", xns::fmt_host(host), dev.describe());
    loop {
        let mut s = teledebug::Server::new(t, host);
        if a.trace { s.trace = Some(Box::new(|m: &str| eprintln!("{m}"))); }
        let end = s.run(dev.as_mut(), None)?;
        eprintln!("{:?} after {} requests", end, s.requests);
        t = s.mem;
        if let Some(p) = &a.save { target::Target::save(&mut t, p)?; eprintln!("wrote {}", p.display()); }
        if end == Some(teledebug::ServeEnd::Booted) { return Ok(()); }
        // "resumed": a real machine would run until it called the debugger again
        std::thread::sleep(Duration::from_secs(2));
    }
}
