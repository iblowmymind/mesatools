//! Sword on real archive images, with a world synthesized into a boot
//! file (boot files have no processes or ESV): offline, and through the
//! teledebug protocol to a debuggee server over a NetHub on localhost.

use super::cmds::Session;
use super::syms::SymPath;
use super::target::{ImageTarget, RemoteTarget, Target};
use super::teledebug::{flags, Server, ServeEnd};
use super::world::{reason, World, BRK, PDA};
use super::{net, parse_json_command};
use std::path::{Path, PathBuf};
use std::time::Duration;

const ARCHIVE: &str = "/home/claude/yokwe/mesa-archive/Source";

fn boot() -> Option<PathBuf> {
    let p = PathBuf::from(ARCHIVE).join("AMesa/15.0/Tajo/Public/TajoDuke.boot");
    if p.exists() { Some(p) } else { eprintln!("skipped: {} not found", p.display()); None }
}
fn pilot_symbols() -> PathBuf { PathBuf::from(ARCHIVE).join("APilot/15.0.1/Pilot/Private") }

struct Synth { file: PathBuf, codebase: u32, pc_a: u16, pc_b: u16, lf_a: u16, lf_b: u16, receptacle: u32, patch: u32, esv: u32 }

/// Put an ESV (swap reason breakpoint), two processes and a two-frame stack in PilotControl into a copy of TajoDuke.boot.
fn synthesize(src: &Path, name: &str) -> Synth {
    let mut w = World::new(Box::new(ImageTarget::open(src).unwrap())).unwrap();
    assert!(w.esv.is_none());
    let ls = w.load_state_va().unwrap();
    let m = w.module("PilotControl").unwrap();
    let mut es = w.entries(&m).unwrap();
    es.sort();
    let gaps: Vec<u16> = es.windows(2).filter(|p| p[1] >= p[0] + 16 && p[0] > 0).map(|p| p[0]).collect();
    let (pc_a, pc_b) = (gaps[0] + 1, gaps[1] + 5);
    // a free stretch of the MDS (MDS 3: 600000B) for frames
    let mds: u32 = 3 << 16;
    let base = (mds + 0x100..mds + 0xF000).step_by(64).find(|&a| (0..64).all(|k| w.try_read(a + k).ok().flatten() == Some(0))).expect("free MDS words");
    let (lf_a, lf_b) = ((base + 4 - mds) as u16, (base + 36 - mds) as u16);
    let receptacle = base + 60;
    let wr = |w: &mut World, a: u32, v: u16| w.write(a, v).unwrap();
    for (lf, ret, pc) in [(lf_a, lf_b, pc_a), (lf_b, 0, pc_b)] {
        let va = mds + lf as u32;
        wr(&mut w, va - 4, 2);
        wr(&mut w, va - 3, ret);
        wr(&mut w, va - 2, m.gfh);
        wr(&mut w, va - 1, pc);
        wr(&mut w, va, 0o1234);
    }
    // PDA: two processes; PSB 9 is the one in the debugger
    wr(&mut w, PDA + 1, 2);
    wr(&mut w, PDA + 8 * 8, 1 << 13);
    wr(&mut w, PDA + 8 * 8 + 1, 0xC000);
    wr(&mut w, PDA + 8 * 8 + 2, lf_b);
    wr(&mut w, PDA + 8 * 9, 2 << 13);
    wr(&mut w, PDA + 8 * 9 + 1, 0xC000);
    let esv = PDA + 0x300;
    let patch = PDA + 0x380;
    w.write_long(PDA + 3, esv).unwrap();
    wr(&mut w, esv, 1055);
    w.write_long(esv + 3, ls).unwrap();
    w.write_long(esv + 7, patch).unwrap();
    wr(&mut w, esv + 13, 3);
    wr(&mut w, esv + 28, lf_a);
    wr(&mut w, esv + 29, 9);
    wr(&mut w, esv + 30, reason::BREAKPOINT);
    wr(&mut w, esv + 31, (receptacle - mds) as u16);
    wr(&mut w, patch, 0);
    wr(&mut w, patch + 1, 10);
    w.flush().unwrap();
    let file = std::env::temp_dir().join(format!("sword-test-{name}-{}.boot", std::process::id()));
    w.t.save(&file).unwrap();
    Synth { file, codebase: m.codebase, pc_a, pc_b, lf_a, lf_b, receptacle, patch, esv }
}

fn code_byte(t: &mut dyn Target, codebase: u32, pc: u16) -> u8 {
    let va = codebase + pc as u32 / 2;
    let (_, d) = t.fetch(va >> 8).unwrap().unwrap();
    let w = d[(va & 0xFF) as usize];
    if pc & 1 == 0 { (w >> 8) as u8 } else { w as u8 }
}

fn word(t: &mut dyn Target, va: u32) -> u16 { t.fetch(va >> 8).unwrap().unwrap().1[(va & 0xFF) as usize] }

#[test]
fn offline_real_image() {
    let Some(b) = boot() else { return };
    let mut s = Session::new(World::new(Box::new(ImageTarget::open(&b).unwrap())).unwrap(), SymPath::new(vec![pilot_symbols()]));
    let r = s.exec_line("configs").unwrap();
    assert_eq!(r.json["configs"][0]["name"], "Tajo");
    let r = s.exec_line("modules PilotControl").unwrap();
    assert_eq!(r.json["modules"].as_array().unwrap().len(), 1);
    assert!(s.exec_line("modules").unwrap().json["modules"].as_array().unwrap().len() > 300);
    let r = s.exec_line("dis PilotControl").unwrap();
    assert!(r.json["instructions"].as_array().unwrap().len() > 100);
    assert!(r.text.contains("RET"));
    if pilot_symbols().exists() {
        let r = s.exec_line("globals PilotControl").unwrap();
        let vars = r.json["variables"].as_array().unwrap();
        assert!(vars.iter().any(|v| v["name"] == "pilotType"), "{}", r.text);
        // a procedure by name, from the symbols
        let r = s.exec_line("dis PilotControl.Start").or_else(|_| s.exec_line("dis PilotControl.entry1")).unwrap();
        assert!(!r.json["instructions"].as_array().unwrap().is_empty());
    }
    let r = s.exec_line("processes").unwrap();
    assert!(r.json["processes"].as_array().unwrap().is_empty());
    assert!(s.exec_line("proceed").is_err());
    assert!(s.exec_line("nonsense").is_err());
}

#[test]
fn offline_synthesized_world() {
    let Some(b) = boot() else { return };
    let x = synthesize(&b, "offline");
    let mut s = Session::new(World::new(Box::new(ImageTarget::open(&x.file).unwrap())).unwrap(), SymPath::new(vec![pilot_symbols()]));
    let r = s.exec_line("status").unwrap();
    assert_eq!(r.json["esv"]["reason"], "breakpoint");
    assert_eq!(r.json["frame"]["module"], "PilotControl");
    let r = s.exec_line("processes").unwrap();
    let ps = r.json["processes"].as_array().unwrap();
    assert_eq!(ps.len(), 2);
    assert_eq!(ps[1]["status"], "debugger");
    assert_eq!(ps[0]["frame"], x.lf_b);
    let r = s.exec_line("stack").unwrap();
    let fs = r.json["frames"].as_array().unwrap();
    assert_eq!(fs.len(), 2, "{}", r.text);
    assert_eq!(fs[0]["lf"], x.lf_a);
    assert_eq!(fs[0]["pc"], x.pc_a);
    assert_eq!(fs[1]["pc"], x.pc_b);
    assert!(fs[0]["procedure"].is_string() && fs[1]["procedure"].is_string());
    assert_ne!(fs[0]["entry"], fs[1]["entry"]);
    let r = s.exec_line(&format!("frame {}", x.lf_a)).unwrap();
    assert_eq!(r.json["lf"], x.lf_a);
    let r = s.exec_line(&format!("dis frame {}", x.lf_a)).unwrap();
    let cur: Vec<_> = r.json["instructions"].as_array().unwrap().iter().filter(|i| i["current"] == true).collect();
    assert_eq!(cur.len(), 1);
    assert_eq!(cur[0]["pc"], x.pc_a);
    // a breakpoint in the image: BRK in the code and an entry in the patch table
    let r = s.exec_line(&format!("break PilotControl {}", x.pc_b)).unwrap();
    let old = r.json["old"].as_u64().unwrap() as u8;
    assert_ne!(old, BRK);
    assert_eq!(s.exec_line("breaks").unwrap().json["breaks"].as_array().unwrap().len(), 1);
    assert_eq!(s.exec_line(&format!("read {} 1", x.patch)).unwrap().json["words"][0], 1);
    // the disassembly shows the original instruction, marked
    let r = s.exec_line(&format!("dis PilotControl {} 1", x.pc_b)).unwrap();
    assert_eq!(r.json["instructions"][0]["break"], true);
    s.exec_line(&format!("clear PilotControl {}", x.pc_b)).unwrap();
    assert_eq!(s.exec_line(&format!("read {} 1", x.patch)).unwrap().json["words"][0], 0);
    assert!(s.exec_line("breaks").unwrap().json["breaks"].as_array().unwrap().is_empty());
    let _ = std::fs::remove_file(&x.file);
}

#[test]
fn stale_breaks_are_forgotten() {
    let Some(b) = boot() else { return };
    let x = synthesize(&b, "stale");
    let mut s = Session::new(World::new(Box::new(ImageTarget::open(&x.file).unwrap())).unwrap(), SymPath::new(vec![pilot_symbols()]));
    s.exec_line(&format!("break PilotControl {}", x.pc_b)).unwrap();
    let saved = s.w.breaks.clone();
    // the code still holds BRK: the breakpoint stays
    assert!(s.w.drop_stale_breaks().is_empty());
    assert_eq!(s.w.breaks.len(), 1);
    // a fresh world (the machine booted again) has the original byte back
    let mut w = World::new(Box::new(ImageTarget::open(&x.file).unwrap())).unwrap();
    w.breaks = saved;
    let dropped = w.drop_stale_breaks();
    assert_eq!(dropped.len(), 1);
    assert!(w.breaks.is_empty());
    let _ = std::fs::remove_file(&x.file);
}

#[test]
fn teledebug_over_nethub() {
    let Some(b) = boot() else { return };
    let x = synthesize(&b, "remote");
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let hub = format!("127.0.0.1:{}", l.local_addr().unwrap().port());
    std::thread::spawn(move || net::run_hub(l));
    let host = 0x0000_AA00_1234u64;
    let img = ImageTarget::open(&x.file).unwrap();
    let (x_esv, x_receptacle, x_patch) = (x.esv, x.receptacle, x.patch);
    let mut dev = net::NetHub::connect(&hub).unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    let server = std::thread::spawn(move || {
        let mut s = Server::new(img, host);
        s.mayday_interval = Duration::from_millis(200);
        let end = s.run(&mut dev, Some(Duration::from_secs(120))).unwrap();
        // what Sword wrote before the debuggee ran
        let mut mem = s.mem;
        let m: &mut dyn Target = &mut mem;
        let snap: Vec<u16> = [x_esv + 30, x_receptacle, x_patch, x_esv + 49].iter().map(|&a| word(m, a)).collect();
        tx.send((end, snap, s.requests)).unwrap();
        // the debuggee calls the debugger again
        let mut s2 = Server::new(mem, host);
        s2.mayday_interval = Duration::from_millis(200);
        let end2 = s2.run(&mut dev, Some(Duration::from_secs(120))).unwrap();
        (end2, s2.mem)
    });
    // find the debuggee by its mayday, as Sword does without --host
    let t = RemoteTarget::connect(Box::new(net::NetHub::connect(&hub).unwrap()), 0x0200_5E00_5D05, None, None, 0, Duration::from_secs(10), None).unwrap();
    assert_eq!(t.client.peer.unwrap().host, host);
    let mut s = Session::new(World::new(Box::new(t)).unwrap(), SymPath::new(vec![pilot_symbols()]));
    let r = s.exec_line("status").unwrap();
    assert_eq!(r.json["esv"]["reason"], "breakpoint", "{}", r.text);
    let r = s.exec_line("stack vars").unwrap();
    assert_eq!(r.json["frames"].as_array().unwrap().len(), 2);
    assert_eq!(s.exec_line("processes").unwrap().json["processes"].as_array().unwrap().len(), 2);
    // the break this Sword "had set" where the debuggee stopped, and a new one
    let r = s.exec_line(&format!("break PilotControl {}", x.pc_a)).unwrap();
    let old_a = r.json["old"].as_u64().unwrap() as u16;
    let r = s.exec_line(&format!("break PilotControl {}", x.pc_b)).unwrap();
    let old_b = r.json["old"].as_u64().unwrap() as u8;
    s.exec_line(&format!("write {} 4321B", x.esv + 49)).unwrap();
    let r = s.exec_line("proceed").unwrap();
    assert_eq!(r.json["resumed"], "proceed");
    let (end, snap, requests) = rx.recv().unwrap();
    assert_eq!(end, Some(ServeEnd::Resumed));
    assert!(requests > 10);
    // written back before go: swap reason, the break byte for the broken instruction, the patches, the write
    assert_eq!(snap[0] & 0x1F, reason::PROCEED);
    assert_eq!(snap[1], old_a);
    assert_eq!(snap[2], 2);
    assert_eq!(snap[3], 0o4321);
    assert_ne!(old_b, BRK);
    // while it runs, only wait (and help/status) make sense
    assert!(s.exec_line("processes").is_err());
    assert_eq!(s.exec_line("status").unwrap().json["running"], true);
    let r = s.exec_line("wait 10").unwrap();
    assert_eq!(r.json["called"], true, "{}", r.text);
    assert_eq!(s.exec_line("status").unwrap().json["esv"]["reason"], "proceed");
    assert_eq!(s.exec_line(&format!("read {} 1", x.patch)).unwrap().json["words"][0], 2);
    s.exec_line("boot").unwrap();
    let (end2, mut mem) = server.join().unwrap();
    assert_eq!(end2, Some(ServeEnd::Booted));
    let m: &mut dyn Target = &mut mem;
    assert_eq!(code_byte(m, x.codebase, x.pc_a), BRK);
    assert_eq!(code_byte(m, x.codebase, x.pc_b), BRK);
    let e = x.patch + 2 + 3;
    assert_eq!(word(m, e) as u32 | (word(m, e + 1) as u32) << 16, x.codebase + x.pc_b as u32 / 2);
    let _ = flags::CLEAN;
    let _ = std::fs::remove_file(&x.file);
}

#[test]
fn json_commands() {
    assert_eq!(parse_json_command(r#"{"cmd":"stack","args":["12B","vars"]}"#).unwrap(), vec!["stack", "12B", "vars"]);
    assert_eq!(parse_json_command(r#"["read", 4096, 2]"#).unwrap(), vec!["read", "4096", "2"]);
    assert!(parse_json_command(r#"{"args":[]}"#).is_err());
}

#[test]
#[ignore]
fn show_synthesized() {
    let Some(b) = boot() else { return };
    let x = synthesize(&b, "show");
    let mut s = Session::new(World::new(Box::new(ImageTarget::open(&x.file).unwrap())).unwrap(), SymPath::new(vec![pilot_symbols()]));
    for c in ["status", "processes", "stack vars", &format!("dis frame {}", x.lf_a)] {
        println!("> {c}\n{}", s.exec_line(c).unwrap().text);
    }
    let _ = std::fs::remove_file(&x.file);
}
