//! Networks that carry Ethernet frames between Sword and a debuggee.
//!
//! * **NetHub** (Dodo, github.com/devhawala/dodo): a TCP connection to the
//!   hub (default localhost:3333); every frame is a 2-byte big-endian length
//!   and the raw Ethernet frame, and the hub passes each frame to all other
//!   attached machines.  The same code and framing as the owner's gvwin-port
//!   (src/frontend/net.rs).
//! * **PCap**: a real interface through libpcap (Linux, macOS) or Npcap
//!   (Windows), loaded at run time when it is opened (cargo feature `pcap`,
//!   on by default; nothing is needed at build time).  The interface runs
//!   promiscuous because Sword answers to its own XNS host number.
//! * **Pipe**: an in-process pair of devices, for tests.
//!
//! `run_hub` is a minimal NetHub (frames from one client go to every other
//! client) for tests and for `sword serve` without Dodo.

use anyhow::{anyhow, Result};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

pub trait NetDevice: Send {
    fn send(&mut self, frame: &[u8]) -> Result<()>;
    /// The next frame, waiting at most `timeout`.
    fn recv(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>>;
    fn describe(&self) -> String;
}

// ----------------------------------------------------------------- NetHub

pub struct NetHub {
    out: TcpStream,
    rx: mpsc::Receiver<Vec<u8>>,
    name: String,
}

impl NetHub {
    /// `addr` is host:port, host (port 3333) or :port (localhost).
    pub fn connect(addr: &str) -> Result<NetHub> {
        let (host, port) = match addr.rsplit_once(':') {
            Some((h, p)) => (if h.is_empty() { "localhost" } else { h }, p.parse::<u16>().map_err(|_| anyhow!("NetHub {addr}: bad port"))?),
            None => (if addr.is_empty() { "localhost" } else { addr }, 3333),
        };
        let s = TcpStream::connect((host, port)).map_err(|e| anyhow!("NetHub {host}:{port}: {e}"))?;
        let _ = s.set_nodelay(true);
        let mut inp = s.try_clone()?;
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut len = [0u8; 2];
            while inp.read_exact(&mut len).is_ok() {
                let mut f = vec![0u8; u16::from_be_bytes(len) as usize];
                if inp.read_exact(&mut f).is_err() || tx.send(f).is_err() { break; }
            }
        });
        Ok(NetHub { out: s, rx, name: format!("NetHub {host}:{port}") })
    }
}

impl NetDevice for NetHub {
    fn send(&mut self, frame: &[u8]) -> Result<()> {
        let mut b = Vec::with_capacity(frame.len() + 2);
        b.extend_from_slice(&(frame.len() as u16).to_be_bytes());
        b.extend_from_slice(frame);
        self.out.write_all(&b).map_err(|e| anyhow!("{}: {e}", self.name))
    }
    fn recv(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>> {
        match self.rx.recv_timeout(timeout) {
            Ok(f) => Ok(Some(f)),
            Err(mpsc::RecvTimeoutError::Timeout) => Ok(None),
            Err(mpsc::RecvTimeoutError::Disconnected) => Err(anyhow!("{}: connection closed", self.name)),
        }
    }
    fn describe(&self) -> String { self.name.clone() }
}

/// A minimal NetHub: relay every frame to all other clients.  Runs until
/// the listener fails.
/// How long the hub keeps a debuggee's mayday for debuggers that join later.
/// A debuggee broadcasts one when it stops and then every 30 s, but none once
/// a debugger has talked to it; Sword probes each replayed sender, so an old
/// one costs a fraction of a second.
pub const MAYDAY_KEEP: Duration = Duration::from_secs(600);

pub fn run_hub(l: TcpListener) {
    let clients: Arc<Mutex<Vec<(usize, TcpStream)>>> = Arc::new(Mutex::new(Vec::new()));
    // the last mayday from each debuggee, newest last
    let maydays: Arc<Mutex<Vec<(u64, std::time::Instant, Vec<u8>)>>> = Arc::new(Mutex::new(Vec::new()));
    for (id, s) in l.incoming().enumerate() {
        let Ok(s) = s else { break };
        let _ = s.set_nodelay(true);
        let Ok(mut w) = s.try_clone() else { continue };
        {
            let mut m = maydays.lock().unwrap();
            m.retain(|(_, t, _)| t.elapsed() < MAYDAY_KEEP);
            for (_, _, b) in m.iter().rev() { let _ = w.write_all(b); }
        }
        clients.lock().unwrap().push((id, w));
        let clients = clients.clone();
        let maydays = maydays.clone();
        std::thread::spawn(move || {
            let mut s = s;
            let mut len = [0u8; 2];
            while s.read_exact(&mut len).is_ok() {
                let mut f = vec![0u8; u16::from_be_bytes(len) as usize];
                if s.read_exact(&mut f).is_err() { break; }
                let mut b = len.to_vec();
                b.extend_from_slice(&f);
                if let Some(h) = super::teledebug::mayday_sender(&f) {
                    let mut m = maydays.lock().unwrap();
                    m.retain(|(mh, _, _)| *mh != h);
                    m.push((h, std::time::Instant::now(), b.clone()));
                }
                for (cid, c) in clients.lock().unwrap().iter_mut() {
                    if *cid != id { let _ = c.write_all(&b); }
                }
            }
            clients.lock().unwrap().retain(|(cid, _)| *cid != id);
        });
    }
}

// ------------------------------------------------------------------- Pipe

pub struct Pipe { tx: mpsc::Sender<Vec<u8>>, rx: mpsc::Receiver<Vec<u8>> }

/// Two connected in-process devices.
pub fn pipe() -> (Pipe, Pipe) {
    let (a_tx, b_rx) = mpsc::channel();
    let (b_tx, a_rx) = mpsc::channel();
    (Pipe { tx: a_tx, rx: a_rx }, Pipe { tx: b_tx, rx: b_rx })
}

impl NetDevice for Pipe {
    fn send(&mut self, frame: &[u8]) -> Result<()> { self.tx.send(frame.to_vec()).map_err(|_| anyhow!("pipe closed")) }
    fn recv(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>> {
        match self.rx.recv_timeout(timeout) {
            Ok(f) => Ok(Some(f)),
            Err(mpsc::RecvTimeoutError::Timeout) => Ok(None),
            Err(mpsc::RecvTimeoutError::Disconnected) => Err(anyhow!("pipe closed")),
        }
    }
    fn describe(&self) -> String { "pipe".into() }
}

// ------------------------------------------------------------------- PCap

#[cfg(feature = "pcap")]
mod pcap {
    use super::*;
    use std::os::raw::{c_char, c_long};

    #[repr(C)]
    struct PcapPkthdr { ts: [c_long; 2], caplen: u32, len: u32 }
    #[repr(C)]
    struct PcapIf { next: *mut PcapIf, name: *const c_char, description: *const c_char, addresses: *mut std::ffi::c_void, flags: u32 }
    const PCAP_IF_LOOPBACK: u32 = 1;
    const PCAP_IF_UP: u32 = 2;
    type Handle = *mut std::ffi::c_void;

    pub struct Pcap {
        _lib: libloading::Library,
        handle: Handle,
        next_ex: unsafe extern "C" fn(Handle, *mut *mut PcapPkthdr, *mut *const u8) -> i32,
        sendpacket: unsafe extern "C" fn(Handle, *const u8, i32) -> i32,
        close: unsafe extern "C" fn(Handle),
        name: String,
    }
    // The handle is only used by the thread that owns the Pcap.
    unsafe impl Send for Pcap {}

    fn library() -> Result<libloading::Library> {
        let names: &[&str] = if cfg!(windows) {
            &["C:\\Windows\\System32\\Npcap\\wpcap.dll", "wpcap.dll"]
        } else if cfg!(target_os = "macos") {
            &["libpcap.A.dylib", "/usr/lib/libpcap.A.dylib", "libpcap.dylib"]
        } else {
            &["libpcap.so.1", "libpcap.so.0.8", "libpcap.so"]
        };
        let mut err = String::new();
        for n in names {
            match unsafe { libloading::Library::new(n) } {
                Ok(l) => return Ok(l),
                Err(e) => err = e.to_string(),
            }
        }
        Err(anyhow!("{} not found ({err}); install {}", names[0], if cfg!(windows) { "Npcap (npcap.com)" } else { "libpcap" }))
    }

    impl Pcap {
        /// Open interface `device`, or the first one that is up and not a loopback.
        pub fn open(device: Option<&str>) -> Result<Pcap> {
            let lib = library()?;
            unsafe {
                let sym = |n: &[u8]| -> Result<*const ()> { lib.get::<*const ()>(n).map(|s| *s).map_err(|e| anyhow!("libpcap: {e}")) };
                let open_live: unsafe extern "C" fn(*const c_char, i32, i32, i32, *mut c_char) -> Handle = std::mem::transmute(sym(b"pcap_open_live\0")?);
                let setnonblock: unsafe extern "C" fn(Handle, i32, *mut c_char) -> i32 = std::mem::transmute(sym(b"pcap_setnonblock\0")?);
                let findalldevs: unsafe extern "C" fn(*mut *mut PcapIf, *mut c_char) -> i32 = std::mem::transmute(sym(b"pcap_findalldevs\0")?);
                let freealldevs: unsafe extern "C" fn(*mut PcapIf) = std::mem::transmute(sym(b"pcap_freealldevs\0")?);
                let mut errbuf = [0 as c_char; 256];
                let errtext = |b: &[c_char]| std::ffi::CStr::from_ptr(b.as_ptr()).to_string_lossy().into_owned();
                let name = match device {
                    Some(d) => d.to_string(),
                    None => {
                        let mut all: *mut PcapIf = std::ptr::null_mut();
                        if findalldevs(&mut all, errbuf.as_mut_ptr()) != 0 { return Err(anyhow!("pcap: {}", errtext(&errbuf))); }
                        let mut found = None;
                        let mut p = all;
                        while !p.is_null() {
                            let d = &*p;
                            if d.flags & PCAP_IF_LOOPBACK == 0 && d.flags & PCAP_IF_UP != 0 && !d.name.is_null() {
                                found = Some(std::ffi::CStr::from_ptr(d.name).to_string_lossy().into_owned());
                                break;
                            }
                            p = d.next;
                        }
                        freealldevs(all);
                        found.ok_or_else(|| anyhow!("pcap: no network interface is up (name one with --pcap DEVICE)"))?
                    }
                };
                let cname = std::ffi::CString::new(name.clone())?;
                let handle = open_live(cname.as_ptr(), 2048, 1, 1, errbuf.as_mut_ptr());
                if handle.is_null() { return Err(anyhow!("pcap {name}: {}", errtext(&errbuf))); }
                setnonblock(handle, 1, errbuf.as_mut_ptr());
                Ok(Pcap {
                    next_ex: std::mem::transmute(sym(b"pcap_next_ex\0")?),
                    sendpacket: std::mem::transmute(sym(b"pcap_sendpacket\0")?),
                    close: std::mem::transmute(sym(b"pcap_close\0")?),
                    handle,
                    _lib: lib,
                    name: format!("pcap {name}"),
                })
            }
        }
        fn poll(&mut self) -> Option<Vec<u8>> {
            unsafe {
                let mut h: *mut PcapPkthdr = std::ptr::null_mut();
                let mut d: *const u8 = std::ptr::null();
                if (self.next_ex)(self.handle, &mut h, &mut d) == 1 && !h.is_null() && !d.is_null() {
                    Some(std::slice::from_raw_parts(d, (*h).caplen as usize).to_vec())
                } else {
                    None
                }
            }
        }
    }

    impl NetDevice for Pcap {
        fn send(&mut self, frame: &[u8]) -> Result<()> {
            let mut f = frame.to_vec();
            if f.len() < 60 { f.resize(60, 0); }
            if unsafe { (self.sendpacket)(self.handle, f.as_ptr(), f.len() as i32) } == 0 { Ok(()) } else { Err(anyhow!("{}: send failed", self.name)) }
        }
        fn recv(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>> {
            let t = Instant::now();
            loop {
                if let Some(f) = self.poll() { return Ok(Some(f)); }
                if t.elapsed() >= timeout { return Ok(None); }
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        fn describe(&self) -> String { self.name.clone() }
    }

    impl Drop for Pcap {
        fn drop(&mut self) { unsafe { (self.close)(self.handle) } }
    }
}

/// Open a real interface (None: the first one that is up).
pub fn open_pcap(device: Option<&str>) -> Result<Box<dyn NetDevice>> {
    #[cfg(feature = "pcap")]
    { Ok(Box::new(pcap::Pcap::open(device)?)) }
    #[cfg(not(feature = "pcap"))]
    { let _ = device; Err(anyhow!("this mesatools was built without the `pcap` feature")) }
}

#[allow(unused)]
fn _instant_used(_: Instant) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nethub_framing() {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        let mut hub = NetHub::connect(&format!("127.0.0.1:{port}")).unwrap();
        let (mut peer, _) = l.accept().unwrap();
        hub.send(&[1, 2, 3]).unwrap();
        let mut b = [0u8; 5];
        peer.read_exact(&mut b).unwrap();
        assert_eq!(b, [0, 3, 1, 2, 3]);
        peer.write_all(&[0, 2, 9, 8]).unwrap();
        assert_eq!(hub.recv(Duration::from_secs(5)).unwrap(), Some(vec![9, 8]));
    }

    #[test]
    fn hub_relays() {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = format!("127.0.0.1:{}", l.local_addr().unwrap().port());
        std::thread::spawn(move || run_hub(l));
        let mut a = NetHub::connect(&addr).unwrap();
        let mut b = NetHub::connect(&addr).unwrap();
        std::thread::sleep(Duration::from_millis(100));
        a.send(&[7; 20]).unwrap();
        assert_eq!(b.recv(Duration::from_secs(5)).unwrap(), Some(vec![7; 20]));
        assert_eq!(a.recv(Duration::from_millis(50)).unwrap(), None);
    }

    #[test]
    fn hub_replays_the_last_mayday() {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = format!("127.0.0.1:{}", l.local_addr().unwrap().port());
        std::thread::spawn(move || run_hub(l));
        let mut a = NetHub::connect(&addr).unwrap();
        let mayday = |host| super::super::teledebug::Server::new(NoMem, host).mayday();
        a.send(&mayday(0x0200_0000_0042)).unwrap();
        a.send(&mayday(0x0200_0000_0042)).unwrap();
        a.send(&[7; 20]).unwrap();
        a.send(&mayday(0x0200_0000_0043)).unwrap();
        std::thread::sleep(Duration::from_millis(100));
        // one per debuggee, newest first, and nothing else
        let mut b = NetHub::connect(&addr).unwrap();
        let sender = |f: Option<Vec<u8>>| f.and_then(|f| super::super::teledebug::mayday_sender(&f));
        assert_eq!(sender(b.recv(Duration::from_secs(5)).unwrap()), Some(0x0200_0000_0043));
        assert_eq!(sender(b.recv(Duration::from_secs(5)).unwrap()), Some(0x0200_0000_0042));
        assert_eq!(b.recv(Duration::from_millis(100)).unwrap(), None);
    }

    struct NoMem;
    impl super::super::teledebug::DebuggeeMemory for NoMem {
        fn fetch(&mut self, _: u32) -> Option<(u16, Vec<u16>)> { None }
        fn store(&mut self, _: u32, _: u16, _: &[u16]) -> bool { false }
    }
}
