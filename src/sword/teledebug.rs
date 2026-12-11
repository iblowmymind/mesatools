//! The Pilot teledebug protocol (TeledebugProtocol.mesa, TeledebugImpl.mesa)
//! over XNS packet exchange, socket 48: the debugger's side (`Client`, as
//! in Sword's WVMTeledebug) and the debuggee's (`Server`, as in Pilot's
//! germ, used by tests and `sword serve`).
//!
//! A teledebug buffer is a Mesa record sent word by word:
//! word 0 packet type, word 1 request tag (the variant of the body), then
//! the body: page (LONG CARDINAL, low word first), and per variant flags
//! (one word) or a map log entry (7 words) and the page's 256 words.
//! The debuggee broadcasts `mayday` every 30 s once it has called the
//! debugger; every request is answered by returning the buffer with type
//! `ack` (or `nak` for a failed disk transfer).  `go` is answered with
//! `ack` and must be followed by `goReply`, which resumes the debuggee
//! without an answer; `remoteDestruct`/`remoteDestructReply` boot it.

use super::net::NetDevice;
use super::xns::*;
use anyhow::{anyhow, bail, Result};
use std::time::{Duration, Instant};

pub const PAGE_WORDS: usize = 256;

pub mod pt {
    pub const MAYDAY: u16 = 0;
    pub const ACK: u16 = 1;
    pub const NAK: u16 = 2;
    pub const CORE_STORE: u16 = 10;
    pub const CORE_FETCH: u16 = 11;
    pub const DISK_STORE: u16 = 12;
    pub const DISK_FETCH: u16 = 13;
    pub const GO: u16 = 14;
    pub const GO_REPLY: u16 = 15;
    pub const REMOTE_DESTRUCT: u16 = 16;
    pub const REMOTE_DESTRUCT_REPLY: u16 = 17;
    pub fn name(t: u16) -> &'static str {
        match t {
            0 => "mayday", 1 => "ack", 2 => "nak", 10 => "coreStore", 11 => "coreFetch", 12 => "diskStore",
            13 => "diskFetch", 14 => "go", 15 => "goReply", 16 => "remoteDestruct", 17 => "remoteDestructReply", _ => "?",
        }
    }
}

/// RequestType: the variant tag in word 1.
pub mod rq {
    pub const NULL: u16 = 0;
    pub const CORE_STORE_REQ: u16 = 1;
    pub const CORE_STORE_ACK: u16 = 2;
    pub const CORE_FETCH_REQ: u16 = 3;
    pub const CORE_FETCH_ACK: u16 = 4;
    pub const DISK_STORE_REQ: u16 = 5;
    pub const DISK_STORE_ACK: u16 = 6;
    pub const DISK_FETCH_REQ: u16 = 7;
    pub const DISK_FETCH_ACK: u16 = 8;
}

/// Sizes in words (TeledebugProtocol.*Size).
pub mod size {
    pub const NULL: usize = 2;
    pub const CORE_STORE_REQ: usize = 261;
    pub const CORE_STORE_ACK: usize = 5;
    pub const CORE_FETCH_REQ: usize = 4;
    pub const CORE_FETCH_ACK: usize = 261;
    pub const DISK_STORE_REQ: usize = 267;
    pub const DISK_STORE_ACK: usize = 11;
    pub const DISK_FETCH_REQ: usize = 11;
    pub const DISK_FETCH_ACK: usize = 267;
}

/// PageFlags
pub mod flags {
    pub const CLEAN: u16 = 0;
    pub const REFERENCED: u16 = 1;
    pub const DIRTY: u16 = 2;
    pub const DIRTY_REFERENCED: u16 = 3;
    pub const WRITE_PROTECTED: u16 = 4;
    pub const WRITE_PROTECTED_REFERENCED: u16 = 5;
    pub const VACANT: u16 = 6;
    pub const ILLEGAL: u16 = 7;
}

pub const ENTRY_WORDS: usize = 7;

fn put_page(b: &mut Vec<u16>, page: u32) { b.push(page as u16); b.push((page >> 16) as u16); }
fn get_page(b: &[u16]) -> u32 { b[2] as u32 | (b[3] as u32) << 16 }

pub fn null_buffer(t: u16) -> Vec<u16> { vec![t, rq::NULL] }
pub fn core_fetch_req(page: u32) -> Vec<u16> { let mut b = vec![pt::CORE_FETCH, rq::CORE_FETCH_REQ]; put_page(&mut b, page); b }
pub fn core_store_req(page: u32, fl: u16, data: &[u16]) -> Vec<u16> {
    let mut b = vec![pt::CORE_STORE, rq::CORE_STORE_REQ];
    put_page(&mut b, page);
    b.push(fl);
    b.extend_from_slice(data);
    b
}
pub fn disk_fetch_req(page: u32, entry: &[u16]) -> Vec<u16> {
    let mut b = vec![pt::DISK_FETCH, rq::DISK_FETCH_REQ];
    put_page(&mut b, page);
    b.extend_from_slice(&entry[..ENTRY_WORDS]);
    b
}
pub fn disk_store_req(page: u32, entry: &[u16], data: &[u16]) -> Vec<u16> {
    let mut b = vec![pt::DISK_STORE, rq::DISK_STORE_REQ];
    put_page(&mut b, page);
    b.extend_from_slice(&entry[..ENTRY_WORDS]);
    b.extend_from_slice(data);
    b
}

// ------------------------------------------------------------------ Client

/// One page as the debuggee reported it.
pub struct FetchedPage { pub flags: u16, pub data: Vec<u16> }

pub struct Client {
    dev: Box<dyn NetDevice>,
    /// Our address (the host number is our Ethernet address).
    pub me: Addr,
    /// The debuggee (socket 48).
    pub peer: Option<Addr>,
    pub next_id: u32,
    /// Retransmission interval (Sword: 1.5 s on the local net, plus 2 s per hop).
    pub timeout: Duration,
    pub tries: u32,
    pub trace: Option<Box<dyn FnMut(&str) + Send>>,
    pub exchanges: u64,
    /// Senders of maydays that came in while we waited for something else.
    heard: Vec<Addr>,
}

/// How long a probe waits for an answer, and how often it asks.
pub const PROBE_TIMEOUT: Duration = Duration::from_millis(400);
pub const PROBE_TRIES: u32 = 2;

/// The sender of a teledebug mayday in an Ethernet frame, if the frame is one.
pub fn mayday_sender(frame: &[u8]) -> Option<u64> {
    let (_, p) = decode_frame(frame).ok()?;
    if p.client != PEX_TELEDEBUG || p.src.socket != TELEDEBUG_SOCKET || p.data.len() < 4 { return None; }
    (bytes_to_words(&p.data)[0] == pt::MAYDAY).then_some(p.src.host)
}

/// A time-based first exchange ID, so that the IDs of successive runs keep
/// increasing (the debuggee drops packets whose ID is older than the last).
pub fn initial_exchange_id() -> u32 {
    let ms = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_millis()).unwrap_or(0);
    (ms as u64).wrapping_mul(16) as u32
}

/// thisID is newer than or the same as prevID (TeledebugImpl.NewerOrSame).
pub fn newer_or_same(this: u32, prev: u32) -> bool { this.wrapping_sub(prev) < 7 * (u32::MAX / 8) }

impl Client {
    pub fn new(dev: Box<dyn NetDevice>, me_host: u64) -> Client {
        let socket = 0x4000 | (std::process::id() as u16 & 0x3FFF);
        Client {
            dev, me: Addr { net: 0, host: me_host, socket }, peer: None, next_id: initial_exchange_id(),
            timeout: Duration::from_millis(1500), tries: 8, trace: None, exchanges: 0, heard: Vec::new(),
        }
    }

    pub fn describe(&self) -> String { self.dev.describe() }

    fn log(&mut self, s: impl FnOnce() -> String) {
        if let Some(t) = self.trace.as_mut() { t(&s()); }
    }

    fn send(&mut self, words: &[u16], id: u32) -> Result<()> {
        let peer = self.peer.ok_or_else(|| anyhow!("no debuggee: give --host or wait for a mayday"))?;
        let p = Pex { dst: peer, src: self.me, id, client: PEX_TELEDEBUG, data: words_to_bytes(words) };
        self.log(|| format!("-> {} {} id {:08x} page {}", fmt_host(peer.host), pt::name(words[0]), id, if words.len() >= 4 { get_page(words).to_string() } else { "-".into() }));
        self.dev.send(&encode_frame(&p, self.me.host))
    }

    /// Our next packet for this exchange, or None at `deadline`.
    fn receive(&mut self, id: Option<u32>, deadline: Instant) -> Result<Option<(Addr, Vec<u16>)>> {
        loop {
            let now = Instant::now();
            if now >= deadline { return Ok(None); }
            let Some(f) = self.dev.recv(deadline - now)? else { continue };
            let Ok((ether_dst, p)) = decode_frame(&f) else { continue };
            if p.client != PEX_TELEDEBUG || p.data.len() < 4 { continue; }
            let w = bytes_to_words(&p.data);
            match id {
                Some(id) => {
                    if w[0] == pt::MAYDAY && p.src.socket == TELEDEBUG_SOCKET && !self.heard.iter().any(|a| a.host == p.src.host) {
                        self.heard.push(p.src);
                    }
                    if ether_dst != self.me.host || p.dst.socket != self.me.socket || p.id != id { continue; }
                    if let Some(peer) = self.peer { if p.src.host != peer.host { continue; } }
                }
                None => {
                    if w[0] != pt::MAYDAY || p.src.socket != TELEDEBUG_SOCKET { continue; }
                    if let Some(peer) = self.peer { if p.src.host != peer.host { continue; } }
                }
            }
            self.log(|| format!("<- {} {} id {:08x}", fmt_host(p.src.host), pt::name(w[0]), p.id));
            return Ok(Some((p.src, w)));
        }
    }

    /// Wait for a debuggee's mayday (it broadcasts one every 30 s); adopt it as the peer.
    /// A mayday can be old (a hub replays the last one to a debugger that joins
    /// late), so its sender must also answer a probe.
    pub fn wait_mayday(&mut self, timeout: Duration) -> Result<Option<Addr>> {
        let deadline = Instant::now() + timeout;
        let fixed = self.peer;
        let mut tried: Vec<u64> = Vec::new();
        loop {
            let src = if self.heard.is_empty() {
                match self.receive(None, deadline)? { Some((src, _)) => src, None => break }
            } else {
                self.heard.remove(0)
            };
            if tried.contains(&src.host) || fixed.is_some_and(|f| f.host != src.host) { continue; }
            tried.push(src.host);
            let a = Addr { net: src.net, host: src.host, socket: TELEDEBUG_SOCKET };
            if self.probe(a, PROBE_TIMEOUT, PROBE_TRIES)? { return Ok(self.peer); }
            self.peer = fixed;
        }
        Ok(None)
    }

    /// Ask `peer` for a page, with a short timeout. True when it answers: it is
    /// in its teledebug server now, waiting for a debugger. The peer stays
    /// `peer` only then.
    pub fn probe(&mut self, peer: Addr, timeout: Duration, tries: u32) -> Result<bool> {
        let old = self.peer.replace(peer);
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        let req = core_fetch_req(0);
        for _ in 0..tries {
            self.send(&req, id)?;
            let deadline = Instant::now() + timeout;
            while let Some((_, w)) = self.receive(Some(id), deadline)? {
                if w[0] == pt::ACK || w[0] == pt::NAK { self.exchanges += 1; self.heard.clear(); return Ok(true); }
            }
        }
        self.peer = old;
        Ok(false)
    }

    /// Send `req` until an answer with tag `want` (or a nak) comes back.
    fn exchange(&mut self, req: &[u16], want: u16, min_words: usize) -> Result<Vec<u16>> {
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        self.exchanges += 1;
        for _ in 0..self.tries {
            self.send(req, id)?;
            let deadline = Instant::now() + self.timeout;
            while let Some((_, w)) = self.receive(Some(id), deadline)? {
                if w[0] == pt::NAK { return Ok(w); }
                if w[0] != pt::ACK { continue; }
                if want == rq::NULL && w.len() >= size::NULL { return Ok(w); }
                if w.len() >= min_words && w[1] == want && (req.len() < 4 || get_page(&w) == get_page(req)) { return Ok(w); }
            }
        }
        bail!("no answer from the debuggee to {} after {} tries", pt::name(req[0]), self.tries)
    }

    pub fn core_fetch(&mut self, page: u32) -> Result<FetchedPage> {
        let w = self.exchange(&core_fetch_req(page), rq::CORE_FETCH_ACK, size::CORE_FETCH_ACK)?;
        if w[0] == pt::NAK { bail!("debuggee refused to fetch page {page:#x}"); }
        Ok(FetchedPage { flags: w[4], data: w[5..5 + PAGE_WORDS].to_vec() })
    }

    /// Returns the flags the debuggee reports (vacant: not stored).
    pub fn core_store(&mut self, page: u32, fl: u16, data: &[u16]) -> Result<u16> {
        let w = self.exchange(&core_store_req(page, fl, data), rq::CORE_STORE_ACK, size::CORE_STORE_ACK)?;
        if w[0] == pt::NAK { bail!("debuggee refused to store page {page:#x}"); }
        Ok(w[4])
    }

    /// A page from the backing store described by map log `entry`; None if the debuggee says nak.
    pub fn disk_fetch(&mut self, page: u32, entry: &[u16]) -> Result<Option<Vec<u16>>> {
        let w = self.exchange(&disk_fetch_req(page, entry), rq::DISK_FETCH_ACK, size::DISK_FETCH_ACK)?;
        if w[0] == pt::NAK || w.len() < size::DISK_FETCH_ACK { return Ok(None); }
        Ok(Some(w[11..11 + PAGE_WORDS].to_vec()))
    }

    pub fn disk_store(&mut self, page: u32, entry: &[u16], data: &[u16]) -> Result<bool> {
        let w = self.exchange(&disk_store_req(page, entry, data), rq::DISK_STORE_ACK, size::DISK_STORE_ACK)?;
        Ok(w[0] == pt::ACK)
    }

    fn proceed(&mut self, first: u16) -> Result<()> {
        self.exchange(&null_buffer(first), rq::NULL, size::NULL)?;
        // The second packet is not answered and is sent once, as Sword does: a
        // copy could reach the debuggee's next teledebug session and resume it
        // at once.  If it is lost, the debuggee goes on by itself after 60 s.
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        self.send(&null_buffer(first + 1), id)?;
        Ok(())
    }

    /// Resume the debuggee (go, then goReply).
    pub fn go(&mut self) -> Result<()> { self.proceed(pt::GO) }
    /// Press the debuggee's boot button (remoteDestruct, then its reply).
    pub fn remote_destruct(&mut self) -> Result<()> { self.proceed(pt::REMOTE_DESTRUCT) }
}

// ------------------------------------------------------------------ Server

/// The debuggee's memory, as the teledebug server sees it.
pub trait DebuggeeMemory {
    /// A mapped page and its flags; None if vacant or not implemented.
    fn fetch(&mut self, page: u32) -> Option<(u16, Vec<u16>)>;
    /// Store a page; false if the page is vacant.
    fn store(&mut self, page: u32, flags: u16, data: &[u16]) -> bool;
    /// Read a backing-store page through map log `entry` (nak if None).
    fn disk_fetch(&mut self, _page: u32, _entry: &[u16]) -> Option<Vec<u16>> { None }
    fn disk_store(&mut self, _page: u32, _entry: &[u16], _data: &[u16]) -> bool { false }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ServeEnd { Resumed, Booted }

pub struct Server<M: DebuggeeMemory> {
    pub mem: M,
    pub me: Addr,
    prev_id: Option<u32>,
    time_prev_id: Instant,
    required: Option<u16>,
    got_debugger: bool,
    pub mayday_interval: Duration,
    pub proceed_timeout: Duration,
    pub id_timeout: Duration,
    pub requests: u64,
    pub trace: Option<Box<dyn FnMut(&str) + Send>>,
}

impl<M: DebuggeeMemory> Server<M> {
    pub fn new(mem: M, host: u64) -> Server<M> {
        Server {
            mem, me: Addr { net: 0, host, socket: TELEDEBUG_SOCKET }, prev_id: None, time_prev_id: Instant::now(),
            required: None, got_debugger: false, mayday_interval: Duration::from_secs(30),
            proceed_timeout: Duration::from_secs(60), id_timeout: Duration::from_secs(120), requests: 0, trace: None,
        }
    }

    /// The broadcast frame that says this debuggee waits for a debugger.
    pub fn mayday(&self) -> Vec<u8> {
        let p = Pex {
            dst: Addr { net: 0, host: BROADCAST, socket: TELEDEBUG_SOCKET }, src: self.me,
            id: initial_exchange_id(), client: PEX_TELEDEBUG, data: words_to_bytes(&null_buffer(pt::MAYDAY)),
        };
        encode_frame(&p, self.me.host)
    }

    /// Process one request packet; returns the answer and whether the session ended.
    pub fn handle(&mut self, frame: &[u8]) -> (Option<Vec<u8>>, Option<ServeEnd>) {
        let Ok((ether_dst, p)) = decode_frame(frame) else { return (None, None) };
        if ether_dst != self.me.host || p.dst.socket != TELEDEBUG_SOCKET || p.client != PEX_TELEDEBUG { return (None, None); }
        if let Some(prev) = self.prev_id {
            if !newer_or_same(p.id, prev) && self.time_prev_id.elapsed() <= self.id_timeout { return (None, None); }
        }
        let mut b = bytes_to_words(&p.data);
        if b.len() < size::NULL { return (None, None); }
        self.handle_words(&mut b, p.id).map_or((None, None), |(reply, end)| {
            let answer = reply.then(|| {
                let q = Pex { dst: p.src, src: p.dst, id: p.id, client: PEX_TELEDEBUG, data: words_to_bytes(&b) };
                encode_frame(&q, self.me.host)
            });
            (answer, end)
        })
    }

    /// Some((send the buffer back?, end)) for a good packet; None for a bad or ignored one.
    fn handle_words(&mut self, b: &mut Vec<u16>, id: u32) -> Option<(bool, Option<ServeEnd>)> {
        let n = b.len();
        let t = b[0];
        if let Some(req) = self.required {
            if t != req && t != req - 1 { return None; }
        }
        if let Some(tr) = self.trace.as_mut() { tr(&format!("{} id {id:08x}", pt::name(t))); }
        let mut end = None;
        let mut reply = true;
        match t {
            pt::MAYDAY | pt::ACK | pt::NAK => return None,
            pt::CORE_FETCH => {
                if n != size::CORE_FETCH_REQ || b[1] != rq::CORE_FETCH_REQ { return None; }
                let page = get_page(b);
                b.resize(size::CORE_FETCH_ACK, 0);
                match self.mem.fetch(page) {
                    Some((fl, data)) => { b[4] = fl; b[5..].copy_from_slice(&data[..PAGE_WORDS]); }
                    None => b[4] = flags::VACANT,
                }
                b[0] = pt::ACK;
                b[1] = rq::CORE_FETCH_ACK;
            }
            pt::CORE_STORE => {
                if n != size::CORE_STORE_REQ || b[1] != rq::CORE_STORE_REQ || b[4] > flags::VACANT { return None; }
                let page = get_page(b);
                if !self.mem.store(page, b[4], &b[5..5 + PAGE_WORDS]) { b[4] = flags::VACANT; }
                b.truncate(size::CORE_STORE_ACK);
                b[0] = pt::ACK;
                b[1] = rq::CORE_STORE_ACK;
            }
            pt::DISK_FETCH => {
                if n != size::DISK_FETCH_REQ || b[1] != rq::DISK_FETCH_REQ { return None; }
                let page = get_page(b);
                let entry = b[4..11].to_vec();
                b.resize(size::DISK_FETCH_ACK, 0);
                match self.mem.disk_fetch(page, &entry) {
                    Some(d) => { b[11..].copy_from_slice(&d[..PAGE_WORDS]); b[0] = pt::ACK; }
                    None => b[0] = pt::NAK,
                }
                b[1] = rq::DISK_FETCH_ACK;
            }
            pt::DISK_STORE => {
                if n != size::DISK_STORE_REQ || b[1] != rq::DISK_STORE_REQ { return None; }
                let page = get_page(b);
                let ok = self.mem.disk_store(page, &b[4..11].to_vec(), &b[11..11 + PAGE_WORDS].to_vec());
                b.truncate(size::DISK_STORE_ACK);
                b[0] = if ok { pt::ACK } else { pt::NAK };
                b[1] = rq::DISK_STORE_ACK;
            }
            pt::GO | pt::REMOTE_DESTRUCT => {
                if n != size::NULL || b[1] != rq::NULL { return None; }
                self.required = Some(t + 1);
                b[0] = pt::ACK;
            }
            pt::GO_REPLY => {
                if n != size::NULL || b[1] != rq::NULL { return None; }
                reply = false;
                end = Some(ServeEnd::Resumed);
            }
            pt::REMOTE_DESTRUCT_REPLY => {
                if n != size::NULL || b[1] != rq::NULL { return None; }
                reply = false;
                end = Some(ServeEnd::Booted);
            }
            _ => return None,
        }
        self.requests += 1;
        self.prev_id = Some(id);
        self.time_prev_id = Instant::now();
        self.got_debugger = true;
        Some((reply, end))
    }

    /// Serve until a debugger resumes or boots us (or `limit` passes: None).
    pub fn run(&mut self, dev: &mut dyn NetDevice, limit: Option<Duration>) -> Result<Option<ServeEnd>> {
        let start = Instant::now();
        let mut last_mayday: Option<Instant> = None;
        let mut proceed_since: Option<Instant> = None;
        loop {
            if limit.is_some_and(|l| start.elapsed() >= l) { return Ok(None); }
            if !self.got_debugger && last_mayday.is_none_or(|t| t.elapsed() >= self.mayday_interval) {
                dev.send(&self.mayday())?;
                last_mayday = Some(Instant::now());
            }
            if self.required.is_some() {
                let since = *proceed_since.get_or_insert_with(Instant::now);
                if since.elapsed() >= self.proceed_timeout {
                    // fabricate the reply the debugger did not send
                    return Ok(Some(if self.required == Some(pt::GO_REPLY) { ServeEnd::Resumed } else { ServeEnd::Booted }));
                }
            }
            if let Some(f) = dev.recv(Duration::from_millis(20))? {
                let (answer, end) = self.handle(&f);
                if let Some(a) = answer { dev.send(&a)?; }
                if end.is_some() { return Ok(end); }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sword::net::pipe;
    use std::collections::HashMap;

    struct Mem(HashMap<u32, (u16, Vec<u16>)>);
    impl DebuggeeMemory for Mem {
        fn fetch(&mut self, page: u32) -> Option<(u16, Vec<u16>)> { self.0.get(&page).cloned() }
        fn store(&mut self, page: u32, fl: u16, data: &[u16]) -> bool {
            match self.0.get_mut(&page) { Some(p) => { *p = (fl, data.to_vec()); true } None => false }
        }
        fn disk_fetch(&mut self, page: u32, entry: &[u16]) -> Option<Vec<u16>> {
            (entry[2] >> 14 == 1).then(|| vec![page as u16 ^ 0x5555; PAGE_WORDS])
        }
    }

    #[test]
    fn exchange_ids() {
        assert!(newer_or_same(5, 5));
        assert!(newer_or_same(6, 5));
        assert!(newer_or_same(1, u32::MAX));
        assert!(!newer_or_same(4, 5));
    }

    #[test]
    fn sizes_match_buffers() {
        assert_eq!(core_fetch_req(1).len(), size::CORE_FETCH_REQ);
        assert_eq!(core_store_req(1, 0, &[0; PAGE_WORDS]).len(), size::CORE_STORE_REQ);
        assert_eq!(disk_fetch_req(1, &[0; 7]).len(), size::DISK_FETCH_REQ);
        assert_eq!(disk_store_req(1, &[0; 7], &[0; PAGE_WORDS]).len(), size::DISK_STORE_REQ);
        // the whole of a disk fetch answer fits in one packet exchange packet
        assert!(size::DISK_FETCH_ACK * 2 <= 540 + 6);
    }

    #[test]
    fn late_debuggers_find_the_debuggee_at_once() {
        // the debuggee broadcasts once when it stops; the next would be 60 s on
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let hub = format!("127.0.0.1:{}", l.local_addr().unwrap().port());
        std::thread::spawn(move || super::super::net::run_hub(l));
        let host = 0x0200_0000_0042;
        let mut dev = super::super::net::NetHub::connect(&hub).unwrap();
        let h = std::thread::spawn(move || {
            let mut s = Server::new(Mem(HashMap::new()), host);
            s.mayday_interval = Duration::from_secs(60);
            s.run(&mut dev, Some(Duration::from_secs(60))).unwrap()
        });
        std::thread::sleep(Duration::from_millis(300));
        let client = |me| Client::new(Box::new(super::super::net::NetHub::connect(&hub).unwrap()), me);
        // a debugger that joins after the mayday gets it from the hub
        let t = Instant::now();
        let mut a = client(0x0200_0000_0001);
        assert_eq!(a.wait_mayday(Duration::from_secs(5)).unwrap().unwrap().host, host);
        assert_eq!(a.core_fetch(0x100).unwrap().flags, flags::VACANT);
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        drop(a);
        // it has talked to a debugger, so it broadcasts no more: the replayed
        // mayday and the last host still find it, and a mayday from a machine
        // that has gone is passed over
        let gone = Server::new(Mem(HashMap::new()), 0x0200_0000_0099);
        super::super::net::NetHub::connect(&hub).unwrap().send(&gone.mayday()).unwrap();
        std::thread::sleep(Duration::from_millis(100));
        let t = Instant::now();
        let mut b = client(0x0200_0000_0002);
        assert_eq!(b.wait_mayday(Duration::from_secs(5)).unwrap().unwrap().host, host);
        assert!(t.elapsed() < Duration::from_secs(3), "{:?}", t.elapsed());
        drop(b);
        let t = Instant::now();
        let mut c = client(0x0200_0000_0003);
        assert!(c.probe(Addr { net: 0, host, socket: TELEDEBUG_SOCKET }, PROBE_TIMEOUT, PROBE_TRIES).unwrap());
        assert!(!c.probe(Addr { net: 0, host: 0x0200_0000_0099, socket: TELEDEBUG_SOCKET }, PROBE_TIMEOUT, PROBE_TRIES).unwrap());
        assert_eq!(c.peer.unwrap().host, host);
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        c.go().unwrap();
        assert_eq!(h.join().unwrap(), Some(ServeEnd::Resumed));
    }

    #[test]
    fn client_and_server() {
        let (a, mut b) = pipe();
        let mut pages = HashMap::new();
        pages.insert(0x100, (flags::CLEAN, (0..256).collect::<Vec<u16>>()));
        let host = 0x0200_0000_0042;
        let h = std::thread::spawn(move || {
            let mut s = Server::new(Mem(pages), host);
            s.mayday_interval = Duration::from_millis(100);
            let end = s.run(&mut b, Some(Duration::from_secs(20))).unwrap();
            (end, s.mem.0.get(&0x100).unwrap().clone())
        });
        let mut c = Client::new(Box::new(a), 0x0200_0000_0001);
        let peer = c.wait_mayday(Duration::from_secs(5)).unwrap().unwrap();
        assert_eq!(peer.host, host);
        let p = c.core_fetch(0x100).unwrap();
        assert_eq!(p.flags, flags::CLEAN);
        assert_eq!(p.data[7], 7);
        assert_eq!(c.core_fetch(0x9999).unwrap().flags, flags::VACANT);
        let mut d = p.data.clone();
        d[7] = 0o77;
        assert_eq!(c.core_store(0x100, flags::DIRTY, &d).unwrap(), flags::DIRTY);
        assert_eq!(c.core_store(0x9999, flags::DIRTY, &d).unwrap(), flags::VACANT);
        let e = [0x200, 0, 0x4000 | 5, 0, 77, 0, 0];
        assert_eq!(c.disk_fetch(0x200, &e).unwrap().unwrap()[0], 0x200 ^ 0x5555);
        assert_eq!(c.disk_fetch(0x200, &[0; 7]).unwrap(), None);
        c.go().unwrap();
        let (end, page) = h.join().unwrap();
        assert_eq!(end, Some(ServeEnd::Resumed));
        assert_eq!(page.0, flags::DIRTY);
        assert_eq!(page.1[7], 0o77);
    }
}
