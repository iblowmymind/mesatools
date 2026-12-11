//! Where a world's memory comes from: a teledebugged machine, or a memory
//! image on disk (a boot file, or an outload file: the world-swap file
//! Pilot writes before it calls the debugger, which has the boot file's
//! format).

use super::net::NetDevice;
use super::teledebug::{self, Client, DebuggeeMemory, PAGE_WORDS};
use crate::boot::BootImage;
use anyhow::{bail, Result};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub trait Target {
    fn describe(&self) -> String;
    /// A live machine (can be resumed).
    fn live(&self) -> bool;
    /// A mapped page and its PageFlags; None if vacant.
    fn fetch(&mut self, page: u32) -> Result<Option<(u16, Vec<u16>)>>;
    /// Store a page with PageFlags `flags`; false if the page is vacant.
    fn store(&mut self, page: u32, flags: u16, data: &[u16]) -> Result<bool>;
    /// A page from backing storage through a map log entry.
    fn disk_fetch(&mut self, _page: u32, _entry: &[u16]) -> Result<Option<Vec<u16>>> { Ok(None) }
    /// Resume the debuggee.
    fn go(&mut self) -> Result<()> { bail!("{} cannot run: it is a memory image", self.describe()) }
    /// Boot the debuggee.
    fn boot(&mut self) -> Result<()> { bail!("{} cannot be booted: it is a memory image", self.describe()) }
    /// Wait until the debuggee calls the debugger again (a mayday).
    fn wait(&mut self, _timeout: Duration) -> Result<bool> { bail!("{} is a memory image: nothing to wait for", self.describe()) }
    /// The load state's address when the world has no external state vector (boot files).
    fn load_state_hint(&self) -> Option<u32> { None }
    /// Write the changed image.
    fn save(&mut self, _path: &Path) -> Result<()> { bail!("only memory images can be saved") }
    fn stats(&self) -> serde_json::Value { serde_json::json!({}) }
    /// The next exchange ID (to keep across runs).
    fn exchange_id(&self) -> Option<u32> { None }
}

// ------------------------------------------------------------- image

pub struct ImageTarget {
    pub img: BootImage,
    pub path: PathBuf,
    pub changed: HashSet<u32>,
    pub writes_allowed: bool,
}

impl ImageTarget {
    pub fn open(path: &Path) -> Result<ImageTarget> {
        let bytes = std::fs::read(path).map_err(|e| anyhow::anyhow!("{}: {e}", path.display()))?;
        let img = BootImage::parse(crate::words::to_words(&bytes)).map_err(|e| anyhow::anyhow!("{}: {e}", path.display()))?;
        Ok(ImageTarget { img, path: path.to_path_buf(), changed: HashSet::new(), writes_allowed: true })
    }
    fn page_slice(&mut self, page: u32) -> Option<&mut [u16]> {
        let fp = *self.img.map.get(&page)? as usize * PAGE_WORDS;
        self.img.file.get_mut(fp..fp + PAGE_WORDS)
    }
}

impl Target for ImageTarget {
    fn describe(&self) -> String { format!("image {}", self.path.display()) }
    fn live(&self) -> bool { false }
    fn fetch(&mut self, page: u32) -> Result<Option<(u16, Vec<u16>)>> {
        Ok(self.page_slice(page).map(|s| (teledebug::flags::CLEAN, s.to_vec())))
    }
    fn store(&mut self, page: u32, _flags: u16, data: &[u16]) -> Result<bool> {
        if !self.writes_allowed { bail!("{} is open read-only", self.describe()); }
        match self.page_slice(page) {
            Some(s) => { s.copy_from_slice(&data[..PAGE_WORDS]); self.changed.insert(page); Ok(true) }
            None => Ok(false),
        }
    }
    fn load_state_hint(&self) -> Option<u32> { crate::boot::load_state(&self.img).ok().map(|l| l.va) }
    fn save(&mut self, path: &Path) -> Result<()> {
        std::fs::write(path, crate::words::to_bytes(&self.img.file))?;
        Ok(())
    }
    fn stats(&self) -> serde_json::Value {
        serde_json::json!({ "pages": self.img.map.len(), "changed_pages": self.changed.len() })
    }
}

/// An image as a debuggee, for `sword serve` and tests.
impl DebuggeeMemory for ImageTarget {
    fn fetch(&mut self, page: u32) -> Option<(u16, Vec<u16>)> { Target::fetch(self, page).ok().flatten() }
    fn store(&mut self, page: u32, flags: u16, data: &[u16]) -> bool { Target::store(self, page, flags, data).unwrap_or(false) }
}

// ------------------------------------------------------------- remote

pub struct RemoteTarget { pub client: Client }

impl RemoteTarget {
    /// Talk to debuggee `host` over `dev`, or to the first one that sends a
    /// mayday within `wait` if `host` is None.
    /// Without `host`, `last` (the debuggee of the previous run) is asked first:
    /// a machine that has talked to a debugger broadcasts no more maydays, and
    /// one that has not broadcasts only every 30 s.
    pub fn connect(dev: Box<dyn NetDevice>, me: u64, host: Option<u64>, last: Option<u64>, net: u32, wait: Duration, first_id: Option<u32>) -> Result<RemoteTarget> {
        let mut client = Client::new(dev, me);
        if let Some(id) = first_id {
            // keep increasing across runs, as the debuggee wants
            if teledebug::newer_or_same(id, client.next_id) { client.next_id = id; }
        }
        match host {
            Some(h) => client.peer = Some(super::xns::Addr { net, host: h, socket: super::xns::TELEDEBUG_SOCKET }),
            None => {
                let known = match last {
                    Some(h) => client.probe(super::xns::Addr { net, host: h, socket: super::xns::TELEDEBUG_SOCKET }, teledebug::PROBE_TIMEOUT, teledebug::PROBE_TRIES)?,
                    None => false,
                };
                if !known && client.wait_mayday(wait)?.is_none() {
                    bail!("no debuggee called for a debugger within {} s on {} (give --host, or --wait longer: a debuggee broadcasts every 30 s)", wait.as_secs(), client.describe());
                }
            }
        }
        Ok(RemoteTarget { client })
    }
}

impl Target for RemoteTarget {
    fn describe(&self) -> String {
        match self.client.peer {
            Some(p) => format!("debuggee {} via {}", super::xns::fmt_host(p.host), self.client.describe()),
            None => format!("no debuggee via {}", self.client.describe()),
        }
    }
    fn live(&self) -> bool { true }
    fn fetch(&mut self, page: u32) -> Result<Option<(u16, Vec<u16>)>> {
        let p = self.client.core_fetch(page)?;
        Ok(if p.flags == teledebug::flags::VACANT { None } else { Some((p.flags, p.data)) })
    }
    fn store(&mut self, page: u32, flags: u16, data: &[u16]) -> Result<bool> {
        Ok(self.client.core_store(page, flags, data)? != teledebug::flags::VACANT)
    }
    fn disk_fetch(&mut self, page: u32, entry: &[u16]) -> Result<Option<Vec<u16>>> { self.client.disk_fetch(page, entry) }
    fn go(&mut self) -> Result<()> { self.client.go() }
    fn boot(&mut self) -> Result<()> { self.client.remote_destruct() }
    fn wait(&mut self, timeout: Duration) -> Result<bool> { Ok(self.client.wait_mayday(timeout)?.is_some()) }
    fn stats(&self) -> serde_json::Value { serde_json::json!({ "exchanges": self.client.exchanges }) }
    fn exchange_id(&self) -> Option<u32> { Some(self.client.next_id) }
}
