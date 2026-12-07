//! The archive test harness for the compiler port (mesac): compile archive
//! sources with the interfaces their BCDs name, and compare.

use anyhow::Result;
use std::path::{Path, PathBuf};

pub fn run(_target: &Path, _search: &[PathBuf]) -> Result<String> { anyhow::bail!("not yet") }
