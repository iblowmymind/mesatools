//! Mesa memory is word addressed; files store words big-endian.

use anyhow::{bail, Result};

/// Read a file as 16-bit big-endian words. An odd trailing byte becomes the
/// high byte of a last word (Pilot files are whole pages, so it is real data).
pub fn to_words(bytes: &[u8]) -> Vec<u16> {
    bytes.chunks(2).map(|c| u16::from_be_bytes([c[0], c.get(1).copied().unwrap_or(0)])).collect()
}

pub fn to_bytes(words: &[u16]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes()).collect()
}

/// Byte `i` of a word array (Mesa byte order: high byte first).
pub fn byte_at(words: &[u16], i: usize) -> u8 {
    let w = words[i / 2];
    if i % 2 == 0 { (w >> 8) as u8 } else { w as u8 }
}

/// `n` bytes starting at byte offset `start`.
pub fn bytes_from(words: &[u16], start: usize, n: usize) -> Vec<u8> {
    (start..start + n).map(|i| byte_at(words, i)).collect()
}

/// A LONG value stored low word first (Mesa LONG CARDINAL / LONG POINTER).
pub fn long(lo: u16, hi: u16) -> u32 {
    (hi as u32) << 16 | lo as u32
}

pub fn get(words: &[u16], i: usize) -> Result<u16> {
    match words.get(i) {
        Some(w) => Ok(*w),
        None => bail!("word {i:#x} is past the end of the data ({:#x} words)", words.len()),
    }
}

/// Field `[first..last]` of a word, Mesa bit numbering (bit 0 = most significant).
pub fn bits(w: u16, first: u32, last: u32) -> u16 {
    let width = last - first + 1;
    let shift = 15 - last;
    ((w as u32 >> shift) & ((1u32 << width) - 1)) as u16
}

pub fn bit(w: u16, n: u32) -> bool {
    bits(w, n, n) != 0
}

pub const WORDS_PER_PAGE: usize = 256;
pub const BYTES_PER_PAGE: usize = 512;
