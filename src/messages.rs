//! ViewPoint / GlobalView `.messages` files (the XMessage files an
//! application loads with ApplicationFolderExtra.InitMessages), and
//! `mesatools msg` / `unmsg`.
//!
//! Layout (reverse-engineered; see docs/formats.md):
//!
//! page 0 (directory)  0: seal 23FEH   1..5: stamp   6: 0101H   7: 0
//!                     8: n segments   9..: (first page, page count) per segment
//! segment page        0: seal 721EH   1..5: stamp   6: 0   7: n messages
//!                     8: offset-table position (17)   9: string-area position
//!                     10: string-area bytes   11..13: 0   14..16: copy of 8..10
//!                     17..: n word offsets into the string area
//!                     (a key whose offset is 0 is listed as NIL)
//! string area         StringBody records (length, maxlength, bytes), the
//!                     domain name first (offset 0), then the messages.
//! Strings are XString-encoded (see xstring.rs).

use crate::words::*;
use crate::xstring;
use anyhow::{bail, Context, Result};
use std::fmt::Write as _;

const FILE_SEAL: u16 = 0x23FE;
const SEGMENT_SEAL: u16 = 0x721E;
const SEG_HEADER_WORDS: usize = 17;

/// A message whose offset is 0 (it would read back as the domain name) is None (NIL).
pub struct Segment { pub stamp: [u16; 5], pub name: Vec<u8>, pub messages: Vec<Option<Vec<u8>>> }
pub struct MessageFile { pub stamp: [u16; 5], pub segments: Vec<Segment> }

fn stamp_at(w: &[u16], i: usize) -> [u16; 5] { [w[i], w[i + 1], w[i + 2], w[i + 3], w[i + 4]] }
fn stamp_text(s: &[u16; 5]) -> String { s.iter().map(|x| format!("{x:04X}")).collect::<Vec<_>>().join(" ") }

fn string_at(w: &[u16], at: usize) -> Result<Vec<u8>> {
    let len = get(w, at)? as usize;
    if at + 2 + len.div_ceil(2) > w.len() { bail!("string at word {at} runs past the end of the file"); }
    Ok(bytes_from(w, (at + 2) * 2, len))
}

impl MessageFile {
    pub fn parse(w: &[u16]) -> Result<MessageFile> {
        if w.len() < WORDS_PER_PAGE || w[0] != FILE_SEAL {
            bail!("not a .messages file (seal {:#06x}, expected {FILE_SEAL:#06x})", w.first().copied().unwrap_or(0));
        }
        let n = w[8] as usize;
        let mut segments = Vec::new();
        for s in 0..n {
            let page = get(w, 9 + 2 * s)? as usize;
            let b = page * WORDS_PER_PAGE;
            if get(w, b)? != SEGMENT_SEAL { bail!("segment {s} at page {page}: bad seal {:#06x}", get(w, b)?); }
            let count = get(w, b + 7)? as usize;
            let tab = b + get(w, b + 8)? as usize;
            let sa = b + get(w, b + 9)? as usize;
            let name = string_at(w, sa).with_context(|| format!("segment {s} name"))?;
            let mut messages = Vec::new();
            for k in 0..count {
                let off = get(w, tab + k)? as usize;
                messages.push(if off == 0 { None } else { Some(string_at(w, sa + off).with_context(|| format!("segment {s} message {k}"))?) });
            }
            segments.push(Segment { stamp: stamp_at(w, b + 1), name, messages });
        }
        Ok(MessageFile { stamp: stamp_at(w, 1), segments })
    }

    pub fn to_words(&self) -> Vec<u16> {
        let mut out = vec![0u16; WORDS_PER_PAGE];
        out[0] = FILE_SEAL;
        out[1..6].copy_from_slice(&self.stamp);
        out[6] = 0x0101;
        out[8] = self.segments.len() as u16;
        for (s, seg) in self.segments.iter().enumerate() {
            let n = seg.messages.len();
            let mut strings: Vec<u16> = Vec::new();
            let mut offsets = Vec::new();
            let push = |bytes: &[u8], strings: &mut Vec<u16>| -> u16 {
                let at = strings.len() as u16;
                strings.push(bytes.len() as u16);
                strings.push((bytes.len() + (bytes.len() & 1)) as u16);
                let mut b = bytes.to_vec();
                if b.len() % 2 == 1 { b.push(0); }
                strings.extend(to_words(&b));
                at
            };
            push(&seg.name, &mut strings);
            for m in &seg.messages { offsets.push(match m { Some(m) => push(m, &mut strings), None => 0 }); }
            let tab = SEG_HEADER_WORDS as u16;
            let sa = tab + n as u16;
            let mut w = vec![0u16; SEG_HEADER_WORDS];
            w[0] = SEGMENT_SEAL;
            w[1..6].copy_from_slice(&seg.stamp);
            w[7] = n as u16;
            w[8] = tab; w[9] = sa; w[10] = (strings.len() * 2) as u16;
            w[14] = tab; w[15] = sa; w[16] = (strings.len() * 2) as u16;
            w.extend(offsets);
            w.extend(strings);
            let pages = w.len().div_ceil(WORDS_PER_PAGE);
            w.resize(pages * WORDS_PER_PAGE, 0);
            out[9 + 2 * s] = (out.len() / WORDS_PER_PAGE) as u16;
            out[10 + 2 * s] = pages as u16;
            out.extend(w);
        }
        out
    }

    pub fn to_text(&self, source: &str) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "-- {source}: listed by mesatools unmsg");
        let _ = writeln!(o, "-- Each SEGMENT is one message domain (the name an application passes to");
        let _ = writeln!(o, "-- ApplicationFolderExtra.InitMessages); its messages follow, by key.");
        let _ = writeln!(o, "-- Strings are XString text: \\\\ \\\" \\t \\r \\n \\xHH and \\[set:code] escapes.");
        let _ = writeln!(o, "-- Rebuild with: mesatools msg <this file> <name>.messages");
        let _ = writeln!(o, "FILE {}", stamp_text(&self.stamp));
        for seg in &self.segments {
            let _ = writeln!(o, "\nSEGMENT {} {}", xstring::quote(&xstring::decode(&seg.name)), stamp_text(&seg.stamp));
            for (k, m) in seg.messages.iter().enumerate() {
                match m {
                    Some(m) => { let _ = writeln!(o, "{k:4} {}", xstring::quote(&xstring::decode(m))); }
                    None => { let _ = writeln!(o, "{k:4} NIL"); }
                }
            }
        }
        o
    }

    pub fn from_text(text: &str) -> Result<MessageFile> {
        let parse_stamp = |s: &str, line: usize| -> Result<[u16; 5]> {
            let v: Vec<u16> = s.split_whitespace().map(|x| u16::from_str_radix(x, 16)).collect::<Result<_, _>>()
                .with_context(|| format!("line {line}: bad stamp"))?;
            if v.is_empty() { return Ok([0; 5]); }
            if v.len() != 5 { bail!("line {line}: a stamp is 5 hex words"); }
            Ok([v[0], v[1], v[2], v[3], v[4]])
        };
        let mut f = MessageFile { stamp: [0; 5], segments: Vec::new() };
        for (i, raw) in text.lines().enumerate() {
            let line = i + 1;
            let l = raw.trim();
            if l.is_empty() || l.starts_with("--") { continue; }
            if let Some(rest) = l.strip_prefix("FILE") {
                f.stamp = parse_stamp(rest, line)?;
            } else if let Some(rest) = l.strip_prefix("SEGMENT") {
                let (name, rest) = xstring::unquote(rest).with_context(|| format!("line {line}"))?;
                f.segments.push(Segment { stamp: parse_stamp(rest, line)?, name: xstring::encode(&name).with_context(|| format!("line {line}"))?, messages: Vec::new() });
            } else {
                let Some(seg) = f.segments.last_mut() else { bail!("line {line}: message before the first SEGMENT") };
                let (key, rest) = l.split_once(char::is_whitespace).with_context(|| format!("line {line}: expected `key \"text\"`"))?;
                let key: usize = key.parse().with_context(|| format!("line {line}: bad key {key}"))?;
                if key < seg.messages.len() { bail!("line {line}: key {key} repeated or out of order"); }
                seg.messages.resize(key, Some(Vec::new()));
                if rest.trim() == "NIL" { seg.messages.push(None); continue; }
                let (s, tail) = xstring::unquote(rest).with_context(|| format!("line {line}"))?;
                if !tail.trim().is_empty() && !tail.trim().starts_with("--") { bail!("line {line}: unexpected text after the string"); }
                seg.messages.push(Some(xstring::encode(&s).with_context(|| format!("line {line}"))?));
            }
        }
        if f.segments.is_empty() { bail!("no SEGMENT in the listing"); }
        Ok(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_round_trip() {
        let text = "FILE 0800 3700 5374 A75D 2DCC\nSEGMENT \"Demo\" 0800 3700 5374 A75C 2DCC\n   0 \"Hello\"\n   1 NIL\n   3 \"日本語 \\\"q\\\"\"\n";
        let f = MessageFile::from_text(text).unwrap();
        let w = f.to_words();
        let g = MessageFile::parse(&w).unwrap();
        assert_eq!(g.segments[0].messages.len(), 4);
        assert_eq!(g.segments[0].messages[1], None);
        assert_eq!(g.to_words(), w);
        assert!(g.to_text("t").contains("   3 \"日本語 \\\"q\\\"\""));
    }
}
