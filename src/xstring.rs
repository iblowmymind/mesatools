//! XString byte encoding (Xerox Character Code Standard, 8-bit runs) to and
//! from editable text.
//!
//! An encoded string is a sequence of runs: 0377 c switches to character
//! set c; every following byte b is the character (c, b).  Character set
//! 0 holds ASCII; character sets 041..176 used by J-Star/ViewPoint for
//! Japanese have the codes of JIS X 0208 (set = row, byte = cell).
//!
//! Text form: printable ASCII and mapped JIS characters as themselves;
//! `\\`, `\"`, `\t`, `\r`, `\n`, `\xHH` (character set 0) and `\[SS:CC]`
//! (any other character, hex) escapes.

use anyhow::{bail, Result};
use std::collections::HashMap;
use std::sync::OnceLock;

static JIS_TEXT: &str = include_str!("jis0208.txt");

fn jis() -> &'static (Vec<char>, HashMap<char, (u8, u8)>) {
    static T: OnceLock<(Vec<char>, HashMap<char, (u8, u8)>)> = OnceLock::new();
    T.get_or_init(|| {
        let v: Vec<char> = JIS_TEXT.chars().collect();
        let mut r = HashMap::new();
        for (i, &c) in v.iter().enumerate() {
            if c != '\0' {
                r.entry(c).or_insert(((0x21 + i / 94) as u8, (0x21 + i % 94) as u8));
            }
        }
        (v, r)
    })
}

fn jis_char(set: u8, code: u8) -> Option<char> {
    if !(0x21..0x7f).contains(&set) || !(0x21..0x7f).contains(&code) { return None; }
    let c = jis().0[(set as usize - 0x21) * 94 + code as usize - 0x21];
    (c != '\0').then_some(c)
}

/// Encoded XString bytes -> text.
pub fn decode(bytes: &[u8]) -> String {
    let mut s = String::new();
    let mut set = 0u8;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == 0xFF {
            set = bytes.get(i + 1).copied().unwrap_or(0);
            i += 2;
            continue;
        }
        if set == 0 {
            match b {
                b'\\' => s.push_str("\\\\"),
                b'"' => s.push_str("\\\""),
                b'\t' => s.push_str("\\t"),
                b'\r' => s.push_str("\\r"),
                b'\n' => s.push_str("\\n"),
                0x20..=0x7E => s.push(b as char),
                _ => s.push_str(&format!("\\x{b:02X}")),
            }
        } else {
            match jis_char(set, b) {
                Some(c) => s.push(c),
                None => s.push_str(&format!("\\[{set:02X}:{b:02X}]")),
            }
        }
        i += 1;
    }
    s
}

/// Text -> encoded XString bytes.
pub fn encode(text: &str) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut set = 0u8;
    let mut put = |out: &mut Vec<u8>, s: u8, b: u8| {
        if s != set { out.push(0xFF); out.push(s); set = s; }
        out.push(b);
    };
    let mut it = text.chars().peekable();
    while let Some(c) = it.next() {
        if c == '\\' {
            match it.next() {
                Some('\\') => put(&mut out, 0, b'\\'),
                Some('"') => put(&mut out, 0, b'"'),
                Some('t') => put(&mut out, 0, b'\t'),
                Some('r') => put(&mut out, 0, b'\r'),
                Some('n') => put(&mut out, 0, b'\n'),
                Some('x') => {
                    let h: String = it.by_ref().take(2).collect();
                    put(&mut out, 0, u8::from_str_radix(&h, 16).map_err(|_| anyhow::anyhow!("bad \\x escape \\x{h}"))?);
                }
                Some('[') => {
                    let e: String = it.by_ref().take_while(|&c| c != ']').collect();
                    let (a, b) = e.split_once(':').ok_or_else(|| anyhow::anyhow!("bad \\[..] escape \\[{e}]"))?;
                    put(&mut out, u8::from_str_radix(a, 16)?, u8::from_str_radix(b, 16)?);
                }
                o => bail!("unknown escape \\{}", o.map(String::from).unwrap_or_default()),
            }
        } else if (' '..='~').contains(&c) {
            put(&mut out, 0, c as u8);
        } else if let Some(&(s, b)) = jis().1.get(&c) {
            put(&mut out, s, b);
        } else {
            bail!("character {c:?} (U+{:04X}) has no XCS code here; write it as \\[SS:CC]", c as u32);
        }
    }
    Ok(out)
}

/// Quote text for a listing.
pub fn quote(s: &str) -> String { format!("\"{s}\"") }

/// Parse a quoted string starting at the beginning of `s`; returns the
/// raw (still escaped) text and the rest of the line.
pub fn unquote(s: &str) -> Result<(String, &str)> {
    let s = s.trim_start();
    let Some(body) = s.strip_prefix('"') else { bail!("expected a quoted string: {s}") };
    let mut esc = false;
    for (i, c) in body.char_indices() {
        if esc { esc = false; continue; }
        if c == '\\' { esc = true; continue; }
        if c == '"' { return Ok((body[..i].to_string(), &body[i + 1..])); }
    }
    bail!("unterminated string: {s}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jis_runs() {
        // "PC" then katakana (character set 045) "ファイル"
        let b = b"PC\xff%U!$k";
        assert_eq!(decode(b), "PCファイル");
        assert_eq!(encode(&decode(b)).unwrap(), b.to_vec());
        assert_eq!(encode("a\\[30:21]b").unwrap(), b"a\xff\x30\x21\xff\x00b".to_vec());
    }
}
