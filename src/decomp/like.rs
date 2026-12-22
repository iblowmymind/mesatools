//! How like its original source a decompiled module is: the tokens of each
//! procedure of the two, compared in order.

use std::collections::{BTreeMap, HashMap};

/// The tokens of Mesa source, with comments gone and what is only spelling
/// evened out: `BEGIN` is `{`, `PROC` is `PROCEDURE`, `10B` is `8`.
pub fn tokens(t: &str) -> Vec<String> {
    let c: Vec<char> = t.chars().collect();
    let mut v: Vec<String> = vec![];
    let mut i = 0;
    let eol = |c: char| c == '\n' || c == '\r';
    while i < c.len() {
        let at = |k: usize| c.get(i + k).copied().unwrap_or('\0');
        if c[i].is_whitespace() || c[i] == ';' || c[i] == ',' { i += 1; continue; }
        if c[i] == '-' && at(1) == '-' {
            i += 2;
            while i < c.len() && !eol(c[i]) && !(c[i] == '-' && c.get(i + 1) == Some(&'-')) { i += 1; }
            if i < c.len() && c[i] == '-' { i += 2; }
            continue;
        }
        if c[i] == '<' && at(1) == '<' {
            let mut d = 0;
            while i < c.len() {
                let two = (c[i], c.get(i + 1).copied().unwrap_or('\0'));
                if two == ('<', '<') { d += 1; i += 2; } else if two == ('>', '>') { d -= 1; i += 2; } else { i += 1; }
                if d == 0 { break; }
            }
            continue;
        }
        if c[i] == '\'' { let n = if at(1) == '\\' { 3 } else { 2 }; v.push(c[i..(i + n).min(c.len())].iter().collect()); i += n; continue; }
        if c[i] == '"' {
            let s = i;
            i += 1;
            while i < c.len() { if c[i] == '\\' { i += 2; continue; } if c[i] == '"' { if c.get(i + 1) == Some(&'"') { i += 2; continue; } break; } i += 1; }
            i += 1;
            v.push(c[s..i.min(c.len())].iter().filter(|c| !c.is_whitespace()).collect());
            if c.get(i).is_some_and(|c| matches!(c, 'L' | 'G' | 'l' | 'g')) { i += 1; }
            continue;
        }
        if c[i].is_ascii_alphanumeric() {
            let s = i;
            while i < c.len() && c[i].is_ascii_alphanumeric() { i += 1; }
            let w: String = c[s..i].iter().collect();
            v.push(match w.as_str() {
                "BEGIN" => "{".into(), "END" => "}".into(), "PROC" => "PROCEDURE".into(), "CHAR" => "CHARACTER".into(), "BOOL" => "BOOLEAN".into(), "INT" => "INTEGER".into(),
                w if w.starts_with(|c: char| c.is_ascii_digit()) => number(w),
                w => w.into(),
            });
            continue;
        }
        let two: String = c[i..(i + 2).min(c.len())].iter().collect();
        let w = match two.as_str() { "=>" | "<=" | ">=" | ".." | "**" => two, "~=" => { i += 2; v.push("#".into()); continue; } _ => c[i].to_string() };
        i += w.chars().count();
        // the archive's left arrow is an underscore, or a byte that is no UTF-8
        v.push(match w.as_str() { "_" | "\u{FFFD}" | "\u{AC}" => "←".into(), "~" => "NOT".into(), _ => w });
    }
    v
}
fn number(w: &str) -> String {
    let u = w.to_ascii_uppercase();
    let digits = |s: &str, base| u64::from_str_radix(s, base).ok().map(|n| n.to_string());
    let split = |c: char| u.split_once(c);
    let r = if let Some((m, e)) = split('B').filter(|_| u.bytes().all(|b| b.is_ascii_digit() || b == b'B')) { digits(m, 8).and_then(|m| m.parse::<u64>().ok()).map(|m| (m << (3 * e.parse::<u32>().unwrap_or(0).min(12))).to_string()) }
        else if let Some(m) = u.strip_suffix('H') { digits(m, 16) } else if let Some(m) = u.strip_suffix('D') { digits(m, 10) } else { digits(&u, 10) };
    r.unwrap_or(u)
}

/// The bodies of the procedures in `v`, by name (inner ones too).
pub fn procs(v: &[String]) -> HashMap<String, (usize, usize)> {
    let mut m = HashMap::new();
    for i in 1..v.len().saturating_sub(1) {
        if v[i] != ":" || !v[i - 1].starts_with(|c: char| c.is_alphabetic()) { continue; }
        // `Name: TYPE = {`, where the type may be a named one
        let mut k = i + 1;
        let mut d = 0;
        while k < v.len() && k < i + 400 { match v[k].as_str() { "[" => d += 1, "]" => d -= 1, "=" | "←" | "{" | "}" | ":" if d == 0 => break, _ => {} } k += 1; }
        if v.get(k).map(|s| s.as_str()) != Some("=") { continue; }
        k += 1;
        if v.get(k).is_some_and(|s| s == "INLINE") { continue; }
        if v.get(k).map(|s| s.as_str()) != Some("{") || v[i + 1] == "TYPE" { continue; }
        let (s, mut d) = (k, 0);
        while k < v.len() { match v[k].as_str() { "{" => d += 1, "}" => { d -= 1; if d == 0 { break; } } _ => {} } k += 1; }
        m.entry(v[i - 1].clone()).or_insert((s, k.min(v.len())));
    }
    m
}

/// Twice the length of the longest common subsequence over both lengths, in thousandths.
pub fn alike(a: &[String], b: &[String]) -> usize {
    if a.is_empty() && b.is_empty() { return 1000; }
    let mut ids: BTreeMap<&str, u32> = BTreeMap::new();
    let num = |v: &[String]| vec![0u32; v.len()];
    let (mut x, mut y) = (num(a), num(b));
    for (v, o) in [(a, &mut x), (b, &mut y)] { for (s, o) in v.iter().zip(o.iter_mut()) { let n = ids.len() as u32; *o = *ids.entry(s).or_insert(n); } }
    let mut row = vec![0u32; y.len() + 1];
    for p in &x {
        let mut diag = 0;
        for (j, q) in y.iter().enumerate() {
            let up = row[j + 1];
            row[j + 1] = if p == q { diag + 1 } else { up.max(row[j]) };
            diag = up;
        }
    }
    2000 * row[y.len()] as usize / (x.len() + y.len())
}
