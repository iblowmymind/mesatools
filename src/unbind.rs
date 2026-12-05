//! `mesatools unbind`: split a bound configuration BCD into one BCD per
//! module plus the C/Mesa .config that binds them.
//!
//! Each module BCD gets the module's own version stamp (so its symbols
//! still match), its code segment copied verbatim (offsets unchanged),
//! its entry vector, and a link fragment whose external links point at
//! the module's own imports:
//!
//! * a link the Binder left to one of the configuration's imports
//!   becomes an import of that interface;
//! * a link the Binder resolved to another module of the configuration
//!   becomes an import of that *module* (BcdDefs.Portable = module),
//!   because the bound BCD no longer records which interface item it was.
//!
//! The configuration's EXPORTS are distributed to the modules that
//! implement them.  Interfaces bound inside the configuration and never
//! exported are not recorded in a bound BCD, so they cannot be recovered.

use crate::bcd::*;
use crate::config;
use crate::words::*;
use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Target { Interface(u16), Module(u16) }

/// Dummy-gfi spans of a configuration's imports: (import, first gfi, span).
fn import_spans(b: &Bcd) -> Vec<(Import, u16, u16)> {
    let mut imps = b.imports();
    imps.sort_by_key(|i| i.gfi);
    let end = b.first_dummy() + b.n_dummies();
    let mut v = Vec::new();
    for k in 0..imps.len() {
        let next = imps.get(k + 1).map(|n| n.gfi).unwrap_or(end);
        let span = next.saturating_sub(imps[k].gfi).max(1);
        v.push((imps[k].clone(), imps[k].gfi, span));
    }
    v
}

pub struct SplitModule {
    pub name: String,
    pub words: Vec<u16>,
    pub notes: Vec<String>,
}

/// Build a stand-alone BCD for module `m` of bound BCD `b`.
pub fn split_module(b: &Bcd, m: &Module) -> SplitModule {
    let name = b.name(m.name);
    let mut notes = Vec::new();
    let modules = b.modules();
    let spans = import_spans(b);
    let my_gfi = b.module_gfi(m.off);
    let mut bl = Builder::new();
    bl.version = if m.file == FT_SELF || m.file == FT_NULL { b.version() } else { b.file(m.file).map(|f| f.version).unwrap_or_default() };
    bl.creator = b.creator();
    let file_of = |fti: u16| -> (String, Stamp) {
        b.file(fti).map(|f| (b.name(f.name), f.version)).unwrap_or_else(|| (String::new(), Stamp::default()))
    };

    // imports used by the link fragment
    let links = b.links(m.links);
    let classify = |l: &Link| -> Option<(Target, u16)> {
        if l.is_null() || l.is_unbound() || l.tag() == LinkTag::Type { return None; }
        let g = l.gfi();
        if b.first_dummy() > 0 && g >= b.first_dummy() {
            spans.iter().find(|(_, first, span)| g >= *first && g < first + span).map(|(i, first, _)| (Target::Interface(i.off), g - first))
        } else {
            modules.iter().find(|x| b.module_gfi(x.off) == g).map(|x| (Target::Module(x.off), 0))
        }
    };
    let mut targets: BTreeMap<Target, u16> = BTreeMap::new(); // target -> span
    for l in &links {
        if let Some((t, _)) = classify(l) {
            let span = match t {
                Target::Interface(off) => spans.iter().find(|(i, _, _)| i.off == off).map(|s| s.2).unwrap_or(1),
                Target::Module(_) => 1,
            };
            targets.insert(t, span);
        }
    }
    // assign dummy gfis from 2 (the module itself is gfi 1)
    let mut dummy: BTreeMap<Target, u16> = BTreeMap::new();
    let mut next = 2u16;
    for (t, span) in &targets {
        let (iname, port_module, file) = match t {
            Target::Interface(off) => {
                let i = spans.iter().find(|(i, _, _)| i.off == *off).unwrap().0.clone();
                let (fname, fver) = file_of(i.file);
                (b.name(i.name), i.port_module, if fname.is_empty() { FT_NULL } else { bl.add_file(&fname, fver) })
            }
            Target::Module(off) => {
                let x = modules.iter().find(|x| x.off == *off).unwrap();
                let (fname, fver) = file_of(x.file);
                (b.name(x.name), true, if fname.is_empty() { FT_NULL } else { bl.add_file(&fname, fver) })
            }
        };
        bl.add_import(&iname, port_module, false, file, next);
        dummy.insert(*t, next);
        next += span;
    }
    bl.n_imports = targets.len() as u16;
    bl.first_dummy = 2;
    bl.n_dummies = next - 2;
    let new_links: Vec<Link> = links.iter().map(|l| match classify(l) {
        Some((t, extra)) => Link { w0: (l.w0 & 0xC000) | (dummy[&t] + extra), w1: l.w1 },
        None => *l,
    }).collect();
    let n_type = links.iter().filter(|l| l.tag() == LinkTag::Type).count();
    if n_type > 0 { notes.push(format!("{n_type} type links kept as they are (the type table is not copied)")); }

    // exports this module implements
    let mut n_exports = 0;
    for e in b.exports() {
        let mine = |l: &Link| !l.is_null() && !l.is_unbound() && l.tag() != LinkTag::Type && l.gfi() == my_gfi;
        if !e.links.iter().any(mine) { continue; }
        let ls: Vec<Link> = e.links.iter().map(|l| if mine(l) { Link { w0: (l.w0 & 0xC000) | 1, w1: l.w1 } } else { Link { w0: 0, w1: 0 } }).collect();
        let (fname, fver) = file_of(e.file);
        let f = if fname.is_empty() { FT_NULL } else { bl.add_file(&fname, fver) };
        bl.add_export(&b.name(e.name), e.port_module, false, e.type_exported, f, &ls);
        n_exports += 1;
    }
    bl.n_exports = n_exports;

    // segments
    let copy_segment = |bl: &mut Builder, sgi: u16, what: &str, notes: &mut Vec<String>| -> u16 {
        let Some(sg) = b.segment(sgi) else { return NULL_INDEX };
        if sg.file == FT_SELF && !b.file.is_empty() {
            let start = (sg.base as usize).saturating_sub(1) * WORDS_PER_PAGE;
            let n = (sg.pages + if sg.class == SegClass::Symbols { sg.extra_pages } else { 0 }) as usize * WORDS_PER_PAGE;
            let end = (start + n).min(b.file.len());
            if start < end {
                let base = bl.append_pages(&b.file[start..end]);
                return bl.add_segment(FT_SELF, base, sg.pages, sg.extra_pages, sg.class);
            }
            notes.push(format!("{what} segment pages are missing from the input"));
        }
        let (fname, fver) = file_of(sg.file);
        let f = if fname.is_empty() { FT_NULL } else { bl.add_file(&fname, fver) };
        if sg.file != FT_SELF { notes.push(format!("{what} in {fname} (referenced, not copied)")); }
        bl.add_segment(f, sg.base, sg.pages, sg.extra_pages, sg.class)
    };
    let sgi = copy_segment(&mut bl, m.sgi, "code", &mut notes);
    let sseg = if m.sseg == m.sgi { sgi } else { copy_segment(&mut bl, m.sseg, "symbols", &mut notes) };

    let en = if m.entries == NULL_INDEX { NULL_INDEX } else { bl.add_entries(&b.entries(m.entries)) };
    let lf = if m.links == NULL_INDEX { NULL_INDEX } else { bl.add_links(&new_links) };
    if m.atoms != NULL_INDEX { notes.push("atoms not copied".into()); }
    let mname = bl.name(&name);
    bl.add_module(&Module {
        off: 0, name: mname, file: FT_SELF, config: NULL_INDEX, sgi, code_offset: m.code_offset, code_length: m.code_length,
        sseg, links: lf, flags: m.flags & !(1 << 13), framesize: m.framesize, entries: en, atoms: NULL_INDEX,
    });
    bl.n_modules = 1;
    SplitModule { name, words: bl.finish(true), notes }
}

/// Write `<config>.config` and one `<Module>.bcd` per module into `dir`.
pub fn unbind(b: &Bcd, dir: &Path) -> Result<String> {
    std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    let mut report = String::new();
    let src = b.file_name(b.source_file());
    let cfg_name = b.configs().first().map(|c| b.name(c.name)).unwrap_or_else(|| "config".into());
    let cfg_file = if src.to_ascii_lowercase().ends_with(".config") { src.clone() } else { format!("{cfg_name}.config") };
    std::fs::write(dir.join(&cfg_file), config::reconstruct(b, &src))?;
    let _ = writeln!(report, "{}", dir.join(&cfg_file).display());
    let mut seen = std::collections::HashSet::new();
    for m in b.modules() {
        let sm = split_module(b, &m);
        let mut fname = format!("{}.bcd", sm.name);
        let mut k = 2;
        while !seen.insert(fname.to_ascii_lowercase()) { fname = format!("{}.{k}.bcd", sm.name); k += 1; }
        std::fs::write(dir.join(&fname), to_bytes(&sm.words))?;
        let _ = writeln!(report, "{}{}", dir.join(&fname).display(),
            if sm.notes.is_empty() { String::new() } else { format!("  ({})", sm.notes.join("; ")) });
    }
    Ok(report)
}
