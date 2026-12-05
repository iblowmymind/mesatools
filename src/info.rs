//! `mesatools info`: print a BCD's header and tables.

use crate::bcd::*;
use std::fmt::Write;

pub fn describe(b: &Bcd, verbose: bool) -> String {
    let mut s = String::new();
    let o = &mut s;
    let src = b.file_name(b.source_file());
    let _ = writeln!(o, "BCD version {}  creator {}  source {}", b.version(), b.creator(), src);
    let mut kind = vec![];
    if b.definitions() { kind.push("definitions"); }
    if b.repackaged() { kind.push("repackaged"); }
    if b.type_exported() { kind.push("typeExported"); }
    if b.table_compiled() { kind.push("tableCompiled"); }
    let _ = writeln!(o, "{} configs, {} modules, {} imports, {} exports, {} pages{}{}",
        b.n_configs(), b.n_modules(), b.n_imports(), b.n_exports(), b.n_pages(),
        if kind.is_empty() { "" } else { ", " }, kind.join(", "));
    let _ = writeln!(o, "first dummy gfi {}, {} dummies", b.first_dummy(), b.n_dummies());

    let configs = b.configs();
    if !configs.is_empty() {
        let _ = writeln!(o, "\nConfigurations:");
        for c in &configs {
            let parent = if c.parent == NULL_INDEX { String::new() } else { format!(" in {}", b.config(c.parent).map(|p| b.name(p.name)).unwrap_or_default()) };
            let ctl: Vec<String> = c.controls.iter().map(|n| namee_name(b, *n)).collect();
            let _ = writeln!(o, "  [{}] {}{}  file {}{}", c.off, b.name(c.name), parent, b.file_name(c.file),
                if ctl.is_empty() { String::new() } else { format!("  CONTROL {}", ctl.join(", ")) });
        }
    }
    let _ = writeln!(o, "\nModules:");
    for m in b.modules() {
        let sg = b.segment(m.sgi);
        let cfg = if m.config == NULL_INDEX { String::new() } else { b.config(m.config).map(|c| format!(" in {}", b.name(c.name))).unwrap_or_default() };
        let _ = writeln!(o, "  gfi {:3} {}{}  file {}  code: seg {} offset {:#x} length {:#x}{}  frame {}  entries {}  links {}{}",
            b.module_gfi(m.off), b.name(m.name), cfg, b.file_name(m.file), m.sgi, m.code_offset, m.code_length,
            sg.map(|s| format!(" ({} p{})", b.file_name(s.file), s.base)).unwrap_or_default(),
            m.framesize, b.entries(m.entries).len(), b.links(m.links).len(),
            {
                let mut f = m.flag_names();
                f.insert(0, ["links in frame", "links in code", "links anywhere"][m.link_loc().min(2) as usize]);
                format!("  [{}]", f.join(" "))
            });
    }
    let imps = b.imports();
    if !imps.is_empty() {
        let _ = writeln!(o, "\nImports:");
        for i in &imps {
            let _ = writeln!(o, "  gfi {:3} {}{}  file {}", i.gfi, b.name(i.name), if i.port_module { " (module)" } else { "" }, b.file_name(i.file));
        }
    }
    let exps = b.exports();
    if !exps.is_empty() {
        let _ = writeln!(o, "\nExports:");
        for e in &exps {
            let _ = writeln!(o, "  {}{}  file {}  {} items", b.name(e.name), if e.port_module { " (module)" } else { "" }, b.file_name(e.file), e.links.len());
            if verbose {
                for (k, l) in e.links.iter().enumerate() {
                    let _ = writeln!(o, "    [{k}] {}", link_name(b, *l));
                }
            }
        }
    }
    let _ = writeln!(o, "\nSegments:");
    for sg in b.segments() {
        let _ = writeln!(o, "  [{}] {:?}  file {}  base page {}  {} pages (+{} extra)", sg.off, sg.class, b.file_name(sg.file), sg.base, sg.pages, sg.extra_pages);
    }
    let _ = writeln!(o, "\nFiles:");
    for f in b.files() {
        let _ = writeln!(o, "  [{}] {}  {}", f.off, b.name(f.name), f.version);
    }
    let sps = b.spaces();
    if !sps.is_empty() {
        let _ = writeln!(o, "\nCode packs (spaces):");
        for sp in &sps {
            let names: Vec<String> = sp.spaces.iter().map(|(n, res, off, pages)| format!("{}{}@{}+{}", b.name(*n), if *res { " RESIDENT" } else { "" }, off, pages)).collect();
            let _ = writeln!(o, "  seg {} {}: {}", sp.seg, b.name(sp.name), names.join(", "));
        }
    }
    let fps = b.frame_packs();
    if !fps.is_empty() {
        let _ = writeln!(o, "\nFrame packs:");
        for fp in &fps {
            let mods: Vec<String> = fp.modules.iter().map(|m| b.modules().iter().find(|x| x.off == *m).map(|x| b.name(x.name)).unwrap_or_default()).collect();
            let _ = writeln!(o, "  {}: {}", b.name(fp.name), mods.join(", "));
        }
    }
    if verbose {
        for m in b.modules() {
            let links = b.links(m.links);
            if links.is_empty() { continue; }
            let _ = writeln!(o, "\nLinks of {}:", b.name(m.name));
            for (k, l) in links.iter().enumerate() {
                let _ = writeln!(o, "  [{k:3}] {}", link_name(b, *l));
            }
        }
    }
    s
}

pub fn namee_name(b: &Bcd, n: Namee) -> String {
    match n.kind {
        NameeKind::Config => b.config(n.index).map(|c| b.name(c.name)).unwrap_or_else(|| format!("?ct{}", n.index)),
        NameeKind::Module => b.modules().iter().find(|m| m.off == n.index).map(|m| b.name(m.name)).unwrap_or_else(|| format!("?mt{}", n.index)),
        NameeKind::Import => b.imports().iter().find(|m| m.off == n.index).map(|m| b.name(m.name)).unwrap_or_else(|| format!("?imp{}", n.index)),
        NameeKind::Export => b.exports().iter().find(|m| m.off == n.index).map(|m| b.name(m.name)).unwrap_or_else(|| format!("?exp{}", n.index)),
    }
}

/// "Module.ep (proc)" or "Interface[ep] (proc)" for a link.
pub fn link_name(b: &Bcd, l: Link) -> String {
    if l.is_null() { return "NIL".into(); }
    if l.is_unbound() { return "(unbound)".into(); }
    let g = l.gfi();
    if l.tag() == LinkTag::Type { return format!("type {}", l.w1); }
    let mods = b.modules();
    let who = if g >= b.first_dummy() && b.first_dummy() > 0 {
        match b.import_for_gfi(g) {
            Some(i) => {
                let extra = g - i.gfi;
                let part = if extra > 0 { format!("+{extra}") } else { String::new() };
                return format!("{}{}[{}] ({})", b.name(i.name), part, l.ep(), l.tag_name());
            }
            None => format!("?gfi{g}"),
        }
    } else {
        mods.iter().find(|m| b.module_gfi(m.off) == g).map(|m| b.name(m.name)).unwrap_or_else(|| format!("?gfi{g}"))
    };
    format!("{}.{} ({})", who, l.ep(), l.tag_name())
}
