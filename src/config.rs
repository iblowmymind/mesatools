//! Reconstruct the C/Mesa configuration description that a bound BCD was
//! made from.  Names, IMPORTS, EXPORTS, CONTROL lists and the component
//! order are recorded in the BCD; comments, renaming (Foo: Bar), PLUS/THEN
//! expressions and nested configurations' own IMPORTS/EXPORTS are not.

use crate::bcd::*;
use crate::info::namee_name;
use std::fmt::Write;

pub fn reconstruct(b: &Bcd, source_name: &str) -> String {
    let mut o = String::new();
    let configs = b.configs();
    let modules = b.modules();
    let _ = writeln!(o, "-- {}: reconstructed by mesatools unbind from {source_name}", b.file_name(b.source_file()));
    let _ = writeln!(o, "-- BCD version {}, creator {}", b.version(), b.creator());
    let _ = writeln!(o);

    if configs.is_empty() {
        for m in &modules {
            let _ = writeln!(o, "-- single module {}", b.name(m.name));
        }
        return o;
    }
    let links = if modules.is_empty() { "" }
        else if modules.iter().all(|m| m.link_loc() == 1) { " LINKS: CODE" }
        else if modules.iter().all(|m| m.link_loc() == 0) { " LINKS: FRAME" } else { "" };
    let top: Vec<&Config> = configs.iter().filter(|c| c.parent == NULL_INDEX).collect();
    for (i, c) in top.iter().enumerate() {
        if i > 0 { let _ = writeln!(o); }
        emit_config(&mut o, b, c, &configs, &modules, 0, links, i == 0);
    }
    o
}

#[allow(clippy::too_many_arguments)]
fn emit_config(o: &mut String, b: &Bcd, c: &Config, configs: &[Config], modules: &[Module], depth: usize, links: &str, outer: bool) {
    let ind = "  ".repeat(depth);
    let _ = writeln!(o, "{ind}{}: CONFIGURATION{}", b.name(c.name), if depth == 0 { links } else { "" });
    if outer {
        let imps: Vec<String> = b.imports().iter().map(|i| b.name(i.name)).collect();
        let exps: Vec<String> = b.exports().iter().map(|e| b.name(e.name)).collect();
        if !imps.is_empty() { let _ = writeln!(o, "{ind}  IMPORTS {}", wrap(&imps, &ind)); }
        if !exps.is_empty() { let _ = writeln!(o, "{ind}  EXPORTS {}", wrap(&exps, &ind)); }
    } else {
        let _ = writeln!(o, "{ind}  -- (a nested configuration's IMPORTS and EXPORTS are not recorded in the BCD)");
    }
    let ctl: Vec<String> = c.controls.iter().map(|n| namee_name(b, *n)).collect();
    if !ctl.is_empty() { let _ = writeln!(o, "{ind}  CONTROL {} =", wrap(&ctl, &ind)); } else { let _ = writeln!(o, "{ind}  ="); }
    let _ = writeln!(o, "{ind}BEGIN");
    // components in module-table order; a nested config appears where its first module does
    let mut emitted: Vec<u16> = Vec::new();
    for m in modules {
        let mut owner = m.config;
        let mut path = vec![];
        while owner != NULL_INDEX && owner != c.off {
            path.push(owner);
            owner = configs.iter().find(|x| x.off == owner).map(|x| x.parent).unwrap_or(NULL_INDEX);
        }
        if owner != c.off { continue; }
        match path.last() {
            None => { let _ = writeln!(o, "{ind}  {};", b.name(m.name)); }
            Some(&child) => {
                if !emitted.contains(&child) {
                    emitted.push(child);
                    if let Some(cc) = configs.iter().find(|x| x.off == child) {
                        emit_config(o, b, cc, configs, modules, depth + 1, links, false);
                    }
                }
            }
        }
    }
    let _ = writeln!(o, "{ind}END{}", if depth == 0 { "." } else { ";" });
}

fn wrap(items: &[String], ind: &str) -> String {
    let mut s = String::new();
    let mut col = 10;
    for (i, it) in items.iter().enumerate() {
        if i > 0 {
            s.push(',');
            if col + it.len() > 76 { s.push('\n'); s.push_str(ind); s.push_str("    "); col = 4; } else { s.push(' '); col += 1; }
        }
        s.push_str(it);
        col += it.len() + 1;
    }
    s
}
