//! Tests of the Copier on symbol segments of the Mesa archive's BCDs.

use super::*;
use std::path::{Path, PathBuf};

pub(crate) const ARCHIVE: &str = "/home/claude/yokwe/mesa-archive/Source";

pub(crate) fn bcds_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut es: Vec<_> = rd.flatten().map(|e| e.path()).collect();
    es.sort();
    for p in es {
        if p.is_dir() { bcds_under(&p, out) }
        else if p.extension().is_some_and(|e| e.eq_ignore_ascii_case("bcd")) { out.push(p) }
    }
}

/// Check the table read from a symbol segment against `crate::symbols`
/// (an independent reader) and walk its hash, module and context tables.
fn check_table(words: &[u16]) -> Result<usize, String> {
    let st = symtab_from_segment(words);
    let other = crate::symbols::SymbolTable::parse(words).map_err(|e| e.to_string())?;
    let n = st.ht_len as usize;
    if other.hash.len() != n { return Err(format!("{} hash entries, symbols.rs has {}", n, other.hash.len())) }
    for hti in 1..n as u32 {
        let s = st.ht_bytes(hti);
        if String::from_utf8_lossy(&s) != other.hash[hti as usize] {
            return Err(format!("hash {hti}: {:?} vs {:?}", String::from_utf8_lossy(&s), other.hash[hti as usize]))
        }
        // the hash vector and chains find every entry (names are unique)
        if st.find_string(&s) != hti { return Err(format!("FindString {:?} -> {} not {hti}", String::from_utf8_lossy(&s), st.find_string(&s))) }
    }
    // module table: names are hash entries
    let mut mdi = 0;
    while mdi < st.md_limit {
        if st.md_module_id(mdi) as usize >= n || st.md_file_id(mdi) as usize >= n { return Err(format!("md {mdi}: bad ids")) }
        let mut ctx = st.md_ctx(mdi);
        let mut k = 0;
        while ctx != CTX_NULL {
            if st.ctx_module(ctx) != mdi { return Err(format!("md {mdi}: ctx {ctx} has module {}", st.ctx_module(ctx))) }
            ctx = st.ctx_chain(ctx);
            k += 1;
            if k > 10000 { return Err("ctx chain loops".into()) }
        }
        mdi += SIZE_MD;
    }
    // the directory context names each module of the table
    let dir = sth_directory_ctx(&st.header);
    let mut sei = st.first_ctx_se(dir);
    let mut k = 0;
    while sei != ISE_NULL {
        if st.se_is_cons(sei) { return Err(format!("directory entry {sei} is a cons")) }
        if st.id_hash(sei) as usize >= n { return Err(format!("directory entry {sei}: bad hash")) }
        sei = st.next_se(sei);
        k += 1;
        if k > 10000 { return Err("directory loops".into()) }
    }
    Ok(n)
}

#[test]
#[ignore]
fn copier_load_archive() {
    let dir = std::env::var("MESA_DIR").unwrap_or_else(|_| format!("{ARCHIVE}/AMesa/14.0"));
    let mut files = Vec::new();
    bcds_under(Path::new(&dir), &mut files);
    let (mut ok, mut failed, mut skipped) = (0, 0, 0);
    for f in &files {
        let bytes = std::fs::read(f).unwrap();
        let Some((_, words)) = read_symbol_segment(&bytes, b"") else { skipped += 1; continue };
        if words.first() != Some(&SYMBOL_VERSION_ID) { skipped += 1; continue }
        match check_table(&words) {
            Ok(_) => ok += 1,
            Err(e) => { failed += 1; if failed <= 20 { eprintln!("{}: {e}", f.display()) } }
        }
    }
    eprintln!("{ok} ok, {failed} failed, {skipped} skipped (no own symbol segment of version 8140)");
    assert_eq!(failed, 0);
}

/// Passes 1 and 2 over `src`, then what Pass3B does with the directory:
/// enter each file, open it, and fill each directory entry from it. Returns
/// the compiler and each entry with its (included) context.
pub(crate) fn included(src: &[u8], search: Vec<PathBuf>) -> Option<(crate::mesac::Compiler, Vec<(ISEIndex, CTXIndex)>)> {
    use crate::mesac::symtab::*;
    let mut c = crate::mesac::adapter::tests::prefilled(src);
    c.opts.search = search;
    if !c.p1_unit().unwrap() || c.data.n_errors != 0 { return None }
    let root = c.own.pop_tree();
    c.own.tree_reset();
    let root = c.p2_unit(root);
    c.data.object_file = "Test".into();
    c.copier_file_init();
    c.copier_copier_init(false);
    let node = c.own.get_node(root);
    let dir = c.own.son(node, 1);
    let id = c.own.id_hash(c.own.bb_id(ROOT_BTI));
    c.own.set_md_module_id(OWN_MDI, id);
    let n = c.own.list_length(dir);
    c.copier_create_file_table(n);
    let mut items = Vec::new();
    let mut files = Vec::new();
    c.scan_list(dir, &mut |c, t| {
        let node = c.own.get_node(t);
        let mut l = c.own.son(node, 1);
        while let L::Subtree(i) = l.kind() { l = c.own.son(i, 1) }
        items.push(c.own.get_se(l));
        // the file is the FROM string, else the id
        files.push(match c.own.son(node, 2).kind() { L::Str(s) => Some(c.own.string_value(s)), _ => None });
    });
    let mut mdis = Vec::new();
    for (&sei, file) in items.iter().zip(files) {
        let id = c.own.id_hash(sei);
        let name = file.unwrap_or_else(|| c.own.ht_bytes(id));
        mdis.push(c.copier_enter_file(id, &name));
    }
    for &mdi in &mdis {
        if let Some(h) = c.copier_get_symbol_table(mdi) { c.copier_free_symbol_table(h) }
    }
    let mut out = Vec::new();
    for (&sei, &mdi) in items.iter().zip(&mdis) {
        let id = c.own.id_hash(sei);
        c.copier_fill_module(sei, id, mdi);
        let t = c.own.under_type(c.own.id_type(sei));
        let ctx = if c.own.se_is_cons(t) && c.own.cons_tag(t) == tc::DEFINITION { c.own.def_ctx(t) }
            else if c.own.se_is_cons(t) && c.own.cons_tag(t) == tc::TRANSFER && c.own.id_info(sei) != BT_NULL { c.own.bb_local_ctx(c.own.id_info(sei)) }
            else { CTX_NULL };
        out.push((sei, ctx));
    }
    Some((c, out))
}

#[test]
fn copier_environment() {
    let dir = PathBuf::from(format!("{ARCHIVE}/APilot/15.0.1/Mesa/Public"));
    if !dir.join("Environment.bcd").exists() { return }
    let src = b"DIRECTORY Environment USING [Byte, Block], Inline;\nTest: PROGRAM = {b: Environment.Byte;}.\n";
    let (mut c, items) = included(src, vec![dir]).unwrap();
    assert_eq!(c.data.n_errors, 0, "{}", c.log_text());
    for &(sei, ctx) in &items {
        assert_ne!(ctx, CTX_NULL, "{}", String::from_utf8_lossy(&c.own.ht_bytes(c.own.id_hash(sei))));
        assert_eq!(c.own.ctx_tag(ctx), ctx_tag::INCLUDED);
        let byte = c.own.enter_string(b"Byte");
        let (found, s) = c.copier_search_file_ctx(byte, ctx);
        if c.own.ht_bytes(c.own.id_hash(sei)) == b"Environment" {
            assert!(found);
            assert_eq!(c.own.id_type(s), TYPE_TYPE);
        }
        c.copier_complete_context(ctx, closure::FULL);
        // every entry of the interface's context was copied
        let mdi = c.own.ctx_module(ctx);
        let ih = c.copier_get_symbol_table(mdi).unwrap();
        let theirs = c.ext[ih].as_ref().unwrap().ctx_entries(c.own.ctx_map(ctx));
        assert_eq!(c.own.ctx_entries(ctx), theirs);
    }
    c.copier_copier_reset();
    c.print_symbols(true);
    let t = std::mem::take(&mut c.debug);
    if std::env::var("SHOW").is_ok() { eprintln!("{t}") }
    assert!(t.contains("Byte"));
}

/// The directories of archive sources, each with the interface versions its
/// `files` and, transitively, the files that their BCDs name (the first
/// version of a name wins).
fn closure_files(index: &crate::harness::Index, mut files: Vec<(String, crate::mesac::symtab::Stamp)>) -> Vec<(String, crate::mesac::symtab::Stamp)> {
    let mut k = 0;
    while k < files.len() {
        let (name, v) = files[k].clone();
        k += 1;
        let Some(p) = index.find(&name, v) else { continue };
        let Ok(n) = crate::harness::needs(&std::fs::read(p).unwrap_or_default()) else { continue };
        for f in n.files {
            if !files.iter().any(|(m, _)| m.eq_ignore_ascii_case(&f.0)) { files.push(f) }
        }
    }
    files
}

/// BCD names: every directory entry is filled and its context completed.
#[test]
#[ignore]
fn copier_archive_directories() {
    use crate::harness::{needs, search_dir, sources, Index};
    let dir = std::env::var("MESA_DIR").unwrap_or_else(|_| format!("{ARCHIVE}/AMesa/14.0"));
    let index = Index::build(Path::new(ARCHIVE));
    let work = std::env::temp_dir().join(format!("mesac-copier-test-{}", std::process::id()));
    // DEPTH=unit or rc for the closure a compilation uses (default full)
    let depth = match std::env::var("DEPTH").as_deref() { Ok("unit") => closure::UNIT, Ok("rc") => closure::RC, _ => closure::FULL };
    let hook = std::panic::take_hook();
    if std::env::var("TRACE").is_err() { std::panic::set_hook(Box::new(|_| {})) }
    let (mut ok, mut errors, mut panics, mut skipped, mut entries, mut full) = (0, 0, 0, 0, 0usize, 0);
    for (src, bcd) in sources(Path::new(&dir)) {
        let Some(bcd) = bcd else { skipped += 1; continue };
        let Ok(n) = needs(&std::fs::read(&bcd).unwrap()) else { skipped += 1; continue };
        let _ = std::fs::remove_dir_all(&work);
        if !search_dir(&index, &n.files, &work).unwrap().is_empty() { skipped += 1; continue }
        // FULL closure reaches the interfaces those include: add what can be found
        let _ = std::fs::remove_dir_all(&work);
        let missing = search_dir(&index, &closure_files(&index, n.files.clone()), &work).unwrap();
        if std::env::var("TRACE").is_ok() && !missing.is_empty() { eprintln!("  not in the archive: {}", missing.join(", ")) }
        let text = std::fs::read(&src).unwrap();
        if std::env::var("TRACE").is_ok() { eprintln!("{} {:?}", src.display(), n.files.iter().map(|f| &f.0).collect::<Vec<_>>()) }
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let (mut c, items) = included(&text, vec![work.clone()])?;
            let mut k = 0;
            for &(_, ctx) in &items {
                if ctx != CTX_NULL && c.own.ctx_tag(ctx) == ctx_tag::INCLUDED {
                    c.copier_complete_context(ctx, depth);
                    k += c.own.ctx_entries(ctx) as usize;
                }
            }
            c.copier_copier_reset();
            c.print_symbols(true);
            Some((c.data.n_errors, c.log_text(), k))
        }));
        match r {
            Ok(Some((0, _, k))) => { ok += 1; entries += k }
            Ok(Some((_, log, _))) => { errors += 1; if errors <= 10 || std::env::var("ALL").is_ok() { eprintln!("{}: {}", src.display(), log.lines().take(3).collect::<Vec<_>>().join(" | ")) } }
            Ok(None) => skipped += 1,
            Err(p) => {
                let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
                // copying every interface whole can fill the table, as Mesa's would
                if m.starts_with("Alloc.Failure") {
                    full += 1;
                    if std::env::var("TRACE").is_ok() {
                        let b = std::fs::read(&bcd).unwrap();
                        let se = crate::mesac::copier::read_symbol_segment(&b, n.module.as_bytes())
                            .map(|(_, w)| crate::mesac::copier::symtab_from_segment(&w).a.top(crate::mesac::alloc::SE));
                        eprintln!("  filled the table; the compiler's own SE table was {se:?} words");
                    }
                    continue
                }
                panics += 1;
                if panics <= 20 { eprintln!("{}: PANIC {m}", src.display()) }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&work);
    std::panic::set_hook(hook);
    eprintln!("{ok} ok ({entries} entries copied), {errors} with errors, {panics} panicked, {full} filled the table, {skipped} skipped");
    assert_eq!(panics, 0);
}
