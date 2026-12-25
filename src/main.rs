//! mesatools: a multi-tool for Xerox Mesa / Pilot object files.
#![allow(dead_code)]

mod asm;
mod bcd;
mod bind;
mod boot;
mod bootparm;
mod compile;
mod mesac;
mod config;
mod decomp;
mod disasm;
mod harness;
mod info;
mod keys;
mod makeboot;
mod messages;
mod opcodes;
mod pcfa;
mod symbols;
mod sword;
mod tip;
mod unbind;
mod unflop;
mod words;
mod xstring;

use anyhow::{bail, Context, Result};
use clap::{Parser, Subcommand};
use std::path::{Path, PathBuf};

#[derive(Parser)]
#[command(name = "mesatools", version, about = "Tools for Xerox Mesa / Pilot object files (BCDs, boot files, symbols)",
    long_about = "Tools for Xerox Mesa / Pilot object files.\n\n\
Formats: BcdDefs version 6103 BCDs (Mesa 11..15, ViewPoint, XDE, GlobalView), Pilot boot\n\
files (BootFile version 103) and PrincOps 4.0 code.")]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Print a BCD's header and tables (modules, imports, exports, segments, files)
    Info {
        /// The .bcd (or .symbols) file
        bcd: PathBuf,
        /// Also list every export item and every module's link fragment
        #[arg(short, long)]
        verbose: bool,
    },
    /// Disassemble the code of a BCD's modules
    #[command(visible_alias = "dis")]
    Disassemble {
        /// The .bcd file (a module, or a bound configuration with its code)
        bcd: PathBuf,
        /// Output listing (default: standard output)
        output: Option<PathBuf>,
        /// Symbols for procedure names: a .symbols file, or a module .bcd
        /// that carries its own symbol segment (repeatable)
        #[arg(short, long)]
        symbols: Vec<PathBuf>,
        /// Only this module (by name)
        #[arg(short, long)]
        module: Option<String>,
        /// Print operands in octal (as the Xerox Lister does)
        #[arg(long)]
        octal: bool,
        /// Leave out the rest of the BCD (tables, links, symbols), which otherwise follows the
        /// code in hex so that `assemble` can rebuild the .bcd from the listing alone
        #[arg(long)]
        code_only: bool,
        /// Hidden: the default
        #[arg(long, hide = true, conflicts_with = "code_only")]
        full: bool,
    },
    /// Decompile a BCD, or a listing written by `disassemble`, into Mesa source
    #[command(visible_alias = "dec")]
    Decompile {
        /// The .bcd (a module, or a bound configuration with its code) or the .dis listing
        input: PathBuf,
        /// Output source (default: standard output)
        output: Option<PathBuf>,
        /// Symbols for names and types: a .symbols file, or a module .bcd that carries its own
        /// symbol segment (repeatable)
        #[arg(short, long)]
        symbols: Vec<PathBuf>,
        /// Only this module (by name)
        #[arg(short, long)]
        module: Option<String>,
        /// Directory with the BCDs of the interfaces the module uses, for their defaults
        /// (repeatable; the input's own directory is searched too)
        #[arg(short = 'I', long)]
        search: Vec<PathBuf>,
        /// Write the source as it first comes out, without compiling it to see whether it gives
        /// the same code and trying other ways to write what doesn't
        #[arg(long)]
        once: bool,
        /// Hidden: print the symbol table instead
        #[arg(long, hide = true)]
        dump_symbols: bool,
        /// Hidden: decompile the archive's BCDs, compile the result and compare the code
        #[arg(long, hide = true)]
        archive_test: bool,
    },
    /// Split a bound configuration BCD into its module BCDs plus the C/Mesa .config that binds them
    Unbind {
        /// The bound .bcd
        bcd: PathBuf,
        /// Output directory (default: <name>.unbound)
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Link module BCDs into a configuration BCD by a C/Mesa .config (the Binder)
    #[command(long_about = "Link module BCDs into a configuration BCD by a C/Mesa .config.\n\n\
A port of the Mesa 14 Binder. Component BCDs are looked up as <name>.bcd (case-insensitively)\n\
in the .config's directory and the -I directories. As in the Binder, code is copied into the\n\
output BCD and symbols are not, unless switches say otherwise.\n\n\
The output version stamp is [net, host, time]; the Binder took time from the new file's create\n\
time and net/host from the processor ID. To reproduce an existing BCD byte for byte, pass\n\
--like OLD.bcd, which takes its version, creator and source stamps.")]
    Bind {
        /// The .config source
        config: PathBuf,
        /// The output .bcd (default: <config name>.bcd next to the .config)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Directories searched for the component .bcd files (the .config's directory is always searched first)
        #[arg(short = 'I', long = "search")]
        search: Vec<PathBuf>,
        /// Binder switches: c (copy code, default on), s (copy symbols), a (copy all into the BCD); prefix - or ~ to negate, e.g. "-c" or "s"
        #[arg(short, long, allow_hyphen_values = true)]
        switches: Option<String>,
        /// Copy code into this separate file (Binder `code: FILE`)
        #[arg(long)]
        code: Option<String>,
        /// Copy symbols into this separate file (Binder `symbols: FILE`)
        #[arg(long)]
        symbols: Option<String>,
        /// Command-line DIRECTORY entries, `Id=file`
        #[arg(short = 'D', long = "define")]
        defines: Vec<String>,
        /// Output version time (hex Mesa seconds) or a full stamp net#host#time (default: now)
        #[arg(long)]
        time: Option<String>,
        /// Source version stamp of the .config (default: its modification time)
        #[arg(long)]
        source_version: Option<String>,
        /// Creator stamp, the Binder's own version (default: 0#0#A2F9EA03, the Mesa 14 Binder)
        #[arg(long)]
        creator: Option<String>,
        /// Take the version, creator and source stamps from an existing BCD
        #[arg(long)]
        like: Option<PathBuf>,
    },
    /// Extract a Pilot boot file's loaded configurations: bound BCDs with their code, .config files and the MakeBoot parameter file
    Unboot {
        /// The .boot file
        boot: PathBuf,
        /// Output directory (default: <name>.unbooted)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Also unbind each configuration into module BCDs
        #[arg(long)]
        split: bool,
    },
    /// Build a Pilot boot file from a bound BCD and MakeBoot parameter files (the Mesa 14 MakeBoot)
    Makeboot {
        /// The main bound configuration .bcd
        bcd: PathBuf,
        /// The output .boot (default: <bcd name>.boot, or .germ with -s g)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// MakeBoot parameter (.bootmesa) files, processed in order (MakeBoot's parm: argument)
        #[arg(short, long = "parm")]
        parm: Vec<PathBuf>,
        /// Further BCDs to load after the main one, in order (MakeBoot's bcd: argument)
        #[arg(short = 'b', long = "bcd")]
        bcds: Vec<PathBuf>,
        /// Directories searched for BCDs and parameter files, and for code files before Mesa 14
        #[arg(short = 'I', long = "search")]
        search: Vec<PathBuf>,
        /// Load state module slots (overrides LOADSTATEMODULES)
        #[arg(long)]
        ls_modules: Option<u16>,
        /// Load state BCD slots (overrides LOADSTATEBCDS)
        #[arg(long)]
        ls_bcds: Option<u16>,
        /// Number of processes (overrides PROCESSES)
        #[arg(long)]
        processes: Option<u16>,
        /// Pilot boot switches stored in the boot file, with \\ escapes (MakeBoot's switches: argument)
        #[arg(long)]
        boot_switches: Option<String>,
        /// MakeBoot switches: c (code links), d (debug listing), g (germ), h (hex loadmap), u (utility Pilot); - or ~ negates
        #[arg(short, long, allow_hyphen_values = true, default_value = "")]
        switches: String,
        /// Build time as hex Pilot seconds (default: now)
        #[arg(long)]
        time: Option<String>,
        /// Take the build time and the start list's never-set words from an existing boot file
        #[arg(long)]
        like: Option<PathBuf>,
        /// The Mesa release whose MakeBoot to imitate: 14 (the default; 15 is the same), or 11, 12 or 13
        /// for the Pilots before 14 that Star OS 5.2 and its kin were built on. Those have no global
        /// frame table: global frames sit in the MDS with a 4-word overhead and links name them directly
        #[arg(long, default_value_t = 14, value_parser = clap::value_parser!(u32).range(11..=15))]
        mesa: u32,
    },
    /// Compile a Mesa source module into a BCD (the Mesa 14 compiler, ported)
    Compile {
        /// The .mesa source
        source: PathBuf,
        /// The output BCD (default: the source name with .bcd)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Directories searched for the BCDs of the DIRECTORY's interfaces
        #[arg(long)]
        search: Vec<PathBuf>,
        /// Compiler switches, as Mesa's /switches: letters a-z, - or ~ negates the next one (e.g. "-w")
        #[arg(long, allow_hyphen_values = true, default_value = "")]
        switches: String,
        /// Print the parse tree after pass 1, as the compiler's pass-1 debug switch did
        #[arg(long)]
        tree: bool,
        /// Print the tree and the symbols after the passes from N on (the /debug pass)
        #[arg(long)]
        debug_pass: Option<u32>,
        /// A text file written into the BCD right after its header, as Xerox's builds did with a
        /// copyright notice (line ends become CRs)
        #[arg(long)]
        header_text: Option<PathBuf>,
        /// The Mesa release whose compiler to imitate: 14 (the default; 15 is the same compiler), or
        /// 11, 12 or 13 for the compilers Star and the Pilots before 14 were built with. Those put
        /// global frames in the MDS (as /o) and lay out symbol tables a little differently, so a
        /// module compiles to the BCD they made
        #[arg(long, default_value_t = 14, value_parser = clap::value_parser!(u32).range(11..=15))]
        mesa: u32,
        /// Hidden: compile archive sources and compare with their BCDs (a directory or one .mesa); see harness.rs
        #[arg(long, hide = true)]
        archive_test: bool,
    },
    /// Assemble a disassembly listing (.dis) back into a BCD
    #[command(long_about = "Assemble a disassembly listing (as `disassemble` writes it) back into PrincOps code.\n\n\
A listing holds the whole BCD and needs nothing else. One made with `disassemble --code-only`, or by\n\
an older mesatools, holds a module's code but not its links, entry vector, frame size or symbols, so give the BCD it was\n\
made from: the code goes into a copy of it, keeping its version stamp. Each line is\n\
put at the pc it is listed at; nothing moves. The mnemonic and operands are what count (the raw\n\
byte column only checks that the listing belongs to the BCD); a jump may give its target as\n\
`-> 0x1a`, and a two-byte operand may be one word (`LIW 0x1234`). Data lines need their |text|\n\
column. Bytes the listing leaves out keep the BCD's values. Lines past the end of a module's code\n\
make it longer, up to the end of its code segment.")]
    #[command(visible_alias = "asm")]
    Assemble {
        /// The listing (.dis)
        listing: PathBuf,
        /// The BCD the listing was made from (not needed unless the listing holds the code only)
        bcd: Option<PathBuf>,
        /// The output (default: the listing's name with .bcd, or .bin with --raw; never the input BCD,
        /// which becomes NAME.assembled.bcd)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Only this module of the listing (by name)
        #[arg(short, long)]
        module: Option<String>,
        /// Write the module's code bytes alone instead of a BCD (the BCD is then optional, but
        /// fills in what the listing leaves out)
        #[arg(long)]
        raw: bool,
        /// Plain operands are octal (`disassemble --octal` listings say so themselves)
        #[arg(long)]
        octal: bool,
        /// Assemble even if the listing seems to be of another version of the BCD
        #[arg(long)]
        force: bool,
        /// Hidden: disassemble and reassemble every BCD under a directory and compare
        #[arg(long, hide = true)]
        archive_test: bool,
    },
    /// Debug a Pilot world like Xerox's Sword: a machine over teledebug (NetHub or pcap), or a boot/outload image
    Sword(sword::SwordArgs),
    /// Compile a TIP table (.TIP) into its compiled form (.TIPC)
    Tip {
        /// The .TIP source
        source: PathBuf,
        /// The output .TIPC (default: the source name + "C")
        output: Option<PathBuf>,
        /// Mark the table opaque (as TIP.CreatePlaceholder/opaque callers do)
        #[arg(long)]
        opaque: bool,
        /// Write the macro-expanded source to standard output instead
        #[arg(long)]
        expand: bool,
    },
    /// Decompile a compiled TIP table (.TIPC) back to TIP source
    Untip {
        /// The .TIPC file
        tipc: PathBuf,
        /// Output .TIP source (default: standard output)
        output: Option<PathBuf>,
    },
    /// Build a .messages file from a text listing (as written by unmsg)
    Msg {
        /// The text listing
        source: PathBuf,
        /// The output .messages file (default: the listing's name with .messages)
        output: Option<PathBuf>,
    },
    /// List a .messages file as editable text
    Unmsg {
        /// The .messages file
        messages: PathBuf,
        /// Output listing (default: standard output)
        output: Option<PathBuf>,
    },
    /// Pack a host file or directory into a GlobalView PC File Access (NSInterop) file
    Pcfa {
        /// The file or directory (a directory becomes an NSFile folder)
        input: PathBuf,
        /// The interop file (default: the input's name with .VP added)
        output: Option<PathBuf>,
        /// Make the top folder an NSFile application instead of a folder
        #[arg(long, conflicts_with = "ns_type")]
        application: bool,
        /// NSFile type for the top item (a number, decimal or 0x hex)
        #[arg(long = "type", value_parser = parse_number)]
        ns_type: Option<u32>,
        /// Ignore the .nsinterop sidecars unpcfa writes (make every attribute afresh)
        #[arg(long)]
        no_meta: bool,
    },
    /// Unpack a GlobalView PC File Access (NSInterop) file into a host file or directory
    Unpcfa {
        /// The interop file
        input: PathBuf,
        /// The file or directory to create (default: the item's NS name, in the current directory)
        output: Option<PathBuf>,
        /// Do not write the .nsinterop sidecars that let pcfa rebuild the file exactly
        #[arg(long)]
        no_meta: bool,
        /// Record applications as applications in the sidecars, so pcfa packs them as
        /// applications again (by default an application becomes a plain folder)
        #[arg(long)]
        keep_applications: bool,
    },
    /// Unpack a serialized Star/ViewPoint folder file copied off an 8010 floppy
    #[command(long_about = "Unpack a serialized Star/ViewPoint file, folder or application folder into a host file or directory.\n\
\n\
These are the files produced when extractXeroxFloppy copies a floppy's folder or application\n\
folder as one file. Only segment 0 of a segmented file is written as the host file, as in unpcfa.")]
    Unflop {
        /// The serialized folder file
        input: PathBuf,
        /// The file or directory to create (default: the item's NS name, in the current directory)
        output: Option<PathBuf>,
    },
}

fn parse_number(s: &str) -> std::result::Result<u32, String> {
    match s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Some(h) => u32::from_str_radix(h, 16),
        None => s.parse(),
    }
    .map_err(|e| format!("{s:?}: {e}"))
}

fn main() {
    let cli = Cli::parse();
    if let Err(e) = run(cli.cmd) {
        eprintln!("mesatools: {e:#}");
        std::process::exit(1);
    }
}

fn write_out(path: &Option<PathBuf>, text: &str) -> Result<()> {
    match path {
        Some(p) => std::fs::write(p, text).with_context(|| format!("writing {}", p.display())),
        None => {
            use std::io::Write;
            std::io::stdout().write_all(text.as_bytes())?;
            Ok(())
        }
    }
}

fn default_dir(input: &Path, suffix: &str) -> PathBuf {
    let stem = input.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "out".into());
    input.with_file_name(format!("{stem}.{suffix}"))
}

#[allow(clippy::too_many_arguments)]
fn run_bind(config: PathBuf, output: Option<PathBuf>, search: Vec<PathBuf>, switches: Option<String>, code: Option<String>,
    symbols: Option<String>, defines: Vec<String>, time: Option<String>, source_version: Option<String>,
    creator: Option<String>, like: Option<PathBuf>) -> Result<()> {
    let src = std::fs::read(&config).with_context(|| format!("reading {}", config.display()))?;
    let mut o = bind::default_options(&config);
    o.search.extend(search);
    // switches, as BcdControl reads them
    let mut copy_all = false;
    if let Some(sw) = &switches {
        let mut sense = true;
        for c in sw.chars() {
            match c.to_ascii_lowercase() {
                '-' | '~' => { sense = !sense; continue; }
                'c' => o.copy_code = sense,
                's' => o.copy_symbols = sense,
                'a' => { copy_all = sense; if sense { o.copy_code = true; o.copy_symbols = true; } }
                'e' | 'p' | 'd' | 'w' => {}
                _ => bail!("unknown Binder switch {c}"),
            }
            sense = true;
        }
    }
    if code.is_some() { o.copy_code = true; }
    if symbols.is_some() { o.copy_symbols = true; }
    let out = output.unwrap_or_else(|| config.with_extension("bcd"));
    o.bcd_name = out.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let root = config.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let set_ext = |n: &str, ext: &str| if n.contains('.') { n.to_string() } else { format!("{n}.{ext}") };
    if o.copy_code {
        if let Some(c) = code {
            let c = set_ext(&c, "code");
            if !c.eq_ignore_ascii_case(&o.bcd_name) { o.code_name = Some(c); }
        }
    }
    if o.copy_symbols && !(copy_all && symbols.is_none()) {
        let s = set_ext(symbols.as_deref().unwrap_or(&root), "symbols");
        if !s.eq_ignore_ascii_case(&o.bcd_name) { o.symbol_name = Some(s); }
    }
    o.copy_all = copy_all;
    for d in defines {
        let (k, v) = d.split_once('=').with_context(|| format!("-D wants Id=file, not {d}"))?;
        o.args.push((k.to_string(), v.to_string()));
    }
    if let Some(l) = like {
        let b = bcd::Bcd::read(&l)?;
        let v = b.version().0;
        o.net = (v[0] >> 8) as u8;
        o.host = v[0] as u8;
        o.time = (v[2] as u32) << 16 | v[1] as u32;
        o.binder_version = b.creator().0;
        if let Some(f) = b.file(b.source_file()) { o.source_version = f.version.0; }
    }
    if let Some(t) = time {
        let s = bind::parse_stamp(&t)?;
        o.net = (s[0] >> 8) as u8;
        o.host = s[0] as u8;
        o.time = (s[2] as u32) << 16 | s[1] as u32;
    }
    if let Some(s) = source_version { o.source_version = bind::parse_stamp(&s)?; }
    if let Some(s) = creator { o.binder_version = bind::parse_stamp(&s)?; }
    let source_name = o.source_name.clone();
    let r = bind::bind(&src, o)?;
    eprint!("{}", r.log);
    if r.errors > 0 {
        bail!("Binding {source_name}: {} error(s), {} warning(s); no output written", r.errors, r.warnings);
    }
    std::fs::write(&out, words::to_bytes(&r.bcd)).with_context(|| format!("writing {}", out.display()))?;
    let dir = out.parent().map(Path::to_path_buf).unwrap_or_default();
    for (name, w) in r.code_file.iter().chain(r.symbol_file.iter()) {
        let p = dir.join(name);
        std::fs::write(&p, words::to_bytes(w)).with_context(|| format!("writing {}", p.display()))?;
        println!("wrote {}", p.display());
    }
    println!("Binding {source_name}: {} modules, {} configs, {} pages{} -> {}", r.n_modules, r.n_configs, r.n_pages,
        if r.warnings > 0 { format!(", {} warning(s)", r.warnings) } else { String::new() }, out.display());
    Ok(())
}

/// Parse Mesa compiler switches: letters, each negated by a - or ~ before it.
fn parse_switches(s: &str) -> Vec<(char, bool)> {
    let mut out = Vec::new();
    let mut neg = false;
    for c in s.chars() {
        match c {
            '-' | '~' => neg = !neg,
            c if c.is_ascii_alphabetic() => { out.push((c.to_ascii_lowercase(), !neg)); neg = false }
            _ => {}
        }
    }
    out
}

fn run_compile(source: PathBuf, output: Option<PathBuf>, search: Vec<PathBuf>, switches: String, tree: bool,
        debug_pass: Option<u32>, header_text: Option<PathBuf>, mesa: u32) -> Result<()> {
    let text = std::fs::read(&source).with_context(|| format!("reading {}", source.display()))?;
    let header_text = match header_text {
        Some(p) => std::fs::read(&p).with_context(|| format!("reading {}", p.display()))?
            .into_iter().map(|c| if c == b'\n' { b'\r' } else { c }).collect(),
        None => Vec::new(),
    };
    if tree {
        let r = compile::compile(&text, &compile::Options { tree })?;
        if let Some(t) = &r.tree { print!("{t}"); }
    }
    let out_path = output.unwrap_or_else(|| source.with_extension("bcd"));
    let file_name = |p: &Path| p.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let mtime = std::fs::metadata(&source).and_then(|m| m.modified()).map(bind::mesa_time).unwrap_or(0);
    let mut search = search;
    if search.is_empty() { search.push(source.parent().map(Path::to_path_buf).unwrap_or_default()) }
    let opts = mesac::Options {
        switches: parse_switches(&switches),
        search,
        source_name: file_name(&source),
        object_name: file_name(&out_path),
        source_version: mesac::symtab::Stamp { net: 0, host: 0, time: mtime },
        debug_pass,
        header_text,
        // any time before the first change (mesac::compilers) stands for them all
        compiler: if mesa < 14 { 1 } else { 0 },
        ..Default::default()
    };
    let r = mesac::compile(&text, &opts)?;
    eprint!("{}", r.log);
    print!("{}", r.debug);
    let name = source.display();
    if let Some(obj) = &r.object {
        std::fs::write(&out_path, obj).with_context(|| format!("writing {}", out_path.display()))?;
    }
    if r.errors > 0 {
        bail!("{name}: {} error(s), {} warning(s)", r.errors, r.warnings);
    }
    eprintln!("{name} -- source {} lines, code {} bytes, frame {} words, {} links, {} warning(s) -> {}",
        r.source_lines, r.object_bytes, r.object_frame_size, r.link_count, r.warnings, out_path.display());
    Ok(())
}

fn run_assemble(listing: PathBuf, bcd: Option<PathBuf>, output: Option<PathBuf>, module: Option<String>, raw: bool,
        octal: bool, force: bool) -> Result<()> {
    let text = std::fs::read_to_string(&listing).with_context(|| format!("reading {}", listing.display()))?;
    let name = listing.display().to_string();
    // without a BCD, a full listing brings its own
    let embedded = if bcd.is_none() { asm::embedded_bcd(&text, &name, octal)? } else { None };
    let given = match &bcd { Some(p) => Some(bcd::Bcd::read(p)?), None => None };
    let b = given.as_ref().or(embedded.as_ref().map(|e| &e.bcd));
    let opts = asm::Options { module, octal, force };
    if raw {
        let (bytes, report) = asm::assemble_raw(b, &text, &name, &opts)?;
        let out = output.unwrap_or_else(|| listing.with_extension("bin"));
        std::fs::write(&out, &bytes).with_context(|| format!("writing {}", out.display()))?;
        print!("{report}");
        println!("{} bytes -> {}", bytes.len(), out.display());
        return Ok(());
    }
    let Some(b) = b else {
        bail!("{name} is a code-only listing (from --code-only or an older mesatools): it holds the code, but not the links, imports and exports, entry vectors,\n\
            version stamps or symbols a BCD needs. Either\n  \
            - give the BCD it was made from: assemble {name} ORIGINAL.bcd\n  \
            - list the BCD again with `disassemble`, whose listings now assemble on their own\n  \
            - or use --raw for the code bytes alone");
    };
    let same = |a: &Path, b: &Path| match (a.canonicalize(), b.canonicalize()) { (Ok(x), Ok(y)) => x == y, _ => a == b };
    let out = output.unwrap_or_else(|| {
        let o = listing.with_extension("bcd");
        // never write over the original: the BCD given, or for a full listing one of its name
        let original = match &bcd { Some(p) => same(&o, p), None => o.exists() };
        if original {
            let stem = o.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            o.with_file_name(format!("{stem}.assembled.bcd"))
        } else { o }
    });
    if let Some(e) = &embedded {
        // a BCD of definitions has no code to assemble
        let (file, report) = if asm::parse_listing(&text, &name, octal)?.is_empty() { (e.bcd.file.clone(), String::new()) }
            else { let a = asm::assemble_into(b, &text, &name, &opts)?; (a.file, a.report) };
        std::fs::write(&out, words::to_bytes(&file)).with_context(|| format!("writing {}", out.display()))?;
        print!("{report}");
        println!("{} -> {}", if e.is_original(&file) { "word for word the BCD the listing was made from" }
            else { "edited: differs from the BCD the listing was made from" }, out.display());
        return Ok(());
    }
    let a = asm::assemble_into(b, &text, &name, &opts)?;
    std::fs::write(&out, words::to_bytes(&a.file)).with_context(|| format!("writing {}", out.display()))?;
    print!("{}", a.report);
    println!("{} byte{} changed -> {}", a.changed, if a.changed == 1 { "" } else { "s" }, out.display());
    Ok(())
}

fn not_yet(what: &str, why: &str) -> Result<()> {
    bail!("{what} is not implemented yet.\n{why}")
}

/// A file given with --symbols.
fn read_symbols(p: &Path) -> Result<disasm::SymSource> {
    let bytes = std::fs::read(p).with_context(|| format!("reading {}", p.display()))?;
    let words = words::to_words(&bytes);
    let bcd = bcd::Bcd::parse(&words).ok();
    Ok(disasm::SymSource { name: p.display().to_string(), words, bcd })
}

fn run(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::Info { bcd, verbose } => {
            let b = bcd::Bcd::read(&bcd)?;
            print!("{}", info::describe(&b, verbose));
            Ok(())
        }
        Cmd::Disassemble { bcd, output, symbols, module, octal, code_only, full: _ } => {
            let b = bcd::Bcd::read(&bcd)?;
            let mut syms = Vec::new();
            for s in &symbols {
                syms.push(read_symbols(s)?);
            }
            let opts = disasm::Options { octal, module };
            let mut text = disasm::disassemble(&b, &syms, &opts)?;
            if !code_only {
                match asm::full_section(&b, &text) {
                    Ok(rest) => text.push_str(&rest),
                    Err(e) => eprintln!("warning: the listing holds the code only, and needs the BCD to assemble: {e}"),
                }
            }
            write_out(&output, &text)
        }
        Cmd::Decompile { input, output, symbols, module, mut search, once, dump_symbols, archive_test } => {
            if archive_test { print!("{}", decomp::check::run(&input)?); return Ok(()); }
            let mut syms = Vec::new();
            for s in &symbols { syms.push(read_symbols(s)?); }
            let bytes = std::fs::read(&input).with_context(|| format!("reading {}", input.display()))?;
            let name = input.display().to_string();
            let mut whole = None;
            let units = match bcd::Bcd::parse(&words::to_words(&bytes)) {
                Ok(b) => decomp::input::from_bcd(&b, &name, &syms, module.as_deref()),
                Err(e) if input.extension().is_some_and(|x| x.eq_ignore_ascii_case("bcd")) => return Err(e),
                Err(_) => {
                    let text = String::from_utf8_lossy(&bytes);
                    match asm::embedded_bcd(&text, &name, false)? {
                        // a full listing has the whole BCD, symbols too
                        Some(e) => { whole = Some(words::to_bytes(&e.bcd.file)); decomp::input::from_bcd(&e.bcd, &name, &syms, module.as_deref()) }
                        None => decomp::input::from_listing(&text, &name, &syms, module.as_deref(), false)?,
                    }
                }
            };
            let mut text = String::new();
            search.extend(input.parent().map(|p| if p.as_os_str().is_empty() { PathBuf::from(".") } else { p.to_path_buf() }));
            let mut units = units.into_iter().map(|(_, u)| Ok(decomp::input::Unit { search: search.clone(), ..u? })).collect::<anyhow::Result<Vec<_>>>()?;
            decomp::emit::learn(&mut units);
            for u in units {
                if dump_symbols { if let Some(s) = &u.syms { text += &mesac::log::debug::dump_symtab(s); } }
                else {
                    let done = if once || u.syms.is_none() { None } else { match decomp::ways::checked(&u, whole.as_ref().unwrap_or(&bytes)) {
                        Ok(r) => Some(r),
                        Err(why) => { eprintln!("{}: not compiled again: {why}", u.name); None }
                    } };
                    match done {
                        Some((o, same, of)) => { eprintln!("{}: compiled again, {same} of {of} procedures give the original's code", u.name); text += &o.text; }
                        None => text += &decomp::emit::module(&u).text,
                    }
                }
            }
            write_out(&output, &text)
        }
        Cmd::Unbind { bcd, output } => {
            let b = bcd::Bcd::read(&bcd)?;
            let dir = output.unwrap_or_else(|| default_dir(&bcd, "unbound"));
            let report = unbind::unbind(&b, &dir)?;
            print!("{report}");
            Ok(())
        }
        Cmd::Bind { config, output, search, switches, code, symbols, defines, time, source_version, creator, like } =>
            run_bind(config, output, search, switches, code, symbols, defines, time, source_version, creator, like),
        Cmd::Unboot { boot, output, split } => {
            let dir = output.unwrap_or_else(|| default_dir(&boot, "unbooted"));
            let report = boot::unboot(&boot, &dir, split)?;
            print!("{report}");
            Ok(())
        }
        Cmd::Makeboot { bcd, output, parm, bcds, search, ls_modules, ls_bcds, processes, boot_switches, switches, time, like, mesa } => {
            let time = match time { Some(t) => Some(u32::from_str_radix(t.trim_start_matches("0x"), 16).context("--time is hex Pilot seconds")?), None => None };
            let o = makeboot::Options { main: bcd, output, parms: parm, bcds, search, ls_modules, ls_bcds, n_processes: processes,
                boot_switches, switches, time, like, mesa };
            let r = makeboot::makeboot(&o)?;
            print!("{}", r.report);
            Ok(())
        }
        Cmd::Compile { source, output, search, switches, tree, debug_pass, header_text, mesa, archive_test } => {
            if archive_test {
                let r = harness::run(&source, &search)?;
                print!("{r}");
                return Ok(());
            }
            run_compile(source, output, search, switches, tree, debug_pass, header_text, mesa)
        }
        Cmd::Assemble { listing, bcd, output, module, raw, octal, force, archive_test } => {
            if archive_test {
                print!("{}", asm::archive_test(&listing)?);
                return Ok(());
            }
            run_assemble(listing, bcd, output, module, raw, octal, force)
        }
        Cmd::Sword(a) => sword::run(a),
        Cmd::Tip { source, output, opaque, expand } => {
            let src = std::fs::read(&source).with_context(|| format!("reading {}", source.display()))?;
            if expand {
                let e = tip::gpm(&src).with_context(|| source.display().to_string())?;
                let e: Vec<u8> = e.into_iter().map(|c| if c == b'\r' { b'\n' } else { c }).collect();
                return write_out(&None, &String::from_utf8_lossy(&e));
            }
            let t = tip::compile(&src, opaque).with_context(|| source.display().to_string())?;
            let out = output.unwrap_or_else(|| { let mut p = source.clone().into_os_string(); p.push("C"); PathBuf::from(p) });
            std::fs::write(&out, tip::write(&t)).with_context(|| format!("writing {}", out.display()))?;
            println!("{}", out.display());
            Ok(())
        }
        Cmd::Untip { tipc, output } => {
            let b = std::fs::read(&tipc).with_context(|| format!("reading {}", tipc.display()))?;
            let t = tip::read(&b).with_context(|| tipc.display().to_string())?;
            let name = tipc.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            write_out(&output, &tip::decompile(&t, &name))
        }
        Cmd::Unmsg { messages, output } => {
            let bytes = std::fs::read(&messages).with_context(|| format!("reading {}", messages.display()))?;
            let f = messages::MessageFile::parse(&words::to_words(&bytes)).with_context(|| messages.display().to_string())?;
            let name = messages.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            write_out(&output, &f.to_text(&name))
        }
        Cmd::Msg { source, output } => {
            let text = std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
            let f = messages::MessageFile::from_text(&text).with_context(|| source.display().to_string())?;
            let out = output.unwrap_or_else(|| source.with_extension("messages"));
            std::fs::write(&out, words::to_bytes(&f.to_words())).with_context(|| format!("writing {}", out.display()))?;
            println!("{}", out.display());
            Ok(())
        }
        Cmd::Pcfa { input, output, application, ns_type, no_meta } => {
            let ns_type = if application { Some(pcfa::TYPE_APPLICATION) } else { ns_type };
            let i = pcfa::pack(&input, &pcfa::PackOptions { ns_type, no_meta })?;
            let out = output.unwrap_or_else(|| {
                let mut n = input.file_name().map(|n| n.to_os_string()).unwrap_or_else(|| "out".into());
                n.push(".VP");
                input.with_file_name(n)
            });
            std::fs::write(&out, i.to_bytes()).with_context(|| format!("writing {}", out.display()))?;
            println!("{}: {}", out.display(), pcfa::describe(&i));
            Ok(())
        }
        Cmd::Unpcfa { input, output, no_meta, keep_applications } => {
            let d = std::fs::read(&input).with_context(|| format!("reading {}", input.display()))?;
            let i = pcfa::parse(&d).with_context(|| input.display().to_string())?;
            let out = output.unwrap_or_else(|| PathBuf::from(pcfa::host_name(i.root.entry.name())));
            let u = pcfa::unpack(&i, &out, !no_meta, keep_applications)?;
            println!("{}: {} (written as files: {}, folders: {}, from applications: {})", out.display(),
                pcfa::describe(&i), u.files, u.folders, u.applications);
            Ok(())
        }
        Cmd::Unflop { input, output } => {
            let d = std::fs::read(&input).with_context(|| format!("reading {}", input.display()))?;
            let root = unflop::parse(&d).with_context(|| input.display().to_string())?;
            let out = output.unwrap_or_else(|| PathBuf::from(pcfa::host_name(&root.name)));
            let u = unflop::unpack(&root, &out)?;
            println!("{}: {} (written as files: {}, folders: {}, from applications: {})", out.display(),
                unflop::describe(&root), u.files, u.folders, u.applications);
            Ok(())
        }
    }
}
