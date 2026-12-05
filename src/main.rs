//! mesatools: a multi-tool for Xerox Mesa / Pilot object files.
#![allow(dead_code)]

mod bcd;
mod boot;
mod config;
mod disasm;
mod info;
mod keys;
mod messages;
mod opcodes;
mod symbols;
mod tip;
mod unbind;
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
    },
    /// Split a bound configuration BCD into its module BCDs plus the C/Mesa .config that binds them
    Unbind {
        /// The bound .bcd
        bcd: PathBuf,
        /// Output directory (default: <name>.unbound)
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Link module BCDs into a configuration BCD by a C/Mesa .config (the Binder; not yet implemented)
    Bind {
        /// The .config source
        config: PathBuf,
        /// The output .bcd
        output: PathBuf,
        /// Directories searched for the component .bcd files (default: the .config's directory)
        #[arg(short = 'I', long = "search")]
        search: Vec<PathBuf>,
    },
    /// Extract a Pilot boot file's loaded configurations: bound BCDs with their code, split module BCDs and .config files
    Unboot {
        /// The .boot file
        boot: PathBuf,
        /// Output directory (default: <name>.unbooted)
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Do not also unbind each configuration into module BCDs
        #[arg(long)]
        no_split: bool,
    },
    /// Build a Pilot boot file from a bound BCD and a MakeBoot parameter file (not yet implemented)
    Makeboot {
        /// The bound configuration .bcd
        bcd: PathBuf,
        /// MakeBoot parameter (.bootmesa) file
        params: Option<PathBuf>,
        /// The output .boot
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Compile a Mesa source module into a BCD (not yet implemented)
    Compile { source: PathBuf, output: Option<PathBuf> },
    /// Teledebug a remote Pilot machine like Sword (not yet implemented)
    Sword { host: String },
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
    /// Turn a folder into a ViewPoint application (not yet implemented)
    Applize { folder: PathBuf, output: Option<PathBuf> },
    /// Turn a ViewPoint application into a folder (not yet implemented)
    Unapplize { app: PathBuf, output: Option<PathBuf> },
    /// Serialize a directory into GlobalView PC File Access form (not yet implemented)
    Pcfa { input: PathBuf, output: Option<PathBuf> },
    /// Deserialize GlobalView PC File Access form into a directory (not yet implemented)
    Unpcfa { input: PathBuf, output: Option<PathBuf> },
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

fn not_yet(what: &str, why: &str) -> Result<()> {
    bail!("{what} is not implemented yet.\n{why}")
}

fn run(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::Info { bcd, verbose } => {
            let b = bcd::Bcd::read(&bcd)?;
            print!("{}", info::describe(&b, verbose));
            Ok(())
        }
        Cmd::Disassemble { bcd, output, symbols, module, octal } => {
            let b = bcd::Bcd::read(&bcd)?;
            let mut syms = Vec::new();
            for s in &symbols {
                let bytes = std::fs::read(s).with_context(|| format!("reading {}", s.display()))?;
                let words = words::to_words(&bytes);
                let bcd = bcd::Bcd::parse(&words).ok();
                syms.push(disasm::SymSource { name: s.display().to_string(), words, bcd });
            }
            let opts = disasm::Options { octal, module };
            let text = disasm::disassemble(&b, &syms, &opts)?;
            write_out(&output, &text)
        }
        Cmd::Unbind { bcd, output } => {
            let b = bcd::Bcd::read(&bcd)?;
            let dir = output.unwrap_or_else(|| default_dir(&bcd, "unbound"));
            let report = unbind::unbind(&b, &dir)?;
            print!("{report}");
            Ok(())
        }
        Cmd::Bind { .. } => not_yet("bind", "See README.md, 'Status'."),
        Cmd::Unboot { boot, output, no_split } => {
            let dir = output.unwrap_or_else(|| default_dir(&boot, "unbooted"));
            let report = boot::unboot(&boot, &dir, !no_split)?;
            print!("{report}");
            Ok(())
        }
        Cmd::Makeboot { .. } => not_yet("makeboot", "Use 'unboot' for the reverse direction. See README.md, 'Status'."),
        Cmd::Compile { .. } => not_yet("compile", "The Mesa compiler is about 44,000 lines of Mesa (AMesa/14.0/Compiler); see README.md, 'Status'."),
        Cmd::Sword { .. } => not_yet("sword", "See README.md, 'Status'."),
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
        Cmd::Applize { .. } | Cmd::Unapplize { .. } => not_yet("applize/unapplize",
            "An application is a folder whose NSFile type is changed; outside ViewPoint it only exists inside\n\
             a PC File Access (NSInterop) file, whose format is not yet known (see 'pcfa'). See README.md, 'Status'."),
        Cmd::Pcfa { .. } | Cmd::Unpcfa { .. } => not_yet("pcfa/unpcfa",
            "PC File Access stores files in NSInterop format (a 512-byte header, then the serialized NS file).\n\
             Only the NSInterop interface is available, not its implementation or sample files. See README.md, 'Status'."),
    }
}
