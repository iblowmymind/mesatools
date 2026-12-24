//! The Mesa 14 compiler, passes 2 to 5, ported from the Xerox sources.
//!
//! Pass 1 (scanner and parser) is in `crate::compile`; `adapter` moves its
//! result into the tables here. Every Mesa module becomes an `impl Compiler`
//! block, and the tables keep their original word layouts (see `symtab`), so
//! the symbol segment and BCD written at the end are the ones the original
//! compiler wrote.
//!
//! # Conventions (all modules follow these)
//!
//! * The compiler's own symbol table is `self.own` (dataPtr.ownSymbols, the
//!   `syms`/`h` of most modules); ComData is `self.data`.
//! * SymbolOps, LiteralOps and TreeOps procedures that take no callback are
//!   `SymTab` methods named in snake case: `self.own.under_type(t)`,
//!   `self.own.push_node(nn::APPLY, 2)`, `self.own.lit_find(v)`. Those that
//!   take a Scan, Map or Test are `Compiler` methods (`self.scan_list(t, &mut
//!   |c, t| c.p3_foo(t))`), see `treeops`.
//! * A Mesa procedure exported from an interface becomes a `Compiler` method
//!   named `<prefix>_<snake_case name>`, with the prefix of its interface:
//!   CLog `log_`, Copier `copier_`, Types `types_`, SymLiteralOps `symlit_`,
//!   P3/P3S/P3POps `p3_`, P4 `p4_`, everything of pass 5 (P5, P5S, P5U, P5L,
//!   P5F, CodeDefs, Stack, PeepholeDefs, Counting, OpTableDefs) `p5_`, and
//!   CompilerUtil keeps the names below (`p2_unit`, `table_out`, ...). A
//!   private procedure gets its module's prefix instead (Pass3D `p3d_`,
//!   Pass4Xa `p4xa_`, VarMove `p5vm_`, ...).
//! * Module variables live in the `State` struct of the pass's module
//!   (`self.p3`, `self.p4`, `self.p5`, ...).
//! * Types: CARDINAL, NAT, indexes and WORD/UNSPECIFIED values are `u32`
//!   (kept to 16 bits when stored), INTEGER is `i32`, LONG CARDINAL is `u32`,
//!   LONG INTEGER `i32`, BOOLEAN `bool`, Tree.Link `Link`, NodeName `u32`
//!   (constants in `symtab::nn`), enumerations `u32` constants in a module.
//! * A SIGNAL that is caught and RESUMEd becomes a returned flag (see
//!   `SymTab::fill_ctx_se`) or a field the handler sets; an ERROR that is
//!   never caught is a `panic!`.
//! * Records written with omitted fields are zeroed first, then filled.
//! * A SymbolTable.Handle parameter that is the compiler's own table
//!   (dataPtr.ownSymbols, the usual `syms`/`h`) is dropped. One that names a
//!   table the Copier read from another module's BCD is a `usize` index into
//!   `self.ext` (and `H::Ext(i)` where `treeops` takes an `H`).
//! * TreeOps Decode*/Encode* and SymbolOps To*/From* are identity casts here
//!   (everything is `u32`), so just use the value; ToBitAddr/FromBitAddr are
//!   `BitAddress::from_unspec`/`to_unspec`.
//! * STRING, LONG STRING and String.SubString parameters are `&[u8]`; a
//!   string result is `Vec<u8>`.
//! * A record type an interface declares (P3.Attr, P4.Attr, P4.Prop, P5's
//!   Lexeme and Var, ...) is a Rust struct (Copy, Clone, Default, Debug) of
//!   the same CamelCase name in that interface's module (`pass3`, `pass4`,
//!   `pass5`, ...), with snake_case fields. A Mesa enumeration is a set of
//!   `u32` constants in a submodule named after it in snake case.
//! * Several results become a tuple, in order; VAR or POINTER TO results
//!   become results too.
//! * Copier signals (FileProblem, FileVersion, FileVersionMix,
//!   TableRelocated, CopyingInline, UnknownModule) are handled inside the
//!   Copier the way Pass3 and Pass3B handled them (log, then resume), and
//!   their callers ignore them.
//! * Each port agent writes only its own modules. A call into a procedure
//!   another agent owns that does not exist yet gets a `todo!()` body with the
//!   signature these rules give it in `stubs/<agent>.rs`; the stubs are
//!   deleted when the work is merged.

pub mod alloc;
pub mod symtab;
pub mod treeops;
pub mod litops;
pub mod symops;
pub mod symext;
pub mod comdata;
pub mod symlit;
pub mod sequencer;
// Agent-owned modules.
pub mod log;
pub mod prefill;
pub mod adapter;
pub mod types;
pub mod copier;
pub mod pass2;
pub mod pass3;
pub mod pass4;
pub mod objout;
pub mod ieee;
pub mod pass5;

#[allow(unused_imports)]
pub use symtab::{nn, Link, L, SymTab};
#[allow(unused_imports)]
pub use treeops::H;

/// The object file as it is written: a byte stream with a position, like
/// the Pilot Stream the compiler wrote through (GetIndex/SetIndex/PutWord/
/// PutBlock). Words are big-endian, as on the D-machines.
#[derive(Clone, Debug, Default)]
pub struct ObjStream {
    pub bytes: Vec<u8>,
    pub pos: usize,
}

impl ObjStream {
    pub fn get_index(&self) -> u32 { self.pos as u32 }
    pub fn set_index(&mut self, i: u32) {
        self.pos = i as usize;
        if self.bytes.len() < self.pos { self.bytes.resize(self.pos, 0) }
    }
    pub fn put_byte(&mut self, b: u8) {
        if self.pos < self.bytes.len() { self.bytes[self.pos] = b } else { self.bytes.push(b) }
        self.pos += 1;
    }
    pub fn put_word(&mut self, w: u16) { self.put_byte((w >> 8) as u8); self.put_byte(w as u8) }
    pub fn put_words(&mut self, ws: &[u16]) { for &w in ws { self.put_word(w) } }
    pub fn put_bytes(&mut self, bs: &[u8]) { for &b in bs { self.put_byte(b) } }
    pub fn len(&self) -> u32 { self.bytes.len() as u32 }
    /// The word at byte index `i` (for rereading what was written).
    pub fn word_at(&self, i: u32) -> u16 {
        let i = i as usize;
        ((self.bytes.get(i).copied().unwrap_or(0) as u16) << 8) | self.bytes.get(i + 1).copied().unwrap_or(0) as u16
    }
}

/// What `compile` is asked to do.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Compiler switches ('a'..'z'), as Mesa's /switches; `None` keeps the default.
    pub switches: Vec<(char, bool)>,
    /// Directories searched for the BCDs of DIRECTORY entries.
    pub search: Vec<std::path::PathBuf>,
    /// File map entries: interface name -> file name.
    pub file_map: Vec<(String, String)>,
    /// The source file's name (as recorded in the symbols, e.g. "Foo.mesa").
    pub source_name: String,
    /// The object file's name (e.g. "Foo.bcd").
    pub object_name: String,
    /// The source version stamp (net, host, time in Pilot seconds).
    pub source_version: symtab::Stamp,
    /// The object version stamp; zero means derive one from the source stamp.
    pub object_version: symtab::Stamp,
    /// Print the tree and symbols after the given pass (the /debug pass), if any.
    pub debug_pass: Option<u32>,
    /// Text written into the BCD right after its header, as Xerox's own builds
    /// did with a copyright notice (CR, notice, CR); padded to a whole word.
    pub header_text: Vec<u8>,
    /// The compiler to imitate, by the time in its version stamp (Pilot
    /// seconds, as a BCD's creator stamp holds it); 0 means Mesa 14's own.
    /// The compilers Star and the Pilots before 14 were built with, and the
    /// Mesa 14 compilers before its release, laid out symbol tables in ways
    /// that `compilers` lists, and `predates` tells which apply.
    pub compiler: u32,
}

/// The compilers at which the symbol tables a module compiles to changed, by
/// the time in their version stamps.
pub mod compilers {
    /// 14-Aug-86, the first Mesa 14 compiler: global frames leave the MDS
    /// unless /o asks for it, LONG STRING becomes a predefined type, and an
    /// included module's name is entered in the hash table before its file's.
    /// This one compiler also names the interface files in the BCD's file
    /// table with ".bcd" on.
    pub const MESA_14: u32 = 0xA10B_B1D0;
    /// 9-Apr-87, the first compiler in the archive with machine-dependent
    /// record layouts (MDRDefs); the one before it is of 5-Mar-87. A RECORD's
    /// tree gains a son holding its layout, and MACHINE DEPENDENT no longer
    /// passes from a record to the variants, sequences and enumerations
    /// written inside it.
    pub const MD_LAYOUTS: u32 = 0xA245_2F9A;
    /// 16-Jun-86 and 19-Jul-86: Mesa 14 development compilers that already
    /// predefine LONG STRING. (The Daisy tools' compiler of 8-Jul-86, between
    /// them, is of the older line and doesn't.)
    pub const EARLY_LONG_STRING: [u32; 2] = [0xA0BD_C8C5, 0xA0E8_2F50];
}

impl Options {
    /// Whether the compiler to imitate is older than the one stamped `t`.
    pub fn predates(&self, t: u32) -> bool { self.compiler != 0 && self.compiler < t }

    /// Whether LONG STRING is a predefined type, as from Mesa 14 on.
    pub fn predefines_long_string(&self) -> bool {
        !self.predates(compilers::MESA_14) || compilers::EARLY_LONG_STRING.contains(&self.compiler)
    }
}

/// The result of a compilation.
#[derive(Clone, Debug, Default)]
pub struct Outcome {
    /// The compiler log (errors and warnings), as the Mesa compiler wrote it.
    pub log: String,
    pub errors: u32,
    pub warnings: u32,
    pub source_lines: u32,
    /// The object file (BCD with code and symbols), when there were no errors.
    pub object: Option<Vec<u8>>,
    pub object_bytes: u32,
    pub object_frame_size: u32,
    pub link_count: u32,
    /// Debug printout (tree and symbols), when asked for.
    pub debug: String,
    /// The Other bodies (by index in the body table) that got no code, so no
    /// relOffset: the Xerox compiler left theirs unspecified.
    pub unset_rel_offsets: Vec<u32>,
    /// How often the text names each import and global, which says where they
    /// are, in the order they were counted in: 0 for a procedure imported, 1
    /// for something else imported, 2 and its words for a global.
    pub mentions: Vec<(u32, String, u32)>,
    /// How often each variable of a procedure is named, and then those of the
    /// blocks in it, which have no name.
    pub locals: Vec<(String, Vec<(String, u32)>)>,
}

/// The whole compiler state for one compilation.
pub struct Compiler {
    pub own: SymTab,
    /// Symbol tables read from other modules' BCDs (Copier).
    pub ext: Vec<Option<SymTab>>,
    pub data: comdata::ComData,
    pub opts: Options,
    /// The source text.
    pub source: Vec<u8>,
    /// The object file being written.
    pub obj: ObjStream,
    /// Debug printout.
    pub debug: String,
    pub log: log::State,
    pub copier: copier::State,
    pub p2: pass2::State,
    pub p3: pass3::State,
    pub p4: pass4::State,
    pub objout: objout::State,
    pub p5: pass5::State,
}

impl Compiler {
    pub fn new(source: Vec<u8>, opts: Options) -> Compiler {
        Compiler {
            own: SymTab::default(), ext: Vec::new(), data: comdata::ComData::default(), opts, source,
            obj: ObjStream::default(), debug: String::new(),
            log: Default::default(), copier: Default::default(), p2: Default::default(), p3: Default::default(),
            p4: Default::default(), objout: Default::default(), p5: Default::default(),
        }
    }
}

/// Compile one Mesa source module.
pub fn compile(source: &[u8], opts: &Options) -> anyhow::Result<Outcome> {
    let mut c = Compiler::new(source.to_vec(), opts.clone());
    c.compile_action()
}
