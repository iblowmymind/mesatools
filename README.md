# mesatools

A command-line multi-tool for Xerox Mesa / Pilot object files: BCDs, Pilot
boot files, symbol tables, TIP tables and ViewPoint/GlobalView message files.
It handles the formats of Mesa 11 to 15, XDE, ViewPoint and GlobalView, which
are BCD version 6103, BootFile version 103 and PrincOps 4.0 code.

```bash
cargo build --release
```

```bash
./target/release/mesatools --help
```

```bash
./target/release/mesatools unboot --help
```

## Commands

| Command | Does |
|---|---|
| `info BCD [-v]` | Prints a BCD's header and tables: configurations, modules, imports, exports, segments, files, spaces and frame packs. `-v` adds export items and link fragments. |
| `disassemble BCD [OUT] [-s SYMBOLS]... [-m MODULE] [--octal]` | Disassembles each module's code, naming procedures from the module's own symbols, a `.symbols` file, or a module `.bcd` that carries symbols. |
| `unbind BCD [-o DIR]` | Splits a bound configuration BCD into one BCD per module, plus a reconstructed C/Mesa `.config`. |
| `unboot BOOT [-o DIR] [--split]` | Extracts every configuration MakeBoot loaded into a Pilot boot file as a stand-alone bound BCD with its code, and writes its `.config`. It also writes `BOOT.bootmesa`, the MakeBoot parameters rebuilt from the image, and the `makeboot` command that remakes the boot file. With `--split` it also unbinds each configuration into module BCDs. |
| `tip SOURCE.TIP [OUT.TIPC] [--opaque] [--expand]` | Compiles a TIP table. `--expand` only runs the GPM macro pass. |
| `untip TABLE.TIPC [OUT.TIP]` | Decompiles a compiled TIP table into TIP source. |
| `unmsg FILE.messages [OUT.txt]` | Lists a `.messages` file as editable text. |
| `msg LISTING.txt [OUT.messages]` | Builds a `.messages` file from such a listing. |
| `bind CONFIG [-o OUT] [-I DIR]... [-s SWITCHES] [--symbols FILE] [--code FILE] [--like OLD.bcd]` | Binds module and configuration BCDs into a bound BCD by a C/Mesa `.config`, as the Mesa 14 Binder does. |
| `makeboot BCD [-b BCD]... [-p PARM.bootmesa]... [-o OUT] [-s SWITCHES] [--like OLD.boot]` | Loads bound BCDs into a Pilot boot file, as the Mesa 14 MakeBoot does. |
| `compile SOURCE.mesa [--tree]` | Runs the Mesa 14 compiler's pass 1: it scans and parses the module, reports syntax errors with the compiler's error recovery and messages, and builds the parse tree. `--tree` prints the tree. It doesn't write a BCD yet. |
| `sword`, `applize`/`unapplize`, `pcfa`/`unpcfa` | Not implemented yet. See [Status](#status). |

Examples:

```bash
mesatools unboot BWSDove.boot -o dove
```

```bash
mesatools dis dove/BWSStuff/QuickSortImpl.bcd
```

```bash
mesatools dis Fetch.bcd -s Fetch.symbols
```

```bash
mesatools unbind PCPSPrinting.bcd
```

```bash
mesatools bind WSTool.config -I ../bcds
```

```bash
mesatools makeboot BWSStuff.bcd -b DoveSpecific.bcd -b OtherGuys.bcd -p BWSPilot.bootmesa -p Dove.bootmesa
```

```bash
mesatools unmsg ContainerList.3.2a.US.messages cl.txt
```

```bash
mesatools msg cl.txt ContainerList.3.2a.US.messages
```

```bash
mesatools untip Scrollbar.TIPC Scrollbar.TIP
```

```bash
mesatools tip Scrollbar.TIP
```

## How the pieces fit

- The Compiler turns one `.mesa` module into one module BCD.
- The Binder links module BCDs into a configuration BCD (a bound BCD)
  according to a C/Mesa `.config`. Bound BCDs nest, so a configuration can
  contain other configurations.
- The Packager can rearrange the code of a bound BCD's modules into shared
  code segments.
- MakeBoot loads one or more bound BCDs into a virtual-memory image and
  writes it as a `.boot` file. `BWSDove.boot` holds BWSStuff, DoveSpecific,
  OtherGuys and a few one-module BCDs.

`unboot` reverses MakeBoot and `unbind` reverses the Binder. Both directions
are architecturally possible, with the limits listed below.

### bind

`bind` is a port of the Mesa 14 Binder (AMesa/14.0/Binder): the C/Mesa
scanner and parser, semantic entries, loading and naming, link resolution
(including dummy gfis for outer imports), and the BCD writer. It handles
nested configurations, `PACK`, `LINKS: CODE/FRAME`, `EXPORTS ALL`, named
instances, `THEN` exports, CONTROL lists and the Binder's switches:

- Code is copied into the output BCD by default and symbols are not.
- `-s s` copies symbols into `<config>.symbols`, `-s a` copies both into the
  BCD itself, and `-s -c` leaves code in the component files.
- `--code FILE` and `--symbols FILE` copy into separate files, like the
  Binder's `code:` and `symbols:` switches.

Component BCDs are found as `<name>.bcd` in the `.config`'s directory and the
`-I` directories. The Binder took the output's version stamp from the new
file's create time and the processor ID. `--like OLD.bcd` takes the version,
creator and source stamps from an existing BCD instead, so the output can be
compared with it.

Tested against the FX source tree. For each bound BCD whose `.config` is
beside it, the component BCDs with the right version stamps were gathered and
the configuration rebound with `--like`:

- 29 of the 55 outputs are byte-for-byte identical, except for the unused
  bytes after the tables on the last table page.
- In the other 8 that bind, every differing byte is memory the Binder never
  initialized. One is the pad byte at the end of the string table, which
  comes from the previous table's storage. The rest are in the last page of a
  copied code segment, past the end of the component file the Binder read.
  Every module, segment, link and string is the same.
- 18 cannot be bound because component BCDs with the right stamps are not in
  the tree. Their errors are the Binder's "cannot be opened" messages and
  the errors that follow from them.

### makeboot

`makeboot` is a port of the Mesa 14 MakeBoot (AMesa/14.0/MakeBoot) and the
parts of Pilot's loader it runs (LoaderCoreImplA/B with MakeBoot's own
LoadedMem, LoadState and VM). It follows the original step by step:

1. It builds the PDA, the AV, SD and ESC trap pages, the local frame heap
   (`FRAMEWEIGHT` and `FRAMEPAGES`) and the global frame table.
2. It loads each BCD: frame packs and global frames, code mapped by segment,
   control lists, export records, and import binding, including binding
   back to earlier BCDs. Then it writes the load state.
3. It sets the WART start link and the NOTRAP modules.
4. It classifies pages from the `.bootmesa` RESIDENT, RESIDENTDESCRIPTOR and
   IN lists, lays out the start list's spaces and swap units, and assigns
   backing pages.
5. It writes the boot file: the header, map entries and trailers, the
   boot-loaded pages, then the swappable pages.

Arguments:

- `-p` takes `.bootmesa` parameter files, processed in order, with the
  original keywords and syntax.
- `-b` adds further BCDs to load after the main one.
- `--ls-modules`, `--ls-bcds`, `--processes` and `--boot-switches` are
  MakeBoot's command-line keys.
- `-s` takes MakeBoot's switches: `c` code links, `d` debug listing, `g`
  germ, `u` utility Pilot.
- `--time` sets the build time. Without it, the build time is now.

Each space entry in the start list ends in two words that MakeBoot never set.
They are zero unless `--like OLD.boot` copies them, together with the build
time, from an existing boot file.

Tested by round trip. Each boot file was unbooted, which also rebuilds its
parameter file (see [unboot](#unboot)), and was made again with the
`makeboot` command `unboot` writes into `unboot.txt`.

For the `BWSDove.boot` of GlobalView 3.2.3.8 (437 modules in 5 BCDs) and of
ViewPoint 2.0 (423 modules in 4 BCDs), the output has the same length as the
original, and every word is identical except the tail of the start list's
last page. That is storage MakeBoot never initialized: 107 and 179 words, and
each page appears twice in the file. This covers the following, all identical:

- every frame, link and GFT entry;
- the load state;
- the start list;
- the backing-page layout;
- every code page.

The germ path (`-s g`) and code links (`-s c`) are ported but untested,
because no germ or code-links boot file was available to compare against.
The loadmap is a short summary, not MakeBoot's listing.

### compile

`compile` is a port of the front end of the Mesa 14 compiler
(AMesa/14.0/Compiler): the Scanner, the LALR Parser with its error
recovery, and Pass1T, whose 256 reduction rules build the parse tree. It is
driven by the compiler's own parse tables. `src/mesatab.bin` holds the table
words of MesaTab.bcd, which PGS generated from MesaTab.grammar, so it accepts
exactly the language the compiler accepted.

- Syntax errors are printed as the compiler printed them: the source line, a
  `↑` under the error, then `Syntax Error [index]` and the text the
  recovery deleted or inserted. After 25 errors it prints `... Parse
  abandoned.`. Scanner errors such as `invalid number` follow the same
  format.
- `--tree` prints the tree in Debug.PrintTree's format. Node numbers follow
  the compiler's chunk allocator, so they should match the original's. The
  exception is predeclared type symbols such as `INTEGER`, which pass 1 gets
  from the symbol table. They print as `INTEGER[?]`.

It was tested on 2,567 `.mesa` files from mesa-archive and the FX sources.
Of these, 2,562 parse with no
errors. The other 5 contain real syntax errors: ErrorTab.mesa is missing a
comma, ExecServer.mesa a `THEN`, and the two Java DataStream files spell
`UNCOUNTED` as `UNCOUTED`. No output was compared against the original
compiler, because none was available to run.

Passes 2 to 5 are not ported: declarations and type checking, code
generation, the symbol table and the BCD writer. So `compile` checks syntax
and shows the tree, but it does not produce a BCD.

### unboot

`unboot` reads the boot file's page map, adds the start list's self-backed
spaces, reads the load state (LoadStateFormat 6113), and copies each loaded
BCD out of virtual memory.

Each module's code is found through its global frame table entry. The code
segment start is the codebase minus the module's code offset. Each code
segment is copied back to the file page its segment record names, so the
extracted BCD is the file MakeBoot read, and `makeboot` can rebuild the boot
file from it. A segment that doesn't fit there is appended to the file and its
record is rewritten to point at it.

Symbol segments are not in boot files. They stay references to their
`.symbols` files.

`unboot` also writes `BOOT.bootmesa`, MakeBoot's parameters as far as the
image records them, and puts a `makeboot` command line that uses it at the end
of `unboot.txt`:

- WART, NOTRAP, and the RESIDENT, RESIDENTDESCRIPTOR and IN code and frame
  packs come from the start list's swap units and the global frame table.
- MDSBASE, PROCESSES, PDAPAGES, STATEVECTORSIZE and STATEVECTORCOUNT come from
  the start list header. GFT and LOCALFRAMEPAGES come from the system data.
- FRAMEPAGES and FRAMEWEIGHT, with the lists' END or INDIRECT ends, are worked
  out from the local frame heap. `unboot` walks the AV lists, then finds the
  weights whose layout under MakeBoot's DivideAllocationArea gives exactly
  those frames. For the Dove boot files these are the weights in Xerox's
  `BWSPilotGuam.bootmesa`.
- LOADSTATEMODULES and LOADSTATEBCDS are worked out from the load state's
  header by undoing the rounding up to whole pages.
- CODEBASE is the lowest page that holds code. MakeBoot only uses it as a lower
  bound, so the original value may be lower (the Dove files' was 2000B). Both
  values lay the code out the same way.

The file rebuilds the same image, but it is not the original text. Comments,
the order and grouping of the lists, RESERVEDVM, and parameters that had no
effect are not recorded in a boot file. It was tested on three Dove boot
files, each run through `unboot` and then the `makeboot` command it wrote. Each
result differs from its original only in the start-list words MakeBoot never
set (see [makeboot](#makeboot)).

Tested on the BWSDove.boot of GlobalView 3.2.3.8 and of ViewPoint 2.0:

- 5 and 4 configurations respectively.
- 437 and 423 modules respectively.
- 55 extracted modules have the same version stamp as a module BCD in the
  FX source tree. All 1,356 of their procedures disassemble to the same
  instructions as the separately compiled modules. 1,310 listings are
  identical. In the other 46, one listing runs longer than the other
  because the Packager placed the procedures in a different order and a
  listing runs on to the next label; the instructions they share are
  identical.

### unbind

Each split module keeps its version stamp, entry vector, frame size and code,
copied verbatim at the same offset. So its symbols still match, and its code
disassembles exactly like the separately compiled module. Validated with
PCPSPrinting/UXPIOImpl.

The module's link fragment is rewritten to refer to the module's own
imports:

- A link that the Binder left pointing at one of the configuration's imports
  becomes an import of that interface.
- A link that the Binder resolved to another module of the configuration
  becomes an import of that **module**. Bound BCDs don't record which
  interface item the link was.
- The configuration's EXPORTS are given to the modules that implement them.

Interfaces bound inside the configuration and never exported are not in the
bound BCD, so they can't be restored. Neither can comments, renamings or
nested configurations' own IMPORTS and EXPORTS. Apart from those, the
reconstructed `.config` has the original's IMPORTS, EXPORTS, CONTROL list,
LINKS option, component order and nesting.

In a packaged bound BCD a module's code has no length. The Packager may move
its procedures anywhere after its 4-word prefix in a shared segment, so a
split module carries the whole segment. The disassembler then shows only the
code reachable from the module's entries.

### disassemble

- Opcode names and lengths come from the Mesa 14 compiler's `OpTable.mesa`
  and `ESCAlpha.mesa`.
- Flow analysis starts from the entry vector and the catch entry vector,
  follows jumps and `JIB`/`JIW` jump tables, and prints whatever it doesn't
  reach as data: the prefix, catch tables, jump tables and strings.
- External calls (`EFCn`, `EFCB`, `LLKB`, and so on) are labeled with their
  link: `Interface[item]` or `Module.entry`.
- Procedure names come from symbol segments (STHeader 8140/8100).
- Checked against Xerox Lister `.cl` listings.

### tip and untip

`tip` is a port of Tajo 15's TIPTableBuilder and GPMImpl, which is Strachey's
General Purpose Macrogenerator: `[DEF,name,(body)]`, `[name,args]` and `~n`.
`untip` reads the compiled form that TIPTable.mesa documents.

All 20 TIP/TIPC pairs in the FX sources compile byte-for-byte to the shipped
`.TIPC`, both Small and Fast tables. Decompiling and recompiling each `.TIPC`
also reproduces it exactly. Macros and comments are not stored in a `.TIPC`,
so decompiled source has them expanded.

### msg and unmsg

The `.messages` layout was reverse-engineered; see `docs/formats.md`.

- Strings are XString runs. Japanese character sets are converted to and
  from Unicode via JIS X 0208.
- All 13 `.messages` files in the FX sources round-trip.
- 12 of them are word-for-word identical except for the unused bytes at the
  end of pages. In the 13th, the messages are written in a different order
  in the file.

## Status

| Command | Status |
|---|---|
| `bind` | Done. See [bind](#bind). |
| `makeboot` | Done. See [makeboot](#makeboot). |
| `compile` | Pass 1 only. See [compile](#compile). Passes 2–5 are not ported. |
| `sword` | Not implemented. Teledebugging speaks the Pilot teledebug protocol over Ethernet (PUP/XNS). From a PC it could run over a raw-Ethernet capture library or a dodo NetHub connection. That's possible, but it's a project of its own. |
| `pcfa`/`unpcfa` | Not implemented. GlobalView PC File Access stores files in NSInterop "interoperability" format: a 512-byte header (stored date, sizes, NS type, dates, name, version, copy level, client data), then the serialized NS file. The FX sources have NSInterop's interface but not its implementation, so the header's byte layout is unknown. One or two sample files would be enough to finish it. |
| `applize`/`unapplize` | Not implemented. An application is a folder whose NSFile type has been changed. Outside ViewPoint it only exists inside such an interop file, so it depends on `pcfa`. |

## Layout

| File | Contents |
|---|---|
| `src/bcd.rs` | BCD reader and writer (`Builder`) |
| `src/info.rs` | `info` and link naming |
| `src/disasm.rs`, `src/opcodes.rs` | Disassembler |
| `src/symbols.rs` | Symbol segments |
| `src/bind.rs` | `bind`, a port of the Binder |
| `src/unbind.rs`, `src/config.rs` | `unbind` and `.config` reconstruction |
| `src/boot.rs` | Boot files and `unboot` |
| `src/bootparm.rs` | Rebuilding a `.bootmesa` from a boot file |
| `src/makeboot.rs` | `makeboot`, a port of MakeBoot |
| `src/compile.rs`, `src/mesatab.bin` | `compile`: the compiler's Scanner, Parser and Pass1T, and its parse tables |
| `src/tip.rs`, `src/keys.rs` | TIP tables and GPM |
| `src/messages.rs`, `src/xstring.rs`, `src/jis0208.txt` | `.messages` files and XString text |
| `docs/formats.md` | Format notes |

## Credits

Formats and algorithms come from the Xerox Mesa and Pilot sources in yokwe's
mesa-archive: BcdDefs, the Binder (BcdControl, BcdLoad, BcdBind, BcdWrite and their companions), MakeBoot (MBMain, MBParse, MBScript, MBOutput, MBVMemory and their companions), LoaderCoreImplA/B, the compiler's Scanner, Parser, Pass1T, TreePack and Debug, LoadStateFormat, BootFile, StartList, PrincOps,
OpTable, ESCAlpha, TIPTable, TIPTableBuilder, GPMImpl and Keys. They were
cross-checked against yokwe's mesa-emulator (guam) and Fuji Xerox
ViewPoint/GlobalView sources. Xerox and Fuji Xerox material is theirs; this
repository contains original code, generated tables of opcode and key
names, a JIS X 0208 table and, in `src/mesatab.bin`, the Mesa 14
compiler's parse tables, copied from MesaTab.bcd.

MIT licence.
