# Tool details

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

## bind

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

## makeboot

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

## compile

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

## unboot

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

## unbind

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

## disassemble

- Opcode names and lengths come from the Mesa 14 compiler's `OpTable.mesa`
  and `ESCAlpha.mesa`.
- Flow analysis starts from the entry vector and the catch entry vector,
  follows jumps and `JIB`/`JIW` jump tables, and prints whatever it doesn't
  reach as data: the prefix, catch tables, jump tables and strings.
- External calls (`EFCn`, `EFCB`, `LLKB`, and so on) are labeled with their
  link: `Interface[item]` or `Module.entry`.
- Procedure names come from symbol segments (STHeader 8140/8100).
- Checked against Xerox Lister `.cl` listings.

## tip and untip

`tip` is a port of Tajo 15's TIPTableBuilder and GPMImpl, which is Strachey's
General Purpose Macrogenerator: `[DEF,name,(body)]`, `[name,args]` and `~n`.
`untip` reads the compiled form that TIPTable.mesa documents.

All 20 TIP/TIPC pairs in the FX sources compile byte-for-byte to the shipped
`.TIPC`, both Small and Fast tables. Decompiling and recompiling each `.TIPC`
also reproduces it exactly. Macros and comments are not stored in a `.TIPC`,
so decompiled source has them expanded.

## msg and unmsg

The `.messages` layout was reverse-engineered; see `docs/formats.md`.

- Strings are XString runs. Japanese character sets are converted to and
  from Unicode via JIS X 0208.
- All 13 `.messages` files in the FX sources round-trip.
- 12 of them are word-for-word identical except for the unused bytes at the
  end of pages. In the 13th, the messages are written in a different order
  in the file.
  
## sword

Not implemented. Teledebugging also requires XNS/PUP over Npcap or Dodo NetHub. Sword will be a tool with both an interactive TUI interface, as well as a CLI/JSON based interface for automation.
  
## pcfa and unpcfa

GlobalView PC File Access keeps NS files on the PC in NSInterop
("interoperability") format: a 512-byte header, then the serialized NS file.

```
mesatools unpcfa FILE.VP [OUT] [--no-meta]
mesatools pcfa DIR-OR-FILE [OUT.VP] [--application | --type N] [--no-meta]
```

- `unpcfa` writes a file's data segment as a host file and a folder as a
  host directory, recursively. An application (a folder whose NSFile type
  is 4387, 0x1123) becomes a plain directory. The default output is the
  item's NS name in the current directory. Modification times are set from
  modifiedOn.
- `pcfa` packs a host file as one NS file (type 0 unless `--type`), or a
  directory as an NSFile folder with its contents mapped recursively.
  `--application` makes the top folder an application. The default output
  is the input's name with `.VP` added.
- Names are XString; on the host they use the text form of `unmsg` (JIS X
  0208 characters as Unicode, `\x2F` for `/`).

### Sidecars

What a host file system cannot hold goes into hidden sidecars, unless you
pass `--no-meta`. That covers createdOn, the header, the attribute block,
the other segments of a document and the order of a folder's children.

- A file `F` gets `.F.nsinterop` next to it. It holds the file's interop
  entry without the data segment's bytes.
- A folder `D` gets `D/.nsinterop`, which holds:
  - the folder's own entry;
  - for the top folder of a file, the container header;
  - the host names of its children, in order, one per line.

When a sidecar is present, `pcfa` uses it and updates only what changed on
the host:
- the data, with its sizes;
- modifiedOn, when the host time differs;
- the name, when the host file was renamed;
- the children and their count.

New items get a fresh attribute block in the form GlobalView writes. The
user name is GlobalView's default `BWS:BWS:CatalogImpl`. File IDs are
numbered from 1.

### Format

This comes from GlobalView's own NSInterop modules in the GVWin boot file,
checked against the archive's installation media. The modules are
NSInteropHeaderImpl, NSInteropAttrImpl, NSInteropTarImpl and
NSTranslateImpl. Numbers are big-endian, and times are Xerox seconds since
1901 (Unix + 2177452800; 0x7E059280 means "none").

Header fields:

| offset | field |
|---|---|
| 0x00 | seal 0x17EE (0x0A65 for type 0x1100), header version 1 |
| 0x04 | stored date |
| 0x08 | entry size, header included (the whole file for a container) |
| 0x0C | NSFile type |
| 0x10 | createdOn |
| 0x14 | modifiedOn |
| 0x18 | stored size (each segment rounded up to 512, summed; 0 for a folder) |
| 0x1C | name (100 bytes), length at 0x80, XString context at 0x82 |
| 0x86 | NSFile version |
| 0x88 | copy level: 0 = folder tree follows, 1 = one file follows |
| 0x89 | isDirectory |
| 0x8A | number of children |
| 0x92 | client data length (≤ 360), data at 0x96 |
| 0x1FE | 0xFFFF |

A file (copy level 1) is followed by:
- a segment table: length, attribute block length, then (length, ID) for
  each segment;
- the attribute block (1024 or 2048 bytes);
- the segments.

Segment 0 is the data; documents have more segments.

A folder or application (copy level 0) is followed by tar entries. Each
entry is a tar header followed by a copy-level-1 entry. The tar header has
the name made PC-safe, a blank checksum and type `0`:
- `:`, `=` and `@` are doubled;
- bytes from 0xC0 up become `=` plus a code letter, and 0x80 to 0xBF become
  `@` plus a code letter;
- control characters and ``space!"$&'()*-/;<>?[\]^`{|}~`` become `:` plus a
  code letter.

The entries are the folder itself, then everything in it, in pre-order; each
folder's child count gives the nesting.

The attribute block starts with a fixed part:

| offset | field |
|---|---|
| 0x0C | file ID |
| 0x14 | size in bytes |
| 0x24 | version |
| 0x2C | parent ID |
| 0x34 | type |
| 0x3C | createdOn |
| 0x40 | (another time, usually modifiedOn) |
| 0x44 | modifiedOn |
| 0x4C | number of children |

After the fixed part comes a directory at 0x8A of (type, flags and end
offset) entries, followed by their values:
- the name;
- createdBy, filedBy and modifiedBy (Clearinghouse names);
- readBy;
- the access lists;
- an internal record;
- application-defined attributes.

### Tested

- Unit tests round-trip files and nested folders, including JIS names, an
  empty folder and an empty file:
  - `pcfa` then `unpcfa` gives the same tree and times;
  - with sidecars, a second `pcfa` gives the identical file;
  - changed and added files are picked up.
- With `PCFA_SAMPLES` set to a directory of interop files, `cargo test
  pcfa` reads every one and writes it back byte for byte, then runs
  `unpcfa` and `pcfa` and checks that the result is identical. The 117
  sample files in the archive's media pass, including:
  - folders;
  - two applications inside a folder;
  - documents with four segments;
  - a 2048-byte attribute block;
  - files from an older writer.

### Limits

- 104 installation files in the media use a folder container that is not
  GlobalView's tar layout (possibly compressed or split over disks).
  `unpcfa` reports them as unsupported.
- The meaning of several fixed attribute fields, the internal record and the
  directory flags is not known. A freshly made attribute block copies
  GlobalView's values, but it has not been tried in GlobalView itself.
