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
- `-I` adds directories to search for BCDs, parameter files and code files.
- `--time` sets the build time. Without it, the build time is now.
- `--mesa 11`, `12` or `13` builds as the MakeBoots before Mesa 14 did, for
  the Pilots that Star OS 5.2 and its kin were built on (see Pilots before 14
  below). `--mesa 14`, the default, and `15` are the Mesa 14 MakeBoot.

MakeBoot never set some start list words: the last two words of each space
entry, and the rest of the start list's last page after its end. They are
zero unless `--like OLD.boot` copies them, together with the build time, from
an existing boot file. A space entry takes its two words from the entry at the
same place in `OLD.boot` when that entry describes the same pages.

### Pilots before 14

The Pilots before 14 have no global frame table. Each global frame sits in
the MDS behind a 4-word overhead (PrincOps.GlobalOverhead: a zero, the
GlobalWord, and the code base), and links name frames directly. With
`--mesa` below 14, `makeboot` builds that world:

- A frame is the BCD's frame size plus the 4-word overhead. Each frame pack
  gets whole MDS pages, with 4 words of slack for a small pack and for the
  modules outside any pack. Only a resident pack (`RESIDENT: FRAMEPACK`, or a
  `GLOBALFRAME` naming one of its modules) gives the rest of its last page to
  the local frame heap.
- A procedure link is [frame + 1, pc], a signal link [frame, entry], and an
  unbound link [1, 0]. The GlobalWord has `shared` set when an earlier module
  uses the same code segment, `codelinks` with `-s c`, and `started` on the
  WART module.
- Control lists and fingers come from the frame heap (the AV), and the top
  control list is left as the BCD gives it.
- Code segments are mapped in the order their first module meets them.
- A BCD's code may stay in the files it was bound from (the Binder without
  `/c`). `makeboot` finds those files by name in the current directory, the
  `-I` directories and the BCD's own directory, and checks their version
  stamps when they are BCDs.
- In the load state, a BCD's `exports` bit is set only when it exports
  something.
- No page of the boot file goes to a global frame table, and a boot-loaded
  BCD that misses the run of backing pages keeps none.

Tested by round trip. Each boot file was unbooted, which also rebuilds its
parameter file (see [unboot](#unboot)), and was made again with the
`makeboot` command `unboot` writes into `unboot.txt`.

34 of the 35 boot files in the Mesa archive (AMesa 14.0 to 15.0.3 and APilot
15.0.1 to 15.3) come back byte for byte. These include the utility Pilot
boots: Othello, the offline diagnostics, MiniMugger and the Pilot tests. The
35th, AMesa/14.0's VMTest.boot, holds a load state BCD that `unboot` can't
read.

Three Star OS 5.2 boot files, built with `--mesa 12`:

- PrometheusDlion.boot comes back byte for byte.
- SetTimeDLion.boot keeps its code in two other files. Built from its own BCD,
  with that code in SetTimeConfig.bcd and BasicHeadsDLion.bcd beside it, it
  comes back byte for byte.
- StarDLion.boot (11 BCDs, 821 modules): the header and all 370 boot-loaded
  pages are identical. The 118 words that differ are code segment file
  references in BCD pages, which `unboot` points at the code it copied into
  each BCD. SetTimeDLion.boot built from `unboot`'s output differs in the same
  way, in 10 words.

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

The germ path (`-s g`) is ported but untested, because no germ was
available to compare against. Code links (`-s c`) are tested only on the
Star OS 5.2 boot files.
The loadmap is a short summary, not MakeBoot's listing.

## compile

`compile` is a port of the whole Mesa 14 compiler (AMesa/14.0/Compiler). It
turns one `.mesa` module into a module BCD with its code and symbol segment,
as the original wrote it.

```
mesatools compile Foo.mesa --search ../bcds --search ../more -o Foo.bcd
mesatools compile FooDefs.mesa --switches "-b" --header-text COPYRIGHT.txt
mesatools compile Foo.mesa --tree            # pass 1 only: print the parse tree
mesatools compile Foo.mesa --debug-pass 3    # tree and symbols after pass 3 on
mesatools compile Foo.mesa --mesa 13         # as the compilers before Mesa 14 did
```

- Pass 1 (`src/compile.rs`) is the Scanner, the LALR Parser with its error
  recovery, and Pass1T. It is driven by the compiler's own parse tables:
  `src/mesatab.bin` holds the table words of MesaTab.bcd, which PGS
  generated from MesaTab.grammar.
- Passes 2 to 5 (`src/mesac`) are Pass2, the symbol copier that reads the
  DIRECTORY's interface BCDs, Pass3 (declarations, types, expressions,
  inline expansion), Pass4 (layout, constants, the BCD tables) and Pass5
  (code generation, the peephole optimizer, cross jumping and the final
  code), then ObjectOut and TableOut. Every Mesa module is an `impl
  Compiler` block with the same procedures, and the tables keep their word
  layouts, so the symbol segment is the original's word for word.
- Interfaces are found by file name in the `--search` directories (the
  source's directory first). A missing one, or one of the wrong version, is
  reported as the compiler reported it.
- Errors and warnings print in the compiler's format: the message, then
  `at Proc[index]:` and the source line.
- `--switches` takes Mesa's compiler switches (`b` bounds checks, `n` nil
  checks, `j` cross jumping, `s`, `o`, `w` and the rest; `-` before a letter
  turns it off).
- `--header-text` puts a text file right after the BCD header, as Xerox's
  builds did with their copyright notice.
- `--mesa 11`, `12` or `13` compiles as the compilers before Mesa 14 did,
  the ones Star OS 5.2 and the Pilots before 14 were built with (see Older
  compilers below). `--mesa 14`, the default, and `15` are the Mesa 14
  compiler.

### Tested

The test compiles each source of AMesa/14.0 that has its BCD next to it,
against the interface BCDs that BCD names, and compares the result with
the original BCD word for word: the header, every BCD table, the code and
every block of the symbol segment.

```
cargo build --release
./target/release/mesatools compile --archive-test SOURCE.mesa-OR-DIRECTORY
```

Each interface is found anywhere under the archive (`MESA_ARCHIVE`, by
default `../yokwe/mesa-archive/Source` as set in `src/harness.rs`) by file
name and version stamp. Our source and object version stamps, switches and
object file name are taken from the original. `MESAC_KEEP=DIR` keeps our
BCD, `MESAC_LOG=1` prints the whole compiler log and `MESAC_PANICS=1` keeps
panic messages.

Of the 785 sources with a BCD, 208 can't be tested because an interface
BCD of the right version isn't in the archive. Of the other 577, **574
compile to the original BCD word for word** (December 2026). The other
three:

- `DaybreakMicrocodeTools/Private/CPSymbolImpl` and `CPEvalImpl`: their
  BCDs were compiled before the edits logged at the end of the sources
  (May 1985, CP renamed to CPDefs and so on), so the sources name
  interfaces the BCDs never used. Not a compiler problem.
- `MesaBasics/Private/CommandPack`: cross jumping keeps the earlier of two
  identical code sequences where the original kept the later one.

The original compiler left a few fields uninitialized, so they hold
whatever an earlier compilation in the same session left in that table
page. The test takes the original's value for these, and only these:

- the public bit of pass 5 temporaries and of the implicit imports that
  Pass3B's SetDefaultImport makes (MakeCtxSe leaves it unspecified);
- the entryIndex, frameSize and frameOffset of INLINE procedure bodies;
- the relOffset of block bodies that got no code (inside an INLINE
  procedure, or dead code like `IF FALSE AND ...`);
- the pad byte after odd-length strings.

Some interface BCDs in the archive were written with records that lie past
the end of their table: BcdOpsExtras' inline bodies point to a block body
that its body table left out. The original compiler read those words from
the rest of the symbol segment, and so does the port.

### Older compilers

The compilers before Mesa 14 differ from it in four ways that show in the
BCD, and `--mesa 13` (or 11 or 12) makes all four:

- Global frames live in the MDS, as `/o` gives in Mesa 14, so `/o` is on
  and the module isn't marked as a new Mesa module.
- LONG STRING is not a predefined type, so the symbol table has no entry
  for it unless the module writes one.
- An included module's file name is entered in the hash table before the
  module's name.
- A RECORD's parse tree has no son for a machine-dependent layout (4 tree
  words per record), and MACHINE DEPENDENT on a record holds for the variant
  parts, variants, sequences and enumerations written inside it, so their
  records and enumerations are marked machine dependent too.

The Mesa 14 compilers made between August 1986 and its release took these
up one at a time, and `src/mesac/mod.rs` (`compilers`) lists when. The
archive test reads the compiler from each BCD's creator stamp and follows
it, so a BCD from any of them compiles as its own compiler made it.

Over the whole archive (AMesa and APilot, December 2026), by the compiler
in the BCD's creator stamp:

| Compiler | Testable | Word for word | Before `--mesa` |
| --- | --- | --- | --- |
| Before Mesa 14 (1983 to July 1986) | 1305 | 917 | 1 |
| Mesa 14 development (August 1986 to April 1987) | 283 | 249 | 146 |
| Mesa 14 (from 24 April 1987) | 1850 | 1812 | 1812 |

Most of the older modules that still miss were edited after they were
compiled, so their sources no longer match their BCDs:

- 297 differ first in a source index and start with a copyright line,
  which was added later. 240 of them match word for word once that line is
  taken out; the rest have other edits too.
- Others have `--LOG` where the original had `LOG` after END (it shows in
  the hash table), or an edited header comment.
- 23 modules from one compiler of January 1987 number their included files
  from where an earlier compilation in the same session left off (MD word
  7), which a single compilation can't know.

## unboot

`unboot` reads the boot file's page map, adds the start list's self-backed
spaces, reads the load state (LoadStateFormat 6113), and copies each loaded
BCD out of virtual memory.

Each module's code is found through its code base. Boot files lay that out
in one of two ways, and `unboot` takes the one under which the code bases
land on pages the image holds:

- Pilot 14 and later (the Mesa 14 MakeBoot): the load state holds global
  frame table handles, and the table holds each module's global frame and
  code base.
- Earlier Pilots, such as Star OS 5.2's: the load state holds the
  MDS-relative global frame itself, and the code base is in the frame's
  overhead, two words before the frame (PrincOps.GlobalOverhead). The boot
  procedure in the system data is then a [frame, pc] control link.

The code segment start is the code base minus the module's code offset. Each code
segment is copied back to the file page its segment record names, so the
extracted BCD is the file MakeBoot read, and `makeboot` can rebuild the boot
file from it. A segment that doesn't fit there is appended to the file and its
record is rewritten to point at it.

Symbol segments are not in boot files. They stay references to their
`.symbols` files.

A boot file can leave a loaded BCD out, as AMesa/14.0's VMTest.boot does.
Then `unboot` writes `bcdN.dis`, a listing of the code of that BCD's modules,
which `decompile` reads. It finds the modules through the load state and calls
them `M` and their handle (`M0114`). A module's procedures are the main body,
those that other modules' links name, and those that its code calls or makes a
descriptor of. A procedure that nothing in the boot file uses is not found.
On three boot files that do have their BCDs, this found 58% to 78% of the
procedures: 9,389, and 15 more that no entry vector has.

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
- The RESIDENT, RESIDENTDESCRIPTOR and IN lists also name each loaded BCD's
  own pages (`BCD [...]`), and code segments outside any code pack by their
  first module (`CODE [...]`).
- The boot switches in the start list header go on the command line as
  `--boot-switches`.
- A utility Pilot (MakeBoot's switch `u`) boot-loads every space and keeps the
  MDS resident. The command then has `-s u`.

For a boot file of an earlier Pilot, `BOOT.bootmesa` leaves out GFTBASE, GFT
and LOCALFRAMEPAGES, and the command has `--mesa 12` (11 and 13 build the
same). The GlobalWord's `codelinks` bit adds `-s c`. FRAMEPAGES and
FRAMEWEIGHT come from the frame heap in the MDS. The modules outside any
frame pack go in the lists as `GLOBALFRAME [module]` when their frames are
resident or boot loaded.

The file rebuilds the same image, but it is not the original text. Comments,
the order and grouping of the lists, RESERVEDVM, and parameters that had no
effect are not recorded in a boot file. For the tests, see
[makeboot](#makeboot).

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

Tested on Star OS 5.2 for the 8010 (bitsavers' `star_os_5.2`, seven floppies).
StarDLion.boot spans the three Workstation disks; the copy in its `raw` folder
holds only the first 600 of its 4961 pages, so it has to be put together from
the disks first.

- StarDLion.boot: 11 configurations and 821 modules. Every module's code base
  falls inside the segment its BCD names, in the same place as the other
  modules of that segment, and its prefix agrees with its BCD on the number
  of code links (the three table-compiled modules have no prefix). The boot
  procedure is PilotControl's.
- SetTimeDLion.boot and PrometheusDlion.boot: 1 configuration each, 93 and
  106 modules.
- All 11 configurations, and FDConversionConfig.autoload from the same
  disks, unbind with `--split`.
- The 35 boot files in the Mesa archive unboot to the same BCDs as before.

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
code reachable from the module's entries, and the constants that this code
copies into a frame.

## disassemble

- Opcode names and lengths come from the Mesa 14 compiler's `OpTable.mesa`
  and `ESCAlpha.mesa`.
- Flow analysis starts from the entry vector and the catch entry vector,
  follows jumps and `JIB`/`JIW` jump tables, and prints whatever it doesn't
  reach as data: the prefix, catch tables, jump tables and strings. A
  procedure that isn't in the entry vector, and that only a descriptor made in
  the code leads to (`DESC`, or `GA1` and `LIW pc`), is listed as
  `procedure 0x746`.
- External calls (`EFCn`, `EFCB`, `LLKB`, and so on) are labeled with their
  link: `Interface[item]` or `Module.entry`.
- Procedure names come from symbol segments (STHeader 8140/8100).
- An instruction cut off by the end of the code is listed as data.
- `--octal` listings say so in a `-- operands in octal` line, for `assemble`.
- Checked against Xerox Lister `.cl` listings.
- The rest of the BCD follows the code in hex, so that `assemble` needs only
  the listing. `--code-only` leaves it out.

## assemble

`assemble` turns a listing that `disassemble` wrote back into code. Edit the
listing (change an instruction, an operand or a data byte), then assemble it
into a BCD:

```
mesatools dis Foo.bcd Foo.dis
mesatools asm Foo.dis -o FooPatched.bcd
mesatools asm Foo.dis --raw -o Foo.bin     # the code bytes alone
```

A code-only listing (`dis --code-only`, or one an older mesatools wrote) also
needs the BCD it was made from:

```
mesatools dis Foo.bcd Foo.dis --code-only
mesatools asm Foo.dis Foo.bcd -o FooPatched.bcd
```

- A full listing ends with `--=` lines that hold every word of the file the
  listing itself doesn't give: the header, the tables, the symbols, and the
  code the disassembler didn't list. They are comments to anything else that
  reads listings. `--= object file: N words, crc X` comes first, then
  `--= OFFSET: words` in hex (`word*count` for a repeated word) under
  headings such as `--= table: links`. The words can be edited too.
- `assemble` says whether the result is word for word the BCD the listing
  was made from (by the crc) or an edited one. With no BCD to fill gaps
  from, a deleted line is an error.
- A code-only listing can't be turned into a BCD without the original. It lacks
  the interface version stamps, the module's flags and segments, exports and
  symbols, and `assemble` stops rather than make them up.

- A code-only listing holds a module's code, but not its links, entry vector, frame
  size or symbols. So `assemble` writes a copy of the BCD with the new code
  in place. The copy keeps the BCD's version stamp, so its symbols still
  match.
- Each line goes at the pc it is listed at. Nothing is relocated: an
  instruction that gets longer has to take the bytes of the lines after
  it (delete those lines), and one that gets shorter leaves the old bytes
  behind it unless you write `NOOP`s there. Two lines that write the same
  byte are an error.
- The mnemonic and operands are what count. The raw byte column is only
  used to check that the listing belongs to the BCD: if it disagrees with
  the BCD's code for many instructions, or the `-- code:` line gives
  another length, `assemble` stops (`--force` goes on anyway).
- Operands are decimal, or octal in a `--octal` listing (it says
  `-- operands in octal`, and `--octal` forces it). `0x` hex, `0o` octal and
  Mesa's `17B` and `10D` work anywhere. A two-byte operand can be one word
  (`LIW 0x1234`). A jump can give its target pc instead of a displacement:
  `JB -> 0x35f`, `JEBB 7 -> 0x1e`, `JEP 3 -> 0x26`; `J2`..`J8`, `JZ3` and the
  rest must then land where they jump.
- Undefined opcodes are written as the listing writes them: `?76` (octal),
  `ESC123B` and `ESC123B/L`.
- Data lines are hex bytes followed by their `|text|` column; a hand-written
  data line needs at least the `|`.
- When a BCD is given, bytes the listing leaves out keep its values. That covers the
  "bytes not reached" runs of packaged code and any line you delete.
- Lines past the end of a module's code make the code longer (a patch
  area: jump there, do the work, jump back), up to the end of the module's
  code segment, and not into another module's code. The module table's
  code length is updated. A segment is not given more pages.
- Code kept in a separate code file (the Binder's `code:` option) can't be
  assembled; the disassembler can't list it either.
- `--raw` writes one module's code bytes from pc 0. Without the BCD, the
  listing has to cover every byte, which it does for an unpackaged module.

### Tested

```
./target/release/mesatools assemble --archive-test ../yokwe/mesa-archive/Source
```

disassembles every BCD under the directory, in decimal and in octal,
assembles each listing back into its BCD and compares the result with the
original file word for word. It also rebuilds each unpackaged module's code
from its listing alone. On the archive (December 2026): all 2785 BCDs with
code (13015 modules, 5170 of them packaged, about 15.8 million instruction
lines) come back word for word, and all 7839 unpackaged modules (with a
unique name in their BCD) are rebuilt byte for byte from the listing alone.
All 4680 BCDs with modules, definitions included, also come back word for
word from their full listing alone, in decimal and in octal.

## decompile

`decompile` turns a module's code back into Mesa source:

```
mesatools decompile Foo.bcd Foo.mesa
mesatools decompile Foo.dis Foo.mesa
mesatools decompile Config.bcd -m Foo -s Foo.symbols
```

- The input is a module BCD, a bound configuration that has its code, or a
  listing written by `disassemble`. A full listing holds the whole BCD, so it
  gives the same source as the BCD. A `--code-only` listing has only code.
- Names, types, parameters, blocks and constants come from the symbols: the
  module's own symbol segment, or one given with `-s` (a `.symbols` file or
  a module BCD).
- Without symbols, procedures and variables get made-up names (`Proc3`,
  `arg0`, `g2`, `Module.item4`) and everything is UNSPECIFIED, so reaching
  into memory shows as LOOPHOLEs. That source is for reading. It isn't meant
  to compile. Some things are written only there:
  - `outer0` in a nested procedure is `v0` of the procedure around it, and
    `outerouter0` is one level further out. A comment names the procedure.
  - `At6Bits8To11` is a record whose field `f` is bits 8 to 11 of word 6.
  - `ProcAt746` is a procedure at pc 746H that the entry vector doesn't have.
  - `-- not in the listing --` follows a constant whose bytes the listing
    leaves out, so its value isn't known.
  - How many words a procedure takes and returns is worked out from its code and
    from all the calls of it in the file, so it can be wrong for a procedure of
    another file that is seldom called. Decompile a whole configuration at once
    rather than one of its modules.
- A procedure that is a variable's first value (`op: Op ← {RETURN[n + 1]}`) has
  no name in the symbols. It gets one from its entry number, `Proc3`, and is
  declared beside the variable.
- `w12` is a word of the frame that the symbols have no variable for.
- A comment says so when an ENABLE covers more statements than in the code. With
  symbols that is written only where nothing else would do.
- Modules of the XDE C compiler are written in Mesa too, since that is what the
  tools know: its instructions for bytes (`zMBP`, `zRBPx3`, `zWBPx3`: make a
  pointer to a byte, read a byte, write one) and its reals of four words are
  MACHINE CODE procedures. A `switch` becomes nested IFs, and calls can have
  other arguments than were declared.
- Comments, the layout, the names of temporaries (`t1`) and of labels
  (`L5`), and OPENs are not in a BCD.
- Calls of other modules' INLINE procedures are expanded in the code. The
  symbols still have the names the source used, so where the interface's BCD
  can be found (see `-I`), `decompile` compiles each of those procedures by
  itself and looks for the code it makes: `Space.PageFromLongPointer[p]`.
  An argument written `2 * CARDINAL.SIZE` is a constant that the original's
  compiler kept in a variable, which it does for one worked out late.
  INLINE procedures that it can't recognise appear as the code they became.
- Of the module's own INLINE procedures the symbols have the names and the
  types. What they do is recovered from the places where they were expanded:
  the table of where each statement begins gives all of an expansion the place
  of its call, and the variables in it have the names of its parameters. Each
  way of reading such a place is tried as the procedure's body, and the
  one that brings the callers' code closest to the original's is kept. One that
  can't be recovered has a comment with its type, and its calls appear as the
  code they became. The body can be longer than the source's, because
  what it calls is recovered only sometimes too.
- A monitor lock taken in a procedure that isn't an ENTRY one is written as an
  ENTRY INLINE procedure `Locked1` where that takes the same lock, and with
  `Enter` and `Exit` (as `ProcessOperations` has them) where not.
- `Bits2To7`, `Words3`, `LowHalf`, `BITAND` and the like are declared at the
  top of the module where the source needs them: a field of a word, a few
  words with no type, or an instruction.
- A procedure that can't be written keeps its heading, with
  `-- NOT DECOMPILED: Name: why` above it and `ERROR` for a body. The
  same lines are listed at the top of the file. The usual reasons are words
  of the frame that no variable is known for, and rare instructions.
- An ENABLE whose range ends within a statement is written as several, or as
  catch phrases of the calls it covers.
- `-I DIR` names a directory with the BCDs of the interfaces the module uses,
  for the defaults of their procedures' arguments and for INLINE procedures.
  The input's own directory
  is searched too.
- The output uses `←`. For the original compiler, that is `_`.
- `decompile` checks its source (not a `--code-only` listing's): it compiles it and compares each
  procedure's code with the original. For a procedure whose code differs, it
  tries other ways of writing the same thing (a RETURN or an ELSE, a statement
  after an IF or in its arms, a record as one value or part by part,
  `h.Get[x]` or `Interface.Get[h, x]`, statements that several paths share
  written once or in each, `a < b` or `a IN [0..b)`, and about 50 more), and
  keeps one when the code gets closer to the original's. Then it tries
  some of them again to get the module's links and globals into the
  original's order, which depends on how often the source names each. At the end it says
  how many procedures give the original's code. A procedure that doesn't
  compile is left as comments, with the compiler's message above it and `ERROR`
  for a body, so that the rest of the module does. This needs the interfaces
  (see `-I`). `--once` leaves it out, and is several times faster.

### Tested

```
./target/release/mesatools decompile --archive-test ../yokwe/mesa-archive/Source
```

decompiles every module BCD under the directory that is beside its source (or
the BCDs listed in a `.txt` file), if the archive has all its interfaces. It compares the source with the archive's original source
token by token, where that has the same procedure. Then it compiles the
decompiled source with `compile` and compares the code with the original
BCD's, procedure by procedure. `MESA_ARCHIVE` is where to look for the
interfaces and sources (several directories are separated by `:`),
`DECOMP_KEEP=DIR` keeps what it writes. A module whose interfaces can't all be
found is listed as skipped. With `DECOMP_ONCE=1` it doesn't look for other ways
of writing a procedure.

It was run on two sets in December 2026: mesa-archive, and fx_sources, a
separate collection of sources with their BCDs, of which 392
modules have code and all their interfaces.

| | mesa-archive | fx_sources |
|---|---|---|
| Modules | 1736 | 392 |
| Procedures | 32913 | 6904 |
| Procedures written | 32679 (99%) | 6837 (99%) |
| Modules with every procedure written | 1575 (91%) | 348 (89%) |
| Modules whose decompiled source compiles without errors | 1735 | 392 (all) |
| Tokens the same as in the original source, on average | 84% | 84% |

A module that compiles can still have procedures that weren't written. Those
whose source has errors that no other way of writing them avoids count as not
written: 112 in mesa-archive and 20 in fx_sources. The
procedures that were compiled again, compared with the original code:
instructions, catch phrases and the ranges of the ENABLEs all have to match.
Constants kept in the code are compared by what they hold, and procedures that
are used as values by name, because where they are in the module depends on the
other procedures.

| Compiled again | mesa-archive | fx_sources |
|---|---|---|
| Procedures | 32633 | 6837 |
| to the same instructions | 22328 (68%) | 4813 (70%) |
| to the same instructions with other operands (frame offsets, links, constants' places) | 5352 (16%) | 987 (14%) |
| to other instructions that decompile to the same statements | 2347 (7%) | 463 (7%) |
| to something else | 2606 (8%) | 574 (8%) |

The last group isn't checked further: some of it is equivalent code, and some
of it is the decompiler's mistakes. So read a decompiled procedure as a close
account of the code, not as proven to be the same. 408 modules of mesa-archive
and 98 of fx_sources compile back to the same code as a whole.

Without symbols there is nothing to compile again. That text was checked against
the code: the calls, loops and stores in it, and what is passed from one call to
the next. This was done on the boot files and `--code-only` listings of both
sets, and on the installation disks of Xerox Services 11.0 (1199 modules, whose
21757 procedures are all written but two, of which one is data).

`decompile` was also run with `--once` on the compiled Mesa in two archives:

| | Bitsavers | Xerox PARC archive |
|---|---|---|
| BCDs and boot files | 2441 and 124 | 1790 and 60 |
| Modules, counted each time they occur | 44,058 | 23,881 |
| Procedures | 837,805 | about 394,800 |
| Not written | 272 | about 290 |

Bitsavers' are XDE, ViewPoint, GlobalView and Star releases and tools. Not in
these numbers are boot files and BCDs that are damaged, and BCDs that have
their code in another file. Most of the procedures that aren't written are one
module in several configurations, or data in a boot file where code should be.

The PARC archive has the source of 1517 of its BCDs, and the interfaces of 437
modules with code. Of their 5362 procedures, 5009 were compiled again: 3976 (79%
of those) to the same instructions. 173 modules compile back to the same code
as a whole. About 28,000 more `.bcd` files in that archive are Cedar's, with
version 1280: they have an older instruction set and other tables, which
`mesatools` doesn't read. Some of the PARC modules are for the Dicentra, a
Multibus processor with its own input and output instructions. `decompile`
recognises these by what the instructions take from the stack.

What still differs mostly comes from what a BCD doesn't say:

- INLINE procedures that aren't recognised. Their code is written out as
  statements, and the compiler lays out and merges those differently. Of a
  module's own ones that goes above all for those without variables of their
  own, whose expansions nothing marks as theirs.
- The order of variables, links and strings, which the compiler sorts by how
  often the source text names them. One use more or less moves them.
- The order of evaluation, assignments inside expressions, and which way
  around a test was written.
- Some records with variant parts built with a constructor and shown as stores
  to their fields.
- Temporaries (`t1`) that the source didn't have.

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

`sword` debugs a Pilot world, after Xerox's Sword (the Mesa 14 debugger that
followed CoPilot). It works on two kinds of target:

- A live machine, through Pilot's teledebug protocol. This is XNS packet
  exchange on socket 48 (TeledebugProtocol and TeledebugImpl in APilot 15).
  It runs over Dodo's NetHub (`nethub[:HOST[:PORT]]`, default
  localhost:3333) or over a real Ethernet interface (`pcap[:DEVICE]`).
  libpcap or Npcap is loaded when the interface is opened, so building needs
  neither. The cargo feature `pcap` (on by default) controls this.
- A memory image on disk (a boot file, or an outload file, which has the boot
  file format). Changes stay in memory unless you give `--save FILE` or use
  the `save` command.

```
mesatools sword TajoDuke.boot modules Pilot
mesatools sword TajoDuke.boot -I Pilot/Private globals PilotControl
mesatools sword nethub --host 02-60-8C-12-34-56 status
mesatools sword pcap:eth0 stack vars --json
mesatools sword nethub --json            # JSON lines on stdin and stdout
mesatools sword nethub                   # the TUI
```

### How it talks to the machine

A Pilot machine that calls the debugger (a breakpoint, an uncaught signal, the
interrupt key, a storage fault) runs the teledebug server in its germ. The
server broadcasts a `mayday` every 30 seconds until a debugger answers. Sword
reads and writes whole pages with `coreFetch` and `coreStore`. It reads
swapped-out pages with `diskFetch`, using the map log that Pilot keeps for the
debugger. It resumes the machine with `go` and `goReply`, and boots it with
`remoteDestruct`.

The machine broadcasts its first mayday the moment it stops. Once a debugger
has talked to it, it broadcasts no more. So without `--host`, Sword finds it in
this order, and asks each candidate for a page before it adopts it:

1. The machine of the previous run (Sword keeps it in
   `mesatools-sword-last-host` in the temp directory).
2. The maydays that `mesatools sword hub` kept for debuggers that join later.
   The hub keeps the last one from each machine for ten minutes.
3. The next mayday, waiting up to `--wait` seconds (default 35).

A machine that doesn't answer is passed over, so a mayday from a machine that
has since gone on running costs a fraction of a second. Sword prints the last
host when it finds none.
Exchange IDs must keep increasing between runs. They start from the clock, and
the state file keeps the next one. Before the machine runs again, Sword writes
back the swap reason and every page it changed.

Sword finds the world through the external state vector (ESV), which
`PDA.available` points to. The ESV gives the swap reason, the current process
and frame, the load state, the map log and the patch table. Sword decodes
processes from the PDA's state blocks and walks frames along their return
links. Each global frame handle is matched to a module through the load
state, and the loaded BCDs are read from the world's memory.

### Commands

`help` lists them. Numbers are octal with a `B` (`1234B`), hex with `0x`, or
decimal.

| Command | What it does |
|---|---|
| `status` | Target, swap reason and its details (signal, message, fault), current process and frame |
| `processes [all]` | Process state blocks: priority, state, top frame |
| `stack [PSB \| frame LF] [vars]` | Frames of a process (default: the one in the debugger), optionally with local variables |
| `frame LF` | One frame with its variables |
| `globals MODULE` | A module's global frame and global variables |
| `modules [PATTERN]`, `find`, `configs`, `procs MODULE` | Loaded modules, configurations, and a module's procedures |
| `read ADDR [N]`, `ascii ADDR [N]`, `write ADDR WORD...` | Memory |
| `dis MODULE[.PROC]`, `dis MODULE PC [N]`, `dis frame LF` | Disassembly (`=>` marks the frame's pc, `*` a breakpoint) |
| `break MODULE.PROC[+OFF]` or `break MODULE PC`, `clear ...`, `clear all`, `breaks` | Breakpoints |
| `proceed`, `kill`, `quit`, `boot` | Resume with that swap reason, or boot the machine |
| `wait [SECONDS]` | Wait for the machine to call the debugger again (press its interrupt key) |
| `flush`, `save FILE` | Write changes now, or write a changed image |

A breakpoint works the way it does in Sword. Sword puts BRK (075B) into the
code byte and adds an entry to Pilot's patch table, so a code page read in
again from its file gets the BRK back. When the machine stops at a breakpoint,
`proceed` gives Pilot the original byte through the swap data's instruction
byte receptacle. The original bytes are kept in a state file between runs
(`--state FILE`, default one file per debuggee in the temporary directory).
A saved breakpoint whose code byte no longer holds BRK is forgotten, with a
note: the machine booted again or reloaded the module.

### Symbols

Procedure names and variables come from the compiler's symbol segments. For
each module, Sword looks on `-I` (directories or files, repeatable; default
`.`) for the module's `.bcd` or `.symbols` file. It tries the file the loaded
BCD names first, then every file on the path. It uses the symbol segment whose
version stamp is the module's. Sword shows locals (from the local frame) and
globals (from the global frame) with their types. This covers numbers,
subranges, enumerations, BOOLEAN, characters, pointers (STRING and LONG
STRING with their text), LONG, REAL, records and arrays. Other types are shown
in octal. Without symbols, procedures are `entryN`.

### Interfaces

- With a command: run it and exit. `--json` prints one JSON object instead of
  text, or `{"ok": false, "error": ...}` with exit status 1.
- `--json` without a command: JSON lines. Each input line is a command as
  text, an array (`["read", "1234B", 8]`) or an object
  (`{"cmd": "stack", "args": ["vars"]}`). Each answer is one line,
  `{"ok": true, "result": ...}` or `{"ok": false, "error": ...}`. `exit` ends.
- Without a command, on a terminal: the TUI. It shows the status, a process
  list (Enter shows the selected process's stack and variables), the output
  of the last command, and a command line (Tab recalls history, F5
  refreshes, Ctrl+C quits). `--lines` (or a non-terminal stdin) gives a plain
  text command loop instead.

`mesatools sword serve IMAGE [nethub:...]` serves an image as a teledebuggee,
so you can try Sword without a machine. `mesatools sword hub [PORT]` runs a
minimal NetHub. A fresh boot file has no ESV, so only memory and
disassembly work against it. An outload file of a world that called the
debugger has everything.

### Testing and limits

The tests cover XNS framing and checksums, the NetHub framing, and the
protocol between Sword's client and its debuggee server. They also cover
the map log path to backing storage. On TajoDuke.boot from the archive, the
tests check modules, configurations, disassembly of packaged code, and
globals with symbols from APilot 15.0.1's PilotControl.bcd. They synthesize a
world into that boot file (ESV stopped at a breakpoint, two processes, a
two-frame stack in PilotControl). They debug it offline, and over teledebug
through a NetHub on localhost: stack, variables, breakpoints, patch table,
writes, and proceed with the original instruction byte.

Sword was also run against a live GlobalView 2.2 world in gvwin-port,
over a NetHub: status, modules and configurations. The packet layouts come
from the BCD symbols of TeledebugProtocol and the sources. No real outload
file has been tried, since none are in the archive, and the tests don't
cover pcap.

Not done:

- Conditional breakpoints (break blocks)
- Expressions and the interpreter
- Calling procedures in the debuggee
- Setting a variable by name (use `write`)
- The local world-swap debugger (CoPilot on the same machine)
- PUP: Pilot's teledebugging uses XNS only
- Showing locals of the procedures that enclose a nested procedure

The machine can't be interrupted over the network: it only listens after it
has called the debugger.

## unflop

Star and ViewPoint serialize a file, folder or application folder with
`NSFile.Serialize`. On an 8010 floppy such a serialized object is stored as
one logical file; bitsavers' `extractXeroxFloppy` copies it to the host as
one binary file. `unflop` turns that binary back into a host file or folder:

```
mesatools unflop FILE [OUT]
```

The default output is the item's NS name in the current directory. Folders
and application folders become ordinary directories recursively; ordinary
files become ordinary files. Applications (NSFile type 0x1123) are counted
in the summary but, as with `unpcfa` without `--keep-applications`, the host
result is simply a directory. Names are XString and use the same host text
form as `unpcfa`. The modification time is the serialized createdOn time
(modifiedOn is not part of this serialization).

A segmented file's segment 0 becomes the host file, as in `unpcfa`. The other
segments are parsed but not written as separate host files.

The layout comes from StreamOpsAImpl, StreamOpsBImpl,
NSFileCourierUtilityAImpl and NSAssignedTypes. It starts with a version
number (2 or 3), then a preorder tree. Each item is:

1. an attribute list: a word count, then attributes as (LONG type, word
   length in words, value);
2. the content in groups. A group is (word lastGroup, word lengthInWords),
   followed by that many words. Data ends with a zero-length last group and
   a flag saying whether the final byte is significant (an odd-length
   unsegmented file has one padding byte);
3. a word child count, then that many serialized children.

Relevant attributes include accessList (19), backedUpOn (23), checksum (0),
createdBy (2), createdOn (3), isDirectory (5), name (9), sizeInBytes (16),
sizeInPages (26), subtreeSize (27), type (17), and for directories
childrenUniquelyNamed (1), defaultAccessList (20), ordering (11) and
subtreeSizeLimit (28). Extended attributes use the same type/length/value
form with type values above the standard range.

For a segmented file, the content starts with one page-sized group holding a
segment index: the segment count, then (segment ID, LONG byte length) for
each segment, zero padded to one page. The segment contents follow in
page-sized groups, each padded to a whole page. Non-default segments have
page-multiple lengths. Since the serialization does not itself record whether
a type is segmented, `unflop` recognizes this layout structurally from the
index and the exact padded lengths.

### Tested

The ViewPoint 2.0.6 floppy images on bitsavers contain 195 serialized files
with versions 2 or 3, including application folders, nested folders,
documents and fonts. Every complete one parses; the one failure is the first
part of `VP Document Editor`, whose serialization continues on another
floppy. Unit tests cover a nested tree, an odd-length file, unpacking and a
segmented file.

### Limits

- Only serialization versions 2 and 3 are accepted. Version 2 is what
  ViewPoint/Star writes for floppy folder files; version 3 uses the same
  tree and attribute framing.
- Non-default segments are not represented in the output. Files whose
  segment-0 data is not meaningful by itself (some document-like files) may
  therefore need further conversion.
- A pathological unsegmented 512-byte file can theoretically look like a
  segmented file index, although the zero-padding and exact-length checks
  make this unlikely.

## pcfa and unpcfa

GlobalView PC File Access keeps NS files on the PC in NSInterop
("interoperability") format: a 512-byte header, then the serialized NS file.

```
mesatools unpcfa FILE.VP [OUT] [--no-meta] [--keep-applications]
mesatools pcfa DIR-OR-FILE [OUT.VP] [--application | --type N] [--no-meta]
```

- `unpcfa` writes a file's data segment as a host file and a folder as a
  host directory, recursively. An application (a folder whose NSFile type
  is 4387, 0x1123) becomes a plain directory, and by default its sidecar
  records it as a folder, so `pcfa` packs it back as a folder.
  `--keep-applications` records it as an application instead, so `pcfa`
  packs it as an application again. The default output is the item's NS
  name in the current directory. Modification times are set from
  modifiedOn.
- `pcfa` packs a host file as one NS file (type 0 unless `--type`), or a
  directory as an NSFile folder with its contents mapped recursively.
  `--application` makes the top folder an NSFile application instead. This
  is the only way to make an application outside ViewPoint. The default
  output is the input's name with `.VP` added.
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
