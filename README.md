# MesaTools

A command-line multi-tool for compiling/disassembling, binding/unbinding, makebooting/unbooting Xerox Mesa/Pilot code (and utilities for working with TIP and message files) + a reimplementation of the Sword debugger.

Supports the formats of Mesa 11 to 15; XDE, ViewPoint and GlobalView (BCD version 6103, BootFile version 103 and PrincOps 4.0)

```bash
cargo build --release
./target/release/mesatools --help
./target/release/mesatools unboot --help
```

## Features

| Command | Does |
|---|---|
| `info BCD [-v]` | Prints a BCD's header and tables; configurations, modules, imports, exports, segments, files, spaces and frame packs. `-v` adds export items and link fragments. |
| `disassemble BCD [OUT] [-s SYMBOLS]... [-m MODULE] [--octal]` | Disassembles each module's code, naming procedures from the module's own symbols, a `.symbols` file, or a module `.bcd` that carries symbols. |
| `unbind BCD [-o DIR]` | Splits a bound configuration BCD into one BCD per module, plus a reconstructed C/Mesa `.config`. |
| `unboot BOOT [-o DIR] [--split]` | Extracts every configuration MakeBoot loaded into a Pilot boot file as a stand-alone bound BCD with its code, and writes its `.config`. It also writes `BOOT.bootmesa`. |
| `tip SOURCE.TIP [OUT.TIPC] [--opaque] [--expand]` | Compiles a TIP table. `--expand` only runs the GPM macro pass. |
| `untip TABLE.TIPC [OUT.TIP]` | Decompiles a compiled TIP table into TIP source. |
| `unmsg FILE.messages [OUT.txt]` | Lists a `.messages` file as editable text. |
| `msg LISTING.txt [OUT.messages]` | Builds a `.messages` file from such a listing. |
| `bind CONFIG [-o OUT] [-I DIR]... [-s SWITCHES] [--symbols FILE] [--code FILE] [--like OLD.bcd]` | Binds module and configuration BCDs into a bound BCD by a C/Mesa `.config`, as the Mesa 14 Binder does. |
| `makeboot BCD [-b BCD]... [-p PARM.bootmesa]... [-o OUT] [-s SWITCHES] [--like OLD.boot]` | Loads bound BCDs into a Pilot boot file, as the Mesa 14 MakeBoot does. |
| `compile SOURCE.mesa [--tree]` | Runs the Mesa 14 compiler's pass 1: it scans and parses the module, reports syntax errors with the compiler's error recovery and messages, and builds the parse tree. `--tree` prints the tree. It doesn't write a BCD yet. |
| `sword`, `pcfa`/`unpcfa` | Not implemented yet. |

### Planned

- Finishing compiler pass 2..5 (only pass 1 is implemented right now)
- Sword teledebugger (also requires XNS/PUP over Npcap or Dodo NetHub)
- PCFA/unPCFA (NSInterop translation back and forward + VP application conversion support)

## Examples

```bash
mesatools unboot BWSDove.boot -o dove
mesatools dis dove/BWSStuff/QuickSortImpl.bcd
mesatools dis Fetch.bcd -s Fetch.symbols
mesatools unbind PCPSPrinting.bcd
mesatools bind WSTool.config -I ../bcds
mesatools makeboot BWSStuff.bcd -b DoveSpecific.bcd -b OtherGuys.bcd -p BWSPilot.bootmesa -p Dove.bootmesa
mesatools unmsg ContainerList.3.2a.US.messages cl.txt
mesatools msg cl.txt ContainerList.3.2a.US.messages
mesatools untip Scrollbar.TIPC Scrollbar.TIP
mesatools tip Scrollbar.TIP
```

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

mesatools (its original code and generated tables) is licensed under the MIT license, see `LICENSE`.

Formats and algorithms come from the Xerox Mesa and Pilot sources in yokwe/mesa-archive: BcdDefs, the Binder (BcdControl, BcdLoad, BcdBind, BcdWrite and their companions), MakeBoot (MBMain, MBParse, MBScript, MBOutput, MBVMemory and their companions), LoaderCoreImplA/B, the compiler's Scanner, Parser, Pass1T, TreePack and Debug, LoadStateFormat, BootFile, StartList, PrincOps, OpTable, ESCAlpha, TIPTable, TIPTableBuilder, GPMImpl and Keys.
They were cross-checked against yokwe/mesa-emulator (guam) and mesa-archive.

Xerox and Fuji Xerox material is © Xerox Corporation. This project is not affiliated with or endorsed by Xerox.
