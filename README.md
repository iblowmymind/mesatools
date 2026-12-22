# MesaTools

A command-line multi-tool for compiling/disassembling/assembling, binding/unbinding, makebooting/unbooting Xerox Mesa/Pilot code (and utilities for working with TIP and message files) + a reimplementation of the Sword debugger.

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
| `disassemble BCD [OUT] [-s SYMBOLS]... [-m MODULE] [--octal] [--code-only]` | Disassembles each module's code, naming procedures from the module's own symbols, a `.symbols` file, or a module `.bcd` that carries symbols. The rest of the BCD follows in hex, so the listing alone assembles back into the `.bcd`; `--code-only` leaves it out. |
| `decompile INPUT [OUT.mesa] [-s SYMBOLS]... [-m MODULE]` | Decompiles a BCD, or a `disassemble` listing, into Mesa source: declarations, types, expressions, loops, SELECTs, signals and catch phrases. With symbols (the module's own, or `-s`) names and types are the original ones; without them it still works, with made-up names. |
| `unbind BCD [-o DIR]` | Splits a bound configuration BCD into one BCD per module, plus a reconstructed C/Mesa `.config`. |
| `unboot BOOT [-o DIR] [--split]` | Extracts every configuration MakeBoot loaded into a Pilot boot file as a stand-alone bound BCD with its code, and writes its `.config`. It also writes `BOOT.bootmesa` and the `makeboot` command that rebuilds the boot file from them. Works on the boot files of Pilot 14 and later and of the earlier Pilots, such as Star OS 5.2's. |
| `tip SOURCE.TIP [OUT.TIPC] [--opaque] [--expand]` | Compiles a TIP table. `--expand` only runs the GPM macro pass. |
| `untip TABLE.TIPC [OUT.TIP]` | Decompiles a compiled TIP table into TIP source. |
| `unmsg FILE.messages [OUT.txt]` | Lists a `.messages` file as editable text. |
| `msg LISTING.txt [OUT.messages]` | Builds a `.messages` file from such a listing. |
| `bind CONFIG [-o OUT] [-I DIR]... [-s SWITCHES] [--symbols FILE] [--code FILE] [--like OLD.bcd]` | Binds module and configuration BCDs into a bound BCD by a C/Mesa `.config`, as the Mesa 14 Binder does. |
| `makeboot BCD [-b BCD]... [-p PARM.bootmesa]... [-o OUT] [-I DIR]... [-s SWITCHES] [--mesa N] [--like OLD.boot]` | Loads bound BCDs into a Pilot boot file, as the Mesa 14 MakeBoot does. `--mesa 12` (or 11, 13) builds as the MakeBoots before 14 did, for Star OS 5.2 and the earlier Pilots. 34 of the 35 boot files in the archive and Star OS 5.2's PrometheusDlion.boot rebuild from `unboot`'s output byte for byte. |
| `compile SOURCE.mesa [-o OUT] [--search DIR]... [--switches S] [--header-text FILE] [--mesa N] [--tree] [--debug-pass N]` | Compiles a Mesa module into a BCD, as the Mesa 14 compiler does: all five passes, with the compiler's own error messages. Interfaces are read from the BCDs in the `--search` directories. 570 of the 577 testable sources in the archive compile to their original BCD word for word. `--mesa 13` (or 11, 12) compiles as the compilers before Mesa 14 did, the ones Star and the earlier Pilots were built with. |
| `assemble LISTING.dis [BCD] [-o OUT] [-m MODULE] [--raw]` | Assembles a `disassemble` listing back into code and puts it into the BCD the listing was made from (only a `--code-only` or older listing needs that BCD given), so you can edit instructions in the listing and rebuild. Jumps can name their target (`JB -> 0x35f`), and lines past the end of a module's code make it longer, into its code segment's free space. Every BCD with code in the archive (2785) comes back word for word. `--raw` writes the code bytes alone. |
| `sword TARGET [COMMAND]...` | A Sword-style debugger for a Pilot world: a live machine over teledebug (Dodo's NetHub, or Ethernet through libpcap/Npcap), or a boot or outload file. Processes, stacks, variables with symbols, memory, disassembly, breakpoints, patching and proceed, as a TUI, text lines or JSON. |
| `pcfa INPUT [OUT] [--application] [--type N]` | Packs a host file or folder into a GlobalView PC File Access (NSInterop) file. A folder becomes an NSFile folder, or an application with `--application`. |
| `unpcfa FILE [OUT] [--keep-applications]` | Unpacks a PC File Access file into a host file or folder, with `.nsinterop` sidecars so `pcfa` can rebuild it exactly. |
| `unflop FILE [OUT]` | Unpacks a serialized Star/ViewPoint folder or application folder copied off an 8010 floppy by `extractXeroxFloppy`. |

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
mesatools compile WSToolImpl.mesa --search ../bcds -o WSToolImpl.bcd
mesatools dis Fetch.bcd Fetch.dis      # edit Fetch.dis, then
mesatools asm Fetch.dis -o FetchPatched.bcd
mesatools sword nethub:localhost status
mesatools sword TajoDuke.boot modules
mesatools pcfa Tetris --application
mesatools unpcfa Tetris.VP
mesatools unflop "VP TCP"
```

## Layout

| File | Contents |
|---|---|
| `src/bcd.rs` | BCD reader and writer (`Builder`) |
| `src/info.rs` | `info` and link naming |
| `src/disasm.rs`, `src/opcodes.rs` | Disassembler |
| `src/asm.rs` | `assemble` |
| `src/decomp/` | `decompile`: input, lifting the stack code (`lift`), simplifying it (`opt`), statements (`tree`), naming places and types (`place`, `sym`), text (`render`, `emit`), and the archive test (`check`, `like`) |
| `src/symbols.rs` | Symbol segments |
| `src/bind.rs` | `bind`, a port of the Binder |
| `src/unbind.rs`, `src/config.rs` | `unbind` and `.config` reconstruction |
| `src/boot.rs` | Boot files and `unboot` |
| `src/bootparm.rs` | Rebuilding a `.bootmesa` from a boot file |
| `src/makeboot.rs` | `makeboot`, a port of MakeBoot |
| `src/compile.rs`, `src/mesatab.bin` | `compile` pass 1: the compiler's Scanner, Parser and Pass1T, and its parse tables |
| `src/mesac/` | `compile` passes 2 to 5: Pass2, the symbol copier (`copier/`), Pass3, Pass4, Pass5 and ObjectOut, with the compiler's tables in their original word layouts |
| `src/harness.rs` | The test that compiles archive sources and compares the result with their original BCDs |
| `src/sword/` | `sword`: teledebug over XNS (NetHub, pcap), world images, symbols, commands and the TUI |
| `src/pcfa.rs` | `pcfa` and `unpcfa` |
| `src/unflop.rs` | `unflop` |
| `src/words.rs` | Word and byte helpers |
| `src/tip.rs`, `src/keys.rs` | TIP tables and GPM |
| `src/messages.rs`, `src/xstring.rs`, `src/jis0208.txt` | `.messages` files and XString text |
| `docs/formats.md` | Format notes |
| `examples/tetris/` | Tetris for GlobalView 2.2, built with mesatools only, and how to load and debug it |

## Credits

mesatools (its original code and generated tables) is licensed under the MIT license, see `LICENSE`.

Formats and algorithms come from the Xerox Mesa and Pilot sources in yokwe/mesa-archive: BcdDefs, the Binder (BcdControl, BcdLoad, BcdBind, BcdWrite and their companions), MakeBoot (MBMain, MBParse, MBScript, MBOutput, MBVMemory and their companions), LoaderCoreImplA/B, the compiler (Scanner, Parser, Pass1T, Pass2, Pass3, Pass4, Pass5, CrossJump, ObjectOut, TreePack and Debug), Sword and its TeledebugProtocol, NSFile and PC File Access (NSInterop), NSFile serialization (StreamOps and NSFileCourier), LoadStateFormat, BootFile, StartList, PrincOps, OpTable, ESCAlpha, TIPTable, TIPTableBuilder, GPMImpl and Keys.
They were cross-checked against yokwe/mesa-emulator (guam) and mesa-archive.

Xerox and Fuji Xerox material is © Xerox Corporation. This project is not affiliated with or endorsed by Xerox.
