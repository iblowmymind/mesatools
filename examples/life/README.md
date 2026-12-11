# Life: a standalone Pilot boot file

`LIFE.boot` is a boot file that runs Conway's Game of Life on bare UtilityPilot 15:
no XDE or Tajo, no ViewPoint or GlobalView, no disk. It is built with mesatools only:
`compile`, `bind` and `makeboot`.

![Life in gvwin-port](life.png)

The whole screen below a title bar is the field, one pixel per cell, and it wraps
around. Every generation is computed with BitBlt alone: the neighbour counts are kept
in bit planes and added up a whole bitmap at a time, as in Dan Ingalls' Smalltalk
BitBlt Life. The demo runs four scenes in turn (a title that explodes, a random soup,
glider guns and acorns), moving on after 2,500 generations.

| Input | Action |
|---|---|
| Space | Next scene |
| Left mouse button | Draw cells |
| Right mouse button | Drop a glider |

## Files

| File | Contents |
|---|---|
| `LifeDemo.mesa` | The demo. It exports `PilotClient`, so UtilityPilot starts it after booting |
| `LifeBoot.config` | The boot configuration for Guam: `UtilityPilotKernel`, `BasicHeadsGuam`, the heap and the demo |
| `LifeBoot.bootmesa` | The MakeBoot parameters: Xerox's `UtilityPilot.bootmesa` with the demo as the client |
| `LifeBootDLion.config`, `LifeBootDLion.bootmesa`, `NoDiskHead.mesa`, `VMFindTrap.mesa`, `patch_vmfind.py` | The Dandelion (8010) version; see below |
| `gen/font.py` | Writes the font and pattern tables that are pasted into `LifeDemo.mesa` |
| `build.sh` | The build |

## Build

`build.sh` needs the Pilot BCDs from [mesa-archive](https://github.com/yokwe/mesa-archive)
and the BWS 4.6 sources (the folder with `APilot` and `FXBWSGuam`):

```sh
ARCHIVE=/path/to/mesa-archive/Source FX=/path/to/fx_sources ./build.sh
```

The script writes `build/LIFE.boot` (390 pages). The kernel is APilot 15.2's
`UtilityPilotKernel.bcd`, the heads are GlobalView's `BasicHeadsGuam.bcd` and the heap
is APilot 15.0.1's `UnpackedHeapImpl.bcd`. UtilityPilot keeps only packed code
resident, so `LifeBoot.config` packs the demo with the heap.

## Run it in gvwin-port

gvwin-port boots a stream boot file from `NSINSTLR.DAT` in its folder:

```sh
cp build/LIFE.boot /path/to/gvwin-folder/NSINSTLR.DAT
gvwin --dir /path/to/gvwin-folder --disk empty.dsk --size 1024x768 /l=stream
```

The folder needs `GVWIN.GRM` and `KEYBD.DAT` from GlobalView for Windows. The disk
image (`empty.dsk` here) can be an empty file, since the demo uses no disk.

GVWin's BitBlt ignores the display flags of a plain `BITBLT`, so the demo draws with
`COLORBLT` (the same table with a color flags word) when it runs on Guam.

## The Dandelion (8010) version

```sh
ARCHIVE=... FX=... DLION=/path/to/dlion-heads ./build.sh dlion
```

Pilot 15 has no Dandelion heads, so this version takes the Pilot 14 Dandelion heads
from ViewPoint 2.0: run `mesatools unboot` on its `BWSDLion.boot`, then
`mesatools unbind` on the `DLionSpecific.bcd` that comes out, and point `DLION` at the
folder with `DLionSpecific.bcd` and its module BCDs. Three changes make them fit the
Pilot 15 kernel:

- The heads export the Pilot 14 `PilotDiskFace`. `LifeBootDLion.config` keeps them in a
  nested configuration that doesn't export it, and `NoDiskHead.mesa` gives the kernel a
  Pilot 15 `PilotDiskFace` with no disks.
- At startup Pilot 15 moves swappable pages out of the low real memory, including the
  initialization code it is running. The Dandelion microcode keeps the real address of
  the code, so it would carry on in the old page. `LifeBootDLion.bootmesa` makes the
  initialization packs resident, so nothing has to move.
- The kernel looks up its VM run table with opcode 277B (`VMFIND`), which the Dandelion
  microcode from ViewPoint 2.0 does not have and does not trap: it runs other code there,
  and Pilot stops at MP 0940. `patch_vmfind.py` rewrites the kernel's 13 `VMFIND`s into
  `KFCB` calls through two System Dispatch slots that only Cedar uses, and
  `VMFindTrap.mesa` puts a Mesa binary search in those slots before the kernel's first
  lookup. `VMFindTrap.mesa` explains the details. One of them: the rewrite can't pad
  with a `NOOP`, because on the Dandelion opcode 0 is the microcode's instruction
  buffer refill, and running one in the middle of the code skips the next code word.

The script writes `build/LIFEDL.boot` (384 pages). Written to the boot file area of a
ViewPoint disk image and booted from the rigid disk in the Dunnock emulator, Pilot
gets to MP 0990 after about 19 emulated seconds and Life runs on the 8010's display.
