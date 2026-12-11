# Tetris for GlobalView 2.2

A game of Tetris for GlobalView for Windows 2.2 (BWS 4.6 on Pilot 15), written in
Mesa against the BWS interfaces and built with mesatools only: `compile`, `bind`,
`msg` and `pcfa`.

The game adds a **Tetris** command to the top bar menu. The command opens a window
with the board, the next piece, the score, the high score, lines and level, and
**New Game** and **Pause** buttons. Every text in the window comes from
`Tetris.US.messages`.

| Key | Action |
|---|---|
| A, D | Move left, right |
| W | Rotate |
| S | Move down one row (1 point) |
| Space | Drop (2 points a row) |
| P | Pause |
| N | New game |

A cleared line scores 100, 300, 500 or 800 times the level. The high score lasts
while GlobalView runs.

## Files

| File | Contents |
|---|---|
| `TetrisImpl.mesa` | The game |
| `Tetris.config` | The configuration that `bind` builds into `Tetris.bcd` |
| `Tetris.US.txt` | The messages, as a `mesatools msg` listing |
| `Tetris.adf` | The application definition file: the BCD, the messages and the load priority |
| `build.sh` | The build |

## Build

`build.sh` needs the BWS 4.6 interface sources (the folder with `ABWS`, `APilot`
and `AServices`):

```sh
FX=/path/to/fx_sources ./build.sh
```

The script writes `build/Tetris.VP`, a PC File Access file that holds the
application folder `Tetris` with `Tetris.bcd`, `Tetris.adf` (NSFile type 4385)
and `Tetris.US.messages` (type 4418).

## Run it in gvwin-port

1. In `GVWIN.INI`, map a host folder as a PC drive, for example
   `[Drives]` `D=/path/to/pcdrive`, and copy `build/Tetris.VP` into it.
1. Log on. In **Directory** > **Workstation** > **Basic Icons**, copy
   **PC File Access** to the desktop and open it there.
1. Set the search path to `D:\` and select **Start**. Copy **Tetris** from the
   list to the desktop.
1. Copy the **Tetris** icon into **Directory** > **Workstation** > **Loader**.
   The loader says **Loading...Tetris, Starting...Done**.
1. Open the top bar menu and choose **Tetris**.

## Debug it with Sword

1. In `GVWIN.INI`, add `[Network]` with `Network_Type=NetHub`,
   `NetHubHost=localhost` and `NetHubPort=3333`. To give the machine a fixed
   host number, add `[Processor]` `ID=0200AA001235`.
1. Run the hub: `mesatools sword hub`.
1. Boot gvwin with GV Admin's **Network System With Remote Debugging** switches:
   `--switches 'dOy{|}\346\347\350\377'`.
1. Load and open Tetris, then press Lock, both Shift keys and Stop together
   (on a PC keyboard: Caps Lock, both Shifts and Esc). The machine stops with
   `*** panic interrupt ***` and waits for Sword.

```sh
S="mesatools sword nethub:localhost:3333 --host 02-00-AA-00-12-35 -I examples/tetris/build/obj"
$S globals TetrisImpl     # the global frame address and every variable
$S read GF 40             # the frame's words, to find a variable's address
$S write ADDR 12345 0     # score is a LONG INTEGER: low word first
$S proceed
```

`globals` lists the variables in frame order, so `read` on the global frame
shows where `score`, `topScore` and `nextPiece` are. `nextPiece` takes 0 to 6
for I, J, L, O, S, T and Z. The window shows the new values the next time the
game repaints. `break TetrisImpl.Key` stops the game on every key.

## Notes

* The window's TIP table comes from `TIP.CreateCharTable`. That table has no
  character translator, so key results reach the notify procedure as empty
  strings. The game sets its own translator, which maps keystations to
  characters, so WASD stays under the left hand on any keyboard layout.
* After a debugger stop, the mouse cursor shows the maintenance panel code
  (8000) until it moves to another window.
