#!/bin/sh
# Build the Tetris application for GlobalView 2.2 with mesatools only:
# compile, bind, msg, then pcfa packs the folder as an application (build/Tetris.VP).
# FX is the folder with the BWS 4.6 interfaces (ABWS, APilot, AServices).
set -e
M=${MESATOOLS:-mesatools}
FX=${FX:?set FX to the folder that holds ABWS, APilot and AServices}
here=$(cd "$(dirname "$0")" && pwd)
out=$here/build
rm -rf "$out" && mkdir -p "$out/Tetris" "$out/typed" "$out/obj"
cd "$out/obj"
cp "$here/TetrisImpl.mesa" "$here/Tetris.config" .
$M compile TetrisImpl.mesa --search "$FX/ABWS" --search "$FX/APilot" --search "$FX/AServices"
$M bind Tetris.config
$M msg "$here/Tetris.US.txt" Tetris.US.messages
cp Tetris.bcd "$out/Tetris/"
# The loader finds the ADF by name and by NSFile type 4385, and message files
# have type 4418: pack each with its type, then unpack it, so its sidecar
# carries the type into the folder.
$M pcfa "$here/Tetris.adf" "$out/typed/adf.VP" --type 4385
$M unpcfa "$out/typed/adf.VP" "$out/Tetris/Tetris.adf"
$M pcfa Tetris.US.messages "$out/typed/msg.VP" --type 4418
$M unpcfa "$out/typed/msg.VP" "$out/Tetris/Tetris.US.messages"
$M pcfa "$out/Tetris" "$out/Tetris.VP" --application
