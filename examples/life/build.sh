#!/bin/sh
# Build LIFE.boot, a standalone UtilityPilot boot file that runs Conway's Life,
# with mesatools only: compile, bind and makeboot.
#
#   ./build.sh          Guam (GlobalView for Windows, gvwin-port): build/LIFE.boot
#   ./build.sh dlion    Dandelion (8010): build/LIFEDL.boot
#
# ARCHIVE is yokwe/mesa-archive's Source folder (APilot 15.0.1 and 15.2).
# FX is the folder that holds APilot and FXBWSGuam (the BWS 4.6 / GlobalView sources).
# DLION (Dandelion only) holds DLionSpecific.bcd and its module BCDs, taken from
# ViewPoint 2.0's BWSDLion.boot with `mesatools unboot` and `mesatools unbind`.
set -e
M=${MESATOOLS:-mesatools}
ARCHIVE=${ARCHIVE:?set ARCHIVE to mesa-archive/Source}
FX=${FX:?set FX to the folder that holds APilot and FXBWSGuam}
target=${1:-guam}
here=$(cd "$(dirname "$0")" && pwd)
out=$here/build/$target
rm -rf "$out" && mkdir -p "$out"
cd "$out"
P15=$ARCHIVE/APilot/15.0.1/Pilot
cp "$ARCHIVE/APilot/15.2/Pilot/Public/UtilityPilotKernel.bcd" .
cp "$P15/Private/UnpackedHeapImpl.bcd" .
cp "$here/LifeDemo.mesa" .
$M compile LifeDemo.mesa --search "$FX/APilot" --search "$P15/Public"
case $target in
guam)
  cp "$FX/FXBWSGuam/BasicHeadsGuam.bcd" "$here/LifeBoot.config" "$here/LifeBoot.bootmesa" .
  $M bind LifeBoot.config
  # Boot switches as GVWin's own installer boot passes them.
  $M makeboot LifeBoot.bcd -p LifeBoot.bootmesa -s u --boot-switches '.58\364\373\375' -o ../LIFE.boot
  ;;
dlion)
  DLION=${DLION:?set DLION to the folder with DLionSpecific.bcd and its modules}
  cp "$DLION"/*.bcd .
  cp "$here/NoDiskHead.mesa" "$here/VMFindTrap.mesa" "$here/LifeBootDLion.bootmesa" .
  # The Dandelion microcode does not trap the kernel's VMFIND (277B): turn those
  # instructions into calls to VMFindTrap.
  python3 "$here/patch_vmfind.py" UtilityPilotKernel.bcd UtilityPilotKernel.bcd
  cp "$here/LifeBootDLion.config" LifeBoot.config
  $M compile NoDiskHead.mesa --search "$FX/APilot" --search "$ARCHIVE/APilot/15.0.1/Faces/Friends" --search "$P15/Public"
  $M compile VMFindTrap.mesa --search "$FX/APilot" --search "$ARCHIVE/APilot/15.0.1/Faces/Friends" \
    --search "$P15/Public" --search "$P15/Private" --search "$ARCHIVE/APilot/15.0.1/Mesa/Friends"
  $M bind LifeBoot.config
  $M makeboot LifeBoot.bcd -p LifeBootDLion.bootmesa -s ud -o ../LIFEDL.boot
  ;;
*) echo "usage: build.sh [guam|dlion]" >&2; exit 1 ;;
esac
