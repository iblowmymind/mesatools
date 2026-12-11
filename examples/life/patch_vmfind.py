#!/usr/bin/env python3
"""Rewrite the Pilot 15 kernel's VMFIND instructions for the Dandelion (see VMFindTrap.mesa).

usage: patch_vmfind.py IN.bcd OUT.bcd

Each of UtilityPilotKernel's 13 VMFIND (277B) instructions sits after the push of the run
table base and of pRunTop.  The rewrite drops the base push and puts a KFCB in its place,
which calls VMFindTrap through a System Dispatch slot; VMFindTrap reads the base from its
caller's global frame instead.
"""
import sys

KFCB, DUP, VMFIND = 0o360, 0o250, 0o277
S_GLOBAL0, S_GLOBAL4 = 0o140, 0o141   # VMFindTrap.sFindGlobal0 / sFindGlobal4 (SDDefs.sFirstCedar)
LGD0, LGDB, LGB, RKIB = 0x38, 0x3A, 0x37, 0x78

REWRITES = [
    # LGD0; RKIB 7; VMFIND -> RKIB 7; KFCB sFindGlobal0   (VMDataMapImpl)
    (bytes([LGD0, RKIB, 7, VMFIND]), bytes([RKIB, 7, KFCB, S_GLOBAL0]), 9),
    # LGD0; RKIB 5; VMFIND -> RKIB 5; KFCB sFindGlobal0   (VMDataUtilities)
    (bytes([LGD0, RKIB, 5, VMFIND]), bytes([RKIB, 5, KFCB, S_GLOBAL0]), 1),
    # LGDB 4; LGB 28; VMFIND -> LGB 28; DUP; KFCB sFindGlobal4   (VMDataImpl)
    # The filler can't be a NOOP: on the Dandelion opcode 0 is the IB refill entry, and
    # executing one with bytes still in the IB loses the next code word.
    (bytes([LGDB, 4, LGB, 28, VMFIND]), bytes([LGB, 28, DUP, KFCB, S_GLOBAL4]), 3),
]

def main():
    src, dst = sys.argv[1:3]
    data = bytearray(open(src, "rb").read())
    for old, new, want in REWRITES:
        n = data.count(old)
        if n != want:
            sys.exit(f"patch_vmfind: {old.hex()} found {n} times, expected {want}")
        data = data.replace(old, new)
    open(dst, "wb").write(data)
    print(f"patch_vmfind: rewrote 13 VMFIND instructions -> {dst}")

main()
