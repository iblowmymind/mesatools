//! OpTableDefs (OpTable), the P5 procedures of FOpTable, and OpCodeParams.

#![allow(non_upper_case_globals)]

use super::optable::{mop, FOP_PARMS, OP_PARMS};

// ---------------------------------------------------------------- OpTable
/// OpTableDefs.PushStack.
pub fn p5_push_stack(b: u32) -> u32 { OP_PARMS[b as usize].0 as u32 }
/// OpTableDefs.PopStack.
pub fn p5_pop_stack(b: u32) -> u32 { OP_PARMS[b as usize].1 as u32 }
/// OpTableDefs.InstLength.
pub fn p5_inst_length(b: u32) -> u32 { OP_PARMS[b as usize].2 as u32 }
/// OpTableDefs.InstAligned.
pub fn p5_inst_aligned(_b: u32) -> bool { false }

// ---------------------------------------------------------------- FOpTable
/// P5.PushEffect.
pub fn p5_push_effect(b: u32) -> u32 { FOP_PARMS[b as usize].0 as u32 }
/// P5.PopEffect.
pub fn p5_pop_effect(b: u32) -> u32 { FOP_PARMS[b as usize].1 as u32 }
/// P5.NumberOfParams.
pub fn p5_number_of_params(b: u32) -> u32 { FOP_PARMS[b as usize].2 as u32 }
/// FOpTable.MinimalStack.
pub fn p5_minimal_stack(_b: u32) -> bool { false }

// ---------------------------------------------------------------- OpCodeParams
pub const GLOBAL_BASE: u32 = 0;
/// GlobalHB: [GlobalBase..GlobalBase+16)
pub fn global_hb(x: u32) -> bool { (GLOBAL_BASE..GLOBAL_BASE + 16).contains(&x) }
/// GlobalAddressSlots: [GlobalBase..GlobalBase+1]
pub fn global_address_slots(x: u32) -> bool { (GLOBAL_BASE..=GLOBAL_BASE + 1).contains(&x) }
/// LongGlobalAddressSlots: [GlobalBase..GlobalBase]
pub fn long_global_address_slots(x: u32) -> bool { x == GLOBAL_BASE }
/// GlobalLoadSlots: [GlobalBase..GlobalBase+2]
pub fn global_load_slots(x: u32) -> bool { (GLOBAL_BASE..=GLOBAL_BASE + 2).contains(&x) }
/// GlobalDoubleLoadSlots: [GlobalBase..GlobalBase]
pub fn global_double_load_slots(x: u32) -> bool { x == GLOBAL_BASE }

pub const LOCAL_BASE: u32 = 0;
/// LocalHB: [LocalBase..LocalBase+16)
pub fn local_hb(x: u32) -> bool { (LOCAL_BASE..LOCAL_BASE + 16).contains(&x) }
/// LocalAddressSlots: [LocalBase..LocalBase+3]
pub fn local_address_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 3).contains(&x) }
/// LocalLoadSlots: [LocalBase..LocalBase+11]
pub fn local_load_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 11).contains(&x) }
/// LocalDoubleLoadSlots: [LocalBase..LocalBase+8] (also LocalBase+10)
pub fn local_double_load_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 8).contains(&x) }
/// LocalStoreSlots: [LocalBase..LocalBase+10]
pub fn local_store_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 10).contains(&x) }
/// LocalDoubleStoreSlots: [LocalBase..LocalBase+6] (also LocalBase+8)
pub fn local_double_store_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 6).contains(&x) }
/// LocalPutSlots: [LocalBase..LocalBase+3]
pub fn local_put_slots(x: u32) -> bool { (LOCAL_BASE..=LOCAL_BASE + 3).contains(&x) }
/// LocalDoublePutSlots: [LocalBase..LocalBase]
pub fn local_double_put_slots(x: u32) -> bool { x == LOCAL_BASE }

/// HB: [0..16)
pub fn hb(x: u32) -> bool { x < 16 }
/// LoadImmediateSlots: [0..10]
pub fn load_immediate_slots(x: u32) -> bool { x <= 10 }
/// LoadImmediateDoubleSlots: [0..0]
pub fn load_immediate_double_slots(x: u32) -> bool { x == 0 }
/// ReadSlots: [0..1]
pub fn read_slots(x: u32) -> bool { x <= 1 }
pub fn read_long_slots(x: u32) -> bool { x == 0 }
pub fn read_double_slots(x: u32) -> bool { x == 0 }
pub fn read_double_long_slots(x: u32) -> bool { x == 0 }
pub fn put_swapped_double_slots(x: u32) -> bool { x == 0 }
/// ReadLocalIndirect0Slots: [0..3]
pub fn read_local_indirect0_slots(x: u32) -> bool { x <= 3 }
pub fn read_double_local_indirect0_slots(x: u32) -> bool { x == 0 }
pub fn descriptor_slots(x: u32) -> bool { x == 0 }

pub const MAX_FB_JUMPS: i32 = 121;
pub const MAX_BB_JUMPS: i32 = 127;
pub const MAX_FIA_JUMPS: i32 = 7;

/// JumpASlots: [2..4] (also 6, 8)
pub fn jump_a_slots(x: i32) -> bool { (2..=4).contains(&x) }
/// JumpZSlots: [3..4]
pub fn jump_z_slots(x: i32) -> bool { (3..=4).contains(&x) }
/// JumpNZSlots: [3..4]
pub fn jump_nz_slots(x: i32) -> bool { (3..=4).contains(&x) }

pub const EXTERNAL_PROC_BASE: u32 = 0;
pub const LOCAL_PROC_BASE: u32 = 1;
/// ExternalProcSlots: [0..12]
pub fn external_proc_slots(x: u32) -> bool { x <= 12 }
/// LocalProcSlots: [1..5]
pub fn local_proc_slots(x: u32) -> bool { (1..=5).contains(&x) }

/// RW, GL, SL, Amount (indexes of RiImplemented and RiOp).
pub mod rw { pub const READ: usize = 0; pub const WRITE: usize = 1; }
pub mod gl { pub const GLOBAL: usize = 0; pub const LOCAL: usize = 1; }
pub mod sl { pub const SHORT: usize = 0; pub const LONG: usize = 1; }
pub mod amount { pub const SINGLE: usize = 0; pub const DOUBLE: usize = 1; pub const FIELD: usize = 2; }

const T: bool = true;
const F: bool = false;
/// RiImplemented[RW][GL][SL][Amount].
pub const RI_IMPLEMENTED: [[[[bool; 3]; 2]; 2]; 2] = [
    [[[T, F, F], [T, F, F]], [[T, T, T], [T, T, T]]],
    [[[F, F, F], [F, F, F]], [[T, F, F], [T, T, F]]],
];
/// RiOp[RW][GL][SL][Amount].
pub const RI_OP: [[[[u32; 3]; 2]; 2]; 2] = [
    [[[mop::zRGIP, mop::zNOOP, mop::zNOOP], [mop::zRGILP, mop::zNOOP, mop::zNOOP]],
     [[mop::zRLIP, mop::zRLDIP, mop::zRLIPF], [mop::zRLILP, mop::zRLDILP, mop::zRLILPF]]],
    [[[mop::zNOOP, mop::zNOOP, mop::zNOOP], [mop::zNOOP, mop::zNOOP, mop::zNOOP]],
     [[mop::zWLIP, mop::zNOOP, mop::zNOOP], [mop::zWLILP, mop::zWLDILP, mop::zNOOP]]],
];

pub const zEFCn: u32 = mop::zEFC0;
pub const zLIn: u32 = mop::zLI0;
pub const zLIDn: u32 = mop::zLID0;
pub const zLAn: u32 = mop::zLA0;
pub const zLLn: u32 = mop::zLL0;
pub const zLLDn: u32 = mop::zLLD0;
pub const zSLn: u32 = mop::zSL0;
pub const zSLDn: u32 = mop::zSLD0;
pub const zPLn: u32 = mop::zPL0;
pub const zPLDn: u32 = mop::zPLD0;
pub const zGAn: u32 = mop::zGA0;
pub const zLGAn: u32 = mop::zLGA0;
pub const zLGn: u32 = mop::zLG0;
pub const zLGDn: u32 = mop::zLGD0;
pub const zRn: u32 = mop::zR0;
pub const zRLn: u32 = mop::zRL0;
/// zRDn is zRDL0 and zRDLn is zRD0 in OpCodeParams (kept as written).
pub const zRDn: u32 = mop::zRDL0;
pub const zRDLn: u32 = mop::zRD0;
pub const zWnF: u32 = mop::zW0F;
pub const zWLnF: u32 = mop::zWL0F;
pub const zWSnF: u32 = mop::zWS0F;
pub const zPSDn: u32 = mop::zPSD0;
pub const zPSnF: u32 = mop::zPS0F;
pub const zRLI0n: u32 = mop::zRLI00;
pub const zRLDI0n: u32 = mop::zRLDI00;
pub const zJn: u32 = mop::zJ2;
pub const zJZn: u32 = mop::zJZ3;
pub const zJNZn: u32 = mop::zJNZ3;

#[cfg(test)]
mod tests {
    use super::super::optable::*;
    use super::*;

    fn parse_txt(path: &str) -> Vec<(String, u32, u32, u32, u32)> {
        // name octal(decimal)push,pop,length ;  "+" means previous + 1
        let raw = std::fs::read(path).unwrap();
        let text: String = raw.iter().map(|&b| if b == b'\r' { '\n' } else { b as char }).collect();
        let mut out = Vec::new();
        let mut next = 0u32;
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with("--") { continue }
            let mut it = line.split_whitespace();
            let name = it.next().unwrap().to_string();
            let rest: String = it.collect::<Vec<_>>().join("");
            let (code, rest) = rest.split_at(rest.find('(').unwrap());
            let v = if code == "+" { next } else { u32::from_str_radix(code, 8).unwrap() };
            next = v + 1;
            let nums: Vec<u32> = rest[rest.find(')').unwrap() + 1..].trim_end_matches(';').split(',').map(|s| s.trim().parse().unwrap()).collect();
            out.push((name, v, nums[0], nums[1], nums[2]));
        }
        out
    }

    #[test]
    fn optable_matches_opcodes_txt_and_opcodes_rs() {
        let p = "/home/claude/src14/Compiler/Private/OpCodes.txt";
        if !std::path::Path::new(p).exists() { return }
        for (name, v, push, pop, len) in parse_txt(p) {
            if name == "RESRVD" { continue }
            let q = OP_PARMS[v as usize];
            assert_eq!((q.0 as u32, q.1 as u32, q.2 as u32), (push, pop, len), "{name} {v:o}");
        }
        for b in 0..256u32 {
            let (name, len) = crate::opcodes::MOP[b as usize];
            if name.is_empty() || name == "ESC" || name == "ESCL" { continue }
            assert_eq!(p5_inst_length(b), len as u32, "{name}");
        }
    }

    #[test]
    fn foptable_matches_fopcodes_txt() {
        let p = "/home/claude/src14/Compiler/Private/FOpCodes.txt";
        if !std::path::Path::new(p).exists() { return }
        for (name, v, push, pop, n) in parse_txt(p) {
            let q = FOP_PARMS[v as usize];
            assert_eq!((q.0 as u32, q.1 as u32, q.2 as u32), (push, pop, n), "{name} {v:o}");
        }
        assert_eq!(fop::qLI, 0o122);
        assert_eq!(p5_number_of_params(fop::qLI), 1);
        assert_eq!(p5_push_effect(fop::qLI), 1);
    }

    #[test]
    fn mopcodes_match_opcodes_rs() {
        assert_eq!(crate::opcodes::MOP[mop::zLI0 as usize].0, "LI0");
        assert_eq!(crate::opcodes::MOP[mop::zJIB as usize].0, "JIB");
        assert_eq!(crate::opcodes::MOP[mop::zLGA0 as usize].0, "LGA0");
        assert_eq!(crate::opcodes::MOP[mop::zDESC as usize].0, "DESC");
        assert_eq!(crate::opcodes::MOP[mop::zRLI00 as usize].0, "RLI00");
    }
}
