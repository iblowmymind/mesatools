//! Tests of the back end on hand-built code lists: the peephole passes, the
//! final (jump) passes and the bytes OutChunks writes.

use super::*;
use super::optable::{fop, mop};
use crate::mesac::alloc::{CODE, TREE};
use crate::mesac::{Compiler, Options};

#[derive(Clone, Debug, PartialEq, Eq)]
enum K {
    /// A FOpCodes (not yet real) instruction and its parameters.
    Q(u32, Vec<u32>),
    /// A real (Mopcodes) instruction and its parameter bytes.
    Z(u32, Vec<u32>),
    Label,
    Jump(u32),
}

/// A compiler with an empty code list headed by a start label.
fn setup() -> (Compiler, CCIndex) {
    let mut c = Compiler::new(Vec::new(), Options::default());
    c.own.a.chunkify(TREE);
    c.own.a.chunkify(CODE);
    c.p5_cgen_util_init();
    c.p5_stk_off();
    let start = c.p5_label_alloc();
    c.set_cc_proc_entry(start, true);
    c.p5.codeptr = start;
    c.p5.code_start = start;
    (c, start)
}

/// The cells after start, in order.
fn list(c: &Compiler, start: CCIndex) -> Vec<K> {
    let mut v = Vec::new();
    let mut x = c.cc_flink(start);
    while x != CC_NULL {
        v.push(match c.cc_tag(x) {
            cct::CODE => {
                let ps = (1..=c.p5_param_count(x)).map(|i| c.cc_param(x, i)).collect();
                if c.cc_realinst(x) { K::Z(c.cc_inst(x), ps) } else { K::Q(c.cc_inst(x), ps) }
            }
            cct::LABEL => K::Label,
            cct::JUMP => K::Jump(c.cc_jtype(x)),
            t => panic!("unexpected cell tag {t}"),
        });
        x = c.cc_flink(x);
    }
    v
}

fn q0(i: u32) -> K { K::Q(i, vec![]) }
fn q1(i: u32, p: u32) -> K { K::Q(i, vec![p]) }
fn z0(i: u32) -> K { K::Z(i, vec![]) }
fn z1(i: u32, p: u32) -> K { K::Z(i, vec![p]) }

/// Runs Fixup then OutChunks (as OutBinary does, less the frame-size byte
/// and the fine-grain table) and returns the code bytes.
fn fixup_and_out(c: &mut Compiler, start: CCIndex) -> Vec<u8> {
    c.p5_fixup(start, 0);
    let first = c.cc_flink(start);
    c.p5_out_chunks(first);
    c.set_cc_flink(start, CC_NULL);
    c.obj.bytes.clone()
}

/// The MOP names of the opcode bytes of a code sequence (skipping parameter
/// bytes by the instruction lengths in the opcode table).
fn op_names(bytes: &[u8]) -> Vec<&'static str> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let (name, len) = crate::opcodes::MOP[bytes[i] as usize];
        v.push(name);
        i += len.max(1) as usize;
    }
    v
}

#[test]
fn peep1_exch_before_commutative_op_is_dropped() {
    let (mut c, start) = setup();
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLL, 2);
    c.p5_out0(fop::qADD);
    c.p5_out1(fop::qLL, 3);
    c.p5_out0(fop::qEXCH);
    c.p5_out0(fop::qMUL);
    c.p5.peep.start = start;
    c.p5_peep1();
    assert_eq!(list(&c, start), vec![q1(fop::qLL, 1), q1(fop::qLL, 2), q0(fop::qADD), q1(fop::qLL, 3), q0(fop::qMUL)]);
}

#[test]
fn peep1_exch_exch_cancels_and_exch_of_loads_commutes() {
    let (mut c, start) = setup();
    c.p5_out1(fop::qLL, 1);
    c.p5_out0(fop::qADD);
    c.p5_out0(fop::qEXCH);
    c.p5_out0(fop::qEXCH);
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLI, 5);
    c.p5_out0(fop::qEXCH);
    c.p5_out0(fop::qSUB);
    c.p5.peep.start = start;
    c.p5_peep1();
    assert_eq!(list(&c, start), vec![
        q1(fop::qLL, 1), q0(fop::qADD),
        q1(fop::qLI, 5), q1(fop::qLL, 1), q0(fop::qSUB),
    ]);
}

#[test]
fn peep1_exch_before_conditional_jump_reverses_it() {
    let (mut c, start) = setup();
    let l = c.p5_label_alloc();
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLL, 2);
    c.p5_out0(fop::qADD);
    c.p5_out1(fop::qLL, 3);
    c.p5_out0(fop::qEXCH);
    c.p5_out_jump(jt::JUMP_L, l);
    c.p5_insert_label(l);
    c.p5_out0(fop::qRET);
    c.p5.peep.start = start;
    c.p5_peep1();
    assert_eq!(list(&c, start), vec![
        q1(fop::qLL, 1), q1(fop::qLL, 2), q0(fop::qADD), q1(fop::qLL, 3),
        K::Jump(jt::JUMP_G), K::Label, q0(fop::qRET),
    ]);
}

#[test]
fn peep_z_load_constant_forms() {
    let (mut c, start) = setup();
    for v in [3, 0xFFFF, 200, 0x8000, 0xFF00, 0x1234, 0xFF85, 10, 0xFF00 - 0x100] {
        c.p5_out1(fop::qLI, v);
    }
    c.p5_out0(fop::qRET);
    c.p5_set_real_inst(true);
    c.p5_peep_z(start);
    assert_eq!(list(&c, start), vec![
        z0(mop::zLI0 + 3),
        z0(mop::zLIN1),
        z1(mop::zLIB, 200),
        z0(mop::zLINI),
        z1(mop::zLIHB, 0xFF),
        K::Z(mop::zLIW, vec![0x12, 0x34]),
        z1(mop::zLINB, 0x85),
        z0(mop::zLI0 + 10),
        z1(mop::zLIHB, 0xFE),
        z0(mop::zRET),
    ]);
}

#[test]
fn peephole_real_instructions_for_a_store() {
    let (mut c, start) = setup();
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLI, 1);
    c.p5_out0(fop::qADD);
    c.p5_out1(fop::qSL, 2);
    c.p5_out0(fop::qRET);
    c.p5_peep_hole(start);
    // Peep11 turns LI 1, ADD into INC; PeepZ makes the rest real.
    assert_eq!(list(&c, start), vec![z0(mop::zLL0 + 1), z0(mop::zINC), z0(mop::zSL0 + 2), z0(mop::zRET)]);
}

#[test]
fn fixup_removes_dead_code_and_dot_plus_one_jumps() {
    let (mut c, start) = setup();
    let (l1, l2) = (c.p5_label_alloc(), c.p5_label_alloc());
    c.p5_out1(fop::qLI, 1);
    c.p5_out_jump(jt::JUMP, l1);
    c.p5_out1(fop::qLI, 2); // unreachable
    c.p5_insert_label(l1);
    c.p5_out_jump(jt::JUMP, l2); // jump to .+1
    c.p5_insert_label(l2);
    c.p5_out0(fop::qRET);
    c.p5_fixup(start, 0);
    assert_eq!(list(&c, start), vec![z0(mop::zLI0 + 1), z0(mop::zRET)]);
}

#[test]
fn fixup_and_out_chunks_forward_conditional_jump() {
    // IF LL1 = 0 THEN SL2 <- 5;  as  cj L1; j L2; L1: ...; L2: RET
    let (mut c, start) = setup();
    let (l1, l2) = (c.p5_label_alloc(), c.p5_label_alloc());
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLI, 0);
    c.p5_out_jump(jt::JUMP_E, l1);
    c.p5_out_jump(jt::JUMP, l2);
    c.p5_insert_label(l1);
    c.p5_out1(fop::qLI, 5);
    c.p5_out1(fop::qSL, 2);
    c.p5_insert_label(l2);
    c.p5_out0(fop::qRET);
    let bytes = fixup_and_out(&mut c, start);
    assert_eq!(op_names(&bytes), vec!["LL1", "JNZ3", "LI5", "SL2", "RET"]);
    assert_eq!(bytes, vec![mop::zLL0 as u8 + 1, mop::zJNZ3 as u8, mop::zLI0 as u8 + 5, mop::zSL0 as u8 + 2, mop::zRET as u8]);
    assert_eq!(c.p5.oc.code_byte_index, 5);
}

#[test]
fn fixup_and_out_chunks_backward_jump_and_byte_params() {
    // L0: LL1; JNZ L0 (backward, a byte displacement); LIB 200; LIW 1234B; SLB 300B; RET
    let (mut c, start) = setup();
    let l0 = c.p5_label_alloc();
    c.p5_insert_label(l0);
    c.p5_out1(fop::qLL, 1);
    c.p5_out1(fop::qLI, 0);
    c.p5_out_jump(jt::JUMP_N, l0);
    c.p5_out1(fop::qLI, 200);
    c.p5_out1(fop::qLI, 0x1234);
    c.p5_out1(fop::qSL, 0o300);
    c.p5_out0(fop::qRET);
    let bytes = fixup_and_out(&mut c, start);
    assert_eq!(op_names(&bytes), vec!["LL1", "JNZB", "LIB", "LIW", "SLB", "RET"]);
    assert_eq!(bytes, vec![
        mop::zLL0 as u8 + 1,
        mop::zJNZB as u8, 0xFF, // back 1 byte to L0
        mop::zLIB as u8, 200,
        mop::zLIW as u8, 0x12, 0x34,
        mop::zSLB as u8, 0o300,
        mop::zRET as u8,
    ]);
}
