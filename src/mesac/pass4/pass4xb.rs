//! Pass4Xb: expressions, part B (Pass4Xb.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    /// Pass4XbInit: the value stack.
    pub fn p4_xb_init(&mut self) {
        self.p4.v_stack = vec![ValueDescriptor::default(); 32];
        self.p4.v_i = -1;
    }
    pub fn p4_exp_reset(&mut self) { self.p4.v_stack = Vec::new(); }
    pub fn p4_v_push(&mut self, bias: i32, attr: Attr, n_regs: u32) { todo!("VPush") }
    pub fn p4_v_pop(&mut self) { todo!("VPop") }
    pub fn p4_v_bias(&mut self) -> i32 { todo!("VBias") }
    pub fn p4_v_attr(&mut self) -> Attr { todo!("VAttr") }
    pub fn p4_v_prop(&mut self) -> Prop { todo!("VProp") }
    pub fn p4_v_rep(&mut self) -> u32 { todo!("VRep") }
    pub fn p4_v_regs(&mut self) -> u32 { todo!("VRegs") }
    pub fn p4_operand_type(&mut self, t: Link) -> CSEIndex { todo!("OperandType") }
    pub fn p4_force_type(&mut self, t: Link, type_: CSEIndex) -> Link { todo!("ForceType") }
    pub fn p4_make_structured_literal(&mut self, val: u32, type_: CSEIndex) -> Link { todo!("MakeStructuredLiteral") }
    pub fn p4_literal_attr(&mut self, rep: u32) -> Attr { todo!("LiteralAttr") }
    pub fn p4_binary_attr(&mut self) -> Attr { todo!("BinaryAttr") }
    pub fn p4_regs_for_type(&mut self, type_: CSEIndex) -> u32 { todo!("RegsForType") }
    pub fn p4_compute_regs(&mut self, node: TreeIndex) -> u32 { todo!("ComputeRegs") }
    pub fn p4_compute_index_regs(&mut self, node: TreeIndex) -> u32 { todo!("ComputeIndexRegs") }
    pub fn p4_adjust_regs(&mut self, node: TreeIndex, commute_op: u32) -> u32 { todo!("AdjustRegs") }
    pub fn p4_fold(&mut self, node: TreeIndex, rep: u32) -> Link { todo!("Fold") }
    pub fn p4_folded_attr(&mut self, val: Link, rep: u32) -> Attr { todo!("FoldedAttr") }
    pub fn p4_arith_rep(&mut self, rep: u32, target: u32) -> u32 { todo!("ArithRep") }
    pub fn p4_biased_fold(&mut self, node: TreeIndex, rep: u32) -> Link { todo!("BiasedFold") }
    pub fn p4_adjust_bias(&mut self, t: Link, delta: i32) -> Link { todo!("AdjustBias") }
    pub fn p4_r_value(&mut self, exp: Link, bias: i32, target: u32) -> Link { todo!("RValue") }
    pub fn p4_exp(&mut self, exp: Link, target: u32) -> Link { todo!("Exp") }
}
