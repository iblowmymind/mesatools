//! Pass4Xc: expressions, part C (Pass4Xc.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_neutral_exp(&mut self, t: Link) -> Link { todo!("NeutralExp") }
    pub fn p4_interval(&mut self, node: TreeIndex, bias: i32, target: u32) -> bool { todo!("Interval") }
    /// ConstantInterval[node] = [origin, range]; the flag is TRUE when the
    /// signal EmptyInterval was raised (and RESUMEd).
    pub fn p4_constant_interval(&mut self, node: TreeIndex) -> (i32, i32, bool) { todo!("ConstantInterval") }
    pub fn p4_normalize_range(&mut self, t: Link) -> Link { todo!("NormalizeRange") }
    pub fn p4_type_op(&mut self, node: TreeIndex) -> Link { todo!("TypeOp") }
    pub fn p4_misc_xfer(&mut self, node: TreeIndex) -> Link { todo!("MiscXfer") }
    pub fn p4_addr_op(&mut self, node: TreeIndex) -> Link { todo!("AddrOp") }
    pub fn p4_lengthen(&mut self, node: TreeIndex, target: u32) -> Link { todo!("Lengthen") }
    pub fn p4_add_op(&mut self, node: TreeIndex, target: u32) -> Link { todo!("AddOp") }
    pub fn p4_mult(&mut self, node: TreeIndex, target: u32) -> Link { todo!("Mult") }
    pub fn p4_div_mod(&mut self, node: TreeIndex, target: u32) -> Link { todo!("DivMod") }
}
