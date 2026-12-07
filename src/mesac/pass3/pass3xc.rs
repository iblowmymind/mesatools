//! Pass3Xc: operand properties, ranges, address and boolean operators, right-hand sides.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3xc_init(&mut self) { todo!() }
    pub fn p3_operand_lhs(&mut self, t: Link) -> u32 { todo!() }
    pub fn p3_operand_inline(&mut self, t: Link) -> bool { todo!() }
    pub fn p3_operand_level(&mut self, t: Link) -> u32 { todo!() }
    pub fn p3_operand_internal(&mut self, t: Link) -> bool { todo!() }
    pub fn p3_range(&mut self, t: Link, type_: CSEIndex) -> Link { todo!() }
    pub fn p3_span(&mut self, type_: CSEIndex) -> (SEToken, SEToken) { todo!() }
    pub fn p3_addr_op(&mut self, node: TreeIndex, target: CSEIndex) { todo!() }
    pub fn p3_bool_op(&mut self, node: TreeIndex) { todo!() }
    pub fn p3_rhs(&mut self, exp: Link, lhs_type: CSEIndex) -> Link { todo!() }
    pub fn p3_rhs_prime(&mut self, exp: Link, lhs_type: CSEIndex, shorten_ok: bool) -> Link { todo!() }
    pub fn p3_generic_rhs(&mut self, exp: Link, target: CSEIndex) -> Link { todo!() }
    pub fn p3_balanced_rhs(&mut self, exp: Link, target: CSEIndex) -> Link { todo!() }
}
