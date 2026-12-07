//! Pass3Xb: expressions.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

/// A catch phrase for UnresolvedTypes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnresolvedHandler { Fail }

impl Compiler {
    pub fn p3_pass3xb_init(&mut self) { todo!() }
    pub fn p3_exp_reset(&mut self) { todo!() }
    pub fn p3_r_push(&mut self, type_: CSEIndex, attr: Attr) { todo!() }
    pub fn p3_r_pop(&mut self) { todo!() }
    pub fn p3_r_type(&mut self) -> CSEIndex { todo!() }
    pub fn p3_r_attr(&mut self) -> Attr { todo!() }
    pub fn p3_operand_type(&mut self, t: Link) -> CSEIndex { todo!() }
    pub fn p3_long_path(&mut self, t: Link) -> bool { todo!() }
    pub fn p3_force_type(&mut self, t: Link, type_: CSEIndex) -> Link { todo!() }
    pub fn p3_up_arrow(&mut self, node: TreeIndex) { todo!() }
    pub fn p3_interval(&mut self, t: Link, target: CSEIndex, constant: bool) { todo!() }
    pub fn p3_lengthen(&mut self, t: Link, target: CSEIndex) -> Link { todo!() }
    pub fn p3_shorten(&mut self, t: Link, target: CSEIndex) -> Link { todo!() }
    pub fn p3_float(&mut self, t: Link, type_: CSEIndex, target: CSEIndex) -> Link { todo!() }
    pub fn p3_exp(&mut self, exp: Link, target: CSEIndex) -> Link { todo!() }
    pub fn p3_void_exp(&mut self, t: Link) -> Link { todo!() }
}
