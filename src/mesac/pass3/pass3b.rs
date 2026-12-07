//! Pass3B: module header, directory, imports and exports.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3b_init(&mut self) { todo!() }
    pub fn p3_header(&mut self, node: TreeIndex) { todo!() }
    pub fn p3_set_default_import(&mut self, i_ctx: CTXIndex, implicit_ok: bool) { todo!() }
}
