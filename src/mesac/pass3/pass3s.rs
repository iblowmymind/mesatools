//! Pass3S: bodies, scopes and statements.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3s_init(&mut self) { todo!() }
    pub fn p3_body_list(&mut self, first_bti: BTIndex) { todo!() }
    pub fn p3_scope(&mut self, node: TreeIndex, body: Map) { todo!() }
    pub fn p3_safety_attr(&mut self, node: TreeIndex) -> u32 { todo!() }
    pub fn p3_set_safety(&mut self, new: u32) { todo!() }
    pub fn p3_stmt(&mut self, t: Link) -> Link { todo!() }
    pub fn p3_case(&mut self, node: TreeIndex, selection: Map) { todo!() }
    pub fn p3_bump_arg_refs(&mut self, record: RecordSEIndex, write: bool) { todo!() }
    pub fn p3_check_locals(&mut self, t: Link) -> bool { todo!() }
}
