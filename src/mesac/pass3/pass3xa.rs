//! Pass3Xa: field matching, assignment, extraction, selection and application.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3xa_init(&mut self) { todo!() }
    pub fn p3_check_scope(&mut self, t: Link, type_: CSEIndex) -> Link { todo!() }
    pub fn p3_field_default(&mut self, sei: ISEIndex) -> Link { todo!() }
    pub fn p3_match_fields(&mut self, record: RecordSEIndex, exp_list: Link, init: bool, scope_check: bool) -> Link { todo!() }
    pub fn p3_initialization(&mut self, type_: CSEIndex, t: Link) -> Link { todo!() }
    pub fn p3_assignment(&mut self, node: TreeIndex) { todo!() }
    pub fn p3_extract(&mut self, node: TreeIndex) { todo!() }
    pub fn p3_dot(&mut self, node: TreeIndex, target: CSEIndex) -> TreeIndex { todo!() }
    pub fn p3_apply(&mut self, node: TreeIndex, target: CSEIndex, must_xfer: bool) -> TreeIndex { todo!() }
    pub fn p3_all(&mut self, node: TreeIndex, target: CSEIndex, init: bool) { todo!() }
    pub fn p3_interface_ctx(&mut self, type_: CSEIndex, v: Link) -> CTXIndex { todo!() }
}
