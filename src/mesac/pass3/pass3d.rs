//! Pass3D: declarations and type expressions.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

/// A catch phrase for CheckTypeLoop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeLoopHandler { Node(TreeIndex), False }

impl Compiler {
    pub fn p3_pass3d_init(&mut self) { todo!() }
    pub fn p3_item_id(&mut self, t: Link) -> ISEIndex { todo!() }
    pub fn p3_first_id(&mut self, node: TreeIndex) -> ISEIndex { todo!() }
    pub fn p3_decl_list(&mut self, t: Link) { todo!() }
    pub fn p3_initial_exp(&mut self, t: Link, type_: SEIndex) -> (Link, bool) { todo!() }
    pub fn p3_resolve_type(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_resolve_value(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_type_exp(&mut self, t: Link) -> Link { todo!() }
    pub fn p3_type_appl(&mut self, t: Link) -> Link { todo!() }
    pub fn p3_type_for_tree(&mut self, t: Link) -> SEIndex { todo!() }
}
