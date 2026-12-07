//! Pass4S: statements and bodies (Pass4S.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_body(&mut self, bti: CBTIndex) { todo!("Body") }
    /// MarkString[local] (its body is empty in Mesa 14).
    pub fn p4_mark_string(&mut self, local: bool) {}
    pub fn p4_subst(&mut self, node: TreeIndex) -> Link { todo!("Subst") }
    pub fn p4_bind_type(&mut self, node: TreeIndex, eval: Map) -> Link { todo!("BindType") }
    pub fn p4_bind_case(&mut self, node: TreeIndex, op: u32, eval: &mut dyn FnMut(&mut Compiler, Link, i32) -> Link) -> Link { todo!("BindCase") }
    pub fn p4_case_driver(&mut self, node: TreeIndex, selection: Map, label_bias: i32) -> Link { todo!("CaseDriver") }
    pub fn p4_catch_nest(&mut self, t: Link) { todo!("CatchNest") }
}
