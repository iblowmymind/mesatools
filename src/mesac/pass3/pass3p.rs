//! Pass3P: inline procedures and their expansion (P3Postlude).
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SharingItem { pub old: Link, pub new: Link }

impl Compiler {
    pub fn p3_postlude(&mut self, expand: bool) { todo!() }
    pub fn p3_expand_tree(&mut self, t: Link) -> Link { todo!() }
}
