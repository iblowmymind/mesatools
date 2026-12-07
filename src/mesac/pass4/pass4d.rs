//! Pass4D: declarations and types (Pass4D.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_decl_item(&mut self, item: Link) { todo!("DeclItem") }
    pub fn p4_decl_update(&mut self, item: Link) -> Link { todo!("DeclUpdate") }
    pub fn p4_type_exp(&mut self, type_exp: Link, body: bool, indirect: bool) { todo!("TypeExp") }
    pub fn p4_type_for_tree(&mut self, t: Link) -> SEIndex { todo!("TypeForTree") }
    pub fn p4_canonical_type(&mut self, type_: CSEIndex) -> CSEIndex { todo!("CanonicalType") }
    pub fn p4_bias_for_type(&mut self, type_: CSEIndex) -> i32 { todo!("BiasForType") }
    pub fn p4_rep_for_type(&mut self, type_: CSEIndex) -> u32 { todo!("RepForType") }
    pub fn p4_sparse_rep(&mut self, type_: CSEIndex) -> bool { todo!("SparseRep") }
    pub fn p4_words_for_type(&mut self, type_: CSEIndex) -> u32 { todo!("WordsForType") }
    pub fn p4_comparable_type(&mut self, type_: CSEIndex) -> bool { todo!("ComparableType") }
    pub fn p4_default_basic_ops(&mut self, t: SEIndex, size: u32) -> bool { todo!("DefaultBasicOps") }
}
