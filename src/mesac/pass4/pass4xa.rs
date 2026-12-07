//! Pass4Xa: expressions, part A (Pass4Xa.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_make_arg_record(&mut self, record: RecordSEIndex, exp_list: Link) -> Link { todo!("MakeArgRecord") }
    /// FillMultiWord[words, origin, t]: words is the LiteralOps.ValueDescriptor.
    pub fn p4_fill_multi_word(&mut self, words: &mut [u16], origin: u32, t: Link) { todo!("FillMultiWord") }
    pub fn p4_pad_record(&mut self, t: Link, l_type: CSEIndex) -> Link { todo!("PadRecord") }
    pub fn p4_substx(&mut self, node: TreeIndex) -> Link { todo!("Substx") }
    pub fn p4_call(&mut self, node: TreeIndex) -> Link { todo!("Call") }
    pub fn p4_construct(&mut self, node: TreeIndex) -> Link { todo!("Construct") }
    pub fn p4_union(&mut self, node: TreeIndex) -> Link { todo!("Union") }
    pub fn p4_row_construct(&mut self, node: TreeIndex) -> Link { todo!("RowConstruct") }
    pub fn p4_all(&mut self, node: TreeIndex) -> Link { todo!("All") }
    pub fn p4_dollar(&mut self, node: TreeIndex) -> Link { todo!("Dollar") }
    pub fn p4_index(&mut self, node: TreeIndex) -> Link { todo!("Index") }
    pub fn p4_seq_index(&mut self, node: TreeIndex) -> Link { todo!("SeqIndex") }
    pub fn p4_reloc(&mut self, node: TreeIndex) -> Link { todo!("Reloc") }
    pub fn p4_assignment(&mut self, node: TreeIndex) -> Link { todo!("Assignment") }
    pub fn p4_extract(&mut self, node: TreeIndex) -> Link { todo!("Extract") }
    pub fn p4_new(&mut self, node: TreeIndex) -> Link { todo!("New") }
    pub fn p4_narrow(&mut self, node: TreeIndex) -> Link { todo!("Narrow") }
    pub fn p4_rhs(&mut self, exp: Link, l_type: CSEIndex, void_ok: bool) -> Link { todo!("Rhs") }
    pub fn p4_cover(&mut self, l_type: CSEIndex, l_rep: u32, r_type: CSEIndex, r_rep: u32) -> u32 { todo!("Cover") }
    pub fn p4_check_range(&mut self, t: Link, bound: u32, type_: CSEIndex) -> Link { todo!("CheckRange") }
    pub fn p4_rewrite_assign(&mut self, node: TreeIndex, l_type: CSEIndex) -> Link { todo!("RewriteAssign") }
}
