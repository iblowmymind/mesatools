//! Pass4Ops: literals and constant folding (Pass4Ops.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_tree_literal(&mut self, t: Link) -> bool { todo!("TreeLiteral") }
    pub fn p4_tree_literal_value(&mut self, t: Link) -> u32 { todo!("TreeLiteralValue") }
    pub fn p4_make_tree_literal(&mut self, val: u32) -> Link { todo!("MakeTreeLiteral") }
    pub fn p4_structured_literal(&mut self, t: Link) -> bool { todo!("StructuredLiteral") }
    /// TreeLiteralDesc: the LitDescriptor [offset, length] of a word or
    /// multi-word literal (as LiteralOps.DescriptorValue gives it).
    pub fn p4_tree_literal_desc(&mut self, t: Link) -> (u32, u32) { todo!("TreeLiteralDesc") }
    pub fn p4_literal_rep(&mut self, t: Link, rep: u32) -> u32 { todo!("LiteralRep") }
    pub fn p4_int_to_real(&mut self, node: TreeIndex) -> Link { todo!("IntToReal") }
    pub fn p4_short_to_long(&mut self, node: TreeIndex, rep: u32) -> Link { todo!("ShortToLong") }
    pub fn p4_long_to_short(&mut self, node: TreeIndex, rep: u32) -> Link { todo!("LongToShort") }
    pub fn p4_zero_p(&mut self, t: Link) -> bool { todo!("ZeroP") }
    pub fn p4_fold_expr(&mut self, node: TreeIndex, rep: u32) -> Link { todo!("FoldExpr") }
    pub fn p4_rel_test(&mut self, l: Link, r: Link, op: u32, rep: u32) -> bool { todo!("RelTest") }
    pub fn p4_interval_test(&mut self, l: Link, r: Link, rep: u32) -> bool { todo!("IntervalTest") }
}
