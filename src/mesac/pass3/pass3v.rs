//! Pass3V: variants and discrimination.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3v_init(&mut self) { todo!() }
    pub fn p3_variant_union_type(&mut self, type_: SEIndex) -> CSEIndex { todo!() }
    pub fn p3_select_variant_type(&mut self, type_: SEIndex, tag: HTIndex) -> ISEIndex { todo!() }
    pub fn p3_sequence_field(&mut self, r_sei: RecordSEIndex) -> ISEIndex { todo!() }
    pub fn p3_discriminated_type(&mut self, base_type: CSEIndex, t: Link) -> CSEIndex { todo!() }
    pub fn p3_discrimination(&mut self, node: TreeIndex, selection: Map) { todo!() }
}
