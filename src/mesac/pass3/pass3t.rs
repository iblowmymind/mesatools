//! Pass3T: type predicates and type constructors.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3t_init(&mut self) { todo!() }
    pub fn p3_canonical_type(&mut self, type_: CSEIndex) -> CSEIndex { todo!() }
    pub fn p3_target_type(&mut self, type_: CSEIndex) -> CSEIndex { todo!() }
    pub fn p3_unbundle(&mut self, record: RecordSEIndex) -> CSEIndex { todo!() }
    pub fn p3_access_mode(&mut self, type_: CSEIndex) -> u32 { todo!() }
    pub fn p3_assignable_type(&mut self, type_: CSEIndex, safe: bool) -> bool { todo!() }
    pub fn p3_bundling(&mut self, type_: CSEIndex) -> u32 { todo!() }
    pub fn p3_identified_type(&mut self, type_: CSEIndex) -> bool { todo!() }
    pub fn p3_index_type(&mut self, type_: SEIndex) -> bool { todo!() }
    pub fn p3_newable_type(&mut self, type_: SEIndex) -> bool { todo!() }
    pub fn p3_nullable_type(&mut self, type_: SEIndex) -> bool { todo!() }
    pub fn p3_ordered_type(&mut self, type_: SEIndex) -> bool { todo!() }
    pub fn p3_default(&mut self, type_: SEIndex) -> u32 { todo!() }
    pub fn p3_default_init(&mut self, type_: SEIndex) -> Link { todo!() }
    pub fn p3_voidable(&mut self, type_: SEIndex) -> bool { todo!() }
    pub fn p3_void_item(&mut self, t: Link) -> bool { todo!() }
    pub fn p3_narrowing(&mut self, type_: CSEIndex, target: CSEIndex) -> NarrowOp { todo!() }
    pub fn p3_marked_type(&mut self, type_: CSEIndex) -> CSEIndex { todo!() }
    pub fn p3_make_long_type(&mut self, r_type: SEIndex, hint: CSEIndex) -> CSEIndex { todo!() }
    pub fn p3_make_ref_type(&mut self, c_type: SEIndex, hint: CSEIndex, read_only: bool, counted: bool, var: bool) -> CSEIndex { todo!() }
}
