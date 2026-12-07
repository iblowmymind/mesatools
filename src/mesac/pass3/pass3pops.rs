//! Pass3POps: reference counts and association lists for inline expansion.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_init_pass3_pops(&mut self) { todo!() }
    pub fn p3_counted_sei(&mut self, sei: ISEIndex) -> bool { todo!() }
    pub fn p3_incr_count(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_decr_count(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_adjust_for_name(&mut self, t: Link) { todo!() }
    pub fn p3_set_ctx_counts(&mut self, ctx: CTXIndex, n_refs: u32) { todo!() }
    pub fn p3_compute_arg_counts(&mut self, type_: CSEIndex, body: Link) { todo!() }
    pub fn p3_field_ctx(&mut self, r_sei: RecordSEIndex) -> CTXIndex { todo!() }
    pub fn p3_push_a_list(&mut self, a_link: ANode) { todo!() }
    pub fn p3_pop_a_list(&mut self) -> ANode { todo!() }
    pub fn p3_expand_sei(&mut self, sei: ISEIndex) -> Link { todo!() }
}
