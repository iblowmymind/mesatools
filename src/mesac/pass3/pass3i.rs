//! Pass3I: identifiers, contexts and reference bookkeeping.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefItem { pub kind: u32, pub sei: ISEIndex }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ContextEntry {}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CtxRestriction { pub ctx: CTXIndex, pub list: Link }

impl Compiler {
    pub fn p3_record_mention(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_record_lhs(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_seal_ref_stack(&mut self) { todo!() }
    pub fn p3_unseal_ref_stack(&mut self) { todo!() }
    pub fn p3_clear_ref_stack(&mut self) { todo!() }
    pub fn p3_enter_type(&mut self, type_: SEIndex, canonical: bool) { todo!() }
    pub fn p3_enter_composite(&mut self, type_: CSEIndex, t: Link, init: bool) { todo!() }
    pub fn p3_id(&mut self, hti: HTIndex) -> Link { todo!() }
    pub fn p3_field_id(&mut self, hti: HTIndex, type_: RecordSEIndex) -> (u32, ISEIndex) { todo!() }
    pub fn p3_interface_id(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) { todo!() }
    pub fn p3_cluster_id(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) { todo!() }
    pub fn p3_bump_count(&mut self, sei: ISEIndex) { todo!() }
    pub fn p3_complete_record(&mut self, r_sei: RecordSEIndex, depth: u32) { todo!() }
    pub fn p3_arrange_keys(&mut self, exp_list: Link, next_key: &mut dyn FnMut(&mut Compiler) -> HTIndex,
        omitted_value: &mut dyn FnMut(&mut Compiler) -> Link) -> u32 { todo!() }
    pub fn p3_bind_tree(&mut self, t: Link, binding: &mut dyn FnMut(&mut Compiler, ISEIndex) -> Link) -> Link { todo!() }
    pub fn p3_copy_tree(&mut self, t: Link) -> Link { todo!() }
    pub fn p3_update_tree_attr(&mut self, t: Link) -> Attr { todo!() }
    pub fn p3_push_ctx(&mut self, ctx: CTXIndex) { todo!() }
    pub fn p3_push_record_ctx(&mut self, r_sei: RecordSEIndex, base: Link, indirect: bool) { todo!() }
    pub fn p3_update_record_ctx(&mut self, type_: RecordSEIndex) { todo!() }
    pub fn p3_push_ht_ctx(&mut self, hti: HTIndex, base: Link, indirect: bool) { todo!() }
    pub fn p3_pop_ctx(&mut self) { todo!() }
    pub fn p3_top_ctx(&mut self) -> CTXIndex { todo!() }
    pub fn p3_find_se(&mut self, hti: HTIndex) -> (ISEIndex, Link, bool) { todo!() }
    pub fn p3_search_ctx_list(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) { todo!() }
    pub fn p3_main_included_ctx(&mut self, mdi: MDIndex) -> CTXIndex { todo!() }
    pub fn p3_shared(&mut self, ctx: CTXIndex) -> bool { todo!() }
    pub fn p3_make_id_table(&mut self, n_id_lists: u32) { todo!() }
    pub fn p3_enter_id_list(&mut self, ctx: CTXIndex, list: Link) { todo!() }
    pub fn p3_check_disjoint(&mut self, ctx1: CTXIndex, ctx2: CTXIndex) { todo!() }
    pub fn p3_open_pointer(&mut self, t: Link, type_: CSEIndex) -> (Link, CSEIndex) { todo!() }
    pub fn p3_base_tree(&mut self, t: Link, type_: CSEIndex) -> Link { todo!() }
    pub fn p3_open_base(&mut self, t: Link, hti: HTIndex) -> Link { todo!() }
    pub fn p3_close_base(&mut self, t: Link, hti: HTIndex) { todo!() }
    pub fn p3_pass3i_init(&mut self) { todo!() }
    pub fn p3_id_reset(&mut self, t: Link) { todo!() }
}
