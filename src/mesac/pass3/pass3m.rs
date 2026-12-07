//! Pass3M: miscellaneous statements, transfers, bodies, monitors, catch phrases.
//! (skeleton: the exported procedures, until the port of this module lands)

#![allow(unused_variables, unused_imports)]

use super::*;
use super::super::symtab::*;
use super::super::log::ec;
use super::super::treeops::Map;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3m_init(&mut self) { todo!() }
    pub fn p3_misc_stmt(&mut self, node: TreeIndex) -> Link { todo!() }
    pub fn p3_misc_xfer(&mut self, node: TreeIndex, target: CSEIndex) -> Link { todo!() }
    pub fn p3_make_frame_record(&mut self, t: Link) -> CSEIndex { todo!() }
    pub fn p3_body_for_tree(&mut self, t: Link) -> CBTIndex { todo!() }
    pub fn p3_xfer_for_frame(&mut self, ctx: CTXIndex) -> CSEIndex { todo!() }
    pub fn p3_lock_var(&mut self, t: Link) -> Link { todo!() }
    pub fn p3_find_lock_params(&mut self) -> (ISEIndex, ISEIndex) { todo!() }
    pub fn p3_copy_lock(&mut self) -> Link { todo!() }
    pub fn p3_signal(&mut self, node: TreeIndex) -> Link { todo!() }
    pub fn p3_catch_phrase(&mut self, t: Link) -> bool { todo!() }
    pub fn p3_text_rep(&mut self, r_type: SEIndex) -> u32 { todo!() }
}
