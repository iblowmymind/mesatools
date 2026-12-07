//! Pass4L: storage layout (Pass4L.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_bits_for_type(&mut self, type_: SEIndex) -> u32 { todo!("BitsForType") }
    pub fn p4_assign_entries(&mut self, root_bti: BTIndex) { todo!("AssignEntries") }
    pub fn p4_layout_locals(&mut self, bti: CBTIndex) -> u32 { todo!("LayoutLocals") }
    pub fn p4_layout_globals(&mut self, bti: CBTIndex, stopping: bool, fragments: bool) -> u32 { todo!("LayoutGlobals") }
    pub fn p4_check_block(&mut self, bti: BTIndex) { todo!("CheckBlock") }
    pub fn p4_layout_block(&mut self, bti: BTIndex, origin: u32) -> u32 { todo!("LayoutBlock") }
    pub fn p4_layout_interface(&mut self, bti: CBTIndex) -> u32 { todo!("LayoutInterface") }
    pub fn p4_layout_args(&mut self, arg_record: RecordSEIndex, origin: u32, body: bool) -> u32 { todo!("LayoutArgs") }
    pub fn p4_layout_fields(&mut self, rsei: RecordSEIndex, offset: u32) { todo!("LayoutFields") }
    pub fn p4_check_fields(&mut self, rsei: RecordSEIndex, origin: u32) { todo!("CheckFields") }
}
