//! Pass4B: the BCD (Pass4B.mesa).
//!
//! Stub until the port lands: every exported procedure with its signature.

#![allow(unused_variables, unused_imports)]

use super::super::symtab::*;
use super::super::treeops::Map;
use super::super::Compiler;
use super::*;

impl Compiler {
    pub fn p4_make_dummy_link(&mut self, ep: u32, gfi: u32) -> u32 { dummy_link(ep, gfi) }
    pub fn p4_process_directory(&mut self, t: Link) { todo!("ProcessDirectory") }
    pub fn p4_assign_imports(&mut self, t: Link) { todo!("AssignImports") }
    pub fn p4_process_sym_literals(&mut self) { todo!("ProcessSymLiterals") }
    pub fn p4_process_imports(&mut self, t: Link) { todo!("ProcessImports") }
    pub fn p4_process_exports(&mut self, t: Link) -> Link { todo!("ProcessExports") }
    pub fn p4_init_bcd(&mut self, ids: Link) { todo!("InitBCD") }
    pub fn p4_finish_bcd(&mut self, ids: Link) { todo!("FinishBCD") }
    pub fn p4_match_bcd(&mut self) -> bool { false }
}

/// An entry of typeMap: [opaque: BcdDefs.TMRecord, concrete: BcdDefs.TYPRecord].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeMapEntry {
    pub opaque: [u16; 5],
    pub concrete: [u16; 4],
}
