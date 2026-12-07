//! Stubs for procedures agent C (pass 4) calls that other agents own.
//! Deleted at merge; the real ones are in `types` and `copier` (agent A).

#![allow(unused_variables)]

use super::super::symtab::*;
use super::super::treeops::H;
use super::super::Compiler;

/// Types.Handle: RECORD [stb: SymbolTable.Handle, sei: CSEIndex].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle {
    pub stb: H,
    pub sei: CSEIndex,
}

impl Default for Handle {
    fn default() -> Self { Handle { stb: H::Own, sei: SE_NULL } }
}

impl Compiler {
    /// Types.Assignable [typeL, typeR: Handle] RETURNS [BOOLEAN].
    pub fn types_assignable(&mut self, type_l: Handle, type_r: Handle) -> bool { todo!("Types.Assignable") }
    /// Types.Equivalent [type1, type2: Handle] RETURNS [BOOLEAN].
    pub fn types_equivalent(&mut self, type1: Handle, type2: Handle) -> bool { todo!("Types.Equivalent") }
    /// Copier.GetSymbolTable [mdi] RETURNS [SymbolTable.Handle] (NIL is None).
    pub fn copier_get_symbol_table(&mut self, mdi: MDIndex) -> Option<usize> { todo!("Copier.GetSymbolTable") }
    /// Copier.FreeSymbolTable [SymbolTable.Handle].
    pub fn copier_free_symbol_table(&mut self, h: usize) { todo!("Copier.FreeSymbolTable") }
}
