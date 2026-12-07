//! TypePack (Types interface): type equivalence and assignability.
//!
//! OWNER: agent A.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;
use super::H;

/// Types.Handle: RECORD [stb: SymbolTable.Handle, sei: CSEIndex].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle { pub stb: H, pub sei: CSEIndex }

impl Default for Handle {
    fn default() -> Handle { Handle { stb: H::Own, sei: SE_NULL } }
}

impl Compiler {
    pub fn types_assignable(&mut self, type_l: Handle, type_r: Handle) -> bool { todo!("Types.Assignable {type_l:?} {type_r:?}") }
    pub fn types_equivalent(&mut self, type1: Handle, type2: Handle) -> bool { todo!("Types.Equivalent {type1:?} {type2:?}") }
}
