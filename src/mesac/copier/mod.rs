//! Copier (SymbolCopierA/B, FilePack, SymbolCache): reading other modules' symbol tables.
//!
//! OWNER: agent A. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    pub fn copier_file_init(&mut self) { todo!("Copier.FileInit") }
    pub fn copier_file_reset(&mut self) { todo!("Copier.FileReset") }
}
