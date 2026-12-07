//! ObjectOut: writing the object file (BCD, code, symbol segment).
//!
//! OWNER: agent C. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    pub fn start_object_file(&mut self) { todo!("StartObjectFile") }
    pub fn table_out(&mut self) { todo!("TableOut") }
    pub fn end_object_file(&mut self, update: bool) { todo!("EndObjectFile {update}") }
}
