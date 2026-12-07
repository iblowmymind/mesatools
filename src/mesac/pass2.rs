//! Pass2: contexts and symbol entries for declarations.
//!
//! OWNER: agent A. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    pub fn p2_unit(&mut self, t: Link) -> Link { todo!("P2Unit {t:?}") }
}
