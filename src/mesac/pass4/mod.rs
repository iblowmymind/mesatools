//! Pass 4: storage layout, constant folding and the BCD (P4, Pass4*).
//!
//! OWNER: agent C. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    pub fn p4_unit(&mut self, t: Link) { todo!("P4Unit {t:?}") }
}
