//! Pass 3: name binding and type checking (P3, Pass3*).
//!
//! OWNER: agent B. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    pub fn p3_unit(&mut self, t: Link) -> Link { todo!("P3Unit {t:?}") }
    pub fn p3_postlude(&mut self, expand: bool) { todo!("P3Postlude {expand}") }
}
