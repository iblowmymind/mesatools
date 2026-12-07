//! P1Unit: run pass 1 (crate::compile) and move its hash entries, literals, strings and tree into the own symbol table.
//!
//! OWNER: agent A. Stub until the port lands.

#[allow(unused_imports)]
use super::symtab::*;
#[allow(unused_imports)]
use super::Compiler;


impl Compiler {
    /// P1Unit: parse the source; the root is left on the tree stack. Returns whether it parsed.
    pub fn p1_unit(&mut self) -> anyhow::Result<bool> { todo!("P1Unit") }
}
