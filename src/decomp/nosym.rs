//! A symbol table for a module that has none: only the predeclared types.

use super::input::Unit;
use crate::mesac::alloc;
use crate::mesac::symtab::SymTab;

pub fn table(_u: &Unit) -> SymTab {
    let mut c = crate::mesac::Compiler::new(Vec::new(), Default::default());
    c.data.switches = crate::mesac::sequencer::default_switches();
    c.own.a.chunkify(alloc::TREE);
    c.own.a.chunkify(alloc::CODE);
    c.own.create();
    c.data.outer_ctx = c.prefill_mesa_symbols();
    c.own.header = vec![0; 47];
    std::mem::take(&mut c.own)
}
