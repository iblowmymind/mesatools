//! Stubs for procedures that other agents own and pass 5 calls (agent D).
use crate::mesac::Compiler;

impl Compiler {
    /// ObjectOut.NextFilePage (agent C): the next free page of the object file.
    pub fn next_file_page(&mut self) -> u32 { todo!("NextFilePage") }
}
