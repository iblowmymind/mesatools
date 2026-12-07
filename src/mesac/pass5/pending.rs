//! Procedures of pass 5 not yet ported (removed as the modules land).
use super::*;
impl Compiler {
    pub fn p5drv_module(&mut self) { todo!("Driver.Module") }
    pub fn p5_gen_heap_lex(&mut self) -> Lexeme { todo!("GenHeapLex") }
    pub fn p5_gen_temp_lex(&mut self, n: u32) -> Lexeme { todo!("GenTempLex {n}") }
    pub fn p5_gen_anon_lex(&mut self, n: u32) -> Lexeme { todo!("GenAnonLex {n}") }
}
