//! Procedures of pass 5 not yet ported (removed as the modules land).
use super::*;
impl Compiler {
    pub fn p5drv_module(&mut self) { todo!("Driver.Module") }
}
impl Compiler {
    pub fn p5_move_to_code_word(&mut self) -> u32 { todo!("MoveToCodeWord") }
    pub fn p5_write_code_word(&mut self, w: u32) { todo!("WriteCodeWord {w}") }
    pub fn p5_push_lex(&mut self, l: Lexeme) { todo!("PushLex {l:?}") }
}
