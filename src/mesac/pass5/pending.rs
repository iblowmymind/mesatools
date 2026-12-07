//! Procedures of pass 5 not yet ported (removed as the modules land).
use super::*;
impl Compiler {
    pub fn p5_push_lex(&mut self, l: Lexeme) { todo!("PushLex {l:?}") }
    pub fn p5_exp(&mut self, t: Link) -> Lexeme { todo!("Exp {t:?}") }
    pub fn p5_statement_tree(&mut self, t: Link) -> Link { todo!("StatementTree {t:?}") }
    pub fn p5_pret_lex(&mut self, nrets: u32, node: TreeIndex, sig: bool) -> Lexeme { todo!("PRetLex {nrets} {node} {sig}") }
    pub fn p5_build_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 { todo!("BuildArgRecord {t:?} {rsei} {sigerr} {ref_safe}") }
    pub fn p5_push_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 { todo!("PushArgRecord {t:?} {rsei} {sigerr} {ref_safe}") }
    pub fn p5_extract_from(&mut self, t1: Link, tsei: RecordSEIndex, r: VarIndex, transferrec: bool) { todo!("ExtractFrom {t1:?} {tsei} {r} {transferrec}") }
}
