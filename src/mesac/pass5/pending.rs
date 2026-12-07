//! Procedures of pass 5 not yet ported (removed as the modules land).
use super::*;
impl Compiler {
    pub fn p5_pret_lex(&mut self, nrets: u32, node: TreeIndex, sig: bool) -> Lexeme { todo!("PRetLex {nrets} {node} {sig}") }
    pub fn p5_build_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 { todo!("BuildArgRecord {t:?} {rsei} {sigerr} {ref_safe}") }
    pub fn p5_push_arg_record(&mut self, t: Link, rsei: RecordSEIndex, sigerr: bool, ref_safe: bool) -> u32 { todo!("PushArgRecord {t:?} {rsei} {sigerr} {ref_safe}") }
    pub fn p5_extract_from(&mut self, t1: Link, tsei: RecordSEIndex, r: VarIndex, transferrec: bool) { todo!("ExtractFrom {t1:?} {tsei} {r} {transferrec}") }
    pub fn p5_start(&mut self, node: TreeIndex) { todo!("start {node}") }
    pub fn p5_restart(&mut self, node: TreeIndex) { todo!("restart {node}") }
    pub fn p5_stop(&mut self, node: TreeIndex) { todo!("stop {node}") }
    pub fn p5_call(&mut self, node: TreeIndex) { todo!("call {node}") }
    pub fn p5_sig_err(&mut self, node: TreeIndex) { todo!("sig_err {node}") }
    pub fn p5_label(&mut self, node: TreeIndex) { todo!("label {node}") }
    pub fn p5_assign(&mut self, node: TreeIndex) { todo!("assign {node}") }
    pub fn p5_extract(&mut self, node: TreeIndex) { todo!("extract {node}") }
    pub fn p5_goto(&mut self, node: TreeIndex) { todo!("goto {node}") }
    pub fn p5_catch_mark(&mut self, node: TreeIndex) { todo!("catch_mark {node}") }
    pub fn p5_proc_init(&mut self, node: TreeIndex) { todo!("proc_init {node}") }
    pub fn p5_wait(&mut self, node: TreeIndex) { todo!("wait {node}") }
    pub fn p5_join(&mut self, node: TreeIndex) { todo!("join {node}") }
    pub fn p5_unlock(&mut self, node: TreeIndex) { todo!("unlock {node}") }
    pub fn p5_free(&mut self, node: TreeIndex) { todo!("free {node}") }
    pub fn p5_ret_with_error(&mut self, node: TreeIndex) { todo!("ret_with_error {node}") }
    pub fn p5_sys_error(&mut self) { todo!("sys_error") }
    pub fn p5_exit(&mut self) { todo!("exit") }
    pub fn p5_loop(&mut self) { todo!("loop") }
    pub fn p5_retry(&mut self) { todo!("retry") }
    pub fn p5_continue(&mut self) { todo!("continue") }
    pub fn p5_case_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme { todo!("CaseStmtExp {root_node} {is_exp}") }
    pub fn p5_bind_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme { todo!("BindStmtExp {root_node} {is_exp}") }
    pub fn p5_sys_call(&mut self, alpha: Byte) { todo!("SysCall {alpha}") }
    pub fn p5_flow_tree(&mut self, t: Link, tf: bool, label: LabelCCIndex) { todo!("FlowTree {t:?} {tf} {label}") }
    pub fn p5_get_label_mark(&mut self) -> LabelInfoIndex { todo!("GetLabelMark") }
    pub fn p5_make_exit_label(&mut self) -> (LabelCCIndex, LabelCCIndex) { todo!("MakeExitLabel") }
    pub fn p5_label_create(&mut self, t: Link) { todo!("LabelCreate {t:?}") }
    pub fn p5_label_list(&mut self, t: Link, elabel: LabelCCIndex, mark: LabelInfoIndex) { todo!("LabelList {t:?} {elabel} {mark}") }
    pub fn p5_s_assign(&mut self, sei: ISEIndex) { todo!("SAssign {sei}") }
    pub fn p5_tt_assign(&mut self, t1: Link, t2: Link) { todo!("TTAssign {t1:?} {t2:?}") }
    pub fn p5_case_test(&mut self, t: Link, fail_label: LabelCCIndex) { todo!("CaseTest {t:?} {fail_label}") }
    pub fn p5_assign_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("AssignExp {node}") }
    pub fn p5_extract_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("ExtractExp {node}") }
    pub fn p5_index(&mut self, node: TreeIndex) -> Lexeme { todo!("Index {node}") }
    pub fn p5_dindex(&mut self, node: TreeIndex) -> Lexeme { todo!("DIndex {node}") }
    pub fn p5_seq_index(&mut self, node: TreeIndex) -> Lexeme { todo!("SeqIndex {node}") }
    pub fn p5_construct_exp(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("ConstructExp {t:?} {node} {options:?}") }
    pub fn p5_construct(&mut self, t: Link, node: TreeIndex, options: StoreOptions) { todo!("Construct {t:?} {node} {options:?}") }
    pub fn p5_row_cons(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("RowCons {t:?} {node} {options:?}") }
    pub fn p5_all(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("All {t:?} {node} {options:?}") }
    pub fn p5_body_init(&mut self, node: TreeIndex) -> Lexeme { todo!("BodyInit {node}") }
    pub fn p5_string_init(&mut self, node: TreeIndex) -> Lexeme { todo!("StringInit {node}") }
    pub fn p5_call_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("CallExp {node}") }
    pub fn p5_sig_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("SigExp {node}") }
    pub fn p5_err_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("ErrExp {node}") }
    pub fn p5_sys_err_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("SysErrExp {node}") }
    pub fn p5_start_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("StartExp {node}") }
    pub fn p5_new(&mut self, node: TreeIndex) -> Lexeme { todo!("New {node}") }
    pub fn p5_create(&mut self, node: TreeIndex) -> Lexeme { todo!("Create {node}") }
    pub fn p5_fork_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("ForkExp {node}") }
    pub fn p5_join_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("JoinExp {node}") }
    pub fn p5_narrow_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("NarrowExp {node}") }
    pub fn p5_flow_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("FlowExp {node}") }
}
