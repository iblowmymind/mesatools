//! Procedures of pass 5 not yet ported (removed as the modules land).
use super::*;
impl Compiler {
    pub fn p5_transfer_construct(&mut self, nparms: u32, resident: bool, t: Link, tsei: CSEIndex) { todo!("TransferConstruct {nparms} {resident} {t:?} {tsei}") }
    pub fn p5_label(&mut self, node: TreeIndex) { todo!("label {node}") }
    pub fn p5_goto(&mut self, node: TreeIndex) { todo!("goto {node}") }
    pub fn p5_catch_mark(&mut self, node: TreeIndex) { todo!("catch_mark {node}") }
    pub fn p5_exit(&mut self) { todo!("exit") }
    pub fn p5_loop(&mut self) { todo!("loop") }
    pub fn p5_retry(&mut self) { todo!("retry") }
    pub fn p5_continue(&mut self) { todo!("continue") }
    pub fn p5_case_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme { todo!("CaseStmtExp {root_node} {is_exp}") }
    pub fn p5_bind_stmt_exp(&mut self, root_node: TreeIndex, is_exp: bool) -> Lexeme { todo!("BindStmtExp {root_node} {is_exp}") }
    pub fn p5_flow_tree(&mut self, t: Link, tf: bool, label: LabelCCIndex) { todo!("FlowTree {t:?} {tf} {label}") }
    pub fn p5_get_label_mark(&mut self) -> LabelInfoIndex { todo!("GetLabelMark") }
    pub fn p5_make_exit_label(&mut self) -> (LabelCCIndex, LabelCCIndex) { todo!("MakeExitLabel") }
    pub fn p5_label_create(&mut self, t: Link) { todo!("LabelCreate {t:?}") }
    pub fn p5_label_list(&mut self, t: Link, elabel: LabelCCIndex, mark: LabelInfoIndex) { todo!("LabelList {t:?} {elabel} {mark}") }
    pub fn p5_case_test(&mut self, t: Link, fail_label: LabelCCIndex) { todo!("CaseTest {t:?} {fail_label}") }
    pub fn p5_construct_exp(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("ConstructExp {t:?} {node} {options:?}") }
    pub fn p5_construct(&mut self, t: Link, node: TreeIndex, options: StoreOptions) { todo!("Construct {t:?} {node} {options:?}") }
    pub fn p5_row_cons(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("RowCons {t:?} {node} {options:?}") }
    pub fn p5_all(&mut self, t: Link, node: TreeIndex, options: StoreOptions) -> Lexeme { todo!("All {t:?} {node} {options:?}") }
    pub fn p5_new(&mut self, node: TreeIndex) -> Lexeme { todo!("New {node}") }
    pub fn p5_narrow_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("NarrowExp {node}") }
    pub fn p5_flow_exp(&mut self, node: TreeIndex) -> Lexeme { todo!("FlowExp {node}") }
    pub fn p5_variant_construct(&mut self, t1: Link, t2: Link, options: StoreOptions) { todo!("VariantConstruct {t1:?} {t2:?} {options:?}") }
}
