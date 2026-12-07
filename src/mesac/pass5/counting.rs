//! CountingImpl: routines for counted references (all raise
//! CountingImplCalled in Mesa 14; the procedures are `p5_cnt_<name>`).

use super::*;

impl Compiler {
    fn p5cnt_called(&self) -> ! { panic!("CountingImplCalled") }
    pub fn p5_cnt_fill_counted(&mut self, space: VarIndex, source: VarIndex, options: StoreOptions, typ: SEIndex) { self.p5cnt_called() }
    pub fn p5_cnt_allocate(&mut self, zone: Link, typ: SEIndex, catch: Link, push_size: &mut dyn FnMut(&mut Compiler)) { self.p5cnt_called() }
    pub fn p5_cnt_var_var_assign_counted(&mut self, to: VarIndex, from: VarIndex, options: StoreOptions, typ: SEIndex) -> Lexeme { self.p5cnt_called() }
    pub fn p5_cnt_free(&mut self, var: VarIndex, counted: bool, zone: Link, catch: Link) { self.p5cnt_called() }
    pub fn p5_cnt_load_long_address(&mut self, v: VarIndex) { self.p5cnt_called() }
}
