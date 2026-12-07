//! Flow: code for conditions in flow context (FlowTree), labels, EXIT,
//! LOOP, GOTO, RETRY and CONTINUE.

use super::*;
use super::catchf;
use crate::mesac::L;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// labelStack
    pub label_stack: LabelInfoIndex,
}

/// JumpNN: signed jumps, indexed by relE..relLE.
const JUMP_NN: [u32; 6] = [jt::JUMP_E, jt::JUMP_N, jt::JUMP_L, jt::JUMP_GE, jt::JUMP_G, jt::JUMP_LE];
/// UJumpNN: unsigned jumps, indexed by relE..relLE.
const UJUMP_NN: [u32; 6] = [jt::JUMP_E, jt::JUMP_N, jt::UJUMP_L, jt::UJUMP_GE, jt::UJUMP_G, jt::UJUMP_LE];
/// RNN: the relation with its operands exchanged.
const RNN: [u32; 6] = [nn::REL_E, nn::REL_N, nn::REL_G, nn::REL_LE, nn::REL_L, nn::REL_GE];
/// CNN: the complementary relation.
const CNN: [u32; 6] = [nn::REL_N, nn::REL_E, nn::REL_GE, nn::REL_L, nn::REL_LE, nn::REL_G];

fn jump_nn(n: u32) -> u32 { JUMP_NN[(n - nn::REL_E) as usize] }
fn ujump_nn(n: u32) -> u32 { UJUMP_NN[(n - nn::REL_E) as usize] }
fn rnn(n: u32) -> u32 { RNN[(n - nn::REL_E) as usize] }
fn cnn(n: u32) -> u32 { CNN[(n - nn::REL_E) as usize] }

impl Compiler {
    /// FlowTree: produces code to jump to label on condition tf.
    pub fn p5_flow_tree(&mut self, t: Link, tf: bool, label: LabelCCIndex) {
        match t.kind() {
            L::Symbol(index) => {
                self.p5_push_lex(Lexeme::Se(index));
                self.p5_push_lit_val(0);
                self.p5_out_jump(if tf { jt::JUMP_N } else { jt::JUMP_E }, label);
            }
            L::Subtree(node) => match self.own.tn_name(node) {
                nn::AND | nn::OR => {
                    self.p5.hf.push(Hf::Reject);
                    let sw = if self.own.tn_name(node) == nn::AND { tf } else { !tf };
                    let s1 = self.own.son(node, 1);
                    let s2 = self.own.son(node, 2);
                    if sw {
                        let label1 = self.p5_label_alloc();
                        self.p5_flow_tree(s1, !tf, label1);
                        self.p5_flow_tree(s2, tf, label);
                        self.p5_insert_label(label1);
                    } else {
                        self.p5_flow_tree(s1, tf, label);
                        self.p5_flow_tree(s2, tf, label);
                    }
                    self.p5.hf.pop();
                }
                nn::NOT => { let s1 = self.own.son(node, 1); self.p5_flow_tree(s1, !tf, label) }
                nn::CAST => { let s1 = self.own.son(node, 1); self.p5_flow_tree(s1, tf, label) } // ignore casts
                nn::IN => self.p5fl_flow_in(t, tf, label),
                nn::NOTIN => self.p5fl_flow_in(t, !tf, label),
                nn::REL_E | nn::REL_N | nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE =>
                    self.p5fl_sf_rel(node, tf, label),
                nn::ISTYPE => self.p5_type_rel(node, tf, label),
                _ => {
                    // must be a BOOLEAN expression
                    self.p5_push_rhs(t);
                    self.p5_push_lit_val(0);
                    self.p5_out_jump(if tf { jt::JUMP_N } else { jt::JUMP_E }, label);
                }
            },
            L::Lit(_) | L::Str(_) => {
                let val = self.p5_tree_literal_value(t);
                if tf == (val != 0) { self.p5_out_jump(jt::JUMP, label) }
            }
            _ => {}
        }
    }

    /// Exp[t] with "LogHeapFree => IF calltree = t THEN RESUME [TRUE,
    /// hLex _ P5.GenAnonLex[1]] ELSE RESUME [FALSE, NullLex]"; returns the
    /// lexeme and hLex (unchanged if the handler did not run).
    fn p5fl_exp_anon(&mut self, t: Link, hlex: Lexeme) -> (Lexeme, Lexeme) {
        let (l, h) = self.p5_with_hf(Hf::AnonIfCall { t, hlex }, |c| c.p5_exp(t));
        let hlex = match h { Hf::AnonIfCall { hlex, .. } => hlex, _ => hlex };
        (l, hlex)
    }

    /// PushRhs[t] with the same catch phrase.
    fn p5fl_push_rhs_anon(&mut self, t: Link, hlex: Lexeme) -> Lexeme {
        let ((), h) = self.p5_with_hf(Hf::AnonIfCall { t, hlex }, |c| c.p5_push_rhs(t));
        match h { Hf::AnonIfCall { hlex, .. } => hlex, _ => hlex }
    }

    /// SFRel: main subroutine of Cflow for handling relationals.
    fn p5fl_sf_rel(&mut self, node: TreeIndex, tf: bool, label: LabelCCIndex) {
        let mut t1 = self.own.son(node, 1);
        let t2;
        let mut n = self.own.tn_name(node);
        if self.p5_tree_literal(t1) { n = rnn(n); t2 = t1; t1 = self.own.son(node, 2) }
        else { t2 = self.own.son(node, 2) }
        if !tf { n = cnn(n) }
        let (l1, hlex1) = self.p5fl_exp_anon(t1, NULL_LEX);
        let r1 = self.p5_var_for_lex(l1);
        let (l2, hlex2) = self.p5fl_exp_anon(t2, NULL_LEX);
        let r2 = self.p5_var_for_lex(l2);
        let real = self.own.tn_attr1(node);
        let signed = self.own.tn_attr3(node);
        self.p5fl_var_var_comp(r1, r2, n, real, signed, hlex1, hlex2, label, t1 != TREE_NULL);
    }

    fn p5fl_var_var_comp(&mut self, r1: VarIndex, r2: VarIndex, n: u32, real: bool, signed: bool,
            hlex1: Lexeme, hlex2: Lexeme, label: LabelCCIndex, commutable: bool) {
        let mut r1 = r1;
        let mut r2 = r2;
        let mut hlex1 = hlex1;
        let mut hlex2 = hlex2;
        let free_heap_nodes = |c: &mut Compiler, h1: &mut Lexeme, h2: &mut Lexeme| {
            if *h1 != NULL_LEX { c.p5_free_heap_lex(*h1) }
            if *h2 != NULL_LEX { c.p5_free_heap_lex(*h2) }
            *h1 = NULL_LEX;
            *h2 = NULL_LEX;
        };
        let (bd1, b_size, w_size) = self.p5_var_alignment(r1, md::LOAD);
        let (bd2, _, _) = self.p5_var_alignment(r2, md::LOAD);
        let nw = self.p5_words(w_size, b_size); // r1 and r2 are same size if > 1
        if nw > 1 && bd1 != bd2 { self.p5_code_not_implemented() }
        if nw <= 2 {
            let mut c1 = self.p5_make_component(r1, false);
            let mut c2 = self.p5_make_component(r2, false);
            // the block whose EXITS clause is "double"
            let double = 'blk: {
                if n == nn::REL_E || n == nn::REL_N {
                    // WITH c2 SELECT FROM const => ... opens c2, so wSize and
                    // bSize here are c2's fields
                    if c2.tag == vs::CONST && c2.w_size == 2 && c2.b_size == 0 && !real
                        && c2.d1 == 0 && c2.d2 == 0 {
                        self.p5_load_component(c1);
                        self.p5_out0(fop::qIOR);
                        break 'blk true;
                    }
                }
                self.p5_load_both(&mut c1, &mut c2, (n == nn::REL_E || n == nn::REL_N) && commutable);
                if nw == 2 {
                    self.p5_out0(if real { fop::qFCOMP } else if signed { fop::qDCMP } else { fop::qUDCMP });
                    break 'blk true;
                }
                free_heap_nodes(self, &mut hlex1, &mut hlex2);
                false
            };
            if double {
                free_heap_nodes(self, &mut hlex1, &mut hlex2);
                self.p5_out1(fop::qLI, 0);
            }
            self.p5_out_jump(if signed || nw == 2 { jump_nn(n) } else { ujump_nn(n) }, label);
        } else {
            // multiword quantities, n = relE or relN
            if b_size == 0 {
                let mut code = false;
                if self.p5_in_code(r2) { let tr = r2; r2 = r1; r1 = tr }
                if self.p5_in_code(r1) { code = true }
                if !self.p5_load_address(r1, true) && !code { self.p5_out0(fop::qLP) }
                self.p5_out1(fop::qLI, nw);
                if !self.p5_load_address(r2, false) { self.p5_out0(fop::qLP) }
                self.p5_out0(if code { fop::qBLTECL } else { fop::qBLTEL });
                self.p5_stk_incr(1);
                free_heap_nodes(self, &mut hlex1, &mut hlex2);
                self.p5_out1(fop::qLI, 0);
                self.p5_out_jump(if n != nn::REL_E { jt::JUMP_E } else { jt::JUMP_N }, label);
            } else {
                // do in two pieces
                let (r1b, r1a) = self.p5_reusable_copies(r1, md::LOAD, false, false);
                let (r2b, r2a) = self.p5_reusable_copies(r2, md::LOAD, false, false);
                if bd1 != 0 {
                    self.p5_field_of_var(r1b, 0, 0, 0, b_size);
                    self.p5_field_of_var(r1a, 0, b_size, w_size, 0);
                    self.p5_field_of_var(r2b, 0, 0, 0, b_size);
                    self.p5_field_of_var(r2a, 0, b_size, w_size, 0);
                } else {
                    self.p5_field_of_var(r1b, 0, 0, w_size, 0);
                    self.p5_field_of_var(r1a, w_size, 0, 0, b_size);
                    self.p5_field_of_var(r2b, 0, 0, w_size, 0);
                    self.p5_field_of_var(r2a, w_size, 0, 0, b_size);
                }
                let second_comp = self.p5_label_alloc();
                let first_eq = if n == nn::REL_N { label } else { self.p5_label_alloc() };
                self.p5fl_var_var_comp(r1b, r2b, nn::REL_E, real, signed, NULL_LEX, NULL_LEX, second_comp, false);
                free_heap_nodes(self, &mut hlex1, &mut hlex2); // this looks awful here, but Final sorts it all out
                self.p5_out_jump(jt::JUMP, first_eq);
                self.p5_insert_label(second_comp);
                self.p5fl_var_var_comp(r1a, r2a, n, real, signed, hlex1, hlex2, label, false);
                if n != nn::REL_N { self.p5_insert_label(first_eq) }
            }
        }
    }

    /// FlowIn: generates code for IN expression in flow context.
    pub(crate) fn p5fl_flow_in(&mut self, t: Link, tf: bool, label: LabelCCIndex) {
        let node = self.own.get_node(t);
        let t1 = self.own.son(node, 1);
        let sub_node = self.own.get_node(self.own.son(node, 2)); // interval node
        let n = self.own.tn_name(sub_node);
        let real = self.own.tn_attr1(sub_node);
        let double = real || self.own.tn_attr2(sub_node);
        let signed = self.own.tn_attr3(sub_node);
        let t_low = self.own.son(sub_node, 1);
        let t_up = self.own.son(sub_node, 2);
        // jumpNN points at JumpNN (true) or UJumpNN (false)
        let mut signed_jumps = double || signed;
        let jnn = |s: bool, rel: u32| if s { jump_nn(rel) } else { ujump_nn(rel) };
        let mut hlex = NULL_LEX;

        if real {
            if t == TREE_NULL && self.p5.case_cv_state == ccvs::SINGLE_LOADED { self.p5_stk_require(1) }
            else { self.p5_stk_dump() }
        }
        let (l1, h) = self.p5fl_exp_anon(t1, hlex);
        hlex = h;
        let r1 = self.p5_var_for_lex(l1);
        if !real && self.p5fl_zero(t_low) && (!signed || self.p5fl_constant(t_up))
            && (n == nn::INT_CO || n == nn::INT_CC) {
            self.p5_load_var(r1);
            if hlex != NULL_LEX { self.p5_free_heap_lex(hlex); hlex = NULL_LEX }
            hlex = self.p5fl_push_rhs_anon(t_up, hlex);
            if double {
                self.p5_out0(fop::qUDCMP);
                self.p5_push_lit_val(0);
                signed_jumps = true;
            } else { signed_jumps = false }
            if hlex != NULL_LEX { self.p5_free_heap_lex(hlex); hlex = NULL_LEX }
            match n {
                nn::INT_CO => self.p5_out_jump(if tf { jnn(signed_jumps, nn::REL_L) } else { jnn(signed_jumps, nn::REL_GE) }, label),
                nn::INT_CC => self.p5_out_jump(if tf { jnn(signed_jumps, nn::REL_LE) } else { jnn(signed_jumps, nn::REL_G) }, label),
                _ => {}
            }
        } else {
            let fail = self.p5_label_alloc();
            let out_d_comp = |c: &mut Compiler| {
                c.p5_out0(if real { fop::qFCOMP } else if signed { fop::qDCMP } else { fop::qUDCMP });
                c.p5_push_lit_val(0);
            };
            let mut var1 = self.p5_make_component(r1, false);
            if double { var1 = self.p5_easily_loadable(var1, md::LOAD) }
            self.p5_load_component(var1);
            if hlex != NULL_LEX { self.p5_free_heap_lex(hlex); hlex = NULL_LEX }
            hlex = self.p5fl_push_rhs_anon(t_low, hlex);
            if double { out_d_comp(self) }
            if hlex != NULL_LEX { self.p5_free_heap_lex(hlex); hlex = NULL_LEX }
            match n {
                nn::INT_OO | nn::INT_OC => self.p5_out_jump(jnn(signed_jumps, nn::REL_LE), if tf { fail } else { label }),
                nn::INT_CO | nn::INT_CC => self.p5_out_jump(jnn(signed_jumps, nn::REL_L), if tf { fail } else { label }),
                _ => {}
            }
            if double { self.p5_load_component(var1) } else { self.p5_out0(fop::qREC) }
            hlex = self.p5fl_push_rhs_anon(t_up, hlex);
            if double { out_d_comp(self) }
            if hlex != NULL_LEX { self.p5_free_heap_lex(hlex) }
            match n {
                nn::INT_OO | nn::INT_CO => self.p5_out_jump(if tf { jnn(signed_jumps, nn::REL_L) } else { jnn(signed_jumps, nn::REL_GE) }, label),
                nn::INT_OC | nn::INT_CC => self.p5_out_jump(if tf { jnn(signed_jumps, nn::REL_LE) } else { jnn(signed_jumps, nn::REL_G) }, label),
                _ => {}
            }
            self.p5_insert_label(fail);
        }
    }

    fn p5fl_constant(&self, t: Link) -> bool {
        match t.kind() {
            L::Lit(_) | L::Str(_) => true,
            L::Subtree(index) => self.own.tn_name(index) == nn::MWCONST,
            _ => false,
        }
    }

    fn p5fl_zero(&self, t: Link) -> bool {
        let lti = match t.kind() {
            L::Lit(index) => index,
            L::Subtree(node) => {
                return if self.own.tn_name(node) == nn::MWCONST { self.p5fl_zero(self.own.son(node, 1)) }
                    else { false };
            }
            _ => return false,
        };
        match self.own.lt_kind(lti) {
            lit::SHORT => self.own.lt_value(lti) == 0,
            lit::LONG => match self.own.lt_length(lti) {
                1 => self.own.lt_long_value(lti, 0) == 0,
                2 => self.own.lt_long_value(lti, 1) == 0 && self.own.lt_long_value(lti, 0) == 0,
                _ => false,
            },
            _ => false,
        }
    }

    /// cb[l] _ [thread: labelStack, catchLevel: CPtr.catchcount, body: ...].
    fn p5fl_set_label_info(&mut self, l: LabelInfoIndex, tag: u32, a: u32, b: u32) {
        self.set_li_free(l, false);
        let ls = self.p5.flow.label_stack;
        self.set_li_thread(l, ls);
        let cc = self.p5.catchcount;
        self.set_li_catch_level(l, cc);
        self.set_li_tag(l, tag);
        match tag {
            lir::NAMED => { self.set_li_hti(l, a); self.set_li_cci(l, b) }
            lir::LOOP => { self.set_li_exit(l, a); self.set_li_loop(l, b) }
            _ => { self.set_li_retry(l, a); self.set_li_continue(l, b) }
        }
    }

    /// CatchMark: process a CONTINUEd or RETRYed statement.
    pub fn p5_catch_mark(&mut self, node: TreeIndex) {
        let l = self.p5_get_chunk(SIZE_LABEL_INFO);
        let retry = self.p5_label_alloc();
        let cont = self.p5_label_alloc();
        self.p5fl_set_label_info(l, lir::STMT, retry, cont);
        self.p5.flow.label_stack = l;
        self.p5_insert_label(retry);
        let s1 = self.own.son(node, 1);
        let s1 = self.p5_statement_tree(s1);
        self.own.set_son(node, 1, s1);
        self.p5_insert_label(cont);
        if self.p5.flow.label_stack != l { panic!("CatchMark: labelStack") }
        self.p5.flow.label_stack = self.li_thread(l);
        self.p5_free_chunk(l, SIZE_LABEL_INFO);
    }

    /// Label: process an exitable block.
    pub fn p5_label(&mut self, node: TreeIndex) {
        let elabel = self.p5_label_alloc();
        let labelmark = self.p5.flow.label_stack;
        let s2 = self.own.son(node, 2);
        self.scan_list(s2, &mut |c, t| c.p5_label_create(t));
        let s1 = self.own.son(node, 1);
        let s1 = self.p5_statement_tree(s1);
        self.own.set_son(node, 1, s1);
        self.p5_out_jump(jt::JUMP, elabel);
        let s2 = self.own.son(node, 2);
        self.p5_label_list(s2, elabel, labelmark);
        self.p5_insert_label(elabel);
    }

    pub fn p5_get_label_mark(&mut self) -> LabelInfoIndex { self.p5.flow.label_stack }

    fn p5fl_pop_labels(&mut self, first: LabelInfoIndex) {
        let mut first = first;
        while first != LABEL_INFO_NULL {
            let oldl = first;
            first = self.li_thread(first);
            self.p5_free_chunk(oldl, SIZE_LABEL_INFO);
        }
    }

    fn p5fl_obscure_labels(&mut self, mark: LabelInfoIndex) -> LabelInfoIndex {
        let first = self.p5.flow.label_stack;
        while !(self.p5.flow.label_stack == LABEL_INFO_NULL || self.li_thread(self.p5.flow.label_stack) == mark) {
            self.p5.flow.label_stack = self.li_thread(self.p5.flow.label_stack);
        }
        let ls = self.p5.flow.label_stack;
        self.set_li_thread(ls, LABEL_INFO_NULL);
        self.p5.flow.label_stack = mark;
        first
    }

    fn p5fl_find_label(&self, start: LabelInfoIndex, hti: HTIndex) -> NamedLabelInfoIndex {
        let mut l = start;
        while l != LABEL_INFO_NULL {
            if self.li_tag(l) == lir::NAMED && self.li_hti(l) == hti { return l }
            l = self.li_thread(l);
        }
        panic!("UndeclaredLabel[{hti}]")
    }

    /// LabelList: generates code for labels.
    pub fn p5_label_list(&mut self, t: Link, elabel: LabelCCIndex, mark: LabelInfoIndex) {
        let to_bind = self.p5fl_obscure_labels(mark);
        self.scan_list(t, &mut |c, t| {
            // CLabelItem: generates code for a labelitem
            let node = c.own.get_node(t);
            let s1 = c.own.son(node, 1);
            c.scan_list(s1, &mut |c, t| {
                // PutLabel
                let hti = c.own.get_hash(t);
                let l = c.p5fl_find_label(to_bind, hti);
                let cci = c.li_cci(l);
                c.p5_insert_label(cci);
            });
            let s2 = c.own.son(node, 2);
            let s2 = c.p5_statement_tree(s2);
            c.own.set_son(node, 2, s2);
            c.p5_out_jump(jt::JUMP, elabel);
        });
        self.p5fl_pop_labels(to_bind);
    }

    /// LabelCreate: sets up label cells for labels.
    pub fn p5_label_create(&mut self, t: Link) {
        let node = self.own.get_node(t);
        let s1 = self.own.son(node, 1);
        self.scan_list(s1, &mut |c, t| c.p5fl_push_label(t));
    }

    /// PushLabel: stacks a label for an EXIT clause.
    fn p5fl_push_label(&mut self, t: Link) {
        let l = self.p5_get_chunk(SIZE_LABEL_INFO);
        let hti = self.own.get_hash(t);
        let cci = self.p5_label_alloc();
        self.p5fl_set_label_info(l, lir::NAMED, hti, cci);
        self.p5.flow.label_stack = l;
    }

    /// MakeExitLabel: sets up anonymous label for EXITs.
    pub fn p5_make_exit_label(&mut self) -> (LabelCCIndex, LabelCCIndex) {
        let l = self.p5_get_chunk(SIZE_LABEL_INFO);
        let exit = self.p5_label_alloc();
        let lp = self.p5_label_alloc();
        self.p5fl_set_label_info(l, lir::LOOP, exit, lp);
        self.p5.flow.label_stack = l;
        (exit, lp)
    }

    /// The innermost label record of kind `tag`.
    fn p5fl_find_tag(&self, tag: u32) -> LabelInfoIndex {
        let mut l = self.p5.flow.label_stack;
        while l != LABEL_INFO_NULL {
            if self.li_tag(l) == tag { return l }
            l = self.li_thread(l);
        }
        panic!("Flow: no enclosing label")
    }

    /// Retry: process RETRY statement.
    pub fn p5_retry(&mut self) {
        let l = self.p5fl_find_tag(lir::STMT);
        let (cl, lc) = (self.li_catch_level(l), self.li_retry(l));
        self.p5fl_explicit_jump(cl, lc);
    }

    /// Continue: process CONTINUE statement.
    pub fn p5_continue(&mut self) {
        let l = self.p5fl_find_tag(lir::STMT);
        let (cl, lc) = (self.li_catch_level(l), self.li_continue(l));
        self.p5fl_explicit_jump(cl, lc);
    }

    /// Exit: generate code for EXIT.
    pub fn p5_exit(&mut self) {
        let l = self.p5fl_find_tag(lir::LOOP);
        let (cl, lc) = (self.li_catch_level(l), self.li_exit(l));
        self.p5fl_explicit_jump(cl, lc);
    }

    /// Loop: generate code for LOOP.
    pub fn p5_loop(&mut self) {
        let l = self.p5fl_find_tag(lir::LOOP);
        let (cl, lc) = (self.li_catch_level(l), self.li_loop(l));
        self.p5fl_explicit_jump(cl, lc);
    }

    /// GoTo: generate code for GOTO.
    pub fn p5_goto(&mut self, node: TreeIndex) {
        let hti = self.own.get_hash(self.own.son(node, 1));
        let l = self.p5fl_find_label(self.p5.flow.label_stack, hti);
        let (cl, lc) = (self.li_catch_level(l), self.li_cci(l));
        self.p5fl_explicit_jump(cl, lc);
    }

    /// ExplicitJump: process EXIT/REPEAT/GOTO/etc. statement.
    fn p5fl_explicit_jump(&mut self, cc: u32, lc: LabelCCIndex) {
        if self.p5.catchcount == cc { self.p5_out_jump(jt::JUMP, lc) }
        else {
            let mut var = VarComponent::new(vs::FRAME);
            var.w_size = 1;
            var.wd = 0; // PrincOps.localbase
            var.level = self.p5.curctxlvl.wrapping_sub(self.p5.catchcount.wrapping_sub(cc).wrapping_sub(1)) & 0xFFFF;
            self.p5_load_component(var);
            self.p5_out_jump(jt::JUMP_LIO, lc);
            self.set_cc_offset_loaded(lc, true);
            self.p5_push_lit_val(catchf::EXIT);
            self.p5_stk_decr(2);
            self.p5_out0(fop::qRET);
            self.p5_out_jump(jt::JUMP_RET, LABEL_CC_NULL);
        }
    }
}
