//! FlowExpression: flow expressions (IF expressions, AND, OR, NOT,
//! relationals outside flow, ABS, LONG, SHORTEN, MIN and MAX).

use super::*;
use crate::mesac::log::ec;
use crate::mesac::L;

const JUMP_NN: [u32; 6] = [jt::JUMP_E, jt::JUMP_N, jt::JUMP_L, jt::JUMP_GE, jt::JUMP_G, jt::JUMP_LE];
const UJUMP_NN: [u32; 6] = [jt::JUMP_E, jt::JUMP_N, jt::UJUMP_L, jt::UJUMP_GE, jt::UJUMP_G, jt::UJUMP_LE];
const RNN: [u32; 6] = [nn::REL_E, nn::REL_N, nn::REL_G, nn::REL_LE, nn::REL_L, nn::REL_GE];

fn jump_nn(n: u32) -> u32 { JUMP_NN[(n - nn::REL_E) as usize] }
fn ujump_nn(n: u32) -> u32 { UJUMP_NN[(n - nn::REL_E) as usize] }
fn rnn(n: u32) -> u32 { RNN[(n - nn::REL_E) as usize] }

impl Compiler {
    /// FlowExp: generates code for a flow expression.
    pub fn p5_flow_exp(&mut self, node: TreeIndex) -> Lexeme {
        match self.own.tn_name(node) {
            nn::IFX => self.p5fe_if_exp(node),
            nn::OR => {
                let (s1, s2) = (self.own.son(node, 1), self.own.son(node, 2));
                self.p5fe_cor(true, s1, s2)
            }
            nn::AND => {
                let (s1, s2) = (self.own.son(node, 1), self.own.son(node, 2));
                self.p5fe_cand(true, s1, s2)
            }
            nn::NOT => self.p5fe_not(node),
            nn::REL_E | nn::REL_N | nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE | nn::IN | nn::NOTIN =>
                self.p5fe_rel(node, true),
            nn::ABS => self.p5fe_abs(node),
            nn::LENGTHEN => self.p5fe_lengthen(node),
            nn::SHORTEN => self.p5fe_shorten(node),
            nn::MIN => self.p5fe_min(node),
            nn::MAX => self.p5fe_max(node),
            nn::ISTYPE => self.p5fe_rel(node, true),
            _ => self.p5_code_not_implemented(),
        }
    }

    fn p5fe_awful_check(&mut self) {
        if !self.p5_stk_room_for(3) {
            self.p5_stk_dump();
            if self.data.switch('l') { self.log_warning(ec::AWFUL_CODE) }
        }
    }

    /// Abs: generate code for ABS.
    fn p5fe_abs(&mut self, node: TreeIndex) -> Lexeme {
        let poslabel = self.p5_label_alloc();
        let (nw, real) = if self.own.tn_attr1(node) { (2, true) }
            else if self.own.tn_attr2(node) { (2, false) }
            else { (1, false) };
        let s1 = self.own.son(node, 1);
        if real {
            // delete for strict IEEE floating point
            self.p5fe_awful_check();
            self.p5_push_rhs(s1);
            self.p5_push_lit_val(0o77777);
            self.p5_out0(fop::qAND);
        } else if nw == 2 {
            let mut zero = VarComponent::new(vs::CONST);
            zero.w_size = 2;
            zero.d1 = 0;
            zero.d2 = 0;
            self.p5_stk_mark();
            let l = self.p5_exp(s1);
            let r = self.p5_var_for_lex(l);
            let var = self.p5_make_component(r, false);
            let var = self.p5_easily_loadable(var, md::LOAD);
            self.p5_load_component(var);
            self.p5_load_component(zero);
            self.p5_out0(fop::qDCMP);
            self.p5_push_lit_val(0);
            self.p5_out_jump(jt::JUMP_GE, poslabel);
            self.p5_load_component(zero);
            self.p5_load_component(var);
            self.p5_out0(fop::qDSUB);
            self.p5_stk_reset_to_mark();
            let donelabel = self.p5_label_alloc();
            self.p5_out_jump(jt::JUMP, donelabel);
            self.p5_insert_label(poslabel);
            self.p5_load_component(var);
            self.p5_stk_also(StackBackup::NONE, 2);
            self.p5_stk_un_mark();
            self.p5_insert_label(donelabel);
        } else {
            // nw = 1
            self.p5fe_awful_check();
            self.p5_push_rhs(s1);
            self.p5_out0(fop::qDUP); // don't use Stack.Dup since Neg will clear info
            self.p5_push_lit_val(0);
            self.p5_out_jump(jt::JUMP_GE, poslabel);
            self.p5_out0(fop::qNEG);
            self.p5_insert_label(poslabel);
        }
        self.p5_tos_lex(nw)
    }

    fn p5fe_lengthen(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let sei = self.p5_operand_type(s1);
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        let nw;
        if self.p5_var_alignment(r, md::LOAD).2 == 2 {
            // array descriptor or already long (workaround)
            if self.own.type_form(sei) != tc::ARRAYDESC {
                return Lexeme::Bdo(r); // kludge to work around bad trees for inlines in defs
            }
            if self.p5_all_loaded(r, false) {
                let len = self.p5_stk_temp_store(1);
                self.p5_out0(fop::qLP);
                self.p5_load_component(len);
            } else {
                let (tr1, mut tr2) = self.p5_reusable_copies(r, md::LOAD, true, false);
                self.p5_field_of_var(tr1, 0, 0, 1, 0);
                self.p5_field_of_var(tr2, 1, 0, 1, 0);
                if self.p5_all_loaded(tr2, false) {
                    // clearly on top of stack
                    let v = self.p5_copy_to_temp(tr2, ISE_NULL).0;
                    tr2 = self.p5_o_var_item(v);
                }
                self.p5_load_var(tr1);
                self.p5_out0(fop::qLP);
                self.p5_load_var(tr2);
            }
            nw = 3;
        } else {
            self.p5_load_var(r);
            if self.own.tn_attr1(node) { self.p5_out0(fop::qLP) }
            else if self.own.tn_attr3(node) { self.p5_out0(fop::qLINT) }
            else { self.p5_out1(fop::qLI, 0) }
            nw = 2;
        }
        self.p5_tos_lex(nw)
    }

    fn p5fe_shorten(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        self.p5_push_rhs(s1);
        if !self.own.tn_attr1(node) { self.p5_out0(fop::qDIS) } // no checking
        else if self.own.tn_attr3(node) {
            self.p5_out1(fop::qLI, 0o100000);
            self.p5_out1(fop::qLI, 0);
            self.p5_out0(fop::qDADD);
            self.p5_out1(fop::qLI, 1);
            self.p5_out0(fop::qBNDCK);
            self.p5_out0(fop::qDIS);
            self.p5_out1(fop::qLI, 0o100000);
            self.p5_out0(fop::qADD); // this is faster than XOR
        } else {
            self.p5_out1(fop::qLI, 1);
            self.p5_out0(fop::qBNDCK);
            self.p5_out0(fop::qDIS);
        }
        self.p5_tos_lex(1)
    }

    /// CAnd: main subroutine for Cand.
    fn p5fe_cand(&mut self, tf: bool, t1: Link, t2: Link) -> Lexeme {
        let label = self.p5_label_alloc();
        let elabel = self.p5_label_alloc();
        self.p5_stk_mark();
        self.p5.hf.push(Hf::Reject);
        self.p5_flow_tree(t1, false, label);
        self.p5_flow_tree(t2, false, label);
        self.p5.hf.pop();
        self.p5_push_lit_val(if tf { 1 } else { 0 });
        self.p5_stk_delete_to_mark();
        self.p5_out_jump(jt::JUMP, elabel);
        self.p5_insert_label(label);
        self.p5_push_lit_val(if tf { 0 } else { 1 });
        self.p5_insert_label(elabel);
        self.p5_stk_also(StackBackup::NONE, 1);
        self.p5_tos_lex(1)
    }

    /// COr: main subroutine for Cor.
    fn p5fe_cor(&mut self, tf: bool, t1: Link, t2: Link) -> Lexeme {
        let labelt = self.p5_label_alloc();
        let labelf = self.p5_label_alloc();
        let elabel = self.p5_label_alloc();
        self.p5_stk_mark();
        self.p5.hf.push(Hf::Reject);
        self.p5_flow_tree(t1, true, labelt);
        self.p5_flow_tree(t2, false, labelf);
        self.p5.hf.pop();
        self.p5_insert_label(labelt);
        self.p5_push_lit_val(if tf { 1 } else { 0 });
        self.p5_stk_delete_to_mark();
        self.p5_out_jump(jt::JUMP, elabel);
        self.p5_insert_label(labelf);
        self.p5_push_lit_val(if tf { 0 } else { 1 });
        self.p5_insert_label(elabel);
        self.p5_stk_also(StackBackup::NONE, 1);
        self.p5_tos_lex(1)
    }

    /// Not: generate code for "NOT".
    fn p5fe_not(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        if let L::Subtree(sub_node) = s1.kind() {
            match self.own.tn_name(sub_node) {
                nn::OR => {
                    let (a, b) = (self.own.son(sub_node, 1), self.own.son(sub_node, 2));
                    return self.p5fe_cor(false, a, b);
                }
                nn::AND => {
                    let (a, b) = (self.own.son(sub_node, 1), self.own.son(sub_node, 2));
                    return self.p5fe_cand(false, a, b);
                }
                nn::REL_E | nn::REL_N | nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE | nn::IN | nn::NOTIN =>
                    return self.p5fe_rel(sub_node, false),
                nn::ISTYPE => return self.p5fe_rel(sub_node, false),
                nn::NOT => {
                    let a = self.own.son(sub_node, 1);
                    self.p5_push_rhs(a);
                    return self.p5_tos_lex(1);
                }
                _ => {}
            }
        }
        // VanillaNot
        self.p5_push_rhs(s1);
        self.p5_push_lit_val(1);
        self.p5_out0(fop::qXOR);
        self.p5_tos_lex(1)
    }

    /// Rel: produces code for relationals outside flow.
    fn p5fe_rel(&mut self, node: TreeIndex, tf: bool) -> Lexeme {
        let tlabel = self.p5_label_alloc();
        let elabel = self.p5_label_alloc();
        self.p5_flow_tree(Link::subtree(node), tf, tlabel);
        self.p5_push_lit_val(0);
        self.p5_out_jump(jt::JUMP, elabel);
        self.p5_insert_label(tlabel);
        self.p5_stk_off();
        self.p5_push_lit_val(1);
        self.p5_stk_on();
        self.p5_insert_label(elabel);
        self.p5_stk_also(StackBackup::NONE, 1); // forget backup
        self.p5_tos_lex(1)
    }

    /// IfExp: generates code for an IF expression.
    fn p5fe_if_exp(&mut self, node: TreeIndex) -> Lexeme {
        let t3 = self.own.son(node, 3);
        let t2 = self.own.son(node, 2);
        let mut tsei = ISE_NULL;
        let both_const = self.p5_tree_literal(t2) && self.p5_tree_literal(t3);
        let elabel = self.p5_label_alloc();
        self.p5_stk_mark();
        let s1 = self.own.son(node, 1);
        self.p5_flow_tree(s1, false, elabel);
        self.p5.hf.push(Hf::Reject);
        let l = self.p5_exp(t2);
        let r = self.p5_var_for_lex(l);
        let (nwords, then_long, ts) = self.p5_normalize_exp(r, tsei, both_const);
        tsei = ts;
        let mut else_long = nwords > 2 && self.p5_long_tree_address(t3);
        if else_long && !then_long { self.p5_out0(fop::qLP) }
        self.p5_stk_reset_to_mark();
        let ilabel = self.p5_label_alloc();
        self.p5_out_jump(jt::JUMP, ilabel);
        self.p5_insert_label(elabel);
        let l = self.p5_exp(t3);
        let r = self.p5_var_for_lex(l);
        self.p5_normalize_exp(r, tsei, both_const);
        self.p5_stk_un_mark();
        if then_long && !else_long { self.p5_out0(fop::qLP); else_long = true }
        self.p5_insert_label(ilabel);
        self.p5.hf.pop();
        if tsei != ISE_NULL { self.p5_release_temp_lex(Lexeme::Se(tsei)) }
        let l = self.p5_normal_lex(nwords, else_long, both_const); // either stack or bo with stack base
        if nwords <= 2 { self.p5_stk_also(StackBackup::NONE, nwords) }
        else if both_const { self.p5_stk_also(StackBackup::NONE, 1) }
        else { self.p5_stk_also(StackBackup::NONE, if else_long { 2 } else { 1 }) }
        l
    }

    /// Min: generate code for "MIN[...]".
    fn p5fe_min(&mut self, node: TreeIndex) -> Lexeme {
        let real = self.own.tn_attr1(node);
        let nw = if real || self.own.tn_attr2(node) { 2 } else { 1 };
        let signed = self.own.tn_attr3(node);
        let s1 = self.own.son(node, 1);
        self.p5fe_cmin_max(nn::REL_L, s1, nw, real, signed);
        self.p5_tos_lex(nw)
    }

    /// Max: generates code for "MAX[...]".
    fn p5fe_max(&mut self, node: TreeIndex) -> Lexeme {
        let real = self.own.tn_attr1(node);
        let nw = if real || self.own.tn_attr2(node) { 2 } else { 1 };
        let signed = self.own.tn_attr3(node);
        let s1 = self.own.son(node, 1);
        self.p5fe_cmin_max(nn::REL_G, s1, nw, real, signed);
        self.p5_tos_lex(nw)
    }

    /// CMinMax: common subroutine for Cmin and Cmax.
    fn p5fe_cmin_max(&mut self, n: u32, t: Link, nw: u32, real: bool, signed: bool) {
        let node = self.own.get_node(t);
        let n_args = self.own.list_length(t); // ASSERT nArgs >= 2
        if nw == 1 && n_args == 2 {
            let label1 = self.p5_label_alloc();
            let label2 = self.p5_label_alloc();
            let s1 = self.own.son(node, 1);
            let l1 = self.p5_exp(s1);
            let mut op1 = self.p5_component_for_lex(l1, false);
            let s2 = self.own.son(node, 2);
            let l2 = self.p5_exp(s2);
            let mut op2 = self.p5_component_for_lex(l2, false);
            self.p5_load_both(&mut op1, &mut op2, true);
            self.p5_out_jump(if signed { jump_nn(n) } else { ujump_nn(n) }, label1);
            self.p5_out0(fop::qREC);
            self.p5_out0(fop::qREC);
            self.p5_out0(fop::qEXCH);
            self.p5_out0(fop::qDIS);
            self.p5_out_jump(jt::JUMP, label2);
            self.p5_stk_decr(1);
            self.p5_insert_label(label1);
            self.p5_out0(fop::qREC);
            self.p5_insert_label(label2);
        } else {
            let elabel = self.p5_label_alloc();
            let mut arg = 0u32;
            let s1 = self.own.son(node, 1);
            self.p5_push_rhs(s1);
            let tlex = self.p5_gen_temp_lex(nw);
            self.p5_s_assign(tlex.sei());
            self.scan_list(t, &mut |c, t| {
                // MinMaxItem
                arg += 1;
                if arg > 1 {
                    let label = c.p5_label_alloc();
                    let l = c.p5_exp(t);
                    let r = c.p5_var_for_lex(l);
                    let mut var = c.p5_make_component(r, false);
                    if nw == 2 { var = c.p5_easily_loadable(var, md::LOAD) }
                    c.p5_load_component(var);
                    c.p5_push_lex(tlex);
                    if nw == 2 {
                        c.p5_out0(if real { fop::qFCOMP } else if signed { fop::qDCMP } else { fop::qUDCMP });
                        c.p5_push_lit_val(0);
                        c.p5_out_jump(jump_nn(rnn(n)), label);
                        c.p5_load_component(var);
                    } else {
                        c.p5_out_jump(if signed { jump_nn(rnn(n)) } else { ujump_nn(rnn(n)) }, label);
                        c.p5_out0(fop::qREC);
                    }
                    if arg == n_args { c.p5_out_jump(jt::JUMP, elabel) }
                    else { c.p5_s_assign(tlex.sei()) }
                    c.p5_insert_label(label);
                }
            });
            self.p5_stk_decr(nw);
            self.p5_push_lex(tlex);
            self.p5_stk_also(StackBackup::NONE, nw); // forget backup
            self.p5_insert_label(elabel);
        }
    }
}
