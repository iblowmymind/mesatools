//! Pass4Xc: expressions, part C (Pass4Xc.mesa): intervals, operators on
//! types, transfer and addressing operators, LONG and arithmetic.

use super::super::log::ec;
use super::super::symops::BitAddress;
use super::super::symtab::*;
use super::super::Compiler;
use super::*;

const WORD_LENGTH: u32 = 16;
const BYTE_LENGTH: u32 = 8;
/// SymbolOps.PackedSize: ARRAY PackedBitCount [1..ByteLength] OF CARDINAL.
const PACKED_SIZE: [u32; 8] = [1, 2, 4, 4, 8, 8, 8, 8];
const MAX_INTEGER: u32 = 0x7FFF;
const MAX_WORD: u32 = 0xFFFF;

impl Compiler {
    pub fn p4_neutral_exp(&mut self, t: Link) -> Link {
        let v = self.p4_r_value(t, 0, repr::NONE);
        self.p4_v_pop();
        v
    }

    // interval utilities

    pub fn p4_normalize_range(&mut self, t: Link) -> Link {
        let mut val = t;
        loop {
            let next;
            match val.kind() {
                L::Symbol(index) => {
                    let ut = self.own.under_type(index);
                    let l_bound = self.p4_bias_for_type(ut);
                    for _ in 1..=2 {
                        let lit = self.p4_make_tree_literal(l_bound.unsigned_abs());
                        self.own.push_tree(lit);
                        if l_bound < 0 {
                            self.own.push_node(nn::UMINUS, 1);
                        }
                    }
                    let c = check_over(self.own.cardinality(index));
                    let lit = self.p4_make_tree_literal(c.wrapping_sub(1));
                    self.own.push_tree(lit);
                    self.own.push_node(nn::PLUS, 2);
                    let ti = self.data.type_int;
                    self.own.set_info(ti);
                    next = self.own.make_node(nn::INT_CC, 2);
                }
                L::Subtree(node) => match self.own.tn_name(node) {
                    nn::SUBRANGE_TC | nn::CDOT => {
                        next = self.own.son(node, 2);
                        self.own.set_son(node, 2, TREE_NULL);
                        self.own.free_node(node);
                    }
                    n if (nn::INT_OO..=nn::INT_CC).contains(&n) => break,
                    _ => panic!("NormalizeRange: bad node"),
                },
                _ => panic!("NormalizeRange: bad link"),
            }
            val = next;
        }
        val
    }

    pub fn p4_interval(&mut self, node: TreeIndex, bias: i32, target: u32) -> bool {
        let s = self.p4_r_value(self.own.son(node, 1), bias, target);
        self.own.set_son(node, 1, s);
        let mut attr = self.p4_v_attr();
        let mut n_regs = self.p4_v_regs();
        let s = self.p4_r_value(self.own.son(node, 2), bias, target);
        self.own.set_son(node, 2, s);
        n_regs = self.p4_v_regs().max(n_regs);
        attr = common_attr(attr, self.p4_v_attr());
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(bias, attr, n_regs);
        self.p4_structured_literal(self.own.son(node, 1))
            && self.p4_structured_literal(self.own.son(node, 2))
            && !self.own.tn_attr1(node)
    }

    /// ConstantInterval[node] = [origin, range]; the flag is TRUE when the
    /// signal EmptyInterval was raised (and RESUMEd).
    pub fn p4_constant_interval(&mut self, node: TreeIndex) -> (i32, i32, bool) {
        let rep = self.p4_v_rep();
        let mut empty = false;
        let mut origin = int16(self.p4_tree_literal_value(self.own.son(node, 1)) as i32);
        let mut u_bound = int16(self.p4_tree_literal_value(self.own.son(node, 2)) as i32);
        let name = self.own.tn_name(node);
        if name == nn::INT_OO || name == nn::INT_OC {
            if self.p4_rel_test(self.own.son(node, 1), self.own.son(node, 2), nn::REL_GE, rep) {
                empty = true;
            }
            origin = int16(origin + 1);
            let s = self.own.son(node, 1);
            let f = self.own.free_tree(s);
            self.own.set_son(node, 1, f);
            self.own.set_tn_name(node, if name == nn::INT_OO { nn::INT_CO } else { nn::INT_CC });
            let lit = self.p4_make_tree_literal(origin as u32);
            self.own.set_son(node, 1, lit);
        }
        match self.own.tn_name(node) {
            nn::INT_CC => {
                if self.p4_rel_test(self.own.son(node, 1), self.own.son(node, 2), nn::REL_G, rep) {
                    empty = true;
                }
            }
            nn::INT_CO => {
                if self.p4_rel_test(self.own.son(node, 1), self.own.son(node, 2), nn::REL_GE, rep) {
                    empty = true;
                }
                u_bound = int16(u_bound - 1);
                let s = self.own.son(node, 2);
                let f = self.own.free_tree(s);
                self.own.set_son(node, 2, f);
                self.own.set_tn_name(node, nn::INT_CC);
                let lit = self.p4_make_tree_literal(u_bound as u32);
                self.own.set_son(node, 2, lit);
            }
            _ => panic!("ConstantInterval"),
        }
        if !empty {
            (origin, int16(u_bound - origin), false)
        } else {
            (origin, 0, true)
        }
    }

    // operators on types

    pub fn p4_type_op(&mut self, node: TreeIndex) -> Link {
        match self.own.tn_name(node) {
            nn::SIZE => self.p4xc_size(node),
            nn::FIRST | nn::LAST => self.p4xc_end_point(node),
            nn::TYPECODE => self.p4xc_type_code(node),
            _ => {
                self.log_error(ec::UNIMPLEMENTED);
                self.p4_v_push(0, VOID_ATTR, 0);
                Link::subtree(node)
            }
        }
    }

    fn p4xc_apply_lit(&mut self, op: u32, val: u32) {
        let lit = self.p4_make_tree_literal(val);
        self.own.push_tree(lit);
        self.own.push_node(op, 2);
        let ti = self.data.type_int;
        self.own.set_info(ti);
        self.own.set_attr(1, false);
        self.own.set_attr(2, false);
    }

    fn p4xc_size(&mut self, node: TreeIndex) -> Link {
        let type_;
        if self.own.op_name(self.own.son(node, 1)) == nn::APPLY {
            let sub_node = self.own.get_node(self.own.son(node, 1));
            self.p4_type_exp(self.own.son(sub_node, 1), false, false);
            let tt = self.p4_type_for_tree(self.own.son(sub_node, 1));
            type_ = self.own.under_type(tt);
            let bits_per_item;
            if type_ == self.data.type_string_body {
                bits_per_item = BYTE_LENGTH;
            } else {
                let sei = self.own.variant_field(type_);
                if sei != ISE_NULL {
                    let sub_type = self.own.under_type(self.own.id_type(sei));
                    if self.own.cons_tag(sub_type) == tc::SEQUENCE {
                        let ct = self.own.seq_component_type(sub_type);
                        let packed = self.own.seq_packed(sub_type);
                        bits_per_item = check_over(self.own.bits_per_element(ct, packed));
                    } else {
                        panic!("Size: variant field is not a sequence");
                    }
                } else {
                    panic!("Size: no variant field");
                }
            }
            let s2 = self.own.son(sub_node, 2);
            self.own.push_tree(s2);
            self.own.set_son(sub_node, 2, TREE_NULL);
            if bits_per_item < WORD_LENGTH {
                let items_per_word = WORD_LENGTH / bits_per_item;
                self.p4xc_apply_lit(nn::PLUS, items_per_word - 1);
                self.p4xc_apply_lit(nn::DIV, items_per_word);
            } else {
                self.p4xc_apply_lit(nn::TIMES, bits_per_item / WORD_LENGTH);
            }
            let w = self.p4_words_for_type(type_);
            self.p4xc_apply_lit(nn::PLUS, w);
            if self.own.son(node, 2) != TREE_NULL {
                let s = self.own.son(node, 2);
                self.own.push_tree(s);
                self.own.set_son(node, 2, TREE_NULL);
                self.own.push_node(nn::TIMES, 2);
                let ti = self.data.type_int;
                self.own.set_info(ti);
                self.own.set_attr(1, false);
                self.own.set_attr(2, false);
            }
        } else {
            self.p4_type_exp(self.own.son(node, 1), false, false);
            let tt = self.p4_type_for_tree(self.own.son(node, 1));
            type_ = self.own.under_type(tt);
            if self.own.son(node, 2) == TREE_NULL {
                let w = self.p4_words_for_type(type_);
                let lit = self.p4_make_tree_literal(w);
                self.own.push_tree(lit);
            } else {
                let n_bits = check_over(self.p4_bits_for_type(type_));
                let s = self.own.son(node, 2);
                self.own.push_tree(s);
                self.own.set_son(node, 2, TREE_NULL);
                if n_bits <= BYTE_LENGTH {
                    let n = WORD_LENGTH / PACKED_SIZE[(n_bits as usize).max(1) - 1];
                    self.p4xc_apply_lit(nn::PLUS, n - 1);
                    self.p4xc_apply_lit(nn::DIV, n);
                } else {
                    let w = self.p4_words_for_type(type_);
                    self.p4xc_apply_lit(nn::TIMES, w);
                }
            }
        }
        let t = self.own.pop_tree();
        let tc_ = self.data.type_cardinal;
        let val = self.p4_rhs(t, tc_, false);
        self.own.free_node(node);
        val
    }

    fn p4xc_end_point(&mut self, node: TreeIndex) -> Link {
        let first = self.own.tn_name(node) == nn::FIRST;
        self.p4_type_exp(self.own.son(node, 1), false, false);
        let tt = self.p4_type_for_tree(self.own.son(node, 1));
        let mut type_ = self.own.under_type(tt);
        let val;
        loop {
            let v;
            match self.own.cons_tag(type_) {
                tc::BASIC => {
                    v = match self.own.basic_code(type_) {
                        CODE_INT => if first { MAX_INTEGER + 1 } else { MAX_INTEGER },
                        CODE_CHAR => if first { 0 } else { check_over(self.own.cardinality(type_).wrapping_sub(1)) },
                        _ => if first { 0 } else { MAX_WORD },
                    };
                }
                tc::ENUMERATED => {
                    v = if first { 0 } else { check_over(self.own.cardinality(type_)).wrapping_sub(1) & 0xFFFF };
                }
                tc::RELATIVE => {
                    type_ = self.own.under_type(self.own.rel_offset_type(type_));
                    continue;
                }
                tc::SUBRANGE => {
                    let origin = self.own.sub_origin(type_);
                    v = if first { origin } else { (origin + self.own.sub_range(type_)) & 0xFFFF };
                }
                tc::LONG => {
                    let rt = self.own.under_type(self.own.long_range_type(type_));
                    let vv: [u16; 2] = if rt == self.data.type_int {
                        if first { [0, (MAX_INTEGER + 1) as u16] } else { [MAX_WORD as u16, MAX_INTEGER as u16] }
                    } else if first {
                        [0, 0]
                    } else {
                        [MAX_WORD as u16, MAX_WORD as u16]
                    };
                    let lti = self.own.lit_find_descriptor(&vv);
                    self.own.push_lit(lti);
                    self.own.push_node(nn::MWCONST, 1);
                    self.own.set_info(type_);
                    val = self.own.pop_tree();
                    break;
                }
                _ => panic!("EndPoint"),
            }
            val = self.p4_make_tree_literal(v);
            break;
        }
        self.own.free_node(node);
        let rep = self.p4_rep_for_type(type_);
        let attr = self.p4_literal_attr(rep);
        let regs = self.p4_regs_for_type(type_);
        self.p4_v_push(0, attr, regs);
        val
    }

    fn p4xc_type_code(&mut self, node: TreeIndex) -> Link {
        self.p4_type_exp(self.own.son(node, 1), false, false);
        let val = if self.data.interface {
            Link::subtree(node)
        } else {
            // SymLiteralOps.TypeRef is ERROR in Mesa 14
            panic!("SymLiteralOps.TypeRef")
        };
        let attr = self.p4_literal_attr(repr::BOTH);
        self.p4_v_push(0, attr, 1);
        val
    }

    // misc transfer operators

    pub fn p4_misc_xfer(&mut self, node: TreeIndex) -> Link {
        let mut attr;
        match self.own.tn_name(node) {
            nn::CREATE => {
                let s = self.p4_r_value(self.own.son(node, 1), 0, repr::NONE);
                self.own.set_son(node, 1, s);
                attr = Attr { prop: self.p4_v_prop(), rep: repr::UNSIGNED };
                self.p4_v_pop();
            }
            nn::FORK => {
                let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                self.own.set_son(node, 1, s);
                attr = Attr { prop: self.p4_v_prop(), rep: repr::NONE };
                self.p4_v_pop();
                let type_ = self.p4_operand_type(s);
                if self.own.cons_tag(type_) == tc::TRANSFER {
                    let rec = self.own.arg_record(self.own.xfer_type_in(type_));
                    let a = self.p4_make_arg_record(rec, self.own.son(node, 2));
                    self.own.set_son(node, 2, a);
                    attr.prop = common_prop(attr.prop, self.p4_v_prop());
                    attr.rep = repr::OTHER;
                    self.p4_v_pop();
                } else {
                    panic!("MiscXfer: fork of a non-transfer");
                }
            }
            _ => {
                self.log_error(ec::UNIMPLEMENTED);
                attr = VOID_ATTR;
            }
        }
        attr.prop.no_xfer = false;
        self.p4_v_push(0, attr, MAX_REGS);
        if self.own.tn_n_sons(node) > 2 {
            self.p4_catch_nest(self.own.son(node, 3));
        }
        Link::subtree(node)
    }

    // misc addressing operators

    pub fn p4_addr_op(&mut self, node: TreeIndex) -> Link {
        match self.own.tn_name(node) {
            nn::ADDR => self.p4xc_addr(node),
            nn::BASE => {
                let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                self.own.set_son(node, 1, s);
                let n_regs = self.p4_v_regs();
                let attr = Attr { prop: self.p4_v_prop(), rep: repr::UNSIGNED };
                self.p4_v_pop();
                self.p4_v_push(0, attr, n_regs);
                Link::subtree(node)
            }
            nn::LENGTH => {
                let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
                self.own.set_son(node, 1, s);
                let type_ = self.p4_operand_type(s);
                let (val, attr, n_regs);
                if self.own.cons_tag(type_) == tc::ARRAY {
                    let c = check_over(self.own.cardinality(self.own.arr_index_type(type_)));
                    val = self.p4_make_tree_literal(c);
                    self.own.free_node(node);
                    attr = self.p4_literal_attr(repr::BOTH);
                    n_regs = 1;
                } else {
                    val = Link::subtree(node);
                    attr = Attr { prop: self.p4_v_prop(), rep: repr::BOTH };
                    n_regs = self.p4_v_regs();
                }
                self.p4_v_pop();
                self.p4_v_push(0, attr, n_regs);
                val
            }
            nn::ARRAYDESC => {
                if self.own.op_name(self.own.son(node, 1)) != nn::LIST {
                    self.p4xc_desc(node)
                } else {
                    self.p4xc_desc_list(node)
                }
            }
            _ => {
                self.log_error(ec::UNIMPLEMENTED);
                self.p4_v_push(0, VOID_ATTR, 0);
                Link::subtree(node)
            }
        }
    }

    fn p4xc_addr(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let info = self.own.tn_info(node);
        let n_regs = self.p4_v_regs().max(self.p4_regs_for_type(info));
        let prop = self.p4_v_prop();
        let mut t = s;
        let pass = loop {
            match t.kind() {
                L::Symbol(sei) => {
                    if self.own.id_constant(sei) {
                        break false;
                    }
                    if self.own.ctx_level(self.own.id_ctx(sei)) == LZ
                        && (BitAddress::from_unspec(self.own.id_value(sei)).bd != 0
                            || self.own.id_info(sei) % WORD_LENGTH != 0)
                    {
                        break false;
                    }
                    break true;
                }
                L::Subtree(sub_node) => match self.own.tn_name(sub_node) {
                    nn::DOT | nn::DOLLAR => t = self.own.son(sub_node, 2),
                    nn::INDEX | nn::DINDEX | nn::SEQINDEX => {
                        let ot = self.p4_operand_type(self.own.son(sub_node, 1));
                        let mut type_ = self.own.normal_type(ot);
                        let r = loop {
                            match self.own.cons_tag(type_) {
                                tc::ARRAY => break !self.own.arr_packed(type_),
                                tc::SEQUENCE => break !self.own.seq_packed(type_),
                                tc::ARRAYDESC => type_ = self.own.under_type(self.own.ad_described_type(type_)),
                                _ => panic!("Addr: bad indexed type"),
                            }
                        };
                        break r;
                    }
                    nn::APPLY => break false,
                    nn::UPARROW | nn::RELOC => break true,
                    nn::CAST | nn::CHOP => t = self.own.son(sub_node, 1),
                    nn::BASE | nn::LENGTH => break true,
                    _ => break false,
                },
                _ => break false,
            }
        };
        if !pass {
            self.log_error_tree(ec::NON_ADDRESSABLE, self.own.son(node, 1));
        }
        let mut val = Link::subtree(node);
        if self.own.op_name(self.own.son(node, 1)) == nn::DOT {
            let sub_node = self.own.get_node(self.own.son(node, 1));
            if self.p4_tree_literal(self.own.son(sub_node, 1)) {
                match self.own.son(sub_node, 2).kind() {
                    L::Symbol(index) => {
                        let v = self.p4_tree_literal_value(self.own.son(sub_node, 1))
                            + BitAddress::from_unspec(self.own.id_value(index)).wd;
                        val = self.p4_make_structured_literal(v & 0xFFFF, info);
                        self.own.free_node(node);
                    }
                    _ => panic!("Addr: dot without a field"),
                }
            }
        }
        self.p4_v_pop();
        self.p4_v_push(0, Attr { prop, rep: repr::UNSIGNED }, n_regs);
        val
    }

    fn p4xc_desc(&mut self, node: TreeIndex) -> Link {
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let long = self.own.tn_attr2(sub_node);
        let s = self.p4_exp(self.own.son(sub_node, 1), repr::NONE);
        self.own.set_son(sub_node, 1, s);
        let n_regs = self.p4_v_regs();
        let prop = self.p4_v_prop();
        self.p4_v_pop();
        let sub_type = self.p4_operand_type(s);
        match self.own.cons_tag(sub_type) {
            tc::ARRAY => {
                let n = check_over(self.own.cardinality(self.own.arr_index_type(sub_type)));
                if n == 0 {
                    self.log_warning_tree(ec::SIZE_CLASH, self.own.son(sub_node, 1));
                }
                if self.own.arr_packed(sub_type) && self.p4_bits_for_type(sub_type) % WORD_LENGTH != 0 {
                    self.log_error_tree(ec::NON_ADDRESSABLE, self.own.son(sub_node, 1));
                }
                self.own.push_tree(Link::subtree(sub_node));
                let lit = self.p4_make_tree_literal(n);
                self.own.push_tree(lit);
            }
            tc::SEQUENCE => {
                let copy = self.identity_map(self.own.son(sub_node, 1));
                let s1 = self.own.son(sub_node, 1);
                self.own.push_tree(s1);
                let lit = self.p4_make_tree_literal(0);
                self.own.push_tree(lit);
                self.own.push_node(nn::SEQINDEX, 2);
                let ct = self.own.under_type(self.own.seq_component_type(sub_type));
                self.own.set_info(ct);
                self.own.set_attr(2, long);
                self.own.set_attr(3, false);
                let p = self.own.pop_tree();
                self.own.set_son(sub_node, 1, p);
                self.own.push_tree(Link::subtree(sub_node));
                match copy.kind() {
                    L::Subtree(c_node) => {
                        let s2 = self.own.son(c_node, 2);
                        let f = self.own.free_tree(s2);
                        self.own.set_son(c_node, 2, f);
                        let tag = self.own.seq_tag_sei(sub_type);
                        self.own.set_son(c_node, 2, Link::symbol(tag));
                        let tc_ = self.data.type_cardinal;
                        self.own.set_tn_info(c_node, tc_);
                    }
                    _ => panic!("Desc: sequence copy"),
                }
                self.own.push_tree(copy);
            }
            tc::RECORD => {
                // StringBody only (compatibility glitch)
                let copy = self.identity_map(self.own.son(sub_node, 1));
                let fc = self.own.rec_field_ctx(sub_type);
                let sei = self.own.next_se(self.own.next_se(self.own.first_ctx_se(fc)));
                let s1 = self.own.son(sub_node, 1);
                self.own.push_tree(s1);
                self.own.push_se(sei);
                self.own.push_node(nn::DOLLAR, 2);
                let it = self.own.under_type(self.own.id_type(sei));
                self.own.set_info(it);
                self.own.set_attr(2, long);
                let p = self.own.pop_tree();
                self.own.set_son(sub_node, 1, p);
                self.own.push_tree(Link::subtree(sub_node));
                self.own.push_tree(copy);
                let sei2 = self.own.next_se(self.own.first_ctx_se(fc));
                self.own.push_se(sei2);
                self.own.push_node(nn::DOLLAR, 2);
                let tc_ = self.data.type_cardinal;
                self.own.set_info(tc_);
                self.own.set_attr(2, long);
            }
            _ => {
                self.log_error_tree(ec::TYPE_CLASH, self.own.son(sub_node, 1));
                self.own.push_tree(Link::subtree(sub_node));
                self.own.push_tree(TREE_NULL);
            }
        }
        self.own.push_tree(TREE_NULL);
        self.own.push_node(nn::LIST, 3);
        let p = self.own.pop_tree();
        self.own.set_son(node, 1, p);
        let r = self.p4_regs_for_type(self.own.tn_info(node)).max(n_regs);
        self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, r);
        Link::subtree(node)
    }

    fn p4xc_desc_list(&mut self, node: TreeIndex) -> Link {
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let type_ = self.own.tn_info(node);
        let s = self.p4_r_value(self.own.son(sub_node, 1), 0, repr::UNSIGNED);
        self.own.set_son(sub_node, 1, s);
        let mut n_regs = self.p4_v_regs();
        let mut prop = self.p4_v_prop();
        let sub_type = self.p4_operand_type(s);
        if self.own.cons_tag(sub_type) == tc::REF {
            let rt = self.own.ref_type(sub_type);
            if self.p4_bits_for_type(rt) % WORD_LENGTH != 0 {
                self.log_error_tree(ec::NON_ADDRESSABLE, self.own.son(sub_node, 1));
            }
        }
        let s = self.p4_r_value(self.own.son(sub_node, 2), 0, repr::NONE);
        self.own.set_son(sub_node, 2, s);
        n_regs = self.p4_v_regs().max(n_regs);
        prop = common_prop(self.p4_v_prop(), prop);
        if self.own.son(sub_node, 3) != TREE_NULL {
            self.p4_type_exp(self.own.son(sub_node, 3), false, false);
        }
        self.p4_v_pop();
        self.p4_v_pop();
        let val;
        if self.p4_structured_literal(self.own.son(sub_node, 1)) && self.p4_tree_literal(self.own.son(sub_node, 2)) {
            let n = self.p4_words_for_type(type_) as usize;
            let mut words = vec![0u16; n];
            self.p4_fill_multi_word(&mut words, 0, self.own.son(sub_node, 1));
            words[n - 1] = self.p4_tree_literal_value(self.own.son(sub_node, 2)) as u16;
            let lti = self.own.lit_find_descriptor(&words);
            self.own.push_lit(lti);
            self.own.push_node(nn::MWCONST, 1);
            self.own.set_info(type_);
            val = self.own.pop_tree();
            self.own.free_node(node);
        } else {
            val = Link::subtree(node);
        }
        let r = self.p4_regs_for_type(type_).max(n_regs);
        self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, r);
        val
    }

    pub fn p4_lengthen(&mut self, node: TreeIndex, target: u32) -> Link {
        let mut local_lit = false;
        let s = self.p4_r_value(self.own.son(node, 1), 0, if target == repr::BOTH { repr::UNSIGNED } else { target });
        self.own.set_son(node, 1, s);
        // Need to check for string literals to see if the lengthen is necessary
        // Pass 3 doesn't have enough info to get it right all the time
        let tls = self.data.type_long_string;
        match s.kind() {
            L::Str(index) => {
                if self.p4_operand_type(s) == tls {
                    let m = self.own.master_string(index);
                    self.own.string_reference(m);
                    self.own.set_tn_n_sons(node, 0);
                    self.own.free_node(node);
                    return s;
                }
                self.own.set_tn_attr1(node, true);
                self.own.set_tn_attr2(node, false);
                self.own.set_tn_attr3(node, false);
                let attr = self.p4_v_attr();
                self.p4_v_pop();
                let r = self.p4_regs_for_type(tls);
                self.p4_v_push(0, attr, r);
                return Link::subtree(node);
            }
            L::Subtree(lnode) => {
                if self.own.tn_name(lnode) == nn::LLIT {
                    local_lit = true;
                    let ls = self.own.son(lnode, 1);
                    if let L::Str(index) = ls.kind() {
                        if self.p4_operand_type(ls) == tls {
                            let msti = self.own.master_string(index);
                            let val = Link::string(msti);
                            self.own.string_reference(msti);
                            self.own.free_node(node);
                            let attr = self.p4_v_attr();
                            self.p4_v_pop();
                            let r = self.p4_regs_for_type(tls);
                            self.p4_v_push(0, attr, r);
                            return val;
                        }
                    }
                }
            }
            _ => {}
        }
        let ot = self.p4_operand_type(s);
        let ct = self.p4_canonical_type(ot);
        let addr = local_lit || matches!(self.own.type_form(ct), tc::REF | tc::ARRAYDESC);
        let mut attr = self.p4_v_attr();
        if attr.rep == repr::NONE {
            self.log_error_tree(ec::MIXED_REPRESENTATION, s);
            attr.rep = repr::BOTH;
        }
        self.own.set_tn_attr3(node, common_rep(attr.rep, repr::UNSIGNED) == repr::NONE);
        let info = self.own.tn_info(node);
        let n_regs = self.p4_v_regs().max(self.p4_regs_for_type(info));
        let val;
        if self.p4_tree_literal(s) && (!addr || self.p4_tree_literal_value(s) == 0) {
            val = self.p4_short_to_long(node, attr.rep);
            attr.rep = self.p4_literal_rep(val, attr.rep);
        } else if self.p4_zero_p(s) {
            val = self.p4_pad_record(s, info);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
            attr.rep = self.p4_literal_rep(val, attr.rep);
        } else {
            val = Link::subtree(node);
            self.own.set_tn_attr1(node, addr);
        }
        self.p4_v_pop();
        if attr.rep == repr::UNSIGNED && !addr {
            attr.rep = repr::BOTH;
        }
        self.p4_v_push(0, attr, n_regs);
        val
    }

    /// The SELECT on attr.rep that AddOp and Mult share.
    fn p4xc_arith_attr(&mut self, mut attr: Attr, target: u32, val: Link) -> Attr {
        match attr.rep {
            repr::BOTH => attr.rep = self.p4_arith_rep(attr.rep, target),
            repr::NONE => {
                if target == repr::NONE {
                    self.log_warning_tree(ec::MIXED_REPRESENTATION, val);
                    attr.rep = repr::BOTH;
                } else {
                    attr.rep = if target == repr::BOTH { repr::SIGNED } else { target };
                }
            }
            _ => {}
        }
        attr
    }

    pub fn p4_add_op(&mut self, node: TreeIndex, target: u32) -> Link {
        let op = self.own.tn_name(node);
        let type_ = self.own.tn_info(node);
        let s = self.p4_exp(self.own.son(node, 1), target);
        self.own.set_son(node, 1, s);
        let s = self.p4_exp(self.own.son(node, 2), target);
        self.own.set_son(node, 2, s);
        let mut val = Link::subtree(node);
        let mut attr = self.p4_binary_attr();
        attr = self.p4xc_arith_attr(attr, target, val);
        let bias;
        let n_regs;
        if self.p4_structured_literal(self.own.son(node, 1))
            && self.p4_structured_literal(self.own.son(node, 2))
            && !self.own.tn_attr1(node)
        {
            val = self.p4_biased_fold(node, attr.rep);
            attr = self.p4_folded_attr(val, attr.rep);
            bias = 0;
            n_regs = self.p4_regs_for_type(type_);
        } else {
            n_regs = if op == nn::PLUS { self.p4_adjust_regs(node, nn::PLUS) } else { self.p4_compute_regs(node) };
            let b = self.p4.v_stack[(self.p4.v_i - 1) as usize].bias;
            let mut shift = self.p4.v_stack[self.p4.v_i as usize].bias;
            self.own.set_tn_attr3(node, attr.rep != repr::UNSIGNED);
            if self.p4_tree_literal(self.own.son(node, 2)) {
                val = self.own.son(node, 1);
                shift = int16(shift + self.p4_tree_literal_value(self.own.son(node, 2)) as i32);
                self.own.set_son(node, 1, TREE_NULL);
                self.own.free_node(node);
            } else if op == nn::PLUS && self.p4_tree_literal(self.own.son(node, 1)) {
                val = self.own.son(node, 2);
                shift = int16(shift + self.p4_tree_literal_value(self.own.son(node, 1)) as i32);
                self.own.set_son(node, 2, TREE_NULL);
                self.own.free_node(node);
            }
            bias = int16(b + if op == nn::PLUS { shift } else { -shift });
        }
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(bias, attr, n_regs);
        if type_ != self.data.type_int && self.p4_operand_type(val) != type_ {
            val = self.p4_force_type(val, type_);
        }
        val
    }

    pub fn p4_mult(&mut self, node: TreeIndex, target: u32) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), target);
        self.own.set_son(node, 1, s);
        let s = self.p4_exp(self.own.son(node, 2), target);
        self.own.set_son(node, 2, s);
        let mut val = Link::subtree(node);
        let mut attr = self.p4_binary_attr();
        attr = self.p4xc_arith_attr(attr, target, val);
        let bias;
        let n_regs;
        if self.p4_structured_literal(self.own.son(node, 1))
            && self.p4_structured_literal(self.own.son(node, 2))
            && !self.own.tn_attr1(node)
        {
            n_regs = self.p4_regs_for_type(self.own.tn_info(node));
            val = self.p4_biased_fold(node, attr.rep);
            attr = self.p4_folded_attr(val, attr.rep);
            bias = 0;
        } else {
            n_regs = self.p4_adjust_regs(node, nn::TIMES);
            let const1 = self.p4_tree_literal(self.own.son(node, 1));
            let const2 = self.p4_tree_literal(self.own.son(node, 2));
            let vi = self.p4.v_i;
            if const1 || !const2 {
                let b = self.p4.v_stack[(vi - 1) as usize].bias;
                let s = self.p4_adjust_bias(self.own.son(node, 1), -b);
                self.own.set_son(node, 1, s);
            }
            if !const1 || const2 {
                let b = self.p4.v_stack[vi as usize].bias;
                let s = self.p4_adjust_bias(self.own.son(node, 2), -b);
                self.own.set_son(node, 2, s);
            }
            let v1 = if const1 { self.p4_tree_literal_value(self.own.son(node, 1)) } else { 0 };
            let v2 = if const2 { self.p4_tree_literal_value(self.own.son(node, 2)) } else { 0 };
            self.own.set_tn_attr3(node, attr.rep != repr::UNSIGNED);
            bias = if const1 {
                int16((v1 as i32).wrapping_mul(self.p4.v_stack[vi as usize].bias))
            } else if const2 {
                int16(self.p4.v_stack[(vi - 1) as usize].bias.wrapping_mul(v2 as i32))
            } else {
                0
            };
            if self.p4_structured_literal(self.own.son(node, 1)) {
                let t = self.own.son(node, 2);
                let s1 = self.own.son(node, 1);
                self.own.set_son(node, 2, s1);
                self.own.set_son(node, 1, t);
            }
            if const1 || const2 {
                match if const1 { v1 } else { v2 } {
                    0 => {
                        val = self.own.son(node, 2);
                        self.own.set_son(node, 2, TREE_NULL);
                        self.own.free_node(node);
                        attr.rep = repr::BOTH;
                    }
                    1 => {
                        val = self.own.son(node, 1);
                        self.own.set_son(node, 1, TREE_NULL);
                        self.own.free_node(node);
                        attr = self.p4.v_stack[if const1 { vi } else { vi - 1 } as usize].attr;
                    }
                    0xFFFF => {
                        let s1 = self.own.son(node, 1);
                        self.own.push_tree(s1);
                        self.own.set_son(node, 1, TREE_NULL);
                        self.own.free_node(node);
                        self.own.push_node(nn::UMINUS, 1);
                        let ti = self.data.type_int;
                        self.own.set_info(ti);
                        self.own.set_attr(1, false);
                        self.own.set_attr(2, false);
                        self.own.set_attr(3, true);
                        val = self.own.pop_tree();
                    }
                    _ => {}
                }
            }
        }
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(bias, attr, n_regs);
        val
    }

    pub fn p4_div_mod(&mut self, node: TreeIndex, target: u32) -> Link {
        let s = self.p4_r_value(self.own.son(node, 1), 0, target);
        self.own.set_son(node, 1, s);
        let s = self.p4_r_value(self.own.son(node, 2), 0, target);
        self.own.set_son(node, 2, s);
        let mut val = Link::subtree(node);
        let mut attr = self.p4_binary_attr();
        match attr.rep {
            repr::BOTH => {} // preserved by div and mod
            repr::NONE => {
                if target == repr::NONE {
                    self.log_error_tree(ec::MIXED_REPRESENTATION, val);
                    attr.rep = repr::BOTH;
                } else {
                    attr.rep = target;
                }
            }
            _ => {}
        }
        let n_regs;
        if self.p4_structured_literal(self.own.son(node, 1))
            && self.p4_structured_literal(self.own.son(node, 2))
            && !self.own.tn_attr1(node)
        {
            n_regs = self.p4_regs_for_type(self.own.tn_info(node));
            val = self.p4_fold(node, attr.rep);
            attr = self.p4_folded_attr(val, attr.rep);
        } else {
            n_regs = self.p4_compute_regs(node);
            self.own.set_tn_attr3(node, common_rep(attr.rep, repr::UNSIGNED) == repr::NONE);
            if self.own.tn_name(node) == nn::DIV && self.p4_tree_literal(self.own.son(node, 2)) {
                let v = self.p4_tree_literal_value(self.own.son(node, 2));
                if v == 1 {
                    val = self.own.son(node, 1);
                    self.own.set_son(node, 1, TREE_NULL);
                    self.own.free_node(node);
                } else if v >= 2 && attr.rep == repr::UNSIGNED {
                    attr.rep = repr::BOTH;
                }
            }
        }
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(0, attr, n_regs);
        val
    }
}
