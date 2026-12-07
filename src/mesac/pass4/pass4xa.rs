//! Pass4Xa: expressions, part A (Pass4Xa.mesa): records and arrays,
//! packing of constant values, calls, selection, assignment and Rhs.

use super::super::alloc;
use super::super::log::ec;
use super::super::stubs::c as types;
use super::super::symops::BitAddress;
use super::super::symtab::*;
use super::super::treeops::H;
use super::super::Compiler;
use super::*;

const WORD_LENGTH: u32 = 16;
const BYTE_LENGTH: u32 = 8;
const MAX_INTEGER: i64 = 0x7FFF;
const MAX_CARDINAL: i64 = 0xFFFF;

/// Inline.BITSHIFT: a 16-bit word shifted left (count > 0) or right.
fn bitshift(value: u32, count: i32) -> u32 {
    let v = value & 0xFFFF;
    if count >= 16 || count <= -16 {
        0
    } else if count >= 0 {
        (v << count) & 0xFFFF
    } else {
        v >> (-count)
    }
}

/// StoreBits' Masks: ARRAY [0..WordLength] OF WORD.
fn mask(size: u32) -> u32 { if size >= 16 { 0xFFFF } else { (1 << size) - 1 } }

impl Compiler {
    // expression list manipulation

    fn p4xa_safen(&mut self, t: Link, prop: Prop, type_: CSEIndex) -> Link {
        self.own.push_tree(t);
        if !prop.no_xfer || (!prop.no_assign && self.own.rc_type(type_) != ref_class::NONE) {
            match self.own.op_name(t) {
                nn::CONSTRUCT | nn::UNION | nn::ROWCONS | nn::ALL => {}
                _ => {
                    self.own.push_node(nn::SAFEN, 1);
                    self.own.set_info(type_);
                }
            }
        }
        self.own.pop_tree()
    }

    fn p4xa_variant_type(&self, type_: CSEIndex) -> bool {
        matches!(self.own.cons_tag(type_), tc::UNION | tc::SEQUENCE)
    }

    fn p4xa_make_record(&mut self, record: RecordSEIndex, exp_list: Link) -> Link {
        let mut sei = self.own.first_visible_se(self.own.rec_field_ctx(record));
        let mut konst = true;
        let mut prop = VOID_PROP;
        let mut n_regs = 0u32;
        let val = self.update_list(exp_list, &mut |c, t| {
            let type_ = c.own.under_type(c.own.id_type(sei));
            let v;
            if t == TREE_NULL {
                v = TREE_NULL;
                if c.p4_bits_for_type(type_) != 0 || c.p4xa_variant_type(type_) {
                    konst = false;
                }
            } else {
                let r = c.p4_rhs(t, type_, false);
                if !c.p4_tree_literal(r) {
                    match r.kind() {
                        L::Subtree(index) => match c.own.tn_name(index) {
                            nn::MWCONST => {}
                            nn::UNION => {
                                if !c.own.tn_attr1(index) {
                                    konst = false;
                                }
                            }
                            _ => konst = false,
                        },
                        _ => konst = false,
                    }
                }
                let sub_prop = c.p4_v_prop();
                n_regs = c.p4_v_regs().max(n_regs);
                c.p4_v_pop();
                v = c.p4xa_safen(r, sub_prop, type_);
                prop = common_prop(prop, sub_prop);
            }
            sei = c.own.next_se(sei);
            v
        });
        if self.own.op_name(val) == nn::LIST {
            let sub_node = self.own.get_node(val);
            self.own.set_tn_attr1(sub_node, konst);
        }
        let bias = self.p4_bias_for_type(record);
        self.p4_v_push(bias, Attr { prop, rep: repr::OTHER }, n_regs);
        val
    }

    pub fn p4_make_arg_record(&mut self, record: RecordSEIndex, exp_list: Link) -> Link {
        if exp_list == TREE_NULL {
            self.p4_v_push(0, VOID_ATTR, 0);
            TREE_NULL
        } else if record == RECORD_SE_NULL {
            let v = self.own.free_tree(exp_list);
            self.p4_v_push(0, VOID_ATTR, 0);
            v
        } else if self.own.op_name(exp_list) == nn::LIST {
            self.p4xa_make_record(record, exp_list)
        } else {
            let f = self.own.first_visible_se(self.own.rec_field_ctx(record));
            let type_ = self.own.under_type(self.own.id_type(f));
            self.p4_rhs(exp_list, type_, false)
        }
    }

    // construction of packed values (machine dependent)

    /// FillMultiWord[words, origin, t]: words is the LiteralOps.ValueDescriptor.
    pub fn p4_fill_multi_word(&mut self, words: &mut [u16], origin: u32, t: Link) {
        let (offset, length) = self.p4_tree_literal_desc(t);
        if (origin + length) as usize <= words.len() {
            for i in 0..length {
                words[(origin + i) as usize] = self.own.word(alloc::LT, offset + i);
            }
        }
    }

    fn p4xa_pack_record(&mut self, record: RecordSEIndex, exp_list: Link) -> Link {
        let n = self.p4_words_for_type(record);
        let mut words = vec![0u16; n as usize];
        let root = self.own.record_root(record);
        let mut type_ = root;
        let length = self.own.rec_length(record);
        let offset = if length < WORD_LENGTH { WORD_LENGTH - length } else { 0 };
        let mut list = exp_list;
        let mut more = true;
        let argument = self.own.rec_argument(root);
        let store_bits = |c: &Compiler, words: &mut [u16], sei: ISEIndex, value: u32| {
            let (address, size) = if argument {
                c.own.fn_field(sei)
            } else {
                (BitAddress::from_unspec(c.own.id_value(sei)), c.own.id_info(sei))
            };
            let w = address.wd as usize;
            let shift = int16((WORD_LENGTH - offset) as i32 - (address.bd + size) as i32);
            words[w] |= bitshift(value & mask(size), shift) as u16;
        };
        while more {
            more = false;
            let mut sei = self.own.first_visible_se(self.own.rec_field_ctx(type_));
            let l = list;
            self.scan_list(l, &mut |c, t| {
                if t == TREE_NULL {
                } else if c.p4_tree_literal(t) {
                    let v = c.p4_tree_literal_value(t);
                    store_bits(c, &mut words, sei, v);
                } else {
                    let node = c.own.get_node(t);
                    match c.own.tn_name(node) {
                        nn::MWCONST => {
                            let address = if argument {
                                c.own.fn_field(sei).0
                            } else {
                                BitAddress::from_unspec(c.own.id_value(sei))
                            };
                            let s1 = c.own.son(node, 1);
                            c.p4_fill_multi_word(&mut words, address.wd, s1);
                        }
                        nn::UNION => {
                            let type_id = match c.own.son(node, 1).kind() {
                                L::Symbol(index) => index,
                                _ => panic!("PackRecord: union without a tag"),
                            };
                            let sub_type = c.own.under_type(c.own.id_type(sei));
                            if c.own.cons_tag(sub_type) == tc::UNION {
                                if c.own.union_controlled(sub_type) {
                                    let tag = c.own.union_tag_sei(sub_type);
                                    let v = c.own.id_value(type_id);
                                    store_bits(c, &mut words, tag, v);
                                }
                            } else {
                                panic!("PackRecord: not a union");
                            }
                            type_ = c.own.under_type(type_id);
                            list = c.own.son(node, 2);
                            more = true;
                        }
                        _ => panic!("PackRecord"),
                    }
                }
                sei = c.own.next_se(sei);
            });
        }
        let lti = self.own.lit_find_descriptor(&words);
        self.own.push_lit(lti);
        self.own.push_node(if n == 1 { nn::CAST } else { nn::MWCONST }, 1);
        self.own.set_info(record);
        self.own.pop_tree()
    }

    pub fn p4_pad_record(&mut self, t: Link, l_type: CSEIndex) -> Link {
        if self.p4_structured_literal(t) {
            let n_w = self.p4_words_for_type(l_type);
            let mut words = vec![0u16; n_w as usize];
            if self.p4_tree_literal(t) {
                words[0] = self.p4_tree_literal_value(t) as u16;
            } else {
                let node = self.own.get_node(t);
                match self.own.tn_name(node) {
                    nn::MWCONST => {
                        let s1 = self.own.son(node, 1);
                        self.p4_fill_multi_word(&mut words, 0, s1);
                    }
                    _ => panic!("PadRecord"),
                }
                self.own.free_node(node);
            }
            let lti = self.own.lit_find_descriptor(&words);
            self.own.push_lit(lti);
            self.own.push_node(nn::MWCONST, 1);
        } else {
            self.own.push_tree(t);
            self.own.push_node(nn::PAD, 1);
        }
        self.own.set_info(l_type);
        self.own.pop_tree()
    }

    fn p4xa_extract_value(&mut self, t: Link, addr: BitAddress, size: u32, type_: CSEIndex) -> Link {
        let (offset, _) = self.p4_tree_literal_desc(t);
        let n = size / WORD_LENGTH;
        if n > 1 {
            if addr.bd != 0 {
                self.log_error(ec::UNIMPLEMENTED);
            }
            let words: Vec<u16> = (0..n).map(|i| self.own.word(alloc::LT, offset + addr.wd + i)).collect();
            let lti = self.own.lit_find_descriptor(&words);
            self.own.push_lit(lti);
            self.own.push_node(nn::MWCONST, 1);
            self.own.set_info(type_);
            self.own.pop_tree()
        } else {
            let w = self.own.word(alloc::LT, offset + addr.wd) as u32;
            let v = bitshift(bitshift(w, addr.bd as i32), -(WORD_LENGTH as i32 - size as i32));
            self.p4_make_structured_literal(v, type_)
        }
    }

    fn p4xa_unpack_field(&mut self, t: Link, field: ISEIndex) -> Link {
        let r_type = self.p4_operand_type(t);
        let v_type = self.own.under_type(self.own.id_type(field));
        let mut addr = BitAddress::from_unspec(self.own.id_value(field));
        if self.own.cons_tag(r_type) == tc::RECORD {
            let length = self.own.rec_length(r_type);
            if length < WORD_LENGTH {
                addr.bd += WORD_LENGTH - length;
            }
        } else {
            panic!("UnpackField: not a record");
        }
        let size = self.own.id_info(field);
        self.p4xa_extract_value(t, addr, size, v_type)
    }

    fn p4xa_unpack_element(&mut self, t: Link, i: u32) -> Link {
        let a_type = self.p4_operand_type(t);
        if self.own.cons_tag(a_type) != tc::ARRAY {
            panic!("UnpackElement: not an array");
        }
        let c_type = self.own.under_type(self.own.arr_component_type(a_type));
        let mut n_b = check_over(self.own.bits_per_element(c_type, self.own.arr_packed(a_type)));
        let addr;
        if n_b > BYTE_LENGTH {
            let n_w = (n_b + (WORD_LENGTH - 1)) / WORD_LENGTH;
            addr = BitAddress { wd: i * n_w, bd: 0 };
            n_b = n_w * WORD_LENGTH;
        } else {
            let items_per_word = WORD_LENGTH / n_b;
            let offset = check_over(if self.p4_words_for_type(a_type) == 1 {
                WORD_LENGTH.wrapping_sub(self.p4_bits_for_type(a_type))
            } else {
                0
            });
            addr = BitAddress { wd: i / items_per_word, bd: offset + (i % items_per_word) * n_b };
        }
        self.p4xa_extract_value(t, addr, n_b, c_type)
    }

    // operators

    pub fn p4_substx(&mut self, node: TreeIndex) -> Link {
        let type_ = self.own.tn_info(node);
        let val;
        if self.own.op_name(self.own.son(node, 2)) == nn::RESULT {
            let save_checked = self.p4.checked;
            let sub_node = self.own.get_node(self.own.son(node, 2));
            if !self.own.tn_attr3(node) {
                self.p4.checked = self.own.tn_attr1(node);
            }
            let s = self.p4_neutral_exp(self.own.son(node, 1));
            self.own.set_son(node, 1, s);
            let v = match self.own.list_length(self.own.son(sub_node, 1)) {
                0 => panic!("Substx: empty result"),
                // causes potential size missmatches to be padded or chopped
                1 => self.p4_force_type(self.own.son(sub_node, 1), type_),
                _ => {
                    self.own.push_tree(TREE_NULL);
                    let s1 = self.own.son(sub_node, 1);
                    self.own.push_tree(s1);
                    self.own.push_node(nn::CONSTRUCT, 2);
                    self.own.set_info(type_);
                    self.own.pop_tree()
                }
            };
            self.own.set_son(sub_node, 1, TREE_NULL);
            self.own.free_node(node);
            val = self.p4_rhs(v, type_, false);
            self.p4.checked = save_checked;
        } else {
            val = self.p4_subst(node);
            let bias = self.p4_bias_for_type(type_);
            let rep = self.p4_rep_for_type(type_);
            self.p4_v_push(bias, Attr { prop: EMPTY_PROP, rep }, MAX_REGS);
        }
        val
    }

    pub fn p4_call(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let mut prop = self.p4_v_prop();
        self.p4_v_pop();
        let type_ = self.p4_operand_type(s);
        if self.own.cons_tag(type_) != tc::TRANSFER {
            panic!("Call: not a transfer");
        }
        let type_in = self.own.xfer_type_in(type_);
        let type_out = self.own.xfer_type_out(type_);
        let s2 = self.own.son(node, 2);
        let a = if self.own.tn_attr1(node) && self.own.tn_name(node) != nn::XERROR && type_in != RECORD_SE_NULL {
            self.p4_rhs(s2, type_in, false)
        } else {
            let r = self.own.arg_record(type_in);
            self.p4_make_arg_record(r, s2)
        };
        self.own.set_son(node, 2, a);
        prop = common_prop(prop, self.p4_v_prop());
        self.p4_v_pop();
        prop.no_xfer = false;
        prop.no_assign = false;
        prop.no_free_var = false;
        if self.own.tn_n_sons(node) > 2 {
            self.p4_catch_nest(self.own.son(node, 3));
        }
        let bias = self.p4_bias_for_type(type_out);
        let rep = self.p4_rep_for_type(type_out);
        self.p4_v_push(bias, Attr { prop, rep }, MAX_REGS);
        Link::subtree(node)
    }

    pub fn p4_construct(&mut self, node: TreeIndex) -> Link {
        let type_: RecordSEIndex = self.own.tn_info(node);
        let record = self.own.record_root(type_);
        let k = self.p4_regs_for_type(type_);
        let s2 = self.own.son(node, 2);
        let val;
        if self.own.op_name(s2) == nn::LIST {
            let r = self.p4xa_make_record(record, s2);
            self.own.set_son(node, 2, r);
            let mut n_regs = self.p4_v_regs();
            let prop = self.p4_v_prop();
            let sub_node = self.own.get_node(r);
            if !self.own.tn_attr1(sub_node) {
                // ~all fields constant
                val = Link::subtree(node);
                n_regs = n_regs.max(k);
            } else {
                val = self.p4xa_pack_record(type_, r);
                self.own.free_node(node);
                n_regs = k;
            }
            self.p4_v_pop();
            self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, n_regs);
        } else if s2 == TREE_NULL {
            val = TREE_NULL;
            self.p4_v_push(0, Attr { prop: VOID_PROP, rep: repr::OTHER }, k);
        } else if self.own.op_name(s2) == nn::UNION {
            let n = self.own.get_node(s2);
            let u = self.p4_union(n);
            self.own.set_son(node, 2, u);
            if self.own.op_name(u) == nn::UNION {
                let sub_node = self.own.get_node(u);
                if self.own.tn_attr1(sub_node) {
                    val = self.p4xa_pack_record(type_, u);
                    self.own.free_node(node);
                } else {
                    val = Link::subtree(node);
                }
            } else {
                val = self.p4_force_type(u, type_);
                self.own.set_son(node, 2, TREE_NULL);
                self.own.free_node(node);
            }
        } else {
            val = self.p4xa_cast_uni_list(node, type_, record);
        }
        val
    }

    pub fn p4_union(&mut self, node: TreeIndex) -> Link {
        let v_sei = match self.own.son(node, 1).kind() {
            L::Symbol(index) => index,
            _ => panic!("Union: no tag"),
        };
        let type_: RecordSEIndex = self.own.under_type(v_sei);
        let t_sei = self.own.under_type(self.own.tn_info(node));
        let tagged = self.own.cons_tag(t_sei) == tc::UNION && self.own.union_controlled(t_sei);
        self.own.set_tn_attr2(node, tagged);
        let s2 = self.own.son(node, 2);
        let val;
        if self.own.op_name(s2) == nn::LIST || self.own.op_name(s2) == nn::UNION {
            let r = self.p4xa_make_record(type_, s2);
            self.own.set_son(node, 2, r);
            let n_regs = self.p4_v_regs();
            let mut attr = self.p4_v_attr();
            let a1 = match r.kind() {
                L::Subtree(index) => self.own.tn_attr1(index),
                _ => false,
            };
            self.own.set_tn_attr1(node, a1);
            val = Link::subtree(node);
            self.p4_v_pop();
            attr.rep = repr::OTHER;
            self.p4_v_push(0, attr, n_regs);
        } else if s2 == TREE_NULL {
            self.own.set_tn_attr1(node, true);
            val = Link::subtree(node);
            self.p4_v_push(0, Attr { prop: VOID_PROP, rep: repr::OTHER }, 1);
        } else {
            let first = if tagged {
                self.p4xa_tag_sei(t_sei)
            } else {
                self.own.first_visible_se(self.own.rec_field_ctx(type_))
            };
            if (!tagged || self.own.id_value(v_sei) == 0)
                && self.p4_words_for_type(type_) == 1
                && self.p4xa_zero_offset(first)
            {
                val = self.p4xa_cast_uni_list(node, t_sei, type_);
            } else {
                let r = self.p4xa_make_record(type_, s2);
                self.own.set_son(node, 2, r);
                let mut attr = self.p4_v_attr();
                let a1 = self.p4_structured_literal(r);
                self.own.set_tn_attr1(node, a1);
                val = Link::subtree(node);
                self.p4_v_pop();
                attr.rep = repr::OTHER;
                let regs = self.p4_regs_for_type(type_);
                self.p4_v_push(0, attr, regs);
            }
        }
        val
    }

    fn p4xa_tag_sei(&self, t_sei: CSEIndex) -> ISEIndex {
        if self.own.cons_tag(t_sei) == tc::UNION { self.own.union_tag_sei(t_sei) } else { ISE_NULL }
    }

    fn p4xa_zero_offset(&self, sei: ISEIndex) -> bool { sei != ISE_NULL && self.own.id_value(sei) == 0 }

    fn p4xa_cast_uni_list(&mut self, node: TreeIndex, type_: CSEIndex, r_type: RecordSEIndex) -> Link {
        let f = self.own.first_visible_se(self.own.rec_field_ctx(r_type));
        let target = self.own.under_type(self.own.id_type(f));
        let r = self.p4_rhs(self.own.son(node, 2), target, false);
        let val = self.p4_force_type(r, type_);
        let prop = self.p4_v_prop();
        let n_regs = self.p4_v_regs();
        self.p4_v_pop();
        self.own.set_son(node, 2, TREE_NULL);
        self.own.free_node(node);
        let bias = self.p4_bias_for_type(type_);
        let rep = self.p4_rep_for_type(type_);
        self.p4_v_push(bias, Attr { prop, rep }, n_regs);
        val
    }

    pub fn p4_row_construct(&mut self, node: TreeIndex) -> Link {
        let a_type = self.own.tn_info(node);
        let c_type = self.own.under_type(self.own.arr_component_type(a_type));
        let n = check_over(self.own.cardinality(self.own.arr_index_type(a_type)));
        let mut prop = VOID_PROP;
        let l = self.own.list_length(self.own.son(node, 2));
        if l > n {
            self.log_error_n(ec::LIST_LONG, (l - n) as i32);
        } else if l < n {
            self.log_error_n(ec::LIST_SHORT, (n - l) as i32);
        }
        let (mut konst, mut strings, mut lstrings) = (true, true, true);
        let mut n_regs = 0u32;
        let s = self.update_list(self.own.son(node, 2), &mut |c, t| {
            if t == TREE_NULL {
                konst = false;
                strings = false;
                lstrings = false;
                return TREE_NULL;
            }
            let v = c.p4_rhs(t, c_type, false);
            if c.p4_tree_literal(v) {
                strings = false;
                lstrings = false;
            } else {
                match v.kind() {
                    L::Subtree(index) => {
                        if c.own.tn_name(index) == nn::MWCONST {
                            strings = false;
                            lstrings = false;
                        } else {
                            konst = false;
                            strings = false;
                            lstrings = false;
                        }
                    }
                    L::Str(index) => {
                        konst = false;
                        if c.own.master_string(index) == index {
                            lstrings = false;
                        } else {
                            strings = false;
                        }
                    }
                    L::Lit(_) => {}
                    _ => {
                        konst = false;
                        strings = false;
                        lstrings = false;
                    }
                }
            }
            let sub_prop = c.p4_v_prop();
            n_regs = c.p4_v_regs().max(n_regs);
            c.p4_v_pop();
            let v = c.p4xa_safen(v, sub_prop, c_type);
            prop = common_prop(prop, sub_prop);
            v
        });
        self.own.set_son(node, 2, s);
        let val;
        if konst && l == n {
            let n_w = self.p4_words_for_type(a_type);
            let mut words = vec![0u16; n_w as usize];
            let bit_count = check_over(self.own.bits_per_element(c_type, self.own.arr_packed(a_type)));
            let mut w = 0usize;
            let mut bits_left = if n_w == 1 { check_over(self.p4_bits_for_type(a_type)) } else { WORD_LENGTH };
            let s2 = self.own.son(node, 2);
            self.scan_list(s2, &mut |c, t| {
                if c.p4_tree_literal(t) {
                    bits_left = bits_left.wrapping_sub(bit_count) & 0xFFFF;
                    let v = c.p4_tree_literal_value(t);
                    words[w] |= bitshift(v, int16(bits_left as i32)) as u16;
                    if bits_left < bit_count {
                        w += 1;
                        bits_left = WORD_LENGTH;
                    }
                } else {
                    let node = c.own.get_node(t);
                    match c.own.tn_name(node) {
                        nn::MWCONST => {
                            let s1 = c.own.son(node, 1);
                            c.p4_fill_multi_word(&mut words, w as u32, s1);
                            w += c.p4_words_for_type(c_type) as usize;
                        }
                        _ => panic!("RowConstruct: PackElement"),
                    }
                }
            });
            self.own.free_node(node);
            let lti = self.own.lit_find_descriptor(&words);
            self.own.push_lit(lti);
            self.own.push_node(if n_w == 1 { nn::CAST } else { nn::MWCONST }, 1);
            self.own.set_info(a_type);
            val = self.own.pop_tree();
            n_regs = self.p4_regs_for_type(a_type);
        } else {
            let a1 = strings != lstrings;
            self.own.set_tn_attr1(node, a1);
            if a1 {
                prop.no_free_var = false;
            }
            val = Link::subtree(node);
        }
        self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, n_regs);
        val
    }

    pub fn p4_all(&mut self, node: TreeIndex) -> Link {
        let a_type = self.own.tn_info(node);
        let c_type = self.own.under_type(self.own.arr_component_type(a_type));
        let prop;
        let mut val = Link::subtree(node);
        if self.own.son(node, 1) == TREE_NULL {
            prop = VOID_PROP;
        } else {
            let s = self.p4_rhs(self.own.son(node, 1), c_type, false);
            self.own.set_son(node, 1, s);
            if self.p4_tree_literal(s) && self.p4_words_for_type(a_type) == 1 {
                let n_b = check_over(self.own.bits_per_element(c_type, self.own.arr_packed(a_type)));
                let v = self.p4_tree_literal_value(s);
                let mut w = 0u32;
                let count = self.own.cardinality(self.own.arr_index_type(a_type));
                for _ in 0..count {
                    w = bitshift(w, n_b as i32) | v;
                }
                let lit = self.p4_make_tree_literal(w);
                val = self.p4_force_type(lit, a_type);
                self.own.free_node(node);
            } else if self.p4_operand_type(s) != c_type {
                let f = self.p4_force_type(s, c_type);
                self.own.set_son(node, 1, f);
            }
            prop = self.p4_v_prop();
            self.p4_v_pop();
            // (Mesa writes son[1] even when the node was freed above.)
            let s = self.p4xa_safen(self.own.son(node, 1), prop, c_type);
            self.own.set_son(node, 1, s);
        }
        let regs = self.p4_regs_for_type(a_type);
        self.p4_v_push(0, Attr { prop, rep: repr::OTHER }, regs);
        val
    }

    pub fn p4_dollar(&mut self, node: TreeIndex) -> Link {
        let k = self.p4_regs_for_type(self.own.tn_info(node));
        let ot = self.p4_operand_type(self.own.son(node, 1));
        let b = self.p4_bias_for_type(ot);
        let s = self.p4_r_value(self.own.son(node, 1), b, repr::NONE);
        self.own.set_son(node, 1, s);
        let mut n_regs = self.p4_v_regs();
        let mut attr = Attr { prop: self.p4_v_prop(), rep: repr::NONE };
        self.p4_v_pop();
        let s2 = self.p4_exp(self.own.son(node, 2), repr::NONE);
        self.own.set_son(node, 2, s2);
        attr.rep = self.p4_v_rep();
        let bias = self.p4_v_bias();
        let sei = self.own.get_se(s2);
        if self.own.id_constant(sei) {
            self.log_error_sei(ec::NO_FRAME_PROCS, sei);
        }
        let val;
        if !self.p4_structured_literal(self.own.son(node, 1)) {
            val = Link::subtree(node);
            n_regs = n_regs.max(k);
            attr.prop = common_prop(attr.prop, self.p4_v_prop());
            attr.prop.no_select = false;
        } else {
            match s2.kind() {
                L::Symbol(index) => {
                    val = self.p4xa_unpack_field(self.own.son(node, 1), index);
                    self.own.free_node(node);
                    n_regs = k;
                }
                _ => panic!("Dollar"),
            }
        }
        self.p4_v_pop();
        self.p4_v_push(bias, attr, n_regs);
        val
    }

    pub fn p4_index(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let mut prop = self.p4_v_prop();
        let mut a_type = self.p4_operand_type(s);
        let (i_type, c_type);
        loop {
            match self.own.cons_tag(a_type) {
                tc::ARRAY => {
                    i_type = self.own.under_type(self.own.arr_index_type(a_type));
                    c_type = self.own.under_type(self.own.arr_component_type(a_type));
                    break;
                }
                tc::ARRAYDESC => a_type = self.own.under_type(self.own.ad_described_type(a_type)),
                tc::LONG => a_type = self.own.under_type(self.own.long_range_type(a_type)),
                _ => panic!("Index: not an array"),
            }
        }
        let name = self.own.tn_name(node);
        if name == nn::DINDEX {
            let b = self.p4_bias_for_type(i_type);
            let s2 = self.p4_r_value(self.own.son(node, 2), b, repr::UNSIGNED);
            self.own.set_son(node, 2, s2);
            let n = self.p4.checked || self.data.switch('n');
            let bb = self.p4.checked || self.data.switch('b');
            self.own.set_tn_attr1(node, n);
            self.own.set_tn_attr3(node, bb);
        } else {
            let s2 = self.p4_rhs(self.own.son(node, 2), i_type, true);
            self.own.set_son(node, 2, s2);
        }
        prop = common_prop(prop, self.p4_v_prop());
        let s1 = self.own.son(node, 1);
        let s2 = self.own.son(node, 2);
        let val;
        let n_regs;
        if self.p4_tree_literal(s2) && self.own.op_name(s1) == nn::ALL {
            let sub_node = self.own.get_node(s1);
            val = self.own.son(sub_node, 1);
            self.own.set_son(sub_node, 1, TREE_NULL);
            self.own.free_node(node);
            n_regs = self.p4_regs_for_type(c_type);
        } else if self.p4_tree_literal(s2) && name == nn::INDEX && self.p4_structured_literal(s1) {
            let i = self.p4_tree_literal_value(s2);
            val = self.p4xa_unpack_element(s1, i);
            self.own.free_node(node);
            n_regs = self.p4_regs_for_type(c_type);
        } else {
            val = Link::subtree(node);
            n_regs = self.p4_compute_index_regs(node);
            prop.no_select = false;
        }
        self.p4_v_pop();
        self.p4_v_pop();
        let bias = self.p4_bias_for_type(c_type);
        let rep = self.p4_rep_for_type(c_type);
        self.p4_v_push(bias, Attr { prop, rep }, n_regs);
        val
    }

    pub fn p4_seq_index(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let mut prop = self.p4_v_prop();
        let s_type = self.p4_operand_type(s);
        let (mut i_type, mut c_type) = (CSE_NULL, CSE_NULL);
        match self.own.cons_tag(s_type) {
            tc::SEQUENCE => {
                i_type = self.own.under_type(self.own.id_type(self.own.seq_tag_sei(s_type)));
                c_type = self.own.under_type(self.own.seq_component_type(s_type));
                let a3 = self.own.seq_controlled(s_type) && (self.p4.checked || self.data.switch('b'));
                self.own.set_tn_attr3(node, a3);
            }
            tc::ARRAY => {
                i_type = self.own.under_type(self.own.arr_index_type(s_type));
                c_type = self.own.under_type(self.own.arr_component_type(s_type));
                let a3 = self.p4.checked || self.data.switch('b');
                self.own.set_tn_attr3(node, a3);
            }
            _ => {}
        }
        let b = self.p4_bias_for_type(i_type);
        let r = self.p4_rep_for_type(i_type);
        let s2 = self.p4_r_value(self.own.son(node, 2), b, r);
        self.own.set_son(node, 2, s2);
        let n_regs = self.p4_compute_index_regs(node);
        prop = common_prop(prop, self.p4_v_prop());
        prop.no_select = false;
        self.p4_v_pop();
        self.p4_v_pop();
        let bias = self.p4_bias_for_type(c_type);
        let rep = self.p4_rep_for_type(c_type);
        self.p4_v_push(bias, Attr { prop, rep }, n_regs);
        Link::subtree(node)
    }

    pub fn p4_reloc(&mut self, node: TreeIndex) -> Link {
        let type_ = self.own.tn_info(node);
        let s = self.p4_r_value(self.own.son(node, 1), 0, repr::UNSIGNED);
        self.own.set_son(node, 1, s);
        let mut prop = self.p4_v_prop();
        let s = self.p4_r_value(self.own.son(node, 2), 0, repr::UNSIGNED);
        self.own.set_son(node, 2, s);
        prop = common_prop(prop, self.p4_v_prop());
        let n_regs = self.p4_compute_index_regs(node);
        self.p4_v_pop();
        self.p4_v_pop();
        let val;
        if !self.own.tn_attr1(node) && self.p4_zero_p(self.own.son(node, 1)) {
            let mut sub_type = self.p4_operand_type(self.own.son(node, 2));
            let r_type;
            loop {
                // CanonicalType
                match self.own.cons_tag(sub_type) {
                    tc::RELATIVE => {
                        r_type = self.own.under_type(self.own.rel_result_type(sub_type));
                        let s2 = self.own.son(node, 2);
                        self.own.push_tree(s2);
                        self.own.set_son(node, 2, TREE_NULL);
                        let ot = self.own.under_type(self.own.rel_offset_type(sub_type));
                        if self.own.tn_attr2(node) && self.own.cons_tag(ot) != tc::LONG {
                            self.own.push_node(nn::LENGTHEN, 1);
                            self.own.set_attr(1, false);
                            self.own.set_attr(2, false);
                            self.own.set_attr(3, false);
                        } else {
                            self.own.push_node(nn::CAST, 1);
                        }
                        break;
                    }
                    tc::RECORD => {
                        let f = self.own.first_visible_se(self.own.rec_field_ctx(sub_type));
                        sub_type = self.own.under_type(self.own.id_type(f));
                    }
                    _ => panic!("Reloc"),
                }
            }
            self.own.set_info(r_type);
            self.own.push_node(nn::UPARROW, 1);
            self.own.set_info(type_);
            let n = self.data.switch('n');
            self.own.set_attr(1, n);
            let a2 = self.own.tn_attr2(node);
            self.own.set_attr(2, a2);
            val = self.own.pop_tree();
            self.own.free_node(node);
        } else {
            val = Link::subtree(node);
        }
        prop.no_select = false;
        let bias = self.p4_bias_for_type(type_);
        let rep = self.p4_rep_for_type(type_);
        self.p4_v_push(bias, Attr { prop, rep }, n_regs);
        val
    }

    pub fn p4_assignment(&mut self, node: TreeIndex) -> Link {
        let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
        self.own.set_son(node, 1, s);
        let bias = self.p4_v_bias();
        let mut attr = self.p4_v_attr();
        let n_regs = self.p4_v_regs();
        let lhs_type = self.p4_operand_type(s);
        let s2 = self.p4_rhs(self.own.son(node, 2), lhs_type, false);
        self.own.set_son(node, 2, s2);
        attr.prop = common_prop(attr.prop, self.p4_v_prop());
        attr.prop.no_assign = false;
        self.p4_v_pop();
        self.p4_v_pop();
        self.p4_v_push(bias, attr, n_regs);
        self.p4_rewrite_assign(node, lhs_type)
    }

    pub fn p4_extract(&mut self, node: TreeIndex) -> Link {
        let sub_node = self.own.get_node(self.own.son(node, 1));
        let r_type: RecordSEIndex = self.own.tn_info(sub_node);
        let mut prop = VOID_PROP;
        let mut sei = self.own.first_visible_se(self.own.rec_field_ctx(r_type));
        let s = self.update_list(self.own.son(sub_node, 1), &mut |c, t| {
            let save_type = c.p4.implicit_type;
            let save_bias = c.p4.implicit_bias;
            let save_attr = c.p4.implicit_attr;
            let v;
            if t == TREE_NULL {
                v = TREE_NULL;
            } else {
                let sub = c.own.get_node(t);
                let type_ = c.own.under_type(c.own.id_type(sei));
                c.p4.implicit_type = type_;
                c.p4.implicit_bias = c.p4_bias_for_type(type_);
                c.p4.implicit_attr.rep = c.p4_rep_for_type(type_);
                v = if c.own.tn_name(sub) == nn::EXTRACTX { c.p4_extract(sub) } else { c.p4_assignment(sub) };
                prop = common_prop(prop, c.p4_v_prop());
                c.p4_v_pop();
            }
            sei = c.own.next_se(sei);
            c.p4.implicit_attr = save_attr;
            c.p4.implicit_bias = save_bias;
            c.p4.implicit_type = save_type;
            v
        });
        self.own.set_son(sub_node, 1, s);
        let s2 = self.p4_exp(self.own.son(node, 2), repr::NONE);
        self.own.set_son(node, 2, s2);
        prop = common_prop(prop, self.p4_v_prop());
        self.p4_v_pop();
        let bias = self.p4_bias_for_type(r_type);
        let rep = self.p4_rep_for_type(r_type);
        self.p4_v_push(bias, Attr { prop, rep }, MAX_REGS);
        Link::subtree(node)
    }

    pub fn p4_new(&mut self, node: TreeIndex) -> Link {
        let mut prop = VOID_PROP;
        if self.own.son(node, 1) != TREE_NULL {
            let s = self.p4_exp(self.own.son(node, 1), repr::NONE);
            self.own.set_son(node, 1, s);
            prop = self.p4_v_prop();
            self.p4_v_pop();
        }
        if self.own.op_name(self.own.son(node, 2)) == nn::APPLY {
            let sub_node = self.own.get_node(self.own.son(node, 2));
            self.p4_type_exp(self.own.son(sub_node, 1), false, false);
            let tc_ = self.data.type_cardinal;
            let s = self.p4_rhs(self.own.son(sub_node, 2), tc_, false);
            self.own.set_son(sub_node, 2, s);
            prop = common_prop(prop, self.p4_v_prop());
            self.p4_v_pop();
            let tt = self.p4_type_for_tree(self.own.son(sub_node, 1));
            let v_sei = self.own.variant_field(self.own.under_type(tt));
            if v_sei != ISE_NULL {
                let v_type = self.own.under_type(self.own.id_type(v_sei));
                let n = if self.own.cons_tag(v_type) == tc::SEQUENCE {
                    check_over(self.own.cardinality(self.own.id_type(self.own.seq_tag_sei(v_type))))
                } else {
                    0
                };
                let sub_type = self.p4_operand_type(self.own.son(sub_node, 2));
                let card = self.own.cardinality(sub_type);
                if sub_type == self.data.type_int || !(1..=n).contains(&card) {
                    // (0..n]
                    let s = self.p4_check_range(self.own.son(sub_node, 2), n, tc_);
                    self.own.set_son(sub_node, 2, s);
                }
            }
        } else {
            let body = self.own.op_name(self.own.son(node, 3)) == nn::BODY;
            self.p4_type_exp(self.own.son(node, 2), body, false);
        }
        match self.own.op_name(self.own.son(node, 3)) {
            nn::BODY => {
                let exp_node = self.own.get_node(self.own.son(node, 3));
                self.own.push_node(nn::BODY, 0);
                let info = self.own.tn_info(exp_node);
                self.own.set_info(info);
                let b = self.own.pop_tree();
                self.own.set_son(node, 3, b);
            }
            nn::SIGNALINIT => {}
            _ => {
                if self.own.son(node, 3) != TREE_NULL {
                    let tt = self.p4_type_for_tree(self.own.son(node, 2));
                    let type_ = self.own.under_type(tt);
                    let mut s3 = self.p4_rhs(self.own.son(node, 3), type_, false);
                    let sub_prop = self.p4_v_prop();
                    self.p4_v_pop();
                    if self.own.tn_attr3(node) {
                        s3 = self.p4xa_safen(s3, sub_prop, type_);
                    }
                    self.own.set_son(node, 3, s3);
                    prop = common_prop(prop, sub_prop);
                }
            }
        }
        if self.own.tn_n_sons(node) > 3 {
            self.p4_catch_nest(self.own.son(node, 4));
        }
        prop.no_xfer = false;
        self.p4_v_push(0, Attr { prop, rep: repr::UNSIGNED }, MAX_REGS);
        Link::subtree(node)
    }

    pub fn p4_narrow(&mut self, node: TreeIndex) -> Link {
        let type_ = self.own.tn_info(node);
        if self.own.son(node, 2) != TREE_NULL {
            self.p4_type_exp(self.own.son(node, 2), false, false);
        }
        if self.own.tn_attr2(node) || self.own.tn_attr3(node) {
            let ot = self.p4_operand_type(self.own.son(node, 1));
            let r = self.p4_rep_for_type(ot);
            let s = self.p4_r_value(self.own.son(node, 1), 0, r);
            self.own.set_son(node, 1, s);
            let mut prop = self.p4_v_prop();
            prop.no_xfer = false;
            self.p4_v_pop();
            if self.own.tn_n_sons(node) > 2 {
                self.p4_catch_nest(self.own.son(node, 3));
            }
            let bias = self.p4_bias_for_type(type_);
            let rep = self.p4_rep_for_type(type_);
            self.p4_v_push(bias, Attr { prop, rep }, MAX_REGS);
            Link::subtree(node)
        } else {
            let mut val = self.p4_rhs(self.own.son(node, 1), type_, false);
            self.own.set_son(node, 1, TREE_NULL);
            self.own.free_node(node);
            if self.p4_operand_type(val) != type_ {
                val = self.p4_force_type(val, type_);
            }
            val
        }
    }

    pub fn p4_rhs(&mut self, exp: Link, l_type: CSEIndex, void_ok: bool) -> Link {
        let l_bias = self.p4_bias_for_type(l_type);
        let l_rep = self.p4_rep_for_type(l_type);
        let nw = self.p4_words_for_type(l_type);
        let r_type = self.p4_operand_type(exp);
        // TargetRep is the identity
        let mut val = self.p4_r_value(exp, l_bias, l_rep);
        let r_rep = self.p4_v_rep();
        let lh = types::Handle { stb: H::Own, sei: l_type };
        let rh = types::Handle { stb: H::Own, sei: r_type };
        if !self.types_assignable(lh, rh) {
            self.log_error_tree(ec::TYPE_CLASH, val);
        }
        let ok = if nw == 0 { void_ok } else { self.p4_words_for_type(r_type) == nw };
        if !ok {
            let (lt, rt) = (self.own.cons_tag(l_type), self.own.cons_tag(r_type));
            if lt == tc::RECORD && rt == tc::RECORD {
                val = self.p4_pad_record(val, l_type);
            } else if lt == tc::UNION && rt == tc::UNION {
            } else {
                self.log_error_tree(ec::SIZE_CLASH, val);
            }
        }
        let ti = self.data.type_int;
        if (l_type == ti && r_rep == repr::UNSIGNED)
            || ((r_type == ti && r_rep == repr::SIGNED) && l_rep == repr::UNSIGNED)
        {
            let bound = (check_over(int16(MAX_INTEGER as i32 - l_bias) as u32) + 1) & 0xFFFF;
            val = self.p4_check_range(val, bound, l_type);
        } else {
            match self.own.cons_tag(l_type) {
                tc::SUBRANGE | tc::ENUMERATED | tc::RELATIVE => match self.p4_cover(l_type, l_rep, r_type, r_rep) {
                    covering::FULL => {}
                    covering::PARTIAL => {
                        let bound = check_over(self.own.cardinality(l_type));
                        val = self.p4_check_range(val, bound, l_type);
                    }
                    _ => {
                        if nw != 0 {
                            val = self.p4xa_bounds_fault(val, l_type);
                        }
                    }
                },
                tc::BASIC => {
                    if l_type == self.data.type_char && (r_rep != repr::BOTH || self.p4_tree_literal(val)) {
                        let bound = check_over(self.own.cardinality(l_type));
                        val = self.p4_check_range(val, bound, l_type);
                    }
                }
                _ => {}
            }
        }
        val
    }

    pub fn p4_cover(&mut self, l_type: CSEIndex, l_rep: u32, r_type: CSEIndex, r_rep: u32) -> u32 {
        let (l_lb, l_ub) = self.p4xa_bounds(l_type, l_rep);
        let (r_lb, r_ub) = self.p4xa_bounds(r_type, r_rep);
        if l_lb <= r_lb {
            if l_ub < r_lb {
                covering::NONE
            } else if l_ub < r_ub {
                covering::PARTIAL
            } else {
                covering::FULL
            }
        } else if l_lb <= r_ub {
            covering::PARTIAL
        } else {
            covering::NONE
        }
    }

    fn p4xa_bounds(&self, type_: CSEIndex, rep: u32) -> (i64, i64) {
        match self.own.cons_tag(type_) {
            tc::SUBRANGE => {
                let lb = int16(self.own.sub_origin(type_) as i32) as i64;
                (lb, lb + self.own.sub_range(type_) as i64)
            }
            tc::ENUMERATED => (0, (self.own.enum_n_values(type_).wrapping_sub(1) & 0xFFFF) as i64),
            tc::RELATIVE => self.p4xa_bounds(self.own.under_type(self.own.rel_offset_type(type_)), rep),
            _ => match rep {
                repr::SIGNED => (-MAX_INTEGER - 1, MAX_INTEGER),
                repr::BOTH => (0, MAX_INTEGER),
                _ => (0, MAX_CARDINAL),
            },
        }
    }

    pub fn p4_check_range(&mut self, t: Link, bound: u32, type_: CSEIndex) -> Link {
        if bound == 0 {
            t
        } else if self.p4_tree_literal(t) {
            if self.p4_tree_literal_value(t) >= bound { self.p4xa_bounds_fault(t, type_) } else { t }
        } else if (self.p4.checked || self.data.switch('b')) && !self.p4xa_bounded(t, bound) {
            let lit = self.p4_make_tree_literal(bound);
            self.own.push_tree(lit);
            self.own.push_tree(t);
            self.own.push_node(nn::CHECK, -2);
            self.own.set_info(type_);
            self.own.pop_tree()
        } else {
            t
        }
    }

    fn p4xa_bounded(&mut self, t: Link, bound: u32) -> bool {
        if self.own.op_name(t) == nn::MOD {
            let t2 = self.own.nth_son(t, 2);
            self.p4_tree_literal(t2) && self.p4_tree_literal_value(t2) <= bound
        } else {
            false
        }
    }

    fn p4xa_bounds_fault(&mut self, t: Link, type_: CSEIndex) -> Link {
        let b = self.p4_bias_for_type(type_);
        let a = self.p4_adjust_bias(t, -b);
        self.log_error_tree(ec::BOUNDS_FAULT, a);
        self.own.push_tree(t);
        self.own.set_info(type_);
        self.own.pop_tree()
    }

    pub fn p4_rewrite_assign(&mut self, node: TreeIndex, l_type: CSEIndex) -> Link {
        if self.own.cons_tag(l_type) == tc::UNION {
            if let L::Subtree(sub_node) = self.own.son(node, 1).kind() {
                if self.own.tn_name(sub_node) == nn::DOT {
                    // (dollar and the rest are flagged by code generators for now)
                    let sub_type = self.p4_operand_type(self.own.son(sub_node, 1));
                    let s1 = self.own.son(sub_node, 1);
                    self.own.push_tree(s1);
                    self.own.push_node(nn::UPARROW, 1);
                    let info = if self.own.cons_tag(sub_type) == tc::REF {
                        self.own.under_type(self.own.ref_type(sub_type))
                    } else {
                        TYPE_ANY
                    };
                    self.own.set_info(info);
                    let p = self.own.pop_tree();
                    self.own.set_son(sub_node, 1, p);
                    self.own.set_tn_name(sub_node, nn::DOLLAR);
                }
            }
        }
        if self.own.tn_name(node) == nn::ASSIGNX {
            let ot = self.p4_operand_type(self.own.son(node, 1));
            self.own.set_tn_info(node, ot);
        }
        Link::subtree(node)
    }
}
