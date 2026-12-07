//! Address: array, array descriptor and sequence indexing (P5S.Index,
//! DIndex, SeqIndex).

use super::*;
use crate::mesac::L;

/// MaxShortIndex: LAST[CARDINAL].
const MAX_SHORT_INDEX: u64 = 0xFFFF;
/// Symbols.ByteLength.
const BYTE_LENGTH: u32 = 8;

/// CheckOver: a LONG CARDINAL that must fit a CARDINAL.
fn check_over(lc: u32) -> u32 { if lc > 0xFFFF { panic!("CheckOver") } else { lc } }

/// ScaleComponent: in a packed ind VarItem, the wd of the offset is scaled
/// and measured in units of element size.
fn scale_component(var: &mut VarComponent, grain: u32) {
    let e_per_word = WORD_LENGTH / grain;
    match var.tag {
        vs::FRAME | vs::CODE => {
            var.wd = (var.wd * e_per_word + var.bd / grain) & 0xFFFF;
            var.bd %= grain;
        }
        _ => panic!("ScaleComponent"),
    }
}

fn unscale_component(var: &mut VarComponent, grain: u32) {
    let e_per_word = WORD_LENGTH / grain;
    match var.tag {
        vs::FRAME | vs::CODE => {
            let new_bd = var.bd + (var.wd % e_per_word) * grain;
            var.wd = var.wd / e_per_word + new_bd / WORD_LENGTH;
            var.bd = new_bd % WORD_LENGTH;
        }
        _ => panic!("UnscaleComponent"),
    }
}

impl Compiler {
    /// Write an ind VarItem: [base, index, offset, simple, packinfo]; packinfo
    /// is packed[grain] when `packed`, else notPacked[elementWords].
    fn p5ad_set_ind(&mut self, er: VarIndex, base: VarComponent, index: VarComponent, offset: VarComponent,
                    simple: bool, packed: bool, n: u32) {
        self.p5vu_set_header(er, vt::IND);
        self.set_vi_base(er, base);
        self.set_vi_index(er, index);
        self.set_vi_offset(er, offset);
        self.set_vi_simple(er, simple);
        if packed {
            self.set_vi_packtag(er, ptag::PACKED);
            self.set_vi_grain(er, n);
        } else {
            self.set_vi_packtag(er, ptag::NOT_PACKED);
            self.set_vi_ewords(er, n);
        }
    }

    /// Free the uminus node CheckAdditivity made (its son is the original tree).
    fn p5ad_free_new_tree(&mut self, t2: Link) {
        match t2.kind() {
            L::Subtree(index) => {
                self.own.set_son(index, 1, TREE_NULL);
                self.own.free_node(index);
            }
            _ => panic!("free newTree"),
        }
    }

    /// The constant-index case of Index, DIndex and SeqIndex: false for
    /// tooBig.
    fn p5ad_const_index(&mut self, offset: &mut VarComponent, element_words: u32, d1: u32, owd: u32,
                        packed: bool, grain: u32) -> bool {
        let co = element_words as u64 * d1 as u64;
        if co >> 16 != 0 || owd as u64 + co > MAX_SHORT_INDEX { return false }
        self.p5_mod_component(offset, co as u32 & 0xFFFF, 0);
        if packed { unscale_component(offset, grain) }
        true
    }

    /// Index: generates code for array indexing.
    pub fn p5_index(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let array_type = self.p5_operand_type(s1);
        let element_words;
        let mut grain = 0;
        let mut t2 = self.own.son(node, 2);
        let packed;
        let index_max;
        let owd;
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        let bar = self.p5_make_bo(r);
        if bar == VAR_NULL { self.p5_code_not_implemented() } // no packed arrays of arrays
        let base = self.vi_base(bar);
        let mut offset = self.vi_offset(bar);
        if self.own.cons_tag(array_type) == tc::ARRAY {
            let ct = self.own.arr_component_type(array_type);
            element_words = check_over(self.own.words_for_type(ct));
            if self.own.arr_packed(array_type) && element_words == 1 {
                grain = check_over(self.own.bits_per_element(ct, true));
                packed = grain < WORD_LENGTH;
            } else { packed = false }
            index_max = check_over(self.own.cardinality(self.own.arr_index_type(array_type)));
        } else { panic!("Index: not an array") }
        if packed {
            let t_bits = (index_max * grain) & 0xFFFF;
            if t_bits > 0 && t_bits < WORD_LENGTH {
                let field_size = offset.w_size * WORD_LENGTH + offset.b_size;
                if t_bits < field_size { self.p5_mod_component(&mut offset, 0, field_size - t_bits) }
            }
        }
        match offset.tag {
            vs::FRAME | vs::CODE => {
                if offset.tag == vs::FRAME && offset.level != LZ { panic!("Index: offset level") }
                if packed {
                    scale_component(&mut offset, grain);
                    offset.w_size = 0;
                    offset.b_size = grain;
                } else {
                    if offset.bd != 0 || offset.b_size != 0 { panic!("Index: offset alignment") } // arrays start on word boundaries and are words long
                    offset.w_size = element_words;
                }
                owd = offset.wd;
            }
            _ => panic!("Index: offset"),
        }
        let (nt2, delta, new_tree) = self.p5ad_check_additivity(t2, element_words, owd);
        t2 = nt2;
        self.p5_mod_component(&mut offset, (element_words.wrapping_mul(delta)) & 0xFFFF, 0);
        let l = self.p5_exp(t2);
        let index = self.p5_component_for_lex(l, false);
        if index.tag == vs::CONST && self.p5ad_const_index(&mut offset, element_words, index.d1, owd, packed, grain) {
            self.set_vi_offset(bar, offset);
            return Lexeme::Bdo(bar);
        }
        self.p5_release_var_item(bar);
        let er = self.p5_gen_var_item(vt::IND);
        let simple;
        if packed {
            simple = index_max != 0 && grain as u64 * ((owd + index_max) & 0xFFFF) as u64 <= 4096;
        } else {
            simple = self.p5_words(base.w_size, base.b_size) == 1
                || (index_max != 0 && element_words as u64 * index_max as u64 <= MAX_SHORT_INDEX);
        }
        self.p5ad_set_ind(er, base, index, offset, simple, packed, if packed { grain } else { element_words });
        if new_tree { self.p5ad_free_new_tree(t2) }
        Lexeme::Bdo(er)
    }

    /// CheckAdditivity: [rt, delta (an INTEGER, as its 16 bits), newTree].
    fn p5ad_check_additivity(&mut self, t: Link, element_words: u32, current: u32) -> (Link, u32, bool) {
        let mut rt = t;
        let mut delta = 0u32;
        let mut new_tree = false;
        if let L::Subtree(node) = t.kind() {
            if self.own.tn_info(node) == self.data.type_int { return (rt, delta, new_tree) } // signedIndex: make arithmetic happen before lengthening
            let p = self.own.tn_name(node) == nn::PLUS;
            if p || self.own.tn_name(node) == nn::MINUS {
                let s1 = self.own.son(node, 1);
                let s2 = self.own.son(node, 2);
                if self.p5_tree_literal(s1) {
                    let c_delta = self.p5_tree_literal_value(s1) & 0xFFFF;
                    if c_delta as u64 * element_words as u64 > MAX_SHORT_INDEX - current as u64 { return (rt, delta, new_tree) } // tooBig
                    delta = c_delta; // ok if > LAST[INTEGER] as used later
                    if p { rt = s2 }
                    else {
                        self.own.push_tree(s2);
                        self.own.push_node(nn::UMINUS, 1);
                        let ti = self.data.type_int;
                        self.own.set_info(ti);
                        self.own.set_attr(1, false);
                        rt = self.own.pop_tree();
                        new_tree = true;
                    }
                } else if self.p5_tree_literal(s2) {
                    let c_delta = self.p5_tree_literal_value(s2) & 0xFFFF;
                    if p {
                        if c_delta as u64 * element_words as u64 > MAX_SHORT_INDEX - current as u64 { return (rt, delta, new_tree) }
                        delta = c_delta; // ok if > LAST[INTEGER] as used later
                    } else {
                        if c_delta as u64 * element_words as u64 > current as u64 { return (rt, delta, new_tree) }
                        delta = 0u32.wrapping_sub(c_delta) & 0xFFFF;
                    }
                    rt = s1;
                }
            }
        }
        (rt, delta, new_tree)
    }

    /// DIndex: generates code for indexing from an array descriptor.
    pub fn p5_dindex(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let ot1 = self.p5_operand_type(s1);
        let array_d_type = self.own.normal_type(ot1);
        let array_type = if self.own.cons_tag(array_d_type) == tc::ARRAYDESC {
            self.own.under_type(self.own.ad_described_type(array_d_type))
        } else { panic!("DIndex: not an array descriptor") };
        let packed;
        let mut new_tree = false;
        let mut t2 = self.own.son(node, 2);
        let element_words;
        let mut grain = 0;
        let nilck = false; // syms.tb[node].attr1
        let long = self.own.tn_attr2(node);
        let p_length = if long { 2 } else { 1 };
        let bndck = self.own.tn_attr3(node);
        let owd;
        let mut delta = 0u32;
        let (mut r_base, mut r_bound) = (VAR_NULL, VAR_NULL);
        let mut index;
        if self.own.cons_tag(array_type) == tc::ARRAY {
            let ct = self.own.arr_component_type(array_type);
            element_words = check_over(self.own.words_for_type(ct));
            if self.own.arr_packed(array_type) && element_words == 1 {
                grain = check_over(self.own.bits_per_element(ct, true));
                packed = grain < WORD_LENGTH;
            } else { packed = false }
        } else { panic!("DIndex: not an array") }
        let mut offset = VarComponent::new(vs::FRAME);
        if packed { offset.b_size = grain } else { offset.w_size = element_words }

        let l = self.p5_exp(s1);
        r_base = self.p5_var_for_lex(l);
        if bndck {
            if nilck { (r_base, r_bound) = self.p5_reusable_copies(r_base, md::LOAD, true, false) }
            else { (r_bound, r_base) = self.p5_reusable_copies(r_base, md::LOAD, true, false) }
            self.p5_field_of_var(r_bound, p_length, 0, 1, 0);
            self.p5_field_of_var(r_base, 0, 0, p_length, 0);
        } else { self.p5_field_of_var_only(r_base, 0, 0, p_length, 0) }
        let mut base = self.p5_make_component(r_base, false);
        if nilck {
            self.p5_load_component(base);
            // P5U.Out0[IF long THEN FOpCodes.qNILCKL ELSE FOpCodes.qNILCK];
            base = self.p5_tos_component(p_length);
        }
        if !bndck {
            let (nt2, d, nt) = self.p5ad_check_additivity(t2, element_words, 0);
            t2 = nt2;
            delta = d;
            new_tree = nt;
        }
        owd = element_words.wrapping_mul(delta) & 0xFFFF; // elementWords = 1 if packed
        offset.wd = owd;
        let l = self.p5_exp(t2);
        index = self.p5_component_for_lex(l, false);

        if bndck {
            let mut bound = self.p5_make_component(r_bound, false);
            self.p5_load_both(&mut index, &mut bound, false);
            self.p5_out0(fop::qBNDCK);
            index = self.p5_tos_component(1);
        } else if index.tag == vs::CONST && self.p5ad_const_index(&mut offset, element_words, index.d1, owd, packed, grain) {
            let bar = self.p5_gen_var_item(vt::BO);
            self.p5vu_set_header(bar, vt::BO);
            self.set_vi_base(bar, base);
            self.set_vi_offset(bar, offset);
            return Lexeme::Bdo(bar);
        }

        let er = self.p5_gen_var_item(vt::IND);
        if packed { self.p5ad_set_ind(er, base, index, offset, false, true, grain) }
        else { self.p5ad_set_ind(er, base, index, offset, !long, false, element_words) }
        if new_tree { self.p5ad_free_new_tree(t2) }
        Lexeme::Bdo(er)
    }

    pub fn p5_seq_index(&mut self, node: TreeIndex) -> Lexeme {
        let s1 = self.own.son(node, 1);
        let seq_type = self.p5_operand_type(s1);
        let mut is_string = false;
        let element_words;
        let mut grain = 0;
        let packed;
        let mut new_tree = false;
        let mut t2 = self.own.son(node, 2);
        let mut index_max: u64;
        let long = self.own.tn_attr2(node);
        let bndck = self.own.tn_attr3(node);
        let owd;
        let mut r_bound = VAR_NULL;
        let mut index;
        match self.own.cons_tag(seq_type) {
            tc::ARRAY => {
                is_string = true;
                packed = true;
                grain = BYTE_LENGTH;
                element_words = 1;
                index_max = self.own.cardinality(self.own.arr_index_type(seq_type)) as u64;
                if index_max == 0 { index_max = 0xFFFF + 1 }
            }
            tc::SEQUENCE => {
                let ct = self.own.seq_component_type(seq_type);
                element_words = check_over(self.own.words_for_type(ct));
                if self.own.seq_packed(seq_type) && element_words == 1 {
                    grain = check_over(self.own.bits_per_element(ct, true));
                    packed = grain < WORD_LENGTH;
                } else { packed = false }
                index_max = self.own.cardinality(self.own.id_type(self.own.seq_tag_sei(seq_type))) as u64;
                if index_max == 0 { index_max = 0xFFFF + 1 }
            }
            _ => panic!("SeqIndex: not a sequence"),
        }
        let l = self.p5_exp(s1);
        let r = self.p5_var_for_lex(l);
        let mut bor = self.p5_make_bo(r);
        if bor == VAR_NULL { self.p5_code_not_implemented() } // no packed arrays of sequences
        if bndck {
            (bor, r_bound) = self.p5_reusable_copies(bor, md::LOAD, false, false);
            let b = self.vi_base(bor);
            self.p5_load_component(b);
            let b = self.p5_tos_component(if long { 2 } else { 1 });
            self.set_vi_base(bor, b);
        }
        if is_string {
            if bndck {
                let mut vv = self.vi_offset(r_bound);
                if vv.tag != vs::FRAME { panic!("SeqIndex: bound") }
                vv.wd = 1;
                vv.w_size = 1;
                self.set_vi_offset(r_bound, vv);
            }
        } else {
            let o = self.vi_offset(bor);
            self.p5_field_of_var(bor, o.w_size, o.b_size, 0, 0); // skip tag
        }
        let base = self.vi_base(bor);
        let mut offset = self.vi_offset(bor);
        if packed { offset.b_size = grain; offset.w_size = 0 }
        else { offset.w_size = element_words; offset.b_size = 0 }
        if offset.tag == vs::FRAME {
            if packed { scale_component(&mut offset, grain) }
            owd = offset.wd;
        } else { panic!("SeqIndex: offset") }
        if bndck {
            self.p5_push_rhs(t2);
            self.p5_load_var(r_bound);
            self.p5_out0(fop::qBNDCK);
            index = self.p5_tos_component(1);
        } else {
            let (nt2, delta, nt) = self.p5ad_check_additivity(t2, element_words, owd);
            t2 = nt2;
            new_tree = nt;
            self.p5_mod_component(&mut offset, element_words.wrapping_mul(delta) & 0xFFFF, 0);
            let l = self.p5_exp(t2);
            index = self.p5_component_for_lex(l, false);
        }
        if index.tag == vs::CONST && self.p5ad_const_index(&mut offset, element_words, index.d1, owd, packed, grain) {
            self.set_vi_offset(bor, offset);
            return Lexeme::Bdo(bor);
        }
        self.p5_release_var_item(bor);
        let er = self.p5_gen_var_item(vt::IND);
        let simple = if packed {
            // grain * owd+indexMax: the product is a CARDINAL, the sum LONG
            (((grain * owd) & 0xFFFF) as u64 + index_max) <= 4096
        } else {
            self.p5_words(base.w_size, base.b_size) == 1
                || (index_max != 0 && element_words as u64 * index_max <= MAX_SHORT_INDEX)
        };
        self.p5ad_set_ind(er, base, index, offset, simple, packed, if packed { grain } else { element_words });
        if new_tree { self.p5ad_free_new_tree(t2) }
        Lexeme::Bdo(er)
    }
}
