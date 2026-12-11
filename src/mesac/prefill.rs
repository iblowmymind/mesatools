//! Pass1.PrefillMesaSymbols: the predeclared identifiers and types.
//!
//! OWNER: agent A.

use super::symops::BitAddress;
use super::symtab::*;
use super::Compiler;

/// Number of predeclared ids (outer level only).
const N_OUTER_SYMBOLS: u32 = 20;
/// Number of new predeclared ids.
const N_EXTRA_SYMBOLS: u32 = 4;

impl SymTab {
    fn p1_make_basic_type(&mut self, code: u32, ordered: bool, n_bits: u32) -> CSEIndex {
        let sei = self.make_non_ctx_se(SIZE_BASIC);
        self.set_se_mark3(sei, true); self.set_se_mark4(sei, true);
        self.set_cons_tag(sei, tc::BASIC);
        self.set_basic_ordered(sei, ordered); self.set_basic_code(sei, code); self.set_basic_length(sei, n_bits);
        sei
    }

    fn p1_make_record_type(&mut self, n_bits: u32, default: bool, ref_field: bool) -> RecordSEIndex {
        let r_sei = self.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
        self.set_se_mark3(r_sei, true); self.set_se_mark4(r_sei, true);
        self.set_cons_tag(r_sei, tc::RECORD);
        self.set_rec_machine_dep(r_sei, true);
        self.set_rec_argument(r_sei, false); self.set_rec_monitored(r_sei, false); self.set_rec_painted(r_sei, true);
        self.set_rec_ref_field(r_sei, ref_field);
        self.set_rec_default(r_sei, default);
        self.set_rec_voidable(r_sei, !ref_field && !default);
        let ctx = self.new_ctx(LZ);
        self.set_rec_field_ctx(r_sei, ctx);
        self.set_rec_length(r_sei, n_bits);
        self.set_rec_link_tag(r_sei, 0);
        r_sei
    }

    fn p1_make_ref_type(&mut self, ref_type: SEIndex, counted: bool, list: bool) -> CSEIndex {
        let sei = self.make_non_ctx_se(SIZE_REF);
        self.set_se_mark3(sei, true); self.set_se_mark4(sei, true);
        self.set_cons_tag(sei, tc::REF);
        self.set_ref_counted(sei, counted);
        self.set_ref_list(sei, list);
        self.set_ref_type(sei, ref_type);
        sei
    }

    fn p1_make_long_type(&mut self, range_type: SEIndex) -> CSEIndex {
        let sei = self.make_non_ctx_se(SIZE_LONG);
        self.set_se_mark3(sei, true); self.set_se_mark4(sei, true);
        self.set_cons_tag(sei, tc::LONG);
        self.set_long_range_type(sei, range_type);
        sei
    }

    fn p1_make_subrange_type(&mut self, id_int: ISEIndex, origin: i32, range: u32, empty: bool) -> CSEIndex {
        let sei = self.make_non_ctx_se(SIZE_SUBRANGE);
        self.set_se_mark3(sei, true); self.set_se_mark4(sei, true);
        self.set_cons_tag(sei, tc::SUBRANGE);
        self.set_sub_filled(sei, true); self.set_sub_empty(sei, empty);
        self.set_sub_range_type(sei, id_int);
        self.set_sub_origin(sei, origin as u32 & 0xFFFF);
        self.set_sub_range(sei, range);
        sei
    }

    fn p1_set_id_attr(&mut self, sei: ISEIndex, constant: bool) {
        self.set_id_immutable(sei, constant); self.set_id_constant(sei, constant);
        self.set_id_extended(sei, false); self.set_id_public(sei, false); self.set_id_link_space(sei, false);
        self.set_se_mark3(sei, true); self.set_se_mark4(sei, true);
    }

    fn p1_fill_variable(&mut self, sei: ISEIndex, name: Option<&str>, typ: SEIndex, offset: BitAddress, n_bits: u32) {
        let hti = match name { Some(s) => self.enter_string(s.as_bytes()), None => HT_NULL };
        self.fill_ctx_se(sei, hti, false);
        self.set_id_type(sei, typ); self.set_id_value(sei, offset.to_unspec());
        self.set_id_info(sei, n_bits);
        self.p1_set_id_attr(sei, false);
    }

    fn p1_fill_constant(&mut self, sei: ISEIndex, name: &str, typ: SEIndex, value: u32) {
        let hti = self.enter_string(name.as_bytes());
        self.fill_ctx_se(sei, hti, false);
        self.set_id_type(sei, typ); self.set_id_info(sei, 0);
        self.set_id_value(sei, value);
        self.p1_set_id_attr(sei, true);
    }

    fn p1_fill_xfer_constant(&mut self, sei: ISEIndex, name: &str, typ: SEIndex, ep_n: u32) {
        let hti = self.enter_string(name.as_bytes());
        self.fill_ctx_se(sei, hti, false);
        self.set_id_type(sei, typ); self.set_id_info(sei, CBT_NULL);
        self.set_id_value(sei, ep_n); // DummyLink[gfi: 0, ep: epN]
        self.p1_set_id_attr(sei, true);
    }

    fn p1_fill_named_type(&mut self, sei: ISEIndex, s: &str, typ: SEIndex) {
        let hti = self.enter_string(s.as_bytes());
        self.fill_ctx_se(sei, hti, false);
        self.p1_set_id_attr(sei, true);
        self.set_id_type(sei, TYPE_TYPE); self.set_id_info(sei, typ);
        self.set_id_value(sei, 0); // Tree.NullIndex
        self.p1_set_id_attr(sei, true);
    }

    fn p1_make_tree_literal(&mut self, val: u32) -> Link { Link::lit(self.lit_find(val as u16)) }
}

fn addr(wd: u32, bd: u32) -> BitAddress { BitAddress { wd, bd } }

impl Compiler {
    pub fn prefill_mesa_symbols(&mut self) -> CTXIndex {
        // (made all the same when globals leave the MDS, since string literals there are LONG)
        let long_string = self.opts.predefines_long_string() || !self.data.switch('o');
        let syms = &mut self.own;
        let d = &mut self.data;
        let mut outer_chain: ISEIndex;
        fn next_outer_se(syms: &SymTab, chain: &mut ISEIndex) -> ISEIndex {
            if *chain == ISE_NULL { panic!("PrefillMesaSymbols: outer chain") }
            let next = *chain;
            *chain = syms.next_se(*chain);
            next
        }
        let mut t_sei = syms.p1_make_basic_type(CODE_ANY, true, WORD_LENGTH); // guaranteed position
        d.outer_ctx = syms.new_ctx(LZ);
        let oct = d.outer_ctx;
        outer_chain = syms.make_se_chain(d.outer_ctx, N_OUTER_SYMBOLS, false);
        syms.set_ctx_se_list(d.outer_ctx, outer_chain);
        // make some constants
        d.t_c0 = syms.p1_make_tree_literal(0);
        d.t_c1 = syms.p1_make_tree_literal(1);

        d.id_any = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_named_type(d.id_any, "UNSPECIFIED", t_sei);
        if t_sei != TYPE_ANY { panic!("PrefillMesaSymbols: typeANY") }
        d.id_int = next_outer_se(syms, &mut outer_chain);
        d.type_int = syms.p1_make_basic_type(CODE_INT, true, WORD_LENGTH);
        syms.p1_fill_named_type(d.id_int, "INTEGER", d.type_int);
        d.id_char = next_outer_se(syms, &mut outer_chain);
        d.type_char = syms.p1_make_basic_type(CODE_CHAR, true, BYTE_LENGTH);
        syms.p1_fill_named_type(d.id_char, "CHARACTER", d.type_char);
        d.id_bool = next_outer_se(syms, &mut outer_chain);
        {
            d.type_bool = syms.make_non_ctx_se(SIZE_ENUMERATED);
            let t_ctx = syms.new_ctx(LZ);
            let b = d.type_bool;
            syms.set_se_mark3(b, true); syms.set_se_mark4(b, true);
            syms.set_cons_tag(b, tc::ENUMERATED);
            syms.set_enum_ordered(b, true); syms.set_enum_machine_dep(b, true);
            syms.set_enum_sparse(b, false); syms.set_enum_unpainted(b, false);
            syms.set_enum_value_ctx(b, t_ctx); syms.set_enum_n_values(b, 2);
            let mut se_chain = syms.make_se_chain(t_ctx, 2, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_constant(se_chain, "FALSE", d.id_bool, 0);
            se_chain = syms.next_se(se_chain);
            syms.p1_fill_constant(se_chain, "TRUE", d.id_bool, 1);
            syms.p1_fill_named_type(d.id_bool, "BOOLEAN", d.type_bool);
        }
        d.id_cardinal = next_outer_se(syms, &mut outer_chain);
        d.type_cardinal = syms.p1_make_subrange_type(d.id_int, 0, 0o177777, false);
        syms.p1_fill_named_type(d.id_cardinal, "CARDINAL", d.type_cardinal);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_named_type(sei, "WORD", d.type_cardinal);
        d.id_real = next_outer_se(syms, &mut outer_chain);
        d.type_real = syms.make_non_ctx_se(SIZE_REAL);
        syms.set_se_mark3(d.type_real, true); syms.set_se_mark4(d.type_real, true);
        syms.set_cons_tag(d.type_real, tc::REAL); syms.set_real_range_type(d.type_real, d.id_int);
        syms.p1_fill_named_type(d.id_real, "REAL", d.type_real);
        let id_nat = next_outer_se(syms, &mut outer_chain); // NAT
        let nat = syms.p1_make_subrange_type(d.id_int, 0, 0o77777, false);
        syms.p1_fill_named_type(id_nat, "NAT", nat);
        d.id_text = next_outer_se(syms, &mut outer_chain);
        {
            let r_sei = syms.p1_make_record_type(2 * WORD_LENGTH, true, false);
            syms.set_rec_variant(r_sei, true);
            let t_ctx = syms.rec_field_ctx(r_sei);
            let mut se_chain = syms.make_se_chain(t_ctx, 2, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_variable(se_chain, Some("length"), id_nat, addr(0, 0), WORD_LENGTH);
            syms.enter_extension(se_chain, ext_type::DEFAULT, d.t_c0);
            se_chain = syms.next_se(se_chain);
            let tag = syms.make_se_chain(CTX_NULL, 1, false);
            let seq_sei = syms.make_non_ctx_se(SIZE_SEQUENCE);
            syms.p1_fill_variable(tag, Some("maxLength"), id_nat, addr(1, 0), WORD_LENGTH);
            syms.set_id_immutable(tag, true);
            syms.set_se_mark3(seq_sei, true); syms.set_se_mark4(seq_sei, true);
            syms.set_cons_tag(seq_sei, tc::SEQUENCE);
            syms.set_seq_packed(seq_sei, true); syms.set_seq_machine_dep(seq_sei, true);
            syms.set_seq_controlled(seq_sei, true); syms.set_seq_tag_sei(seq_sei, tag);
            syms.set_seq_component_type(seq_sei, d.id_char);
            syms.p1_fill_variable(se_chain, Some("text"), seq_sei, addr(1, 0), WORD_LENGTH);
            syms.p1_fill_named_type(d.id_text, "TEXT", r_sei);
        }
        d.id_string = next_outer_se(syms, &mut outer_chain);
        let sei = next_outer_se(syms, &mut outer_chain); // StringBody
        {
            let r_sei = syms.p1_make_record_type(2 * WORD_LENGTH, true, false);
            d.type_string_body = r_sei;
            syms.set_rec_assignable(r_sei, true); syms.set_rec_voidable(r_sei, true); // compatibility
            let t_ctx = syms.rec_field_ctx(r_sei);
            let mut se_chain = syms.make_se_chain(t_ctx, 3, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_variable(se_chain, Some("length"), d.id_cardinal, addr(0, 0), WORD_LENGTH);
            syms.enter_extension(se_chain, ext_type::DEFAULT, d.t_c0);
            se_chain = syms.next_se(se_chain);
            syms.p1_fill_variable(se_chain, Some("maxlength"), d.id_cardinal, addr(1, 0), WORD_LENGTH);
            syms.set_id_immutable(se_chain, true);
            se_chain = syms.next_se(se_chain);
            t_sei = syms.make_non_ctx_se(SIZE_ARRAY);
            let index_type = syms.p1_make_subrange_type(d.id_int, 0, 0, true);
            syms.set_se_mark3(t_sei, true); syms.set_se_mark4(t_sei, true);
            syms.set_cons_tag(t_sei, tc::ARRAY);
            syms.set_arr_packed(t_sei, true);
            syms.set_arr_index_type(t_sei, index_type);
            syms.set_arr_component_type(t_sei, d.id_char);
            syms.p1_fill_variable(se_chain, Some("text"), t_sei, addr(2, 0), 0);
            syms.p1_fill_named_type(sei, "StringBody", r_sei);
            d.type_string = syms.p1_make_ref_type(sei, false, false);
            // Mesa 14 added LONG STRING as a predefined type; the earlier
            // compilers made it where a module first wrote it.
            if long_string { d.type_long_string = syms.p1_make_long_type(d.type_string) }
            syms.p1_fill_named_type(d.id_string, "STRING", d.type_string);
        }
        d.id_lock = next_outer_se(syms, &mut outer_chain);
        {
            let r_sei = syms.p1_make_record_type(WORD_LENGTH, true, false);
            let t_ctx = syms.rec_field_ctx(r_sei);
            let se_chain = syms.make_se_chain(t_ctx, 1, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_variable(se_chain, None, d.id_any, addr(0, 0), WORD_LENGTH);
            let lit = syms.p1_make_tree_literal(0o100000);
            syms.enter_extension(se_chain, ext_type::DEFAULT, lit);
            syms.p1_fill_named_type(d.id_lock, "MONITORLOCK", r_sei);
            d.type_lock = r_sei;
        }
        let sei = next_outer_se(syms, &mut outer_chain); // CONDITION
        {
            let r_sei = syms.p1_make_record_type(2 * WORD_LENGTH, true, false);
            d.type_condition = r_sei;
            let t_ctx = syms.rec_field_ctx(r_sei);
            let mut se_chain = syms.make_se_chain(t_ctx, 2, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_variable(se_chain, Some("timeout"), d.id_cardinal, addr(1, 0), WORD_LENGTH);
            syms.enter_extension(se_chain, ext_type::DEFAULT, d.t_c0);
            se_chain = syms.next_se(se_chain);
            syms.p1_fill_variable(se_chain, None, d.id_any, addr(0, 0), WORD_LENGTH);
            syms.enter_extension(se_chain, ext_type::DEFAULT, d.t_c0);
            syms.p1_fill_named_type(sei, "CONDITION", r_sei);
            d.type_condition = r_sei;
        }
        let sei = next_outer_se(syms, &mut outer_chain); // MDSZone
        t_sei = syms.make_non_ctx_se(SIZE_ZONE);
        syms.set_se_mark3(t_sei, true); syms.set_se_mark4(t_sei, true);
        syms.set_cons_tag(t_sei, tc::ZONE);
        syms.set_zone_counted(t_sei, false); syms.set_zone_mds(t_sei, true);
        syms.p1_fill_named_type(sei, "MDSZone", t_sei);
        let sei = next_outer_se(syms, &mut outer_chain);
        d.id_atom = sei;
        {
            t_sei = syms.make_non_ctx_se(SIZE_OPAQUE);
            d.type_atom_record = t_sei;
            let id = syms.next_se(sei);
            syms.set_se_mark3(t_sei, true); syms.set_se_mark4(t_sei, true);
            syms.set_cons_tag(t_sei, tc::OPAQUE);
            syms.set_opq_id(t_sei, id); syms.set_opq_length(t_sei, 0); syms.set_opq_length_known(t_sei, false);
            t_sei = syms.p1_make_ref_type(t_sei, true, false);
            d.type_atom = syms.p1_make_long_type(t_sei);
            syms.p1_fill_named_type(d.id_atom, "ATOM", d.type_atom);
        }
        d.se_anon = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_variable(d.se_anon, Some("?"), TYPE_ANY, addr(0, 0), WORD_LENGTH);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_constant(sei, "TRUE", d.id_bool, 1);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_constant(sei, "FALSE", d.id_bool, 0);
        d.id_unwind = next_outer_se(syms, &mut outer_chain);
        t_sei = syms.make_non_ctx_se(SIZE_TRANSFER);
        syms.set_se_mark3(t_sei, true); syms.set_se_mark4(t_sei, true);
        syms.set_cons_tag(t_sei, tc::TRANSFER);
        syms.set_xfer_mode_of(t_sei, xm::ERROR); syms.set_xfer_safe(t_sei, false);
        syms.set_xfer_type_in(t_sei, RECORD_SE_NULL); syms.set_xfer_type_out(t_sei, RECORD_SE_NULL);
        syms.p1_fill_xfer_constant(d.id_unwind, "UNWIND", t_sei, 1);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_xfer_constant(sei, "ABORTED", t_sei, 2);
        if outer_chain != ISE_NULL { panic!("PrefillMesaSymbols: outer chain") }

        // REF ANY
        t_sei = syms.make_non_ctx_se(SIZE_ANY);
        syms.set_se_mark3(t_sei, true); syms.set_se_mark4(t_sei, true);
        syms.set_cons_tag(t_sei, tc::ANY);
        let r = syms.p1_make_ref_type(t_sei, true, false);
        d.type_ref_any = syms.p1_make_long_type(r);
        // LIST OF REF ANY
        {
            let r_sei = syms.p1_make_record_type(2 * (2 * WORD_LENGTH), true, true);
            let r = syms.p1_make_ref_type(r_sei, true, true);
            d.type_list_any = syms.p1_make_long_type(r);
            syms.set_rec_painted(r_sei, false);
            syms.set_rec_comparable(r_sei, true); syms.set_rec_assignable(r_sei, true);
            syms.set_rec_ref_field(r_sei, true);
            let t_ctx = syms.rec_field_ctx(r_sei);
            let mut se_chain = syms.make_se_chain(t_ctx, 2, false);
            syms.set_ctx_se_list(t_ctx, se_chain);
            syms.p1_fill_variable(se_chain, Some("first"), d.type_ref_any, addr(0, 0), 2 * WORD_LENGTH);
            se_chain = syms.next_se(se_chain);
            syms.p1_fill_variable(se_chain, Some("rest"), d.type_list_any, addr(2, 0), 2 * WORD_LENGTH);
        }

        // predeclared types added for Cedar
        outer_chain = syms.make_se_chain(d.outer_ctx, N_EXTRA_SYMBOLS, true);
        syms.set_ctx_se_list(d.outer_ctx, outer_chain);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_named_type(sei, "BOOL", d.id_bool);
        let sei = next_outer_se(syms, &mut outer_chain);
        syms.p1_fill_named_type(sei, "CHAR", d.id_char);
        let sei = next_outer_se(syms, &mut outer_chain); // INT
        t_sei = syms.p1_make_long_type(d.id_int);
        syms.p1_fill_named_type(sei, "INT", t_sei);
        let sei = next_outer_se(syms, &mut outer_chain); // NATURAL (for SDD Trinity)
        syms.p1_fill_named_type(sei, "NATURAL", id_nat);
        syms.set_se_link(sei, d.id_any);
        if outer_chain != ISE_NULL { panic!("PrefillMesaSymbols: extra chain") }
        oct
    }
}
