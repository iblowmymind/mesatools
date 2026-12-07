//! Pass3T: type mappings, type predicates, defaults, narrowing and type
//! construction.

use super::*;
use super::super::Compiler;

impl Compiler {
    pub fn p3_pass3t_init(&mut self) {}

    // type mappings

    pub fn p3_canonical_type(&mut self, type_: CSEIndex) -> CSEIndex {
        match self.own.cons_tag(type_) {
            tc::SUBRANGE => { let r = self.own.under_type(self.own.sub_range_type(type_)); self.p3_canonical_type(r) }
            tc::RECORD => {
                if self.p3_bundling(type_) != 0 { let u = self.p3_unbundle(type_); self.p3_canonical_type(u) } else { type_ }
            }
            _ => type_,
        }
    }

    pub fn p3_target_type(&mut self, type_: CSEIndex) -> CSEIndex {
        match self.own.cons_tag(type_) {
            tc::SUBRANGE => { let r = self.own.under_type(self.own.sub_range_type(type_)); self.p3_target_type(r) }
            _ => type_,
        }
    }

    pub fn p3_unbundle(&mut self, record: RecordSEIndex) -> CSEIndex {
        let s = &self.own;
        s.under_type(s.id_type(s.ctx_se_list(s.rec_field_ctx(record))))
    }

    // type predicates

    pub fn p3_access_mode(&mut self, type_: CSEIndex) -> u32 {
        let n_type = self.own.normal_type(type_);
        match self.own.cons_tag(n_type) {
            tc::REF => {
                if self.own.ref_read_only(n_type) { lhs_mode::NONE }
                else if self.own.ref_counted(n_type) { lhs_mode::COUNTED }
                else { lhs_mode::UNCOUNTED }
            }
            tc::ARRAYDESC => if self.own.ad_read_only(n_type) { lhs_mode::NONE } else { lhs_mode::UNCOUNTED },
            tc::RELATIVE => { let o = self.own.under_type(self.own.rel_offset_type(n_type)); self.p3_access_mode(o) }
            _ => lhs_mode::NONE,
        }
    }

    pub fn p3_assignable_type(&mut self, type_: CSEIndex, safe: bool) -> bool {
        match self.own.cons_tag(type_) {
            tc::MODE | tc::DEFINITION | tc::ANY | tc::NIL | tc::SEQUENCE => false,
            tc::RECORD => self.own.rec_assignable(type_) && (!safe || !self.own.rec_variant(type_)),
            tc::ARRAY => { let c = self.own.under_type(self.own.arr_component_type(type_)); self.p3_assignable_type(c, safe) }
            tc::TRANSFER => self.own.xfer_mode_of(type_) != xm::PORT,
            tc::OPAQUE => self.own.opq_length_known(type_),
            _ => true,
        }
    }

    pub fn p3_bundling(&mut self, type_: CSEIndex) -> u32 {
        let mut type_ = type_;
        let mut n_levels = 0;
        loop {
            if type_ == SE_NULL { break }
            let next;
            match self.own.cons_tag(type_) {
                tc::RECORD => {
                    if !self.own.rec_unifield(type_) { break }
                    let ctx = self.own.rec_field_ctx(type_);
                    if self.own.ctx_tag(ctx) == ctx_tag::INCLUDED {
                        if self.own.rec_private_fields(type_) && !self.own.md_shared(self.own.ctx_module(ctx)) { break }
                        if !self.own.ctx_complete(ctx) { self.p3_complete_record(type_, closure::UNIT) }
                        if !self.own.ctx_complete(ctx) { break }
                    }
                    if self.own.ctx_entries(ctx) != 1 || self.own.rec_variant(type_) { break }
                    n_levels += 1;
                    next = self.p3_unbundle(type_);
                }
                _ => break,
            }
            type_ = next;
        }
        n_levels
    }

    pub fn p3_identified_type(&mut self, type_: CSEIndex) -> bool {
        match self.own.cons_tag(type_) {
            tc::MODE | tc::DEFINITION | tc::ANY | tc::NIL | tc::UNION | tc::SEQUENCE => false,
            tc::RECORD => {
                if self.own.rec_variant(type_) && !self.own.rec_comparable(type_) {
                    // force copying now
                    let u = self.p3_variant_union_type(type_);
                    !matches!(self.own.cons_tag(u), tc::SEQUENCE)
                } else { true }
            }
            tc::OPAQUE => self.own.opq_length_known(type_),
            _ => true,
        }
    }

    pub fn p3_index_type(&mut self, type_: SEIndex) -> bool {
        let sei = self.own.under_type(type_);
        match self.own.cons_tag(sei) {
            tc::BASIC => self.own.basic_ordered(sei),
            tc::ENUMERATED => self.own.enum_ordered(sei),
            tc::SUBRANGE => { let r = self.own.sub_range_type(sei); self.p3_index_type(r) }
            tc::LONG => { let r = self.own.long_range_type(sei); self.p3_index_type(r) }
            _ => false,
        }
    }

    pub fn p3_newable_type(&mut self, type_: SEIndex) -> bool {
        let sei = self.own.under_type(type_);
        match self.own.cons_tag(sei) {
            tc::MODE | tc::ANY | tc::NIL => false,
            tc::OPAQUE => self.own.opq_length_known(sei),
            _ => true,
        }
    }

    pub fn p3_nullable_type(&mut self, type_: SEIndex) -> bool {
        let sei = self.own.normal_type(self.own.under_type(type_));
        matches!(self.own.cons_tag(sei), tc::REF | tc::TRANSFER | tc::ARRAYDESC | tc::ZONE)
    }

    pub fn p3_ordered_type(&mut self, type_: SEIndex) -> bool {
        let sei = self.own.under_type(type_);
        match self.own.cons_tag(sei) {
            tc::BASIC => self.own.basic_ordered(sei),
            tc::ENUMERATED => self.own.enum_ordered(sei),
            tc::REF => self.own.ref_ordered(sei),
            tc::RELATIVE => { let o = self.own.rel_offset_type(sei); self.p3_ordered_type(o) }
            tc::SUBRANGE => { let r = self.own.sub_range_type(sei); self.p3_ordered_type(r) }
            tc::LONG | tc::REAL => { let r = self.own.long_range_type(sei); self.p3_ordered_type(r) }
            _ => false,
        }
    }

    fn p3t_discrim_id(&self, sei: ISEIndex) -> bool {
        self.own.ctx_level(self.own.id_ctx(sei)) == LZ && self.own.type_link(sei) != SE_NULL
    }

    // defaults

    pub fn p3_default(&mut self, type_: SEIndex) -> u32 {
        let mut form = default_form::NONE;
        let mut s = type_;
        loop {
            let next;
            if !self.own.se_is_cons(s) {
                let sei = s;
                if self.own.id_extended(sei) {
                    let t = self.own.find_extension(sei).1;
                    self.scan_list(t, &mut |c, t| {
                        // TestOption
                        if c.own.op_name(t) == nn::VOID { if form == default_form::NONE { form = default_form::VOID } }
                        else { form = default_form::NON_VOID }
                    });
                    break;
                }
                next = self.own.id_info(sei);
            } else {
                match self.own.cons_tag(s) {
                    tc::REF => { if self.own.ref_counted(s) { form = default_form::NON_VOID } break }
                    tc::ARRAY => next = self.own.arr_component_type(s),
                    tc::RECORD => { if self.own.rec_default(s) { form = default_form::NON_VOID } break }
                    tc::TRANSFER => { form = default_form::NON_VOID; break }
                    tc::LONG => next = self.own.long_range_type(s),
                    tc::ZONE => { if self.own.zone_counted(s) { form = default_form::NON_VOID } break }
                    _ => break,
                }
            }
            s = next;
        }
        form
    }

    #[allow(unused_assignments)]
    pub fn p3_default_init(&mut self, type_: SEIndex) -> Link {
        enum Exit { None, Copy, Eval }
        let mut sub_type = self.own.under_type(type_);
        let mut record_tail = TREE_NULL;
        let mut tag_id = ISE_NULL;
        let mut v = TREE_NULL;
        let mut s = type_;
        let exit = loop {
            let next;
            if !self.own.se_is_cons(s) {
                let sei = s;
                if self.own.id_extended(sei) && record_tail == TREE_NULL {
                    let t = self.own.find_extension(sei).1;
                    self.scan_list(t, &mut |c, t| {
                        // CopyNonVoid
                        if c.own.op_name(t) != nn::VOID && v == TREE_NULL { v = c.p3_copy_tree(t) }
                    });
                    break Exit::Copy;
                } else if self.p3t_discrim_id(sei) && tag_id == ISE_NULL { tag_id = sei }
                next = self.own.id_info(sei);
            } else {
                match self.own.cons_tag(s) {
                    tc::REF => {
                        if self.own.ref_counted(s) { self.own.push_tree(TREE_NULL); self.own.push_node(nn::NIL, 1); break Exit::Eval }
                        else { break Exit::None }
                    }
                    tc::ARRAY => {
                        let c = self.own.arr_component_type(s);
                        if self.p3_default(c) == default_form::NON_VOID {
                            self.own.push_tree(TREE_NULL); self.own.push_node(nn::ALL, 1); break Exit::Eval
                        } else { break Exit::None }
                    }
                    tc::RECORD => {
                        if self.own.rec_default(s) || record_tail != TREE_NULL {
                            self.p3_complete_record(s, closure::UNIT);
                            let n = self.own.visible_ctx_entries(self.own.rec_field_ctx(s));
                            for i in 1..=n { self.own.push_tree(if i != n { TREE_NULL } else { record_tail }) }
                            self.own.push_proper_list(n as i32); record_tail = TREE_NULL;
                            if tag_id == ISE_NULL { self.own.push_tree(TREE_NULL); self.own.push_node(nn::APPLY, -2); break Exit::Eval }
                            else {
                                self.own.push_se(tag_id); tag_id = ISE_NULL;
                                self.own.push_node(nn::APPLY, -2); record_tail = self.own.pop_tree();
                                next = self.own.type_link(s); sub_type = self.own.under_type(next);
                            }
                        } else { break Exit::None }
                    }
                    tc::TRANSFER => { self.own.push_tree(TREE_NULL); self.own.push_node(nn::NIL, 1); break Exit::Eval }
                    tc::ZONE => {
                        if self.own.zone_counted(s) { self.own.push_tree(TREE_NULL); self.own.push_node(nn::NIL, 1); break Exit::Eval }
                        else { break Exit::None }
                    }
                    tc::LONG => next = self.own.long_range_type(s),
                    _ => break Exit::None,
                }
            }
            s = next;
        };
        match exit {
            Exit::None => { v = TREE_NULL; self.p3.phrase_np = np_use::NONE; self.p3_r_push(sub_type, VOID_ATTR) }
            Exit::Copy => { let a = if v == TREE_NULL { VOID_ATTR } else { self.p3_update_tree_attr(v) }; self.p3_r_push(sub_type, a) }
            Exit::Eval => { let t = self.p3_target_type(sub_type); let e = self.own.pop_tree(); v = self.p3_initialization(t, e) }
        }
        v
    }

    pub fn p3_voidable(&mut self, type_: SEIndex) -> bool {
        let mut s = type_;
        loop {
            let next;
            if !self.own.se_is_cons(s) {
                let sei = s;
                if self.own.id_extended(sei) { let t = self.own.find_extension(sei).1; return self.p3_void_item(t) }
                next = self.own.id_info(sei);
            } else {
                match self.own.cons_tag(s) {
                    tc::REF => return !self.own.ref_counted(s),
                    tc::ARRAY => next = self.own.arr_component_type(s),
                    tc::RECORD => return self.own.rec_voidable(s),
                    tc::UNION => return self.own.union_voidable(s),
                    tc::LONG => next = self.own.long_range_type(s),
                    tc::ZONE => return !self.own.zone_counted(s),
                    _ => return true,
                }
            }
            s = next;
        }
    }

    pub fn p3_void_item(&mut self, t: Link) -> bool {
        let mut void = false;
        self.scan_list(t, &mut |c, t| { if c.own.op_name(t) == nn::VOID { void = true } });
        void
    }

    // discrimination operations

    pub fn p3_narrowing(&mut self, type_: CSEIndex, target: CSEIndex) -> NarrowOp {
        let mut op = NarrowOp::default();
        let mut type_l = target;
        let mut type_r = type_;
        let (mut next_l, mut next_r): (SEIndex, SEIndex) = (SE_NULL, SE_NULL);
        if !self.types_equivalent(th(type_), th(target)) {
            loop {
                let tag_l = self.own.cons_tag(type_l);
                match self.own.cons_tag(type_r) {
                    tc::ANY => match tag_l {
                        tc::ANY => break,
                        tc::OPAQUE => {
                            op.rt_test = true;
                            if type_l != self.data.type_atom_record { op.un_impl = true }
                            break
                        }
                        _ => {
                            op.rt_test = true;
                            if !self.p3t_discriminated(type_l) { break }
                            next_l = type_l; next_r = self.own.type_root(type_l);
                        }
                    },
                    tc::RECORD => match tag_l {
                        tc::RECORD => {
                            if self.types_equivalent(th(type_l), th(type_r)) { break }
                            if self.own.rec_linked(type_l) {
                                let link_type = self.own.rec_link_type(type_l);
                                let u_type = self.p3_variant_union_type(link_type);
                                if self.own.cons_tag(u_type) == tc::UNION {
                                    if self.own.union_controlled(u_type) { op.tag_test = true } else { op.computed = true }
                                } else { op.error = true }
                                next_l = link_type; next_r = type_r;
                            } else { op.error = true }
                        }
                        _ => op.error = true,
                    },
                    tc::REF => match tag_l {
                        tc::REF => {
                            if op.indirect || self.own.ref_counted(type_l) != self.own.ref_counted(type_r)
                                || (self.own.ref_read_only(type_r) && !self.own.ref_read_only(type_l)) { op.error = true }
                            op.indirect = true;
                            next_l = self.own.ref_type(type_l); next_r = self.own.ref_type(type_r);
                        }
                        _ => op.error = true,
                    },
                    tc::TRANSFER => match tag_l {
                        tc::TRANSFER => {
                            let (s, l, r) = (&self.own, type_l, type_r);
                            if op.indirect || s.xfer_mode_of(l) != s.xfer_mode_of(r) || s.xfer_safe(l) != s.xfer_safe(r) { op.error = true }
                            match s.xfer_mode_of(l) { xm::PROC | xm::SIGNAL | xm::ERROR => {} _ => op.error = true }
                            if s.type_form(s.xfer_type_in(l)) == tc::ANY || s.type_form(s.xfer_type_out(l)) == tc::ANY {
                                op.error = true; // for now
                            }
                            let (l_in, l_out, r_in, r_out) = (s.xfer_type_in(l), s.xfer_type_out(l), s.xfer_type_in(r), s.xfer_type_out(r));
                            if s.type_form(r_in) == tc::ANY { op.rt_test = true }
                            else if !self.types_equivalent(th(l_in), th(r_in)) { op.error = true }
                            if self.own.type_form(r_out) == tc::ANY { op.rt_test = true }
                            else if !self.types_equivalent(th(l_out), th(r_out)) { op.error = true }
                            break
                        }
                        _ => op.error = true,
                    },
                    tc::LONG => match tag_l {
                        tc::LONG => { next_l = self.own.long_range_type(type_l); next_r = self.own.long_range_type(type_r) }
                        _ => op.error = true,
                    },
                    _ => {
                        if self.types_equivalent(th(type_l), th(type_r)) { break }
                        op.error = true;
                    }
                }
                if op.error { break }
                type_l = self.own.under_type(next_l); type_r = self.own.under_type(next_r);
            }
        }
        op
    }

    fn p3t_discriminated(&self, type_: CSEIndex) -> bool {
        self.own.type_link(type_) != SE_NULL // check that at tag exists?
    }

    pub fn p3_marked_type(&mut self, type_: CSEIndex) -> CSEIndex {
        let sub_type = self.own.normal_type(type_);
        match self.own.cons_tag(sub_type) {
            tc::REF => self.own.under_type(self.own.type_root(self.own.ref_type(sub_type))),
            tc::TRANSFER => sub_type,
            _ => TYPE_ANY,
        }
    }

    // type construction

    pub fn p3_make_long_type(&mut self, r_type: SEIndex, hint: CSEIndex) -> CSEIndex {
        let sub_type = self.own.under_type(r_type);
        if self.own.cons_tag(hint) == tc::LONG {
            let r = self.own.under_type(self.own.long_range_type(hint));
            if self.p3_target_type(r) == self.p3_target_type(sub_type) { return hint }
        }
        let type_;
        match self.own.cons_tag(sub_type) {
            tc::RELATIVE => {
                let (o, r) = (self.own.under_type(self.own.rel_offset_type(sub_type)), self.own.under_type(self.own.rel_result_type(sub_type)));
                let o_type = self.p3_make_long_type(o, r);
                let base = self.own.rel_base_type(sub_type);
                type_ = self.own.make_non_ctx_se(SIZE_RELATIVE);
                self.own.set_se_mark3(type_, true); self.own.set_se_mark4(type_, true);
                self.own.set_cons_tag(type_, tc::RELATIVE);
                self.own.set_rel_base_type(type_, base);
                self.own.set_rel_offset_type(type_, o_type);
                self.own.set_rel_result_type(type_, o_type);
            }
            _ => {
                type_ = self.own.make_non_ctx_se(SIZE_LONG);
                self.own.set_se_mark3(type_, true); self.own.set_se_mark4(type_, true);
                self.own.set_cons_tag(type_, tc::LONG);
                self.own.set_long_range_type(type_, r_type);
            }
        }
        type_
    }

    pub fn p3_make_ref_type(&mut self, c_type: SEIndex, hint: CSEIndex, read_only: bool, counted: bool, var: bool) -> CSEIndex {
        let s = &self.own;
        if s.cons_tag(hint) == tc::REF && !s.ref_ordered(hint)
            && s.ref_read_only(hint) == read_only && s.ref_counted(hint) == counted && s.ref_var(hint) == var
            && s.under_type(s.ref_type(hint)) == s.under_type(c_type) { return hint }
        let type_ = self.own.make_non_ctx_se(SIZE_REF);
        let s = &mut self.own;
        s.set_se_mark3(type_, true); s.set_se_mark4(type_, true);
        s.set_cons_tag(type_, tc::REF);
        s.set_ref_counted(type_, counted);
        s.set_ref_var(type_, var);
        s.set_ref_read_only(type_, read_only);
        s.set_ref_ordered(type_, false); s.set_ref_list(type_, false); s.set_ref_basing(type_, false);
        s.set_ref_type(type_, c_type);
        type_
    }
}
