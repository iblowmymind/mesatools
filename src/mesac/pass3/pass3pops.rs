//! Pass3POps: reference count adjustment and association lists for Pass3P.

use super::*;
use super::super::Compiler;

impl Compiler {
    pub fn p3_init_pass3_pops(&mut self) {
        // syms <- h: the tables are self.own
    }

    // aStack: self.p3.a_stack, the current association list last

    // reference count adjustment

    pub fn p3_counted_sei(&mut self, sei: ISEIndex) -> bool {
        let ctx = self.own.id_ctx(sei);
        !self.own.id_constant(sei) && self.own.ctx_level(ctx) != LZ && self.own.ctx_tag(ctx) != ctx_tag::INCLUDED
    }

    /// modified BumpCount (Pass3I)
    pub fn p3_incr_count(&mut self, sei: ISEIndex) {
        if self.own.id_type(sei) != TYPE_TYPE && (!self.own.se_mark4(sei) || self.p3_counted_sei(sei)) {
            let n = self.own.id_info(sei);
            self.own.set_id_info(sei, (n + 1) & 0xFFFF);
        }
    }

    pub fn p3_decr_count(&mut self, sei: ISEIndex) {
        if self.own.id_type(sei) != TYPE_TYPE && (!self.own.se_mark4(sei) || self.p3_counted_sei(sei)) {
            let n = self.own.id_info(sei);
            if n != 0 { self.own.set_id_info(sei, n - 1) }
        }
    }

    pub fn p3_adjust_for_name(&mut self, t: Link) {
        match t.kind() {
            L::Symbol(index) => self.p3_decr_count(index),
            L::Subtree(node) => {
                if self.own.tn_name(node) == nn::THREAD {
                    let s1 = self.own.son(node, 1);
                    self.p3_adjust_for_name(s1)
                } else { self.scan_sons(t, &mut |c, t| c.p3_adjust_for_name(t)) }
            }
            _ => {}
        }
    }

    pub fn p3_set_ctx_counts(&mut self, ctx: CTXIndex, n_refs: u32) {
        let mut sei = self.own.first_ctx_se(ctx);
        while sei != ISE_NULL {
            if !self.own.id_constant(sei) { self.own.set_id_info(sei, n_refs) }
            sei = self.own.next_se(sei);
        }
    }

    pub fn p3_compute_arg_counts(&mut self, type_: CSEIndex, body: Link) {
        let (type_in, type_out) = self.own.transfer_types(type_);
        let arg_ctx = self.p3_field_ctx(type_in);
        let result_ctx = self.p3_field_ctx(type_out);
        if arg_ctx != CTX_NULL || result_ctx != CTX_NULL {
            self.p3_set_ctx_counts(arg_ctx, 1);
            self.p3_set_ctx_counts(result_ctx, 0);
            self.p3pops_update_count(body, arg_ctx, result_ctx);
        }
    }

    /// ComputeArgCounts' ScanSons[body, UpdateCount].
    fn p3pops_update_count(&mut self, t: Link, arg_ctx: CTXIndex, result_ctx: CTXIndex) {
        self.scan_sons(t, &mut |c, t| match t.kind() {
            L::Symbol(sei) => {
                let ctx = c.own.id_ctx(sei);
                if ctx == CTX_NULL {}
                else if ctx == arg_ctx || ctx == result_ctx {
                    let n = c.own.id_info(sei);
                    c.own.set_id_info(sei, (n + 1) & 0xFFFF);
                }
            }
            L::Subtree(_) => c.p3pops_update_count(t, arg_ctx, result_ctx),
            _ => {}
        });
    }

    pub fn p3_field_ctx(&mut self, r_sei: RecordSEIndex) -> CTXIndex {
        if r_sei == RECORD_SE_NULL { CTX_NULL } else { self.own.rec_field_ctx(r_sei) }
    }

    // association lists

    pub fn p3_push_a_list(&mut self, a_link: ANode) { self.p3.a_stack.push(a_link) }

    pub fn p3_pop_a_list(&mut self) -> ANode {
        self.p3.a_stack.pop().expect("PopAList: empty association stack")
    }

    pub fn p3_expand_sei(&mut self, sei: ISEIndex) -> Link {
        let ctx = self.own.id_ctx(sei);
        let found = self.p3.a_stack.iter().rev()
            .filter(|a| a.ctx == ctx)
            .find_map(|a| a.map.iter().find(|item| item.id == sei).map(|item| item.val));
        match found {
            Some(val) => {
                let save_copying = self.p3.copying;
                self.p3.copying = true;
                let v = self.p3_expand_tree(val);
                self.p3.copying = save_copying;
                v
            }
            None => {
                if self.p3.copying { self.p3_incr_count(sei) }
                Link::symbol(sei)
            }
        }
    }
}
