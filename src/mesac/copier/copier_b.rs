//! SymbolCopierB: copying the extensions (inline bodies, default values,
//! constant values) of included symbols.

use super::super::alloc::BODY;
use super::super::symtab::*;
use super::super::{Compiler, H};

/// TreeOps.EncodeCard[LAST[CARDINAL]].
const LAST_CARDINAL: u32 = 0xFFFF;

impl Compiler {
    pub fn copier_copy_extension(&mut self, sei: ISEIndex, i_sei: ISEIndex, mdi: MDIndex) {
        let ih = self.copier.i_handle.expect("Copier: no included table open");
        let save_current_body = self.own.current_body;
        self.own.current_body = BT_NULL;
        let (i_type, i_tree) = self.st(ih).find_extension(i_sei);
        // IF iType = form THEN SIGNAL CopyingInline[]: Pass3 resumes it
        if let L::Subtree(index) = i_tree.kind() {
            if self.st(ih).tn_name(index) == nn::BODY { self.own.current_body = self.own.id_info(sei) }
        }
        let tree = self.scb_input_tree(i_tree, mdi);
        self.own.enter_extension(sei, i_type, tree);
        self.own.current_body = save_current_body;
    }

    fn scb_ih(&self) -> H { self.copier.i_handle.expect("Copier: no included table open") }

    /// InputExtension.InputTree.
    fn scb_input_tree(&mut self, t: Link, mdi: MDIndex) -> Link {
        let ih = self.scb_ih();
        match t.kind() {
            L::Hash(index) => Link::hash(self.copier_map_hti(index)),
            L::Symbol(index) => Link::symbol(self.copier_copy_included_symbol(index, mdi)),
            L::Lit(_) | L::Str(_) => self.scb_input_literal(t),
            L::Subtree(i_node) => {
                let v = match self.st(ih).tn_name(i_node) {
                    nn::BLOCK | nn::DITEM => self.scb_input_block(i_node, mdi),
                    nn::CATCH => self.scb_input_catch(i_node, mdi),
                    nn::FORSEQ..=nn::DOWNTHRU => self.scb_input_block(i_node, mdi),
                    nn::OPENX => {
                        let s = self.st(ih).son(i_node, 1);
                        self.copy_tree(ih, s, &mut |c, t| c.scb_input_tree(t, mdi))
                    }
                    _ => self.copy_tree(ih, t, &mut |c, t| c.scb_input_tree(t, mdi)),
                };
                if let L::Subtree(node) = v.kind() {
                    let name = self.own.tn_name(node);
                    match name {
                        nn::BODY => { let b = self.own.current_body; self.own.set_tn_info(node, b) }
                        nn::BLOCK | nn::DITEM => self.scb_exit_block(node),
                        nn::BASIC_TC..=nn::DISCRIM_TC | nn::CDOT | nn::APPLY..=nn::TYPECODE | nn::EXLIST => {
                            let i_info = self.st(ih).tn_info(i_node);
                            let s = self.copier_copy_included_symbol(i_info, mdi);
                            self.own.set_tn_info(node, s);
                            match name {
                                nn::CONSTRUCT | nn::EXLIST => {
                                    let r = self.own.tn_info(node);
                                    self.copier_complete_record(r, mdi, true, closure::UNIT);
                                }
                                nn::DOLLAR => self.scb_update_dollar(node),
                                nn::UNION => match self.own.son(node, 1).kind() {
                                    L::Symbol(index) => {
                                        let r = self.own.under_type(index);
                                        self.copier_complete_record(r, mdi, false, closure::UNIT);
                                    }
                                    _ => panic!("Copier.InputTree: union"),
                                },
                                nn::APPLY => {
                                    let u = self.own.under_type(self.own.tn_info(node));
                                    self.copier_fill_union(u, mdi);
                                }
                                nn::BINDX => self.scb_fill_binding(node, mdi),
                                _ => {}
                            }
                        }
                        nn::FORSEQ..=nn::DOWNTHRU => {}
                        // safen: covered by IN [apply..typecode] above, as in Mesa
                        nn::DO => {
                            let s1 = self.own.son(node, 1);
                            if (nn::FORSEQ..=nn::DOWNTHRU).contains(&self.own.op_name(s1)) {
                                let n = self.own.get_node(s1);
                                self.scb_exit_block(n);
                            }
                            self.own.set_tn_info(node, LAST_CARDINAL);
                        }
                        nn::BIND => self.scb_fill_binding(node, mdi),
                        nn::CATCH => {
                            let s1 = self.own.son(node, 1);
                            self.scan_list(s1, &mut |c, t| c.scb_update_type(t, mdi));
                            self.scb_exit_block(node);
                        }
                        nn::ASSIGN..=nn::JOIN | nn::DECL | nn::TYPEDECL => self.own.set_tn_info(node, LAST_CARDINAL),
                        _ => {}
                    }
                }
                v
            }
        }
    }

    fn scb_update_dollar(&mut self, node: TreeIndex) {
        if let L::Subtree(index) = self.own.son(node, 1).kind() {
            let sei = self.own.tn_info(index);
            if self.own.se_is_cons(sei) && self.own.cons_tag(sei) == tc::RECORD && self.own.rec_argument(sei) {
                match self.own.son(node, 2).kind() {
                    L::Symbol(s) => {
                        let found = self.own.search_context(self.own.id_hash(s), self.own.rec_field_ctx(sei));
                        self.own.set_son(node, 2, Link::symbol(found));
                    }
                    _ => panic!("Copier.UpdateDollar"),
                }
            }
        }
    }

    fn scb_update_type(&mut self, t: Link, mdi: MDIndex) {
        if let L::Subtree(index) = t.kind() {
            let i = self.own.tn_info(index);
            let s = self.copier_copy_included_symbol(i, mdi);
            self.own.set_tn_info(index, s);
        }
    }

    fn scb_fill_binding(&mut self, node: TreeIndex, mdi: MDIndex) {
        match self.own.son(node, 1).kind() {
            L::Subtree(sub_node) => {
                let r_type = match self.own.son(sub_node, 2).kind() {
                    L::Symbol(index) => self.own.under_type(self.own.id_type(index)),
                    L::Subtree(index) => self.own.tn_info(index),
                    _ => panic!("Copier.FillBinding"),
                };
                self.copier_complete_record(r_type, mdi, false, closure::UNIT);
            }
            _ => panic!("Copier.FillBinding"),
        }
    }

    /// InputLiteral (LiteralOps.CopyLiteral); strings keep their index.
    fn scb_input_literal(&mut self, t: Link) -> Link {
        match t.kind() {
            L::Lit(index) => {
                let ih = self.scb_ih();
                let lti = if self.st(ih).lt_kind(index) == lit::SHORT {
                    let v = self.st(ih).lt_value(index) as u16;
                    self.own.lit_find(v)
                } else {
                    let words = self.st(ih).lit_words(index);
                    self.own.lit_find_multi_word(&words)
                };
                Link::lit(lti)
            }
            _ => t,
        }
    }

    fn scb_input_block(&mut self, i_node: TreeIndex, mdi: MDIndex) -> Link {
        let ih = self.scb_ih();
        let i_bti = self.st(ih).tn_info(i_node);
        let n = self.st(ih).tn_n_sons(i_node);
        let bti;
        if i_bti == BT_NULL { bti = BT_NULL }
        else {
            let i_ctx = self.st(ih).bb_local_ctx(i_bti);
            let ctx = self.copier_map_ctx(mdi, i_ctx);
            bti = self.own.a.words(BODY, SIZE_BODY_OTHER);
            let i_type = self.st(ih).bb_type(i_bti);
            let typ = self.copier_copy_included_symbol(i_type, mdi);
            let level = self.st(ih).bb_level(i_bti);
            let o = &mut self.own;
            o.zero(BODY, bti, SIZE_BODY_OTHER);
            o.set_bb_first_son(bti, BT_NULL);
            o.set_bb_type(bti, typ);
            o.set_bb_local_ctx(bti, ctx);
            o.set_bb_level(bti, level);
            o.set_bb_source_index(bti, LAST_CARDINAL);
            o.set_bb_kind(bti, body::OTHER);
            let parent = o.current_body;
            o.link_bti(bti, parent);
            o.current_body = bti;
        }
        for i in 1..=n {
            let s = self.st(ih).son(i_node, i);
            let v = self.scb_input_tree(s, mdi);
            self.own.push_tree(v);
        }
        let (name, a1, a2, a3) = { let st = self.st(ih); (st.tn_name(i_node), st.tn_attr1(i_node), st.tn_attr2(i_node), st.tn_attr3(i_node)) };
        self.own.push_node(name, n as i32);
        self.own.set_attr(1, a1);
        self.own.set_attr(2, a2);
        self.own.set_attr(3, a3);
        self.own.set_info(bti);
        let v = self.own.pop_tree();
        if bti != BT_NULL {
            let node = self.own.get_node(v);
            self.own.set_bb_info_mark(bti, body::INTERNAL);
            self.own.set_bb_body_tree(bti, node);
            self.own.set_bb_thread(bti, 0);
        }
        v
    }

    fn scb_input_catch(&mut self, i_node: TreeIndex, mdi: MDIndex) -> Link {
        let ih = self.scb_ih();
        let i_bti = self.st(ih).tn_info(i_node);
        let bti;
        if i_bti == CBT_NULL { bti = CBT_NULL }
        else {
            let id = self.st(ih).bb_id(i_bti);
            let sei = self.copier_copy_included_symbol(id, mdi);
            bti = self.copier_copy_included_body(i_bti, sei, mdi);
            let parent = self.own.current_body;
            self.own.link_bti(bti, parent);
            self.own.current_body = bti;
        }
        let s1 = self.st(ih).son(i_node, 1);
        let v1 = self.scb_input_tree(s1, mdi);
        self.own.push_tree(v1);
        let s2 = self.st(ih).son(i_node, 2);
        let v2 = self.scb_input_tree(s2, mdi);
        self.own.push_tree(v2);
        self.own.push_node(nn::CATCH, 2);
        self.own.set_info(bti);
        let v = self.own.pop_tree();
        if bti != BT_NULL {
            let node = self.own.get_node(v);
            // frameSize: left as copied (a void field of the constructor)
            self.own.set_bb_info_mark(bti, body::INTERNAL);
            self.own.set_bb_body_tree(bti, node);
            self.own.set_bb_thread(bti, 0);
        }
        v
    }

    fn scb_exit_block(&mut self, node: TreeIndex) {
        let info = self.own.tn_info(node);
        if info != BT_NULL { self.own.current_body = self.own.parent_bti(info) }
    }
}
