//! Unit tests for pass 3 on hand-built symbol tables and trees.

use super::*;
use super::super::alloc::{self, CODE, TREE};
use super::super::{Compiler, Options};

/// A compiler with fresh tables (the fixed entries, typeANY at 2) and the
/// pass 3 stacks set up as P3Unit sets them up.
fn fresh() -> Compiler {
    let mut c = Compiler::new(Vec::new(), Options::default());
    c.own.a.chunkify(TREE);
    c.own.a.chunkify(CODE);
    c.own.create();
    let any = c.own.make_non_ctx_se(SIZE_ANY);
    assert_eq!(any, TYPE_ANY);
    c.own.set_cons_tag(any, tc::ANY);
    c.p3_pass3xb_init();
    c.p3_pass3i_init();
    c
}

fn basic_type(c: &mut Compiler, code: u32) -> CSEIndex {
    let t = c.own.make_non_ctx_se(SIZE_BASIC);
    c.own.set_cons_tag(t, tc::BASIC);
    c.own.set_basic_code(t, code);
    c.own.set_basic_length(t, 16);
    t
}

/// A simple context at `level` with `names.len()` ids of type `type_`.
fn ctx_with_ids(c: &mut Compiler, level: u32, names: &[&[u8]], type_: SEIndex) -> (CTXIndex, Vec<ISEIndex>) {
    let ctx = c.own.new_ctx(level);
    let chain = c.own.make_se_chain(ctx, names.len() as u32, false);
    c.own.set_ctx_se_list(ctx, chain);
    let mut ids = Vec::new();
    let mut sei = chain;
    for name in names {
        let h = c.own.enter_string(name);
        c.own.set_id_hash(sei, h);
        c.own.set_id_type(sei, type_);
        ids.push(sei);
        sei = c.own.next_se(sei);
    }
    (ctx, ids)
}

fn record_type(c: &mut Compiler, ctx: CTXIndex) -> RecordSEIndex {
    let r = c.own.make_non_ctx_se(SIZE_RECORD_NOT_LINKED);
    c.own.set_cons_tag(r, tc::RECORD);
    c.own.set_rec_field_ctx(r, ctx);
    r
}

// ---------------------------------------------------------------- P3

#[test]
fn np_maps() {
    use np_use::*;
    for a in [NONE, REF, SET, REFSET, UNSAFE] {
        // none is the identity, unsafe absorbs
        assert_eq!(merge_np(NONE, a), a);
        assert_eq!(sequence_np(NONE, a), a);
        assert_eq!(bound_np(a, NONE), a);
        assert_eq!(sequence_np(UNSAFE, a), UNSAFE);
        assert_eq!(bound_np(a, UNSAFE), UNSAFE);
    }
    assert_eq!(sequence_np(REF, SET), REFSET);
    assert_eq!(sequence_np(SET, REF), UNSAFE);
    assert_eq!(merge_np(REF, SET), UNSAFE);
    assert_eq!(bound_np(SET, REFSET), REFSET);
    assert_eq!(bound_np(REF, SET), UNSAFE);
    assert_eq!([NONE, REF, SET, REFSET, UNSAFE].map(set_np), [SET, REFSET, SET, REFSET, UNSAFE]);
}

#[test]
fn attr_and() {
    assert_eq!(and(FULL_ATTR, VOID_ATTR), VOID_ATTR);
    assert_eq!(and(FULL_ATTR, EMPTY_ATTR), EMPTY_ATTR);
    assert_eq!(and(FULL_ATTR, FULL_ATTR), FULL_ATTR);
}

#[test]
fn insert_catch_label_handlers() {
    let mut c = fresh();
    // Body's ENABLE: logs and resumes
    c.p3.insert_catch_label.push(CatchLabelHandler::LogResume);
    c.p3_insert_catch_label(false, false);
    assert_eq!(c.data.n_errors, 1);
    c.p3.insert_catch_label.pop();

    // the statements' catch phrase: only an unseen label is an error
    c.p3.insert_catch_label.push(CatchLabelHandler::LogUnlessSeenResume);
    c.p3_insert_catch_label(true, false);
    assert_eq!(c.data.n_errors, 1);

    // CONTINUE inside a catch body inside a catch phrase: the phrase notes
    // the label and raises the signal again (seen) to the enclosing phrase
    c.p3.insert_catch_label.push(CatchLabelHandler::CatchPhrase { set_label: false, continued: false });
    c.p3.insert_catch_label.push(CatchLabelHandler::ResumeIfSeen);
    c.p3_insert_catch_label(false, true);
    assert_eq!(c.data.n_errors, 1);
    c.p3.insert_catch_label.pop();
    assert_eq!(c.p3.insert_catch_label.pop(), Some(CatchLabelHandler::CatchPhrase { set_label: true, continued: true }));

    // RETRY directly under the statements: an error
    c.p3_insert_catch_label(false, false);
    assert_eq!(c.data.n_errors, 2);
}

#[test]
#[should_panic(expected = "uncaught signal")]
fn insert_catch_label_uncaught() {
    let mut c = fresh();
    c.p3.insert_catch_label.push(CatchLabelHandler::ResumeIfSeen);
    c.p3_insert_catch_label(false, false);
}

#[test]
fn operand_stack() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    c.p3_r_push(b, FULL_ATTR);
    c.p3_r_push(TYPE_ANY, VOID_ATTR);
    assert_eq!((c.p3_r_type(), c.p3_r_attr()), (TYPE_ANY, VOID_ATTR));
    c.p3_r_pop();
    assert_eq!((c.p3_r_type(), c.p3_r_attr()), (b, FULL_ATTR));
    c.p3_r_pop();
    assert_eq!(c.p3.r_i, -1);
    // the stack grows past its initial length
    for _ in 0..40 { c.p3_r_push(b, EMPTY_ATTR) }
    assert_eq!(c.p3.r_i, 39);
}

#[test]
fn context_stack() {
    let mut c = fresh();
    let ctx1 = c.own.new_ctx(LG);
    let ctx2 = c.own.new_ctx(LL);
    c.p3_push_ctx(ctx1);
    c.p3_push_ctx(ctx2);
    assert_eq!(c.p3_top_ctx(), ctx2);
    c.p3_pop_ctx();
    assert_eq!(c.p3_top_ctx(), ctx1);
    c.p3_pop_ctx();
    assert_eq!(c.p3.ctx_index, -1);
}

#[test]
fn ref_stack_seal() {
    let mut c = fresh();
    c.p3_seal_ref_stack();
    c.p3_seal_ref_stack();
    c.p3_unseal_ref_stack();
    c.p3_unseal_ref_stack();
    assert_eq!(c.p3.ref_index, 0);
}

#[test]
fn make_ref_and_long_types() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    let r1 = c.p3_make_ref_type(b, TYPE_ANY, false, false, false);
    assert_eq!(c.own.cons_tag(r1), tc::REF);
    assert_eq!(c.own.ref_type(r1), b);
    // a matching hint is used again, a different one is not
    assert_eq!(c.p3_make_ref_type(b, r1, false, false, false), r1);
    let r2 = c.p3_make_ref_type(b, r1, true, false, false);
    assert_ne!(r2, r1);
    assert!(c.own.ref_read_only(r2));
    let l1 = c.p3_make_long_type(r1, TYPE_ANY);
    assert_eq!((c.own.cons_tag(l1), c.own.long_range_type(l1)), (tc::LONG, r1));
    assert_eq!(c.p3_make_long_type(r1, l1), l1);
}

// ---------------------------------------------------------------- Pass3POps

#[test]
fn reference_counts() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    let (_, ids) = ctx_with_ids(&mut c, LG, &[b"x", b"T"], b);
    let (x, t) = (ids[0], ids[1]);
    c.own.set_id_type(t, TYPE_TYPE);
    c.own.set_id_info(x, 0xFFFF);
    c.p3_incr_count(x);
    assert_eq!(c.own.id_info(x), 0);
    // DecrCount stops at 0
    c.p3_decr_count(x);
    assert_eq!(c.own.id_info(x), 0);
    c.own.set_id_info(x, 5);
    c.p3_decr_count(x);
    assert_eq!(c.own.id_info(x), 4);
    // types are not counted
    c.own.set_id_info(t, 7);
    c.p3_incr_count(t);
    assert_eq!(c.own.id_info(t), 7);
    // BumpCount (Pass3I) as well
    c.own.set_id_info(x, 3);
    c.p3_bump_count(x);
    assert_eq!(c.own.id_info(x), 4);
}

#[test]
fn association_lists() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    let (ctx, ids) = ctx_with_ids(&mut c, LG, &[b"formal"], b);
    let (_, copies) = ctx_with_ids(&mut c, LG, &[b"copy", b"other"], b);
    let (formal, copy, other) = (ids[0], copies[0], copies[1]);
    c.p3_push_a_list(ANode { ctx, map: vec![AItem { id: formal, name: false, val: Link::symbol(copy) }] });
    // a mapped id expands (copying) to its value, which is counted
    c.own.set_id_info(copy, 0);
    assert_eq!(c.p3_expand_sei(formal), Link::symbol(copy));
    assert_eq!(c.own.id_info(copy), 1);
    assert!(!c.p3.copying);
    // an unmapped id is itself, counted only when copying
    c.own.set_id_info(other, 0);
    assert_eq!(c.p3_expand_sei(other), Link::symbol(other));
    assert_eq!(c.own.id_info(other), 0);
    c.p3.copying = true;
    assert_eq!(c.p3_expand_tree(Link::symbol(other)), Link::symbol(other));
    assert_eq!(c.own.id_info(other), 1);
    let a = c.p3_pop_a_list();
    assert_eq!((a.ctx, a.map.len()), (ctx, 1));
}

#[test]
#[should_panic(expected = "PopAList")]
fn pop_empty_association_stack() {
    let mut c = fresh();
    c.p3_pop_a_list();
}

// ---------------------------------------------------------------- Pass3P

#[test]
fn expand_tree_copies_and_rewrites() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    let (_, ids) = ctx_with_ids(&mut c, LG, &[b"a", b"b"], b);
    c.own.push_se(ids[0]);
    c.own.push_se(ids[1]);
    c.own.push_node(nn::PLUS, 2);
    let t = c.own.pop_tree();
    // in place
    c.p3.copying = false;
    assert_eq!(c.p3_expand_tree(t), t);
    // a copy, with the ids counted again
    c.p3.copying = true;
    let v = c.p3_expand_tree(t);
    assert_ne!(v, t);
    assert_eq!(c.own.op_name(v), nn::PLUS);
    assert_eq!(c.own.nth_son(v, 2), Link::symbol(ids[1]));
    assert_eq!((c.own.id_info(ids[0]), c.own.id_info(ids[1])), (1, 1));
    // a return at body nesting 0 becomes a result
    c.own.push_se(ids[0]);
    c.own.push_list(1);
    c.own.push_node(nn::RETURN, 1);
    let r = c.own.pop_tree();
    c.p3.body_nesting = 0;
    let v = c.p3_expand_tree(r);
    assert_eq!(c.own.op_name(v), nn::RESULT);
    // literals are left alone
    let l = Link::lit(c.own.lit_find(5));
    assert_eq!(c.p3_expand_tree(l), l);
}

// ---------------------------------------------------------------- Pass3S

#[test]
fn safety() {
    let mut c = fresh();
    c.own.push_tree(TREE_NULL);
    c.own.push_node(nn::BLOCK, 1);
    let t = c.own.pop_tree();
    let node = c.own.get_node(t);
    assert_eq!(c.p3_safety_attr(node), safety::NONE);
    c.own.set_tn_attr2(node, true);
    assert_eq!(c.p3_safety_attr(node), safety::ASSERTED);
    c.own.set_tn_attr1(node, true);
    assert_eq!(c.p3_safety_attr(node), safety::CHECKED);

    let (_, ids) = ctx_with_ids(&mut c, LZ, &[b"UNSPECIFIED"], TYPE_TYPE);
    c.data.id_any = ids[0];
    c.p3_set_safety(safety::CHECKED);
    assert_eq!(c.p3.safety, safety::CHECKED);
    assert_ne!(c.p3.checked_any, CSE_NULL);
    assert_eq!(c.own.id_info(ids[0]), c.p3.checked_any);
    c.p3_set_safety(safety::NONE);
    assert_eq!(c.own.id_info(ids[0]), TYPE_ANY);
}

#[test]
fn check_locals_and_arg_refs() {
    let mut c = fresh();
    let root = c.own.a.words(alloc::BODY, SIZE_BODY_OUTER);
    assert_eq!(root, ROOT_BTI);
    c.own.zero(alloc::BODY, root, SIZE_BODY_OUTER);
    c.own.set_bb_level(root, LL);
    c.data.body_index = root;
    let b = basic_type(&mut c, 1);
    let (_, local) = ctx_with_ids(&mut c, LL, &[b"l"], b);
    let (global_ctx, global) = ctx_with_ids(&mut c, LG, &[b"g", b"k"], b);
    c.own.set_id_constant(global[1], true);
    let lit = Link::lit(c.own.lit_find(1));
    for (items, expect) in [
        (vec![lit, Link::symbol(local[0]), Link::symbol(global[1])], true),
        (vec![Link::symbol(local[0]), Link::symbol(global[0])], false),
    ] {
        let n = items.len() as i32;
        for t in items { c.own.push_tree(t) }
        let list = c.own.make_list(n);
        assert_eq!(c.p3_check_locals(list), expect);
    }
    // BumpArgRefs counts writes
    let r = record_type(&mut c, global_ctx);
    c.p3_bump_arg_refs(r, true);
    assert_eq!((c.own.id_info(global[0]), c.own.id_info(global[1])), (1, 1));
}

// ---------------------------------------------------------------- Pass3M

#[test]
fn monitors_without_a_lock() {
    let mut c = fresh();
    c.p3.lock_node = 0;
    assert_eq!(c.p3_copy_lock(), TREE_NULL);
    c.own.push_tree(TREE_NULL);
    c.own.push_tree(TREE_NULL);
    c.own.push_node(nn::LOCK, 2);
    let t = c.own.pop_tree();
    c.p3.lock_node = c.own.get_node(t);
    assert_eq!(c.p3_find_lock_params(), (ISE_NULL, ISE_NULL));
}

#[test]
fn frames_and_bodies() {
    let mut c = fresh();
    let b = basic_type(&mut c, 1);
    let (ctx, _) = ctx_with_ids(&mut c, LL, &[b"v"], b);
    let xfer = c.own.make_non_ctx_se(SIZE_TRANSFER);
    c.own.set_cons_tag(xfer, tc::TRANSFER);
    c.own.set_xfer_mode_of(xfer, xm::PROC);
    // an Other body, then a callable one with the context
    let other = c.own.a.words(alloc::BODY, SIZE_BODY_OTHER);
    c.own.zero(alloc::BODY, other, SIZE_BODY_OTHER);
    c.own.set_bb_kind(other, body::OTHER);
    let callable = c.own.a.words(alloc::BODY, SIZE_BODY_OUTER);
    c.own.zero(alloc::BODY, callable, SIZE_BODY_OUTER);
    c.own.set_bb_kind(callable, body::CALLABLE);
    c.own.set_bb_local_ctx(callable, ctx);
    c.own.set_bb_io_type(callable, xfer);
    assert_eq!(c.p3_xfer_for_frame(ctx), xfer);
    let ctx2 = c.own.new_ctx(LL);
    assert_eq!(c.p3_xfer_for_frame(ctx2), CSE_NULL);

    // BodyForTree
    let (_, ids) = ctx_with_ids(&mut c, LG, &[b"P", b"Q"], xfer);
    let (p, q) = (ids[0], ids[1]);
    c.own.set_se_mark4(p, true);
    c.own.set_id_constant(p, true);
    c.own.set_id_info(p, callable);
    c.own.set_se_mark4(q, true);
    assert_eq!(c.p3_body_for_tree(Link::symbol(p)), callable);
    assert_eq!(c.p3_body_for_tree(Link::symbol(q)), CBT_NULL);
    c.own.push_hash(1);
    c.own.push_se(p);
    c.own.push_node(nn::DOT, 2);
    let dot = c.own.pop_tree();
    assert_eq!(c.p3_body_for_tree(dot), callable);
    assert_eq!(c.p3_body_for_tree(Link::hash(1)), CBT_NULL);
}

#[test]
fn text_rep() {
    let mut c = fresh();
    // a record type whose fields come from the module Rope
    let mdi = c.own.a.words(alloc::MD, SIZE_MD);
    c.own.zero(alloc::MD, mdi, SIZE_MD);
    let rope = c.own.enter_string(b"Rope");
    c.own.set_md_module_id(mdi, rope);
    let ctx = c.own.a.words(alloc::CTX, SIZE_CTX_INCLUDED);
    c.own.zero(alloc::CTX, ctx, SIZE_CTX_INCLUDED);
    c.own.set_ctx_tag(ctx, ctx_tag::INCLUDED);
    c.own.set_ctx_module(ctx, mdi);
    let r = record_type(&mut c, ctx);
    let (_, ids) = ctx_with_ids(&mut c, LZ, &[b"RopeRep", b"TextRep", b"Other"], TYPE_TYPE);
    for &id in &ids { c.own.set_id_info(id, r) }
    assert_eq!(c.p3_text_rep(ids[0]), text_form::ROPE);
    assert_eq!(c.p3_text_rep(ids[1]), text_form::ROPE_TEXT);
    assert_eq!(c.p3_text_rep(ids[2]), text_form::TEXT);
    assert_eq!(c.p3_text_rep(r), text_form::TEXT);
    // not from Rope
    let other = c.own.enter_string(b"Other");
    c.own.set_md_module_id(mdi, other);
    assert_eq!(c.p3_text_rep(ids[0]), text_form::TEXT);
}
