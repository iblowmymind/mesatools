//! Pass4Ops: literals and constant folding (Pass4Ops.mesa).

use super::super::alloc::LT;
use super::super::ieee;
use super::super::log::ec;
use super::super::symtab::*;
use super::super::Compiler;
use super::*;

/// Mode: TYPE = {ss, su, ls, lu, other}.
const SS: u32 = 0;
const SU: u32 = 1;
const LS: u32 = 2;
const LU: u32 = 3;
const OTHER: u32 = 4;

/// ModeMap: ARRAY Repr OF Mode.
const MODE_MAP: [u32; 16] = [SS, SS, SU, SS, LS, LS, LU, LS, OTHER, SS, SU, SS, OTHER, LS, LU, LS];

const MIN_SS: i16 = i16::MIN;
const MAX_SS: u32 = i16::MAX as u32;
const SIGN_WORD: u16 = 0xFFFF;
const MAX_SU: u16 = u16::MAX;
const MIN_LS: i32 = i32::MIN;
const MAX_LS: i32 = i32::MAX;
const MAX_LU: u32 = u32::MAX;

impl Compiler {
    // ---------------------------------------------------------------- literals

    pub fn p4_tree_literal(&mut self, t: Link) -> bool {
        match t.kind() {
            L::Lit(_) => true,
            L::Subtree(index) => match self.own.tn_name(index) {
                nn::CAST => self.p4_tree_literal(self.own.son(index, 1)),
                _ => false,
            },
            _ => false,
        }
    }

    pub fn p4_tree_literal_value(&mut self, t: Link) -> u32 {
        match t.kind() {
            L::Lit(index) => return self.own.lit_value(index) as u32,
            L::Subtree(node) => {
                if self.own.tn_name(node) == nn::CAST {
                    return self.p4_tree_literal_value(self.own.son(node, 1));
                }
            }
            _ => {}
        }
        panic!("Pass4Ops.TreeLiteralValue: {t:?}")
    }

    pub fn p4_make_tree_literal(&mut self, val: u32) -> Link { Link::lit(self.own.lit_find(val as u16)) }

    pub fn p4_structured_literal(&mut self, t: Link) -> bool {
        match t.kind() {
            L::Lit(_) => true,
            L::Subtree(index) => match self.own.tn_name(index) {
                nn::MWCONST => true,
                nn::CAST => self.p4_structured_literal(self.own.son(index, 1)),
                _ => false,
            },
            _ => false,
        }
    }

    /// TreeLiteralDesc: the LitDescriptor [offset, length] of a word or
    /// multi-word literal (as LiteralOps.DescriptorValue gives it).
    pub fn p4_tree_literal_desc(&mut self, t: Link) -> (u32, u32) {
        match t.kind() {
            L::Lit(index) => return self.own.lit_descriptor_value(index),
            L::Subtree(node) => {
                if matches!(self.own.tn_name(node), nn::MWCONST | nn::CAST) {
                    return self.p4_tree_literal_desc(self.own.son(node, 1));
                }
            }
            _ => {}
        }
        panic!("Pass4Ops.TreeLiteralDesc: {t:?}")
    }

    /// LongLiteralValue: a LONG (low word first in the literal).
    fn p4ops_long_literal_value(&mut self, t: Link) -> u32 {
        let (offset, length) = self.p4_tree_literal_desc(t);
        if length != 2 {
            panic!("Pass4Ops.LongLiteralValue: length {length}");
        }
        let w0 = self.own.word(LT, offset) as u32;
        let w1 = self.own.word(LT, offset + 1) as u32;
        w0 | (w1 << 16)
    }

    fn p4ops_make_long_literal(&mut self, val: u32, type_: CSEIndex) -> Link {
        let w = [val as u16, (val >> 16) as u16];
        let lti = self.own.lit_find_descriptor(&w);
        self.own.push_lit(lti);
        self.own.push_node(nn::MWCONST, 1);
        self.own.set_info(type_);
        self.own.pop_tree()
    }

    pub fn p4_literal_rep(&mut self, t: Link, rep: u32) -> u32 {
        if rep == repr::OTHER || rep == repr::NONE {
            rep
        } else if self.p4_tree_literal(t) {
            if self.p4_tree_literal_value(t) > 0o77777 {
                if rep == repr::BOTH { repr::UNSIGNED } else { rep }
            } else {
                repr::BOTH
            }
        } else if self.p4_structured_literal(t) {
            let (offset, length) = self.p4_tree_literal_desc(t);
            if length == 2 {
                if self.own.word(LT, offset + 1) > 0o77777 {
                    if rep == repr::BOTH { repr::UNSIGNED } else { rep }
                } else {
                    repr::BOTH
                }
            } else {
                repr::OTHER
            }
        } else {
            rep
        }
    }

    pub fn p4_int_to_real(&mut self, node: TreeIndex) -> Link {
        let v = self.p4ops_long_literal_value(self.own.son(node, 1)) as i32;
        let (r, signal) = ieee::pair_to_real(v, 0);
        if signal.is_some() {
            let val = Link::subtree(node);
            self.log_error_tree(ec::OVERFLOW, val);
            val
        } else {
            let val = self.p4ops_make_long_literal(r, self.own.tn_info(node));
            self.own.free_node(node);
            val
        }
    }

    pub fn p4_short_to_long(&mut self, node: TreeIndex, rep: u32) -> Link {
        let w0 = self.p4_tree_literal_value(self.own.son(node, 1)) as u16;
        let w1 = if common_rep(rep, repr::UNSIGNED) != repr::NONE || w0 as u32 <= MAX_SS { 0 } else { SIGN_WORD };
        let lti = self.own.lit_find_descriptor(&[w0, w1]);
        self.own.push_lit(lti);
        self.own.push_node(nn::MWCONST, 1);
        let info = self.own.tn_info(node);
        self.own.set_info(info);
        self.own.free_node(node);
        self.own.pop_tree()
    }

    pub fn p4_long_to_short(&mut self, node: TreeIndex, rep: u32) -> Link {
        let (offset, length) = self.p4_tree_literal_desc(self.own.son(node, 1));
        if length != 2 {
            panic!("Pass4Ops.LongToShort: length {length}");
        }
        let v = self.own.word(LT, offset);
        let w = self.own.word(LT, offset + 1);
        let overflow = if common_rep(rep, repr::UNSIGNED) != repr::NONE {
            w != 0
        } else {
            (v as u32 <= MAX_SS && w != 0) || (v as u32 > MAX_SS && w != SIGN_WORD)
        };
        if overflow {
            let val = Link::subtree(node);
            self.log_error_tree(ec::BOUNDS_FAULT, self.own.son(node, 1));
            return val;
        }
        let val = self.p4_make_tree_literal(v as u32);
        self.own.free_node(node);
        val
    }

    pub fn p4_zero_p(&mut self, t: Link) -> bool {
        if !self.p4_structured_literal(t) {
            return false;
        }
        let (offset, length) = self.p4_tree_literal_desc(t);
        let mut zero = true;
        for i in 0..length {
            zero = self.own.word(LT, offset + i) == 0;
            if !zero {
                break;
            }
        }
        zero
    }

    // ---------------------------------------------------------------- dispatch

    pub fn p4_fold_expr(&mut self, node: TreeIndex, rep: u32) -> Link {
        let mode = MODE_MAP[rep as usize];
        match self.own.tn_name(node) {
            nn::PLUS | nn::MINUS | nn::TIMES | nn::DIV | nn::MOD => match mode {
                SS => self.p4ops_binary_ss(node),
                SU => self.p4ops_binary_su(node),
                LS => self.p4ops_binary_ls(node),
                LU => self.p4ops_binary_lu(node),
                _ => panic!("Pass4Ops.OpError"),
            },
            nn::ABS | nn::UMINUS => match mode {
                SS => self.p4ops_unary_ss(node),
                SU => self.p4ops_unary_su(node),
                LS => self.p4ops_unary_ls(node),
                LU => self.p4ops_unary_lu(node),
                _ => self.p4ops_unary_other(node),
            },
            nn::REL_E | nn::REL_N | nn::REL_L | nn::REL_GE | nn::REL_G | nn::REL_LE => {
                let (l, r, op) = (self.own.son(node, 1), self.own.son(node, 2), self.own.tn_name(node));
                let val = if self.p4_rel_test(l, r, op, rep) { self.p4.t_true } else { self.p4.t_false };
                self.own.free_node(node);
                val
            }
            nn::IN | nn::NOTIN => {
                let (l, r) = (self.own.son(node, 1), self.own.son(node, 2));
                let val = if self.p4_interval_test(l, r, rep) == (self.own.tn_name(node) == nn::IN) {
                    self.p4.t_true
                } else {
                    self.p4.t_false
                };
                self.own.free_node(node);
                val
            }
            nn::MIN | nn::MAX => {
                let test = if self.own.tn_name(node) == nn::MIN { nn::REL_L } else { nn::REL_G };
                let val = self.p4ops_choose(self.own.son(node, 1), test, rep);
                let v = self.update_list(self.own.son(node, 1), &mut |_, t| if t == val { TREE_NULL } else { t });
                self.own.set_son(node, 1, v);
                self.own.free_node(node);
                val
            }
            n => panic!("Pass4Ops.FoldExpr: node {n}"),
        }
    }

    pub fn p4_rel_test(&mut self, l: Link, r: Link, op: u32, rep: u32) -> bool {
        // OpMap: ARRAY RelOp OF [map, sense]
        let (map, sense) = match op {
            nn::REL_E => (nn::REL_E, true),
            nn::REL_N => (nn::REL_E, false),
            nn::REL_L => (nn::REL_L, true),
            nn::REL_GE => (nn::REL_L, false),
            nn::REL_G => (nn::REL_G, true),
            nn::REL_LE => (nn::REL_G, false),
            _ => panic!("Pass4Ops.RelTest: op {op}"),
        };
        let result = match MODE_MAP[rep as usize] {
            SS => self.p4ops_test_ss(l, r, map),
            SU => self.p4ops_test_su(l, r, map),
            LS => self.p4ops_test_ls(l, r, map),
            LU => self.p4ops_test_lu(l, r, map),
            _ => self.p4ops_test_other(l, r, map),
        };
        result == sense
    }

    pub fn p4_interval_test(&mut self, l: Link, r: Link, rep: u32) -> bool {
        let sub_node = self.own.get_node(r);
        let (lb, ub) = match self.own.tn_name(sub_node) {
            nn::INT_OO => (nn::REL_G, nn::REL_L),
            nn::INT_OC => (nn::REL_G, nn::REL_LE),
            nn::INT_CO => (nn::REL_GE, nn::REL_L),
            nn::INT_CC => (nn::REL_GE, nn::REL_LE),
            n => panic!("Pass4Ops.IntervalTest: node {n}"),
        };
        self.p4_rel_test(l, self.own.son(sub_node, 1), lb, rep) && self.p4_rel_test(l, self.own.son(sub_node, 2), ub, rep)
    }

    fn p4ops_choose(&mut self, list: Link, test: u32, rep: u32) -> Link {
        let mut started = false;
        let mut val = TREE_NULL;
        self.scan_list(list, &mut |c, t| {
            if !started {
                started = true;
                val = t;
            } else if c.p4_rel_test(t, val, test, rep) {
                val = t;
            }
        });
        val
    }

    // ---------------------------------------------------------------- operations

    /// The Overflow exit of the operations: attr3 is TRUE for a signed mode.
    fn p4ops_overflow(&mut self, node: TreeIndex, signed: bool) -> Link {
        self.own.set_tn_attr3(node, signed);
        let t = Link::subtree(node);
        self.log_error_tree(ec::OVERFLOW, t);
        t
    }

    fn p4ops_short_result(&mut self, node: TreeIndex, v: u16) -> Link {
        let t = self.p4_make_tree_literal(v as u32);
        self.own.free_node(node);
        t
    }

    fn p4ops_long_result(&mut self, node: TreeIndex, v: u32) -> Link {
        let t = self.p4ops_make_long_literal(v, self.own.tn_info(node));
        self.own.free_node(node);
        t
    }

    fn p4ops_rel(op: u32, lt: bool, eq: bool, gt: bool) -> bool {
        match op {
            nn::REL_E => eq,
            nn::REL_L => lt,
            nn::REL_G => gt,
            _ => panic!("Pass4Ops.Test: op {op}"),
        }
    }

    fn p4ops_test_ss(&mut self, t1: Link, t2: Link, op: u32) -> bool {
        let v1 = self.p4_tree_literal_value(t1) as u16 as i16;
        let v2 = self.p4_tree_literal_value(t2) as u16 as i16;
        Self::p4ops_rel(op, v1 < v2, v1 == v2, v1 > v2)
    }

    fn p4ops_unary_ss(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4_tree_literal_value(self.own.son(node, 1)) as u16 as i16;
        let v = match self.own.tn_name(node) {
            nn::UMINUS if v1 != MIN_SS => -v1,
            nn::ABS if v1 != MIN_SS => v1.abs(),
            nn::UMINUS | nn::ABS => return self.p4ops_overflow(node, true),
            n => panic!("Pass4Ops.UnarySS: node {n}"),
        };
        self.p4ops_short_result(node, v as u16)
    }

    fn p4ops_binary_ss(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4_tree_literal_value(self.own.son(node, 1)) as u16 as i16 as i32;
        let v2 = self.p4_tree_literal_value(self.own.son(node, 2)) as u16 as i16 as i32;
        let (min, max) = (MIN_SS as i32, MAX_SS as i32);
        let v = match self.own.tn_name(node) {
            nn::PLUS => {
                if if v1 >= 0 { v2 <= max - v1 } else { v2 >= min - v1 } { Some(v1 + v2) } else { None }
            }
            nn::MINUS => {
                if if v1 >= 0 { v1 - max <= v2 } else { v1 - min >= v2 } { Some(v1 - v2) } else { None }
            }
            nn::TIMES => {
                let ok = if v1 > 0 && v2 > 0 {
                    v2 <= max / v1
                } else if v1 > 0 && v2 < 0 {
                    v2 >= min / v1
                } else if v1 < 0 && v2 > 0 {
                    v1 >= min / v2
                } else if v1 < 0 && v2 < 0 {
                    v1 != min && v2 != min && v2 >= max / v1
                } else {
                    true
                };
                if ok { Some(v1 * v2) } else { None }
            }
            nn::DIV => {
                if v2 != 0 && (v2 != -1 || v1 != min) { Some(v1 / v2) } else { None }
            }
            nn::MOD => {
                if v2 != 0 { Some(v1 % v2) } else { None }
            }
            n => panic!("Pass4Ops.BinarySS: node {n}"),
        };
        match v {
            Some(v) => self.p4ops_short_result(node, v as u16),
            None => self.p4ops_overflow(node, true),
        }
    }

    fn p4ops_test_su(&mut self, t1: Link, t2: Link, op: u32) -> bool {
        let v1 = self.p4_tree_literal_value(t1) as u16;
        let v2 = self.p4_tree_literal_value(t2) as u16;
        Self::p4ops_rel(op, v1 < v2, v1 == v2, v1 > v2)
    }

    fn p4ops_unary_su(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4_tree_literal_value(self.own.son(node, 1)) as u16;
        match self.own.tn_name(node) {
            nn::UMINUS => {
                if v1 != 0 {
                    return self.p4ops_overflow(node, false);
                }
            }
            nn::ABS => {}
            n => panic!("Pass4Ops.UnarySU: node {n}"),
        }
        self.p4ops_short_result(node, v1)
    }

    fn p4ops_binary_su(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4_tree_literal_value(self.own.son(node, 1)) as u16;
        let v2 = self.p4_tree_literal_value(self.own.son(node, 2)) as u16;
        let v = match self.own.tn_name(node) {
            nn::PLUS => (v2 <= MAX_SU - v1).then(|| v1 + v2),
            nn::MINUS => (v1 >= v2).then(|| v1 - v2),
            nn::TIMES => (v1 == 0 || v2 <= MAX_SU / v1).then(|| v1.wrapping_mul(v2)),
            nn::DIV => (v2 != 0).then(|| v1 / v2.max(1)),
            nn::MOD => (v2 != 0).then(|| v1 % v2.max(1)),
            n => panic!("Pass4Ops.BinarySU: node {n}"),
        };
        match v {
            Some(v) => self.p4ops_short_result(node, v),
            None => self.p4ops_overflow(node, false),
        }
    }

    fn p4ops_test_ls(&mut self, t1: Link, t2: Link, op: u32) -> bool {
        let v1 = self.p4ops_long_literal_value(t1) as i32;
        let v2 = self.p4ops_long_literal_value(t2) as i32;
        Self::p4ops_rel(op, v1 < v2, v1 == v2, v1 > v2)
    }

    fn p4ops_unary_ls(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4ops_long_literal_value(self.own.son(node, 1)) as i32;
        let v = match self.own.tn_name(node) {
            nn::UMINUS if v1 != MIN_LS => -v1,
            nn::ABS if v1 != MIN_LS => v1.abs(),
            nn::UMINUS | nn::ABS => return self.p4ops_overflow(node, true),
            n => panic!("Pass4Ops.UnaryLS: node {n}"),
        };
        self.p4ops_long_result(node, v as u32)
    }

    fn p4ops_binary_ls(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4ops_long_literal_value(self.own.son(node, 1)) as i32 as i64;
        let v2 = self.p4ops_long_literal_value(self.own.son(node, 2)) as i32 as i64;
        let (min, max) = (MIN_LS as i64, MAX_LS as i64);
        let v = match self.own.tn_name(node) {
            nn::PLUS => {
                if if v1 >= 0 { v2 <= max - v1 } else { v2 >= min - v1 } { Some(v1 + v2) } else { None }
            }
            nn::MINUS => {
                if if v1 >= 0 { v1 - max <= v2 } else { v1 - min >= v2 } { Some(v1 - v2) } else { None }
            }
            nn::TIMES => {
                let ok = if v1 > 0 && v2 > 0 {
                    v2 <= max / v1
                } else if v1 > 0 && v2 < 0 {
                    v2 >= min / v1
                } else if v1 < 0 && v2 > 0 {
                    v1 >= min / v2
                } else if v1 < 0 && v2 < 0 {
                    v1 != min && v2 != min && v2 >= max / v1
                } else {
                    true
                };
                if ok { Some(v1 * v2) } else { None }
            }
            nn::DIV => {
                if v2 != 0 && (v2 != -1 || v1 != min) { Some(v1 / v2) } else { None }
            }
            nn::MOD => {
                if v2 != 0 { Some(v1 % v2) } else { None }
            }
            n => panic!("Pass4Ops.BinaryLS: node {n}"),
        };
        match v {
            Some(v) => self.p4ops_long_result(node, v as i32 as u32),
            None => self.p4ops_overflow(node, true),
        }
    }

    fn p4ops_test_lu(&mut self, t1: Link, t2: Link, op: u32) -> bool {
        let v1 = self.p4ops_long_literal_value(t1);
        let v2 = self.p4ops_long_literal_value(t2);
        Self::p4ops_rel(op, v1 < v2, v1 == v2, v1 > v2)
    }

    fn p4ops_unary_lu(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4ops_long_literal_value(self.own.son(node, 1));
        match self.own.tn_name(node) {
            nn::UMINUS => {
                if v1 != 0 {
                    return self.p4ops_overflow(node, false);
                }
            }
            nn::ABS => {}
            n => panic!("Pass4Ops.UnaryLU: node {n}"),
        }
        self.p4ops_long_result(node, v1)
    }

    fn p4ops_binary_lu(&mut self, node: TreeIndex) -> Link {
        let v1 = self.p4ops_long_literal_value(self.own.son(node, 1));
        let v2 = self.p4ops_long_literal_value(self.own.son(node, 2));
        let v = match self.own.tn_name(node) {
            nn::PLUS => (v2 <= MAX_LU - v1).then(|| v1 + v2),
            nn::MINUS => (v1 >= v2).then(|| v1 - v2),
            nn::TIMES => (v1 == 0 || v2 <= MAX_LU / v1).then(|| v1.wrapping_mul(v2)),
            nn::DIV => (v2 != 0).then(|| v1 / v2.max(1)),
            nn::MOD => (v2 != 0).then(|| v1 % v2.max(1)),
            n => panic!("Pass4Ops.BinaryLU: node {n}"),
        };
        match v {
            Some(v) => self.p4ops_long_result(node, v),
            None => self.p4ops_overflow(node, false),
        }
    }

    fn p4ops_test_other(&mut self, t1: Link, t2: Link, op: u32) -> bool {
        match op {
            nn::REL_E => self.p4_tree_literal_desc(t1) == self.p4_tree_literal_desc(t2),
            _ => panic!("Pass4Ops.TestOther: op {op}"),
        }
    }

    fn p4ops_unary_other(&mut self, node: TreeIndex) -> Link {
        if !self.own.tn_attr1(node) {
            panic!("Pass4Ops.UnaryOther: not REAL");
        }
        // Negate and Abs raise no RealException, so the Overflow exit
        // (attr3 TRUE, WarningTree[overflow]) is never taken.
        let v1 = self.p4ops_long_literal_value(self.own.son(node, 1));
        let v = match self.own.tn_name(node) {
            nn::UMINUS => ieee::negate(v1),
            nn::ABS => ieee::abs(v1),
            n => panic!("Pass4Ops.UnaryOther: node {n}"),
        };
        self.p4ops_long_result(node, v)
    }
}
