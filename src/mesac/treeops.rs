//! TreePack: the parse tree in the tree table (selector 0) of a SymTab.
//!
//! The procedures that take no callback are methods on `SymTab`; those that
//! take a Scan, Map or Test are methods on `Compiler` (in Mesa they call back
//! into the pass that is running), and the callback gets the compiler back.
//! Each loop re-reads the son from the table at every step, as Mesa did,
//! because a callback may change the tree.

use super::alloc::TREE;
use super::symtab::*;
use super::Compiler;

/// The NodeName of a tree node.
pub type NodeName = u32;

pub type Scan<'a> = &'a mut dyn FnMut(&mut Compiler, Link);
pub type Map<'a> = &'a mut dyn FnMut(&mut Compiler, Link) -> Link;
pub type Test<'a> = &'a mut dyn FnMut(&mut Compiler, Link) -> bool;

impl SymTab {
    pub fn tree_initialize(&mut self) {
        self.tree_stack = Vec::with_capacity(250);
        if self.make_node(nn::NONE, 0) != TREE_NULL { panic!("TreeInitialize: null node not at 0"); }
    }
    pub fn tree_reset(&mut self) {
        if self.tree_stack.capacity() > 250 { self.tree_stack = Vec::with_capacity(250); }
        self.tree_stack.clear();
    }

    pub fn push_tree(&mut self, v: Link) { self.tree_stack.push(v) }
    pub fn pop_tree(&mut self) -> Link { self.tree_stack.pop().expect("PopTree: empty stack") }
    /// InsertTree: put `v` n-1 entries below the top.
    pub fn insert_tree(&mut self, v: Link, n: u32) {
        let at = self.tree_stack.len() + 1 - n as usize;
        self.tree_stack.insert(at, v);
    }
    /// ExtractTree: remove the entry n-1 below the top.
    pub fn extract_tree(&mut self, n: u32) -> Link {
        let at = self.tree_stack.len() - n as usize;
        self.tree_stack.remove(at)
    }

    pub fn make_node(&mut self, name: NodeName, count: i32) -> Link { self.push_node(name, count); self.pop_tree() }
    pub fn make_list(&mut self, size: i32) -> Link { self.push_list(size); self.pop_tree() }

    fn init_node(&mut self, node: TreeIndex, name: NodeName, n_sons: u32) {
        // free stays as GetChunk left it (FALSE)
        self.set_tn_name(node, name);
        self.set_tn_n_sons(node, n_sons);
        self.set_tn_info(node, 0);
        self.set_tn_shared(node, false);
        self.set_tn_attr1(node, false); self.set_tn_attr2(node, false); self.set_tn_attr3(node, false);
    }

    pub fn push_node(&mut self, name: NodeName, count: i32) {
        let n_sons = count.unsigned_abs();
        let node = self.a.get_chunk(SIZE_TREE_NODE + n_sons, TREE);
        self.init_node(node, name, n_sons);
        if count >= 0 {
            for i in (1..=n_sons).rev() { let v = self.pop_tree(); self.set_son(node, i, v); }
        } else {
            for i in 1..=n_sons { let v = self.pop_tree(); self.set_son(node, i, v); }
        }
        self.push_tree(Link::subtree(node));
    }

    pub fn push_list(&mut self, size: i32) {
        let n_sons = size.unsigned_abs();
        match n_sons {
            1 => {}
            0 => self.push_tree(TREE_NULL),
            _ => {
                let node = if n_sons <= MAX_N_SONS {
                    self.a.get_chunk(SIZE_TREE_NODE + n_sons, TREE)
                } else {
                    let node = self.a.get_chunk(SIZE_TREE_NODE + n_sons + 1, TREE);
                    self.set_son(node, n_sons + 1, END_MARK);
                    node
                };
                self.init_node(node, nn::LIST, if n_sons <= MAX_N_SONS { n_sons } else { 0 });
                if size > 0 {
                    for i in (1..=n_sons).rev() { let v = self.pop_tree(); self.set_son(node, i, v); }
                } else {
                    for i in 1..=n_sons { let v = self.pop_tree(); self.set_son(node, i, v); }
                }
                self.push_tree(Link::subtree(node));
            }
        }
    }

    pub fn push_proper_list(&mut self, size: i32) {
        if (-1..=1).contains(&size) {
            let node = self.a.get_chunk(SIZE_TREE_NODE + 1, TREE);
            self.init_node(node, nn::LIST, size.unsigned_abs());
            let s = if size == 0 { END_MARK } else { self.pop_tree() };
            self.set_son(node, 1, s);
            self.push_tree(Link::subtree(node));
        } else {
            self.push_list(size)
        }
    }

    pub fn push_hash(&mut self, hti: HTIndex) { self.push_tree(Link::hash(hti)) }
    pub fn push_se(&mut self, sei: ISEIndex) { self.push_tree(Link::symbol(sei)) }
    pub fn push_lit(&mut self, lti: LTIndex) { self.push_tree(Link::lit(lti)) }
    pub fn push_string_lit(&mut self, sti: STIndex) { self.push_tree(Link::string(sti)) }

    /// The top of the tree stack.
    pub fn top_tree(&self) -> Link { *self.tree_stack.last().expect("tree stack empty") }

    pub fn set_info(&mut self, info: u32) {
        let v = self.top_tree();
        if v != TREE_NULL { if let L::Subtree(node) = v.kind() { self.set_tn_info(node, info) } }
    }
    pub fn set_attr(&mut self, attr: u32, value: bool) {
        let v = self.top_tree();
        match v.kind() {
            L::Subtree(node) if v != TREE_NULL => self.set_tn_attr(node, attr, value),
            _ => panic!("SetAttr: not a node"),
        }
    }

    pub fn free_node(&mut self, node: TreeIndex) {
        if node != 0 && !self.tn_shared(node) {
            let mut n = self.tn_n_sons(node);
            if self.tn_name(node) != nn::LIST || n != 0 {
                for i in 1..=n {
                    if let L::Subtree(s) = self.son(node, i).kind() { self.free_node(s) }
                }
            } else {
                n = 1;
                let mut i = 1;
                loop {
                    let t = self.son(node, i);
                    if t == END_MARK { break; }
                    if let L::Subtree(s) = t.kind() { self.free_node(s) }
                    n += 1; i += 1;
                }
            }
            self.a.free_chunk(node, SIZE_TREE_NODE + n, TREE);
        }
    }
    pub fn free_tree(&mut self, t: Link) -> Link {
        if let L::Subtree(node) = t.kind() { self.free_node(node) }
        TREE_NULL
    }

    pub fn get_hash(&self, t: Link) -> HTIndex { match t.kind() { L::Hash(i) => i, k => panic!("GetHash: {k:?}") } }
    pub fn get_node(&self, t: Link) -> TreeIndex { match t.kind() { L::Subtree(i) => i, k => panic!("GetNode: {k:?}") } }
    pub fn get_se(&self, t: Link) -> ISEIndex { match t.kind() { L::Symbol(i) => i, k => panic!("GetSe: {k:?}") } }
    pub fn nth_son(&self, t: Link, n: u32) -> Link {
        if t == TREE_NULL { panic!("NthSon: null") }
        match t.kind() { L::Subtree(i) => self.son(i, n), k => panic!("NthSon: {k:?}") }
    }
    pub fn op_name(&self, t: Link) -> NodeName {
        if t == TREE_NULL { return nn::NONE }
        match t.kind() { L::Subtree(i) => self.tn_name(i), _ => nn::NONE }
    }
    pub fn shared(&self, t: Link) -> bool {
        match t.kind() { L::Subtree(i) => i != 0 && self.tn_shared(i), _ => false }
    }
    pub fn set_shared(&mut self, t: Link, shared: bool) {
        if let L::Subtree(i) = t.kind() { if i != 0 { self.set_tn_shared(i, shared) } }
    }

    pub fn son_count(&self, node: TreeIndex) -> u32 {
        if node == 0 || node == END_INDEX { return 0 }
        if self.tn_name(node) == nn::LIST && self.tn_n_sons(node) == 0 { self.list_length(Link::subtree(node)) } else { self.tn_n_sons(node) }
    }
    pub fn list_length(&self, t: Link) -> u32 {
        if t == TREE_NULL { return 0 }
        match t.kind() {
            L::Subtree(node) => {
                if self.tn_name(node) != nn::LIST { return 1 }
                let mut n = self.tn_n_sons(node);
                if n != 0 { return n }
                let mut i = 1;
                while self.son(node, i) != END_MARK { n += 1; i += 1 }
                n
            }
            _ => 1,
        }
    }
    pub fn list_head(&self, t: Link) -> Link {
        if t == TREE_NULL { return TREE_NULL }
        match t.kind() {
            L::Subtree(node) => {
                if self.tn_name(node) != nn::LIST { t }
                else if self.son(node, 1) != END_MARK { self.son(node, 1) }
                else { TREE_NULL }
            }
            _ => t,
        }
    }
    pub fn list_tail(&self, t: Link) -> Link {
        if t == TREE_NULL { return TREE_NULL }
        match t.kind() {
            L::Subtree(node) => {
                if self.tn_name(node) != nn::LIST { t }
                else if self.son(node, 1) != END_MARK { self.son(node, self.list_length(t)) }
                else { TREE_NULL }
            }
            _ => t,
        }
    }
    /// NodeSize of a node in this table.
    pub fn node_size(&self, node: TreeIndex) -> u32 {
        if node == 0 { return 0 }
        if self.tn_name(node) != nn::LIST || self.tn_n_sons(node) != 0 { return SIZE_TREE_NODE + self.tn_n_sons(node) }
        let mut size = SIZE_TREE_NODE + 1;
        let mut i = 1;
        while self.son(node, i) != END_MARK { size += 1; i += 1 }
        size
    }

    /// The node words of `src`'s node `s_node`, for CopyTree from another table.
    pub fn node_header(&self, node: TreeIndex) -> (u32, bool, bool, bool, u32, u32) {
        (self.tn_name(node), self.tn_attr1(node), self.tn_attr2(node), self.tn_attr3(node), self.tn_n_sons(node), self.tn_info(node))
    }

    /// IdentityMap: copy a subtree of this table that is not shared.
    pub fn identity_map(&mut self, t: Link) -> Link {
        if t.is_subtree() && !self.shared(t) { self.copy_tree_own(t) } else { t }
    }
    /// CopyTree[h, [@h.tb, t], IdentityMap].
    fn copy_tree_own(&mut self, t: Link) -> Link {
        let s_node = t.index();
        if s_node == 0 { return TREE_NULL }
        let size = self.node_size(s_node);
        let d_node = self.a.get_chunk(size, TREE);
        let (name, a1, a2, a3, n_sons, info) = self.node_header(s_node);
        self.set_tn_name(d_node, name);
        self.set_tn_shared(d_node, false);
        self.set_tn_n_sons(d_node, n_sons);
        self.set_tn_info(d_node, info);
        self.set_tn_attr1(d_node, a1); self.set_tn_attr2(d_node, a2); self.set_tn_attr3(d_node, a3);
        for i in 1..=(size - SIZE_TREE_NODE) {
            let s = self.son(s_node, i);
            let v = if s == END_MARK { END_MARK } else { self.identity_map(s) };
            self.set_son(d_node, i, v);
        }
        Link::subtree(d_node)
    }
}

/// Which table a CopyTree reads from: the compiler's own, or an external one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum H { Own, Ext(usize) }

impl Compiler {
    pub fn st(&self, h: H) -> &SymTab { match h { H::Own => &self.own, H::Ext(k) => self.ext[k].as_ref().expect("no such symbol table") } }
    pub fn st_mut(&mut self, h: H) -> &mut SymTab { match h { H::Own => &mut self.own, H::Ext(k) => self.ext[k].as_mut().expect("no such symbol table") } }

    pub fn scan_sons(&mut self, root: Link, action: Scan) {
        if root == TREE_NULL { return }
        if let L::Subtree(node) = root.kind() {
            let n = self.own.son_count(node);
            for i in 1..=n { let s = self.own.son(node, i); action(self, s) }
        }
    }
    pub fn update_leaves(&mut self, root: Link, map: Map) -> Link {
        if root == TREE_NULL { return TREE_NULL }
        match root.kind() {
            L::Subtree(node) => {
                let n = self.own.son_count(node);
                for i in 1..=n { let s = self.own.son(node, i); let v = map(self, s); self.own.set_son(node, i, v) }
                root
            }
            _ => map(self, root),
        }
    }
    pub fn scan_list(&mut self, root: Link, action: Scan) {
        if root == TREE_NULL { return }
        match root.kind() {
            L::Subtree(node) => {
                if self.own.tn_name(node) != nn::LIST { action(self, root) }
                else {
                    let n = self.own.tn_n_sons(node);
                    if n != 0 {
                        for i in 1..=n { let s = self.own.son(node, i); action(self, s) }
                    } else {
                        let mut i = 1;
                        loop { let t = self.own.son(node, i); if t == END_MARK { break } action(self, t); i += 1 }
                    }
                }
            }
            _ => action(self, root),
        }
    }
    pub fn reverse_scan_list(&mut self, root: Link, action: Scan) {
        if root == TREE_NULL { return }
        match root.kind() {
            L::Subtree(node) => {
                if self.own.tn_name(node) != nn::LIST { action(self, root) }
                else {
                    let n = self.own.list_length(root);
                    for i in (1..=n).rev() { let s = self.own.son(node, i); action(self, s) }
                }
            }
            _ => action(self, root),
        }
    }
    pub fn search_list(&mut self, root: Link, test: Test) {
        if root == TREE_NULL { return }
        match root.kind() {
            L::Subtree(node) => {
                if self.own.tn_name(node) != nn::LIST { test(self, root); }
                else {
                    let n = self.own.tn_n_sons(node);
                    if n != 0 {
                        for i in 1..=n { let s = self.own.son(node, i); if test(self, s) { break } }
                    } else {
                        let mut i = 1;
                        loop { let t = self.own.son(node, i); if t == END_MARK { break } if test(self, t) { break } i += 1 }
                    }
                }
            }
            _ => { test(self, root); }
        }
    }
    pub fn update_list(&mut self, root: Link, map: Map) -> Link {
        if root == TREE_NULL { return TREE_NULL }
        match root.kind() {
            L::Subtree(node) => {
                if self.own.tn_name(node) != nn::LIST { return map(self, root) }
                let n = self.own.tn_n_sons(node);
                if n != 0 {
                    for i in 1..=n { let s = self.own.son(node, i); let v = map(self, s); self.own.set_son(node, i, v) }
                } else {
                    let mut i = 1;
                    loop { let t = self.own.son(node, i); if t == END_MARK { break } let v = map(self, t); self.own.set_son(node, i, v); i += 1 }
                }
                root
            }
            _ => map(self, root),
        }
    }
    pub fn reverse_update_list(&mut self, root: Link, map: Map) -> Link {
        if root == TREE_NULL { return TREE_NULL }
        match root.kind() {
            L::Subtree(node) => {
                if self.own.tn_name(node) != nn::LIST { return map(self, root) }
                let n = self.own.list_length(root);
                for i in (1..=n).rev() { let s = self.own.son(node, i); let v = map(self, s); self.own.set_son(node, i, v) }
                root
            }
            _ => map(self, root),
        }
    }
    /// CopyTree: copy node `root` of table `from` into the own tree table,
    /// mapping each son (that is not the EndMark) through `map`.
    pub fn copy_tree(&mut self, from: H, root: Link, map: Map) -> Link {
        match root.kind() {
            L::Subtree(s_node) => {
                if s_node == 0 { return TREE_NULL }
                let size = self.st(from).node_size(s_node);
                let d_node = self.own.a.get_chunk(size, TREE);
                let (name, a1, a2, a3, n_sons, info) = self.st(from).node_header(s_node);
                let o = &mut self.own;
                o.set_tn_name(d_node, name);
                o.set_tn_shared(d_node, false);
                o.set_tn_n_sons(d_node, n_sons);
                o.set_tn_info(d_node, info);
                o.set_tn_attr1(d_node, a1); o.set_tn_attr2(d_node, a2); o.set_tn_attr3(d_node, a3);
                for i in 1..=(size - SIZE_TREE_NODE) {
                    let t = self.st(from).son(s_node, i);
                    let v = if t == END_MARK { END_MARK } else { map(self, t) };
                    self.own.set_son(d_node, i, v);
                }
                Link::subtree(d_node)
            }
            _ => map(self, root),
        }
    }
    /// TreeOps.IdentityMap on the own table.
    pub fn identity_map(&mut self, t: Link) -> Link { self.own.identity_map(t) }
}
