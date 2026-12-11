//! P1Unit: run pass 1 (crate::compile) and move its hash entries, literals,
//! strings and tree into the own symbol table, as Mesa's pass 1 left them.
//!
//! OWNER: agent A.
//!
//! Pass 1 (`crate::compile::export_pass1`) keeps its own tables; it is
//! started with the hash names PrefillMesaSymbols entered, so its hash
//! indexes are the own table's. Its literals and strings are entered here in
//! the order pass 1 found them (LiteralOps.Find / FindDescriptor /
//! LitFindString at scan time), and its tree nodes are allocated in creation
//! order with the original chunk allocator, so the tree indexes are the ones
//! the Mesa compiler had. The one node pass 1 frees (the record field list
//! of a MONITORED RECORD, Pass1T production 46) is freed at the same point.

use super::alloc::TREE;
use super::symtab::*;
use super::Compiler;

impl Compiler {
    /// P1Unit: parse the source; the root is left on the tree stack. Returns whether it parsed.
    pub fn p1_unit(&mut self) -> anyhow::Result<bool> {
        self.data.text_index = 0;
        self.data.body_index = CBT_NULL;
        let prefilled: Vec<String> = (1..self.own.ht_len).map(|h| self.own.ht_name(h)).collect();
        let (log, errors, lines, complete, hash, lits, strings, nodes, root) =
            crate::compile::export_pass1(&self.source, &prefilled)?;
        self.log.text.push_str(&log);
        self.data.source_lines = lines;
        self.data.n_errors = errors + (!complete && errors == 0) as u32;
        let success = complete;
        if self.data.n_errors == 0 {
            // hash entries
            for (k, name) in hash.iter().enumerate().skip(prefilled.len() + 1) {
                let bytes: Vec<u8> = name.chars().map(|c| c as u8).collect();
                let hti = self.own.enter_string(&bytes);
                if hti != k as u32 { panic!("P1Unit: hash entry {name} at {hti}, not {k}") }
            }
            // literals and strings
            let lti: Vec<LTIndex> = lits.iter()
                .map(|w| if w.len() == 1 { self.own.lit_find(w[0]) } else { self.own.lit_find_descriptor(w) }).collect();
            let sti: Vec<STIndex> = strings.iter().map(|s| self.own.lit_find_string(s)).collect();
            // the tree, node by node
            let mut index: Vec<TreeIndex> = vec![0; nodes.len() + 1];
            let mut freed = vec![false; nodes.len() + 1];
            let reachable = Self::p1_reachable(&nodes, root);
            // Mesa 14 gives each recordTC and monitoredTC a second son, an
            // initlist node holding the machine-dependent layout options; the
            // compilers before those layouts had neither (their tree indices
            // show it). They also kept MACHINE DEPENDENT in one flag, so it held
            // for every variant part, variant, sequence and enumeration written
            // inside a machine-dependent record, where Mesa 14 leaves it off.
            let mut dropped = vec![false; nodes.len() + 1];
            let mut in_md_record = vec![false; nodes.len() + 1];
            if self.opts.predates(super::compilers::MD_LAYOUTS) {
                let mut parent = vec![0usize; nodes.len() + 1];
                for (k0, (name, _, _, n_sons, sons)) in nodes.iter().enumerate() {
                    for &(tag, j) in sons { if tag == 0 && j != 0 { parent[j as usize] = k0 + 1 } }
                    if (*name == nn::RECORD_TC || *name == nn::MONITORED_TC) && *n_sons == 2 {
                        if let Some(&(0, j)) = sons.get(1) {
                            let (jn, _, _, jsons, _) = &nodes[j as usize - 1];
                            if *jn == nn::INITLIST && *jsons == 0 { dropped[j as usize] = true }
                        }
                    }
                }
                // a node's parent is made after it, so parents come first going down
                for k in (1..=nodes.len()).rev() {
                    let p = parent[k];
                    if p == 0 { continue }
                    let (pn, pattr, ..) = &nodes[p - 1];
                    in_md_record[k] = in_md_record[p]
                        || ((*pn == nn::RECORD_TC || *pn == nn::MONITORED_TC) && pattr[0]);
                }
            }
            let d = &self.data;
            let map = |l: (u8, u32), index: &[TreeIndex]| -> Link {
                match l.0 {
                    0 => Link::subtree(index[l.1 as usize]),
                    1 => Link::hash(l.1),
                    2 => Link::symbol(match l.1 { 0 => d.id_any, 1 => d.id_int, _ => d.id_lock }),
                    3 => Link::lit(lti[l.1 as usize]),
                    4 => Link::string(sti[l.1 as usize]),
                    _ => END_MARK,
                }
            };
            for (k0, (name, attr, info, n_sons, sons)) in nodes.iter().enumerate() {
                let k = k0 + 1;
                let drops_son = (*name == nn::RECORD_TC || *name == nn::MONITORED_TC)
                    && matches!(sons.get(1), Some(&(0, j)) if dropped[j as usize]);
                let (n_sons, sons) = if drops_son { (&1u32, &sons[..1]) } else { (n_sons, &sons[..]) };
                if !dropped[k] {
                    let long_list = *name == nn::LIST && *n_sons == 0;
                    let size = SIZE_TREE_NODE + if long_list { sons.len() as u32 + 1 } else { *n_sons };
                    let node = self.own.a.get_chunk(size, TREE);
                    index[k] = node;
                    self.own.set_tn_name(node, *name);
                    self.own.set_tn_n_sons(node, *n_sons);
                    self.own.set_tn_info(node, *info as u32 & 0xFFFF);
                    self.own.set_tn_shared(node, false);
                    let mut attr = *attr;
                    if in_md_record[k] {
                        match *name {
                            nn::UNION_TC | nn::SEQUENCE_TC | nn::VARIANT_TC => attr[0] = true,
                            nn::ENUMERATED_TC => attr[1] = true,
                            _ => {}
                        }
                    }
                    for a in 0..3 { self.own.set_tn_attr(node, a as u32 + 1, attr[a]) }
                    for (i, &s) in sons.iter().enumerate() { let v = map(s, &index); self.own.set_son(node, i as u32 + 1, v) }
                    if long_list { self.own.set_son(node, sons.len() as u32 + 1, END_MARK) }
                }
                // Pass1T production 46 frees the field list right after making the initlist node.
                if *name == nn::INITLIST && *n_sons == 0 {
                    let candidate = (1..k).rev().find(|&j| {
                        let (jn, _, _, _, js) = &nodes[j - 1];
                        *jn == nn::LIST && js.len() >= 2 && js.iter().all(|s| *s == (0, 0)) && !reachable[j] && !freed[j]
                    });
                    if let Some(j) = candidate {
                        if self.p1_frees_after(&nodes, k) { freed[j] = true; self.own.free_node(index[j]) }
                    }
                }
            }
            self.own.push_tree(map(root, &index));
        } else {
            self.own.push_tree(TREE_NULL);
        }
        // EnterHashMark: marks end of symbols from source file in hash table.
        self.own.enter_string(b"");
        Ok(success)
    }

    /// Whether the initlist node `k` is the son of a monitoredTC (the case that frees a list).
    fn p1_frees_after(&self, nodes: &[(u32, [bool; 3], i32, u32, Vec<(u8, u32)>)], k: usize) -> bool {
        nodes.iter().any(|(name, _, _, _, sons)| *name == nn::MONITORED_TC && sons.get(1) == Some(&(0, k as u32)))
    }

    /// The nodes reachable from the root.
    fn p1_reachable(nodes: &[(u32, [bool; 3], i32, u32, Vec<(u8, u32)>)], root: (u8, u32)) -> Vec<bool> {
        let mut seen = vec![false; nodes.len() + 1];
        let mut stack = vec![root];
        while let Some((tag, v)) = stack.pop() {
            if tag != 0 || v == 0 || seen[v as usize] { continue }
            seen[v as usize] = true;
            stack.extend(nodes[v as usize - 1].4.iter().copied());
        }
        seen
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::super::alloc::{CODE, TREE};
    use super::super::{Compiler, Options, SymTab};

    /// A compiler with its tables initialized and the predeclared symbols entered (Sequencer's start).
    pub(crate) fn prefilled(source: &[u8]) -> Compiler {
        let mut c = Compiler::new(source.to_vec(), Options::default());
        c.data.switches = super::super::sequencer::default_switches();
        c.own = SymTab::default();
        c.own.a.chunkify(TREE);
        c.own.a.chunkify(CODE);
        c.own.create();
        c.data.outer_ctx = c.prefill_mesa_symbols();
        c
    }

    #[test]
    fn pass1_into_tables() {
        let src = b"DIRECTORY Foo USING [Bar];\rTest: PROGRAM = BEGIN\r  x: INTEGER _ 3;\r  s: STRING _ \"abc\";\r  P: PROC [a: CARDINAL] RETURNS [CARDINAL] = {RETURN [a+1]};\rEND.\r";
        let mut c = prefilled(src);
        assert!(c.p1_unit().unwrap(), "{}", c.log.text);
        let root = c.own.pop_tree();
        c.print_tree_root(root);
        c.print_symbols(true);
        let t = std::mem::take(&mut c.debug);
        if std::env::var("SHOW").is_ok() { println!("{t}") }
        assert!(t.contains("module["), "{t}");
        assert!(t.contains("UNSPECIFIED [") && t.contains("NATURAL ["), "{t}");
    }
}
