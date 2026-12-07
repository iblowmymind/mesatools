//! `mesatools compile`: the front end of the Mesa 14 compiler
//! (AMesa/14.0/Compiler), that is pass 1: Scanner, Parser with its error
//! recovery, and Pass1T's tree-building actions, driven by the compiler's own
//! parse tables (MesaTab, built by PGS from MesaTab.grammar).  Debug.PrintTree
//! prints the tree in the format the compiler's debug switch did.
//!
//! Passes 2 to 5 (declarations, type checking, code generation, the symbol
//! table and the BCD writer) are not ported.

use anyhow::{bail, Result};
use std::collections::HashMap;
use std::fmt::Write as _;

static MESATAB: &[u8] = include_bytes!("mesatab.bin");

// ------------------------------------------------------------------ ParseTable

const TOKEN_ID: u16 = 1;
const TOKEN_NUM: u16 = 2;
const TOKEN_LNUM: u16 = 3;
const TOKEN_FLNUM: u16 = 4;
const TOKEN_STR: u16 = 5;
const TOKEN_LSTR: u16 = 6;
const TOKEN_CHAR: u16 = 7;
const TOKEN_MINUS: u16 = 23;
const TOKEN_DOT: u16 = 27;
const TOKEN_DOTS: u16 = 12;
const TOKEN_EQUAL: u16 = 15;
const TOKEN_ARROW: u16 = 13;
const TOKEN_LESS: u16 = 17;
const TOKEN_LE: u16 = 19;
const TOKEN_GREATER: u16 = 18;
const TOKEN_GE: u16 = 20;
const INITIAL_SYMBOL: u16 = 27;
const DEFAULT_MARKER: u16 = 0;
const END_MARKER: u16 = 156;
const LAST_HASH_INDEX: u32 = 235;
const LAST_NT_STATE: u16 = 221;
const INITIAL_STATE: u16 = 1;
const FINAL_STATE: u16 = 0;
const NULL_STATE: u16 = 452;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Action(u16);
impl Action {
    fn reduce(self) -> bool { self.0 & 0x8000 != 0 }
    fn p_length(self) -> u16 { (self.0 >> 11) & 0xF }
    fn tag(self) -> u16 { self.0 >> 11 }
    fn transition(self) -> u16 { self.0 & 0x7FF }
}
const SCAN: u16 = 0; // ActionTag [FALSE, 0]

struct Table { w: Vec<u16> }

impl Table {
    fn load() -> Table { Table { w: MESATAB.chunks(2).map(|c| u16::from_be_bytes([c[0], c[1]])).collect() } }
    fn at(&self, field: usize, i: usize) -> u16 { self.w[self.w[field] as usize + i] }
    fn scan_tab(&self, c: u8) -> u16 { if c < 0o40 { 0 } else { self.at(0, c as usize - 0o40) } }
    fn hash_tab(&self, h: usize) -> (u16, usize) { let e = self.at(1, h); (e >> 8, (e & 0xFF) as usize) }
    fn vocab_index(&self, s: usize) -> usize { self.at(2, s) as usize }
    fn vocab_char(&self, i: usize) -> u8 { let w = self.at(3, 2 + i / 2); if i % 2 == 0 { (w >> 8) as u8 } else { w as u8 } }
    fn rule(&self, p: u16) -> u16 { self.at(4, p as usize) >> 8 }
    fn lhs(&self, p: u16) -> u16 { self.at(4, p as usize) & 0xFF }
    fn n_start(&self, s: u16) -> usize { self.at(5, s as usize) as usize }
    fn n_length(&self, s: u16) -> usize { self.at(6, s as usize) as usize }
    fn n_symbol(&self, i: usize) -> u16 { self.at(7, i) }
    fn n_action(&self, i: usize) -> Action { Action(self.at(8, i)) }
    fn nt_default(&self, lhs: u16) -> Action { Action(self.at(9, lhs as usize)) }
    fn t_start(&self, s: u16) -> usize { self.at(10, s as usize) as usize }
    fn t_length(&self, s: u16) -> usize { self.at(11, s as usize) as usize }
    fn t_symbol(&self, i: usize) -> u16 { self.at(12, i) }
    fn t_action(&self, i: usize) -> Action { Action(self.at(13, i)) }
    fn sym_text(&self, sym: u16) -> String {
        if !(1..END_MARKER).contains(&sym) { return sym.to_string(); }
        (self.vocab_index(sym as usize - 1)..self.vocab_index(sym as usize)).map(|i| self.vocab_char(i) as char).collect()
    }
    fn nt_entry(&self, state: u16, lhs: u16) -> Action {
        if state <= LAST_NT_STATE {
            let n = self.n_start(state);
            for i in n..n + self.n_length(state) { if self.n_symbol(i) == lhs { return self.n_action(i); } }
        }
        self.nt_default(lhs)
    }
}

// ------------------------------------------------------------------ values, literals, tree

/// P1.Value: a scalar, or a reference to a hash entry or a literal.
#[derive(Clone, Copy, Default, Debug)]
struct Value { s: i32, r: u32 }

#[derive(Clone, Copy, Default, Debug)]
struct Token { class: u16, value: Value, index: u32 }

#[derive(Clone, Debug, PartialEq)]
enum Link {
    Subtree(usize),
    Hash(u32),
    Symbol(&'static str),
    Word(u32),
    Str(u32),
    End,
}
const NULL: Link = Link::Subtree(0);

#[derive(Clone, Debug)]
struct Node { name: usize, attr: [bool; 3], info: i32, sons: Vec<Link>, index: u16, n_sons: usize }

const NODE_NAMES: [&str; 194] = [
    "list", "item", "decl", "typedecl", "basicTC", "enumeratedTC", "recordTC", "monitoredTC", "variantTC",
    "refTC", "pointerTC", "listTC", "arrayTC", "arraydescTC", "sequenceTC", "procTC", "processTC", "portTC",
    "signalTC", "errorTC", "programTC", "anyTC", "definitionTC", "unionTC", "relativeTC", "subrangeTC", "longTC",
    "opaqueTC", "zoneTC", "linkTC", "varTC", "implicitTC", "frameTC", "discrimTC", "entry", "internal", "unit",
    "diritem", "module", "body", "inline", "lambda", "block", "assign", "extract", "if", "case", "casetest",
    "caseswitch", "bind", "do", "forseq", "upthru", "downthru", "return", "result", "goto", "exit", "loop", "free",
    "resume", "reject", "continue", "retry", "catchmark", "restart", "stop", "lock", "wait", "notify", "broadcast",
    "unlock", "null", "label", "open", "enable", "catch", "dsk", "lsk", "xe", "xf", "syscall", "checked", "spareS2",
    "spareS3", "subst", "call", "portcall", "signal", "error", "syserror", "xerror", "start", "join", "apply",
    "callx", "portcallx", "signalx", "errorx", "syserrorx", "startx", "fork", "joinx", "index", "dindex",
    "seqindex", "reloc", "construct", "union", "rowcons", "sequence", "listcons", "substx", "ifx", "casex",
    "bindx", "assignx", "extractx", "or", "and", "relE", "relN", "relL", "relGE", "relG", "relLE", "in", "notin",
    "plus", "minus", "times", "div", "mod", "dot", "cdot", "dollar", "create", "not", "uminus", "addr", "uparrow",
    "min", "max", "lengthen", "abs", "all", "size", "first", "last", "pred", "succ", "arraydesc", "length", "base",
    "loophole", "nil", "new", "void", "clit", "llit", "cast", "check", "float", "pad", "chop", "safen", "syscallx",
    "narrow", "istype", "openx", "mwconst", "cons", "atom", "typecode", "stringinit", "textlit", "signalinit",
    "procinit", "intOO", "intOC", "intCO", "intCC", "thread", "none", "exlist", "initlist", "ditem", "shorten",
    "self", "gcrt", "proccheck", "ord", "val", "mergecons"];

fn op(name: &str) -> i32 {
    NODE_NAMES.iter().position(|&n| n == name).unwrap_or_else(|| panic!("node name {name}")) as i32
}

/// DebugTab.NodePrintName: the enumeration names, with "?" for the spares.
fn print_name(n: usize) -> &'static str { match NODE_NAMES[n] { "spareS2" | "spareS3" => "?", s => s } }

const MAX_N_SONS: usize = 7;
const CHUNK_SIZE: u16 = 3;
const FIRST_SMALL: u16 = 3;
const N_SMALL: u16 = 4;

/// The compiler's tree table: Tree nodes in an Alloc chunk table (Chunkify
/// with 4 small sizes from 3 words), so node indexes are the original ones.
struct TreeStore {
    nodes: Vec<Node>,
    stack: Vec<Link>,
    top: u16,
    small: [Vec<u16>; N_SMALL as usize],
    rover: Vec<(u16, u16)>,
    by_index: HashMap<u16, usize>,
}

impl TreeStore {
    fn new() -> TreeStore {
        let mut t = TreeStore { nodes: Vec::new(), stack: Vec::new(), top: 0, small: Default::default(), rover: Vec::new(), by_index: HashMap::new() };
        t.push_node(op("none") as usize, 0); // reserve null
        t.stack.pop();
        t
    }
    fn get_chunk(&mut self, size: u16) -> u16 {
        let size = size.max(CHUNK_SIZE);
        if (FIRST_SMALL..FIRST_SMALL + N_SMALL).contains(&size) {
            if let Some(q) = self.small[(size - FIRST_SMALL) as usize].pop() { return q; }
        }
        if let Some(k) = self.rover.iter().position(|&(_, s)| s == size || s >= size + CHUNK_SIZE) {
            let (p, s) = self.rover[k];
            if s == size { self.rover.remove(k); return p; }
            self.rover[k].1 = s - size;
            return p + (s - size);
        }
        let q = self.top;
        self.top += size;
        q
    }
    fn free_chunk(&mut self, index: u16, size: u16) {
        let size = size.max(CHUNK_SIZE);
        if (FIRST_SMALL..FIRST_SMALL + N_SMALL).contains(&size) { self.small[(size - FIRST_SMALL) as usize].push(index); } else { self.rover.push((index, size)); }
    }
    fn new_node(&mut self, name: usize, sons: Vec<Link>, n_sons: usize, words: u16) -> Link {
        let index = self.get_chunk(2 + words);
        self.nodes.push(Node { name, attr: [false; 3], info: 0, sons, index, n_sons });
        let id = self.nodes.len() - 1;
        self.by_index.insert(index, id);
        Link::Subtree(id)
    }
    fn push(&mut self, v: Link) { self.stack.push(v); }
    fn pop(&mut self) -> Link { self.stack.pop().unwrap_or(NULL) }
    fn insert(&mut self, v: Link, n: usize) { let at = self.stack.len() + 1 - n; self.stack.insert(at.min(self.stack.len()), v); }
    fn extract(&mut self, n: usize) -> Link { let at = self.stack.len().saturating_sub(n); if at < self.stack.len() { self.stack.remove(at) } else { NULL } }
    fn pop_n(&mut self, n: usize, reverse: bool) -> Vec<Link> {
        let mut v: Vec<Link> = (0..n).map(|_| self.pop()).collect();
        if !reverse { v.reverse(); }
        v
    }
    fn push_node(&mut self, name: usize, count: i32) {
        let n = count.unsigned_abs() as usize;
        let sons = self.pop_n(n, count < 0);
        let l = self.new_node(name, sons, n, n as u16);
        self.push(l);
    }
    fn make_node(&mut self, name: usize, count: i32) -> Link { self.push_node(name, count); self.pop() }
    fn push_list(&mut self, size: i32) {
        let n = size.unsigned_abs() as usize;
        match n {
            1 => {}
            0 => self.push(NULL),
            _ => {
                let sons = self.pop_n(n, size < 0);
                let (n_sons, words) = if n <= MAX_N_SONS { (n, n as u16) } else { (0, n as u16 + 1) };
                let l = self.new_node(0, sons, n_sons, words);
                self.push(l);
            }
        }
    }
    fn push_proper_list(&mut self, size: i32) {
        if (-1..=1).contains(&size) {
            let sons = if size == 0 { Vec::new() } else { vec![self.pop()] };
            let l = self.new_node(0, sons, size.unsigned_abs() as usize, 1);
            self.push(l);
        } else {
            self.push_list(size);
        }
    }
    fn node_mut(&mut self, l: &Link) -> Option<&mut Node> {
        match l { Link::Subtree(i) if *i != 0 => self.nodes.get_mut(*i), _ => None }
    }
    fn set_attr(&mut self, attr: usize, v: bool) -> Result<()> {
        let t = self.stack.last().cloned().unwrap_or(NULL);
        match self.node_mut(&t) { Some(n) => { n.attr[attr - 1] = v; Ok(()) } None => bail!("SetAttr on a leaf") }
    }
    fn set_info(&mut self, info: i32) {
        let t = self.stack.last().cloned().unwrap_or(NULL);
        if let Some(n) = self.node_mut(&t) { n.info = info; }
    }
    fn op_name(&self, t: &Link) -> usize {
        match t { Link::Subtree(i) => self.nodes[*i].name, _ => op("none") as usize }
    }
    fn list_length(&self, t: &Link) -> usize {
        match t {
            Link::Subtree(0) => 0,
            Link::Subtree(i) => if self.nodes[*i].name != 0 { 1 } else { self.nodes[*i].sons.len() },
            _ => 1,
        }
    }
    fn free_node(&mut self, i: usize) {
        if i == 0 { return; }
        let sons = self.nodes[i].sons.clone();
        for s in &sons { if let Link::Subtree(j) = s { self.free_node(*j); } }
        let n = &self.nodes[i];
        let words = if n.name == 0 && n.n_sons == 0 { n.sons.len() as u16 + 1 } else { n.n_sons as u16 };
        let index = n.index;
        self.free_chunk(index, 2 + words);
    }
}

// ------------------------------------------------------------------ the compiler state for pass 1

pub struct Options { pub tree: bool }

pub struct Outcome { pub log: String, pub tree: Option<String>, pub errors: u32, pub lines: u32 }

struct Lit { words: Vec<u16> }

struct P1 {
    t: Table,
    src: Vec<u8>,
    // Scanner
    pos: usize,
    ch: u8,
    q_dot: bool,
    n_lines: u32,
    n_errors: u32,
    // symbol and literal tables (SymbolOps.EnterString, LiteralOps)
    hash: Vec<String>,
    hash_map: HashMap<String, u32>,
    lits: Vec<Lit>,
    lit_map: HashMap<Vec<u16>, u32>,
    strings: Vec<String>,
    // Parser
    s: Vec<u16>,
    l: Vec<u32>,
    v: Vec<Value>,
    q: Vec<Action>,
    top: usize,
    input_symbol: u16,
    input_value: Value,
    input_loc: u32,
    last_token: Token,
    recovering: bool,
    // Pass1T
    tree: TreeStore,
    public: bool,
    machine_dep: bool,
    trusted: bool,
    checked: bool,
    safety: bool,
    md_status: i32,
    // error recovery
    rec: Recovery,
    log: String,
}

const NOT_MD: i32 = 0;
const DEFAULT_MD: i32 = 0x8000 | 0x4000 | 0x1000;

impl P1 {
    fn new(src: Vec<u8>) -> P1 {
        let mut p = P1 {
            t: Table::load(), src, pos: 0, ch: 0, q_dot: false, n_lines: 0, n_errors: 0,
            hash: vec![String::new()], hash_map: HashMap::new(), lits: Vec::new(), lit_map: HashMap::new(), strings: Vec::new(),
            s: vec![0; 512], l: vec![0; 512], v: vec![Value::default(); 512], q: Vec::new(), top: 0,
            input_symbol: 0, input_value: Value::default(), input_loc: 0, last_token: Token::default(), recovering: false,
            tree: TreeStore::new(), public: false, machine_dep: false, trusted: false, checked: false, safety: false,
            md_status: NOT_MD, rec: Recovery::default(), log: String::new(),
        };
        p.ch = p.src.first().copied().unwrap_or(0);
        p
    }

    fn enter_string(&mut self, s: &str) -> u32 {
        if let Some(&h) = self.hash_map.get(s) { return h; }
        self.hash.push(s.to_string());
        let h = self.hash.len() as u32 - 1;
        self.hash_map.insert(s.to_string(), h);
        h
    }
    fn find_lit(&mut self, words: Vec<u16>) -> u32 {
        if let Some(&i) = self.lit_map.get(&words) { return i; }
        self.lits.push(Lit { words: words.clone() });
        let i = self.lits.len() as u32 - 1;
        self.lit_map.insert(words, i);
        i
    }

    // ---------------------------------------------------------------- Scanner

    fn next_char(&mut self) { self.pos += 1; self.ch = self.src.get(self.pos).copied().unwrap_or(0); }
    fn at_end(&self) -> bool { self.pos + 1 >= self.src.len() }
    fn is_cr(c: u8) -> bool { c == b'\r' || c == b'\n' }

    /// Scanner.Atom.
    fn atom(&mut self) -> Token {
        enum Exit { GetNext, GotNext, EndFile }
        let mut tok = Token::default();
        loop {
            let mut exit = None;
            while self.ch <= b' ' {
                if self.ch == 0 {
                    if self.at_end() { exit = Some(Exit::EndFile); break; }
                    self.next_char();
                    if self.ch == 0 { exit = Some(Exit::EndFile); break; }
                    continue;
                }
                if Self::is_cr(self.ch) { self.n_lines += 1; }
                if self.at_end() { exit = Some(Exit::EndFile); break; }
                self.next_char();
            }
            tok.index = self.pos as u32;
            tok.value = Value::default();
            let exit = match exit {
                Some(e) => e,
                None => match self.ch {
                    b'a'..=b'z' => {
                        let mut id = Vec::new();
                        loop {
                            id.push(self.ch);
                            self.next_char();
                            if !self.ch.is_ascii_alphanumeric() { break; }
                        }
                        tok.class = TOKEN_ID;
                        tok.value.r = self.enter_string(&String::from_utf8_lossy(&id));
                        Exit::GotNext
                    }
                    b'A'..=b'Z' => {
                        let mut id = Vec::new();
                        let mut u_id = true;
                        let first = self.ch as u32;
                        let mut last = first;
                        loop {
                            id.push(self.ch);
                            self.next_char();
                            match self.ch {
                                b'A'..=b'Z' | b'0'..=b'9' => last = self.ch as u32,
                                b'a'..=b'z' => u_id = false,
                                _ => break,
                            }
                        }
                        let mut keyword = None;
                        if u_id {
                            let mut h = (((first * 128 - first) + last) % LAST_HASH_INDEX + 1) as usize;
                            loop {
                                let (j, link) = self.t.hash_tab(h);
                                if j == 0 { break; }
                                let s2 = self.t.vocab_index(j as usize - 1);
                                if self.t.vocab_index(j as usize) - s2 == id.len() && (0..id.len()).all(|k| id[k] == self.t.vocab_char(s2 + k)) {
                                    keyword = Some(j);
                                    break;
                                }
                                if link == 0 { break; }
                                h = link;
                            }
                        }
                        match keyword {
                            Some(j) => tok.class = j,
                            None => { tok.class = TOKEN_ID; tok.value.r = self.enter_string(&String::from_utf8_lossy(&id)); }
                        }
                        Exit::GotNext
                    }
                    b'0'..=b'9' => {
                        let (class, value, valid) = self.collect_number(Vec::new(), false);
                        tok.class = class;
                        tok.value = value;
                        if !valid { self.scan_error("invalid number", tok.index); }
                        Exit::GotNext
                    }
                    b',' | b';' | b':' | b'_' | b'#' | b'+' | b'*' | b'/' | b'^' | b'@' | b'!' | b'(' | b')' | b'[' | b']' | b'{' | b'}' => {
                        tok.class = self.t.scan_tab(self.ch);
                        Exit::GetNext
                    }
                    b'\'' => {
                        self.next_char();
                        let (c, valid, advance) = self.escape();
                        if !valid { self.scan_error("invalid escape sequence", tok.index + 1); }
                        tok.class = TOKEN_CHAR;
                        tok.value.r = self.find_lit(vec![c as u16]);
                        if advance { Exit::GetNext } else { Exit::GotNext }
                    }
                    b'"' => {
                        let mut buf: Vec<u8> = Vec::new();
                        let mut advance = true;
                        let mut eof = false;
                        loop {
                            if advance {
                                if self.at_end() { eof = true; break; }
                                self.next_char();
                            }
                            if self.ch == b'"' {
                                self.next_char();
                                if self.ch != b'"' { break; }
                            }
                            if buf.len() > 4000 { self.scan_error("string unterminated or too long", tok.index); buf.clear(); }
                            let (c, valid, adv) = self.escape();
                            advance = adv;
                            buf.push(c);
                            if !valid { let at = self.pos as u32; self.scan_error("invalid escape sequence", at); }
                        }
                        if eof {
                            self.scan_error("string unterminated or too long", tok.index);
                            self.pos = self.src.len();
                            self.ch = 0;
                        }
                        self.strings.push(buf.iter().map(|&b| b as char).collect());
                        tok.value.r = self.strings.len() as u32 - 1;
                        if self.ch == b'l' || self.ch == b'L' { tok.class = TOKEN_LSTR; Exit::GetNext } else {
                            tok.class = TOKEN_STR;
                            if self.ch == b'g' || self.ch == b'G' { Exit::GetNext } else { Exit::GotNext }
                        }
                    }
                    b'-' => {
                        self.next_char();
                        if self.ch != b'-' {
                            tok.class = TOKEN_MINUS;
                            Exit::GotNext
                        } else {
                            self.ch = 0;
                            let mut end_file = false;
                            loop {
                                let p_char = self.ch;
                                if self.at_end() { end_file = true; break; }
                                self.next_char();
                                if self.ch == b'-' && p_char == b'-' { break; }
                                if Self::is_cr(self.ch) { self.n_lines += 1; break; }
                            }
                            if end_file { Exit::EndFile } else { self.next_char(); continue; }
                        }
                    }
                    b'.' => {
                        if self.q_dot {
                            self.q_dot = false;
                            tok.index -= 1;
                            tok.class = TOKEN_DOTS;
                            Exit::GetNext
                        } else {
                            self.next_char();
                            match self.ch {
                                b'.' => { tok.class = TOKEN_DOTS; Exit::GetNext }
                                b'0'..=b'9' => {
                                    let (class, value, valid) = self.collect_number(vec![b'.'], true);
                                    tok.class = class;
                                    tok.value = value;
                                    if !valid { self.scan_error("invalid number", tok.index); }
                                    Exit::GotNext
                                }
                                _ => { tok.class = TOKEN_DOT; Exit::GotNext }
                            }
                        }
                    }
                    b'=' => {
                        self.next_char();
                        if self.ch == b'>' { tok.class = TOKEN_ARROW; Exit::GetNext } else { tok.class = TOKEN_EQUAL; Exit::GotNext }
                    }
                    b'<' => {
                        self.next_char();
                        match self.ch {
                            b'=' => { tok.class = TOKEN_LE; Exit::GetNext }
                            b'<' => { if self.scan_comment() { Exit::EndFile } else { continue; } }
                            _ => { tok.class = TOKEN_LESS; Exit::GotNext }
                        }
                    }
                    0o253 => { if self.scan_comment() { Exit::EndFile } else { continue; } }
                    b'>' => {
                        self.next_char();
                        if self.ch == b'=' { tok.class = TOKEN_GE; Exit::GetNext } else { tok.class = TOKEN_GREATER; Exit::GotNext }
                    }
                    0o254 => { tok.class = self.t.scan_tab(b'_'); Exit::GetNext }
                    0o255 => { tok.class = self.t.scan_tab(b'^'); Exit::GetNext }
                    0o264 => { tok.class = self.t.scan_tab(b'*'); Exit::GetNext }
                    0o270 => { tok.class = self.t.scan_tab(b'/'); Exit::GetNext }
                    c => {
                        tok.class = self.t.scan_tab(c);
                        if tok.class != 0 { Exit::GetNext } else {
                            self.next_char();
                            self.scan_error("invalid character", tok.index);
                            continue;
                        }
                    }
                },
            };
            match exit {
                Exit::GetNext => self.next_char(),
                Exit::GotNext => {}
                Exit::EndFile => {
                    tok.class = END_MARKER;
                    tok.index = self.pos as u32;
                    tok.value = Value::default();
                    self.pos = self.src.len();
                    self.ch = 0;
                }
            }
            return tok;
        }
    }

    /// The <<...>> comment; true at end of file.
    fn scan_comment(&mut self) -> bool {
        #[derive(PartialEq)]
        enum St { Plain, Left, Right }
        let mut state = St::Plain;
        let mut nest = 1;
        loop {
            if self.at_end() { return true; }
            self.next_char();
            match self.ch {
                b'>' => match state {
                    St::Plain | St::Left => state = St::Right,
                    St::Right => { state = St::Plain; nest -= 1; if nest == 0 { break; } }
                },
                b'<' => match state {
                    St::Plain | St::Right => state = St::Left,
                    St::Left => { state = St::Plain; nest += 1; }
                },
                0o253 => { state = St::Plain; nest += 1; }
                0o273 => { state = St::Plain; nest -= 1; if nest == 0 { break; } }
                _ => state = St::Plain,
            }
        }
        self.next_char();
        false
    }

    /// Scanner.Escape.
    fn escape(&mut self) -> (u8, bool, bool) {
        let mut c = self.ch;
        let (mut valid, mut advance) = (true, true);
        if c == b'\\' {
            self.next_char();
            match self.ch {
                b'n' | b'N' | b'r' | b'R' => c = b'\r',
                b'l' | b'L' => c = b'\n',
                b't' | b'T' => c = b'\t',
                b'b' | b'B' => c = 8,
                b'f' | b'F' => c = 12,
                b'\'' | b'"' | b'\\' => c = self.ch,
                b'0'..=b'7' => {
                    let (mut nc, mut v) = (0, 0u32);
                    loop {
                        if !(b'0'..=b'7').contains(&self.ch) { valid = false; advance = false; break; }
                        v = 8 * v + (self.ch - b'0') as u32;
                        nc += 1;
                        if nc == 3 { break; }
                        self.next_char();
                    }
                    if v > 0o377 { valid = false; v = 0; }
                    c = v as u8;
                }
                _ => { valid = false; advance = false; }
            }
        }
        (c, valid, advance)
    }

    /// Scanner.CollectNumber.
    fn collect_number(&mut self, mut buf: Vec<u8>, mut float: bool) -> (u16, Value, bool) {
        let mut hex_count = 0;
        let mut hex_sig = [false; 8];
        loop {
            match self.ch {
                b'0'..=b'9' => { buf.push(self.ch); self.next_char(); }
                b'e' | b'E' => {
                    hex_sig[4] = true;
                    hex_count += 1;
                    buf.push(self.ch);
                    self.next_char();
                    if (hex_count == 1 && self.ch == b'+') || self.ch == b'-' { float = true; buf.push(self.ch); self.next_char(); }
                }
                b'a'..=b'f' => { hex_sig[(self.ch - b'a') as usize] = true; hex_count += 1; buf.push(self.ch); self.next_char(); }
                b'A'..=b'F' => { hex_sig[(self.ch - b'A') as usize] = true; hex_count += 1; buf.push(self.ch); self.next_char(); }
                b'h' | b'H' => { hex_sig[7] = true; hex_count += 1; buf.push(self.ch); self.next_char(); }
                b'.' => {
                    if hex_count != 0 || float { break; }
                    self.next_char();
                    if self.ch == b'.' { self.q_dot = true; break; }
                    float = true;
                    buf.push(b'.');
                }
                _ => break,
            }
        }
        buf.push(0);
        let mut class = TOKEN_LNUM;
        let (v, valid);
        if float {
            class = TOKEN_FLNUM;
            (v, valid) = scan_floating(&buf);
        } else if hex_sig[7] {
            (v, valid) = scan_radix(&buf, 16, b'h');
        } else {
            match hex_count {
                0 => (v, valid) = scan_radix(&buf, 10, b'd'),
                1 => {
                    let k = hex_sig.iter().position(|&b| b).unwrap_or(0);
                    match k {
                        1 => (v, valid) = scan_radix(&buf, 8, b'b'),
                        2 => { class = TOKEN_CHAR; (v, valid) = scan_octal_char(&buf); }
                        3 => (v, valid) = scan_radix(&buf, 10, b'd'),
                        4 => { class = TOKEN_FLNUM; (v, valid) = scan_floating(&buf); }
                        _ => (v, valid) = scan_radix(&buf, 16, b'h'),
                    }
                }
                _ => (v, valid) = scan_radix(&buf, 16, b'h'),
            }
        }
        let mut value = Value::default();
        match class {
            TOKEN_CHAR => value.r = self.find_lit(vec![v as u16]),
            TOKEN_FLNUM => value.r = self.find_lit(vec![v as u16, (v >> 16) as u16]),
            _ => {
                if v > 0xFFFF { value.r = self.find_lit(vec![v as u16, (v >> 16) as u16]); } else { class = TOKEN_NUM; value.r = self.find_lit(vec![v as u16]); }
            }
        }
        (class, value, valid)
    }

    fn scan_error(&mut self, msg: &str, index: u32) {
        self.n_errors += 1;
        let ctx = self.error_context(msg, index);
        self.log.push_str(&ctx);
        self.log.push('\n');
    }

    /// Scanner.ErrorContext.
    fn error_context(&self, msg: &str, index: u32) -> String {
        let origin = (index as usize).min(self.src.len());
        let mut start = origin;
        let mut line_index = origin;
        for _ in 1..=100 {
            if line_index == 0 { break; }
            line_index -= 1;
            if Self::is_cr(self.src[line_index]) { break; }
            start = line_index;
        }
        let mut out = String::new();
        for &c in self.src[start..].iter().take(100) {
            if Self::is_cr(c) || c == 0x1A { break; }
            out.push(c as char);
        }
        out.push('\n');
        for &c in &self.src[start..origin] { out.push(if c == b'\t' { '\t' } else { ' ' }); }
        let _ = writeln!(out, "\u{2191} {msg} [{origin}]");
        out
    }

    fn reset_scan_index(&mut self, index: u32) -> bool {
        self.pos = index as usize;
        self.ch = self.src.get(self.pos).copied().unwrap_or(0);
        true
    }

    // ---------------------------------------------------------------- Parser

    fn input(&mut self) -> Token {
        if self.recovering { self.recover_input() } else { self.atom() }
    }

    fn ensure(&mut self, n: usize) {
        if n >= self.s.len() {
            let len = n + 256;
            self.s.resize(len, 0);
            self.l.resize(len, 0);
            self.v.resize(len, Value::default());
        }
    }

    /// Parser.Parse.
    fn parse(&mut self) -> Result<(bool, u32)> {
        let mut n_errors = 0u32;
        let mut complete = true;
        let (mut i, mut valid) = (0usize, 0usize);
        self.top = 0;
        self.q.clear();
        let mut current = INITIAL_STATE;
        self.s[0] = current;
        self.last_token.class = 0;
        self.input_symbol = INITIAL_SYMBOL;
        self.input_value = Value::default();
        self.input_loc = 0;
        while current != FINAL_STATE {
            let start = self.t.t_start(current);
            let found = (start..start + self.t.t_length(current)).find(|&k| {
                let s = self.t.t_symbol(k);
                s == self.input_symbol || s == DEFAULT_MARKER
            });
            match found {
                Some(t_i) => {
                    let mut action = self.t.t_action(t_i);
                    if !action.reduce() {
                        if !self.q.is_empty() {
                            for k in valid + 1..=i { self.s[k] = self.s[self.top + (k - valid)]; }
                            let top = self.top;
                            self.process_queue(top)?;
                        }
                        i += 1;
                        self.top = i;
                        valid = i;
                        self.ensure(i);
                        self.last_token.class = self.input_symbol;
                        self.v[i] = self.input_value;
                        self.l[i] = self.input_loc;
                        let t = self.input();
                        self.input_symbol = t.class;
                        self.input_value = t.value;
                        self.input_loc = t.index;
                    }
                    while action.tag() != SCAN {
                        self.q.push(action);
                        i -= action.p_length() as usize;
                        current = self.s[if i > valid { self.top + (i - valid) } else { valid = i; i }];
                        let lhs = self.t.lhs(action.transition());
                        action = self.t.nt_entry(current, lhs);
                        i += 1;
                    }
                    let m = self.top + (i - valid);
                    self.ensure(m);
                    current = action.transition();
                    self.s[m] = current;
                }
                None => {
                    self.last_token.value = self.v[self.top];
                    self.last_token.index = self.l[self.top];
                    self.top = self.top.saturating_sub(1);
                    n_errors += 1;
                    complete = self.syntax_error(n_errors > 25);
                    i = self.top;
                    valid = self.top;
                    self.q.clear();
                    self.last_token.class = 0;
                    current = self.s[i];
                    let t = self.input();
                    self.input_symbol = t.class;
                    self.input_value = t.value;
                    self.input_loc = t.index;
                    if !complete { break; }
                }
            }
        }
        if complete {
            let top = self.top;
            self.process_queue(top)?;
        }
        Ok((complete, n_errors + self.n_errors))
    }
}

// ------------------------------------------------------------------ number scanning

fn scan_radix(s: &[u8], radix: u64, mark: u8) -> (u32, bool) {
    let at = |i: usize| s.get(i).copied().unwrap_or(0);
    let digit = |c: u8| -> Option<u64> {
        let d = match c { b'0'..=b'9' => (c - b'0') as u64, b'A'..=b'F' => (c - b'A' + 10) as u64, b'a'..=b'f' => (c - b'a' + 10) as u64, _ => return None };
        if d < radix { Some(d) } else { None }
    };
    let append = |v: u64, d: u64| -> (u64, bool) {
        let ok = match radix {
            10 => v < 429_496_729 || (v == 429_496_729 && d <= 5),
            8 => v <= 0o3777777777,
            _ => v <= 0o1777777777,
        };
        ((v * radix + d) & 0xFFFF_FFFF, ok)
    };
    let mut valid = true;
    let mut v: u64 = 0;
    let mut i = 0;
    if !at(0).is_ascii_digit() { valid = false; }
    while let Some(d) = digit(at(i)) {
        if valid { (v, valid) = append(v, d); }
        i += 1;
    }
    let mut c = at(i);
    if c.to_ascii_lowercase() == mark {
        let mut scale: u32 = 0;
        loop {
            i += 1;
            c = at(i);
            if !c.is_ascii_digit() { break; }
            if valid {
                let d = (c - b'0') as u32;
                valid = scale < 6553 || (scale == 6553 && d <= 5);
                scale = (scale * 10 + d) & 0xFFFF;
            }
        }
        for _ in 0..scale { if !valid { break; } (v, valid) = append(v, 0); }
    }
    if c != 0 { valid = false; }
    (v as u32, valid)
}

fn scan_octal_char(s: &[u8]) -> (u32, bool) {
    let at = |i: usize| s.get(i).copied().unwrap_or(0);
    let mut valid = true;
    let mut v: u64 = 0;
    let mut i = 0;
    if !(b'0'..=b'7').contains(&at(0)) { valid = false; }
    while (b'0'..=b'7').contains(&at(i)) {
        if valid { valid = v <= 0o3777777777; v = (v * 8 + (at(i) - b'0') as u64) & 0xFFFF_FFFF; }
        i += 1;
    }
    let mut c = at(i);
    if c == b'c' || c == b'C' { i += 1; c = at(i); } else { valid = false; }
    if c != 0 || v > 0o377 { valid = false; }
    (v as u32, valid)
}

/// Scanner.ScanFloating with IeeeFloat.PairToReal.
fn scan_floating(s: &[u8]) -> (u32, bool) {
    let at = |i: usize| s.get(i).copied().unwrap_or(0);
    let valid_fraction = |v: u64, c: u8| v < 214_748_364 || (v == 214_748_364 && c - b'0' <= 7);
    let mut valid = true;
    let mut v: u64 = 0;
    let mut exp: i32 = 0;
    let mut i = 0;
    while at(i).is_ascii_digit() {
        valid = valid && valid_fraction(v, at(i));
        if valid { v = v * 10 + (at(i) - b'0') as u64; } else { exp += 1; }
        i += 1;
    }
    let mut c = at(i);
    if c == b'.' {
        i += 1;
        if !at(i).is_ascii_digit() { valid = false; }
        while at(i).is_ascii_digit() {
            valid = valid && valid_fraction(v, at(i));
            if valid { v = v * 10 + (at(i) - b'0') as u64; exp -= 1; }
            i += 1;
        }
        c = at(i);
    }
    valid = true;
    if c == b'e' || c == b'E' {
        let mut scale: i32 = 0;
        let mut minus = false;
        i += 1;
        match at(i) { b'+' => i += 1, b'-' => { minus = true; i += 1; } _ => {} }
        if !at(i).is_ascii_digit() { valid = false; }
        while at(i).is_ascii_digit() {
            if valid { valid = scale < 6553 || (scale == 6553 && at(i) - b'0' <= 5); scale = scale * 10 + (at(i) - b'0') as i32; }
            i += 1;
        }
        c = at(i);
        exp = if minus { exp - scale } else { exp + scale };
    }
    if c != 0 { valid = false; }
    let f = (v as f64 * 10f64.powi(exp)) as f32;
    if !f.is_finite() { valid = false; }
    (f.to_bits(), valid)
}

// ------------------------------------------------------------------ Pass1T

impl P1 {
    fn bool_v(&self, k: usize) -> bool { self.v[k].s & 1 != 0 }
    fn set_bool_v(&mut self, k: usize, b: bool) { self.v[k].s = b as i32; }
    fn op_v(&self, k: usize) -> i32 { self.v[k].s }
    fn set_op_v(&mut self, k: usize, o: &str) { self.v[k].s = op(o); }
    fn push_hash_v(&mut self, k: usize) { let r = self.v[k].r; self.tree.push(Link::Hash(r)); }
    fn push_lit_v(&mut self, k: usize) { let r = self.v[k].r; self.tree.push(Link::Word(r)); }
    fn push_string_lit_v(&mut self, k: usize) { let r = self.v[k].r; self.tree.push(Link::Str(r)); }
    fn push_node(&mut self, name: &str, count: i32) { self.tree.push_node(op(name) as usize, count); }
    fn push_node_v(&mut self, k: usize, count: i32) { let n = self.v[k].s as usize; self.tree.push_node(n, count); }
    fn push_list_v(&mut self, k: usize) { let n = self.v[k].s; self.tree.push_list(n); }
    fn push_proper_list_v(&mut self, k: usize) { let n = self.v[k].s; self.tree.push_proper_list(n); }
    fn set_attr(&mut self, a: usize, b: bool) -> Result<()> { self.tree.set_attr(a, b) }
    fn set_attr_v(&mut self, a: usize, k: usize) -> Result<()> { let b = self.bool_v(k); self.tree.set_attr(a, b) }
    fn set_attrs(&mut self, a: bool, b: bool, c: bool) -> Result<()> { self.set_attr(1, a)?; self.set_attr(2, b)?; self.set_attr(3, c) }
    fn link_to_source(&mut self, k: usize) { let i = self.l[k] as i32; self.tree.set_info(i); }
    fn push_field(&mut self, id: u32, type_: Link, default: Link, top: usize) -> Result<()> {
        self.tree.push(Link::Hash(id));
        self.tree.push(type_);
        self.tree.push(default);
        self.push_node("decl", 3);
        self.link_to_source(top);
        let p = self.public;
        self.set_attrs(false, p, false)
    }
    fn anon_field(&mut self, type_: Link, default: Link, top: usize) -> Result<()> { self.push_field(0, type_, default, top) }
    fn negated_v(&self, k: usize) -> i32 {
        let o = NODE_NAMES[self.v[k].s as usize];
        op(match o { "relE" => "relN", "relN" => "relE", "relL" => "relGE", "relGE" => "relL", "relG" => "relLE", "relLE" => "relG", "in" => "notin", "notin" => "in", x => x })
    }
    fn id_of_lock(&mut self) -> u32 { self.enter_string("LOCK") }
    fn md_v(&self, k: usize) -> i32 { self.v[k].s }

    /// Pass1T.ProcessQueue.
    fn process_queue(&mut self, mut top: usize) -> Result<()> {
        let queue = std::mem::take(&mut self.q);
        for a in queue {
            top = top + 1 - a.p_length() as usize;
            let rule = self.t.rule(a.transition());
            self.rule(rule, top, a.p_length())?;
        }
        Ok(())
    }

    fn rule(&mut self, rule: u16, top: usize, p_length: u16) -> Result<()> {
        match rule {
            0 => {}
            1 | 2 => {
                let b = if rule == 1 { 6 } else { 4 };
                if !self.bool_v(top + b) { self.tree.insert(NULL, 2); }
                self.tree.push(NULL);
                let t1 = self.tree.make_node(op("body") as usize, 4);
                let t2 = self.tree.extract(2);
                let e = self.tree.extract(5);
                self.tree.push(e);
                self.tree.push(t2);
                self.tree.push(t1);
                if rule == 1 {
                    let (c, t) = (self.checked, self.trusted);
                    self.set_attr(1, c)?;
                    self.set_attr(2, t)?;
                    self.trusted = self.bool_v(top + 4);
                    self.checked = self.bool_v(top + 5);
                }
                self.push_node("decl", 3);
                self.link_to_source(top + 1);
                self.set_attrs(true, true, false)?;
                self.push_node("module", 6);
                self.link_to_source(top);
                self.set_attr_v(1, top + 3)?;
            }
            3 => { self.push_string_lit_v(top + 3); self.push_hash_v(top); self.push_node("diritem", -3); self.link_to_source(top); }
            4 => { self.tree.push(NULL); self.push_hash_v(top); self.push_node("diritem", -3); self.link_to_source(top); }
            5 => { self.push_hash_v(top + 3); self.push_hash_v(top); self.push_node("diritem", -3); self.link_to_source(top); }
            6 => { self.safety = false; self.trusted = false; self.checked = false; }
            7 => {
                let t1 = self.tree.extract(4);
                let a = self.tree.extract(5);
                self.tree.push(a);
                let b = self.tree.extract(5);
                self.tree.push(b);
                self.push_node("programTC", 2);
                self.set_attr_v(1, top + 2)?;
                self.set_attr_v(3, top + 1)?;
                if !self.bool_v(top + 2) || t1 != NULL { self.tree.push(t1); } else {
                    let h = self.id_of_lock();
                    self.tree.push(Link::Hash(h));
                    self.tree.push(NULL);
                    self.push_node("lambda", -2);
                    self.set_attr(1, true)?;
                    let p = self.public;
                    self.set_attr(2, p)?;
                }
                self.machine_dep = false;
                self.md_status = NOT_MD;
            }
            8 => match p_length {
                0 => { self.public = false; self.set_bool_v(top, false); self.l[top] = self.input_loc; }
                1 => { self.public = false; self.set_bool_v(top, true); }
                _ => bail!("Pass1T: bad production length for rule 8"),
            },
            9 => {
                let t1 = self.tree.extract(3);
                let t2 = self.tree.pop();
                self.tree.push(NULL);
                self.tree.push(t2);
                self.push_node("definitionTC", 0);
                self.tree.push(t1);
                self.set_bool_v(top, false);
                self.machine_dep = false;
                self.md_status = NOT_MD;
            }
            10 => self.public = true,
            11 => { self.push_list_v(top + 2); self.tree.push(NULL); self.set_bool_v(top, true); }
            12 => { self.push_node("lambda", -2); self.set_attr(1, false)?; self.set_attr(2, false)?; }
            13 => { self.tree.push(NULL); self.push_node("decl", 3); self.link_to_source(top + 1); self.set_attrs(false, false, false)?; }
            14 => match p_length {
                1 => { self.push_hash_v(top); self.push_hash_v(top); self.push_node("item", 2); self.set_attr(1, false)?; self.link_to_source(top); }
                3 => { self.push_hash_v(top); self.push_hash_v(top + 2); self.push_node("item", 2); self.set_attr(1, true)?; self.link_to_source(top); }
                _ => bail!("Pass1T: bad production length for rule 14"),
            },
            15 => {
                if self.bool_v(top + 3) {
                    let t1 = self.tree.pop();
                    self.push_node("varTC", 1);
                    self.set_attrs(false, false, true)?;
                    self.push_node("longTC", 1);
                    self.tree.push(t1);
                }
                if self.op_v(top + 2) != op("none") { self.push_node_v(top + 2, 1); }
                self.push_node("decl", 3);
                self.link_to_source(top);
                self.set_attr_v(1, top + 5)?;
                let p = self.public;
                self.set_attr(2, p)?;
                self.public = self.bool_v(top + 1);
            }
            16 => {
                self.public = self.bool_v(top + 4);
                self.push_node("typedecl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(true, p, false)?;
                self.public = self.bool_v(top + 1);
            }
            17 => {
                self.push_node("opaqueTC", 1);
                self.tree.push(NULL);
                self.push_node("typedecl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(true, p, false)?;
                self.public = self.bool_v(top + 1);
            }
            18 => { let p = self.public; self.set_bool_v(top, p); self.public = true; }
            19 => { let p = self.public; self.set_bool_v(top, p); self.public = false; }
            20 => { let p = self.public; self.set_bool_v(top, p); }
            21 => self.set_op_v(top, "entry"),
            22 => self.set_op_v(top, "internal"),
            23 => { self.set_op_v(top, "none"); self.l[top] = self.input_loc; }
            24 => { self.push_hash_v(top); self.v[top].s = -1; }
            25 => { self.push_hash_v(top); self.push_node("item", -2); self.v[top].s = -1; }
            26 => { self.push_hash_v(top); self.v[top].s = self.v[top + 2].s - 1; }
            27 => {
                let n = -(self.v[top + 3].s - 1);
                let e = self.tree.extract(n as usize);
                self.tree.push(e);
                self.push_hash_v(top);
                self.push_node("item", -2);
                self.v[top].s = self.v[top + 3].s - 1;
            }
            28 => self.push_node("item", 2),
            29 => self.push_node("intCC", 2),
            30 => self.push_node("intCO", 2),
            31 => self.push_node("intOC", 2),
            32 => self.push_node("intOO", 2),
            33 => self.push_hash_v(top),
            34 => { self.push_hash_v(top); self.push_hash_v(top + 2); self.push_node("dot", 2); }
            35 => { self.push_hash_v(top + 2); self.push_node("dot", 2); }
            36 => { self.push_hash_v(top + 1); self.push_hash_v(top); self.push_node("discrimTC", 2); }
            37 => { self.push_hash_v(top); self.push_node("discrimTC", 2); }
            38 => { self.push_hash_v(top); self.push_node("apply", -2); }
            39 => self.push_node("apply", 2),
            40 => { self.tree.push(Link::Symbol("INTEGER")); self.push_node("subrangeTC", -2); }
            41 => { self.push_hash_v(top); self.push_node("subrangeTC", -2); }
            42 => self.push_node("subrangeTC", 2),
            43 => {
                self.push_list_v(top + 2);
                self.push_node("enumeratedTC", 1);
                let (p, m) = (self.public, self.machine_dep);
                self.set_attr(1, p)?;
                self.set_attr(2, m)?;
                self.machine_dep = self.bool_v(top);
            }
            44 => { self.push_hash_v(top); self.push_node("item", -2); }
            45 => { self.tree.push(Link::Hash(0)); self.push_node("item", -2); }
            46 => {
                let md_tree = self.tree.make_node(op("initlist") as usize, 0);
                let md = self.md_status;
                if let Some(n) = self.tree.node_mut(&md_tree) { n.info = md as i16 as i32; }
                if !self.bool_v(top + 1) {
                    self.tree.push(md_tree);
                    self.push_node("recordTC", 2);
                } else {
                    let t1 = self.tree.pop();
                    let n = self.tree.list_length(&t1);
                    self.v[top + 2].s = n as i32;
                    // UpdateList[t1, DetachItem], then FreeTree
                    match &t1 {
                        Link::Subtree(i) if *i != 0 && self.tree.nodes[*i].name == 0 => {
                            let sons = std::mem::take(&mut self.tree.nodes[*i].sons);
                            let k = sons.len();
                            for s in sons { self.tree.push(s); }
                            self.tree.nodes[*i].sons = vec![NULL; k];
                            self.tree.free_node(*i);
                        }
                        _ => self.tree.push(t1.clone()),
                    }
                    let s = self.v[top + 2].s + 1;
                    self.tree.push_list(s);
                    self.tree.push(md_tree);
                    self.push_node("monitoredTC", 2);
                }
                self.set_attr(1, self.md_status & 0x8000 != 0)?;
                self.set_attr_v(2, top + 3)?;
                self.md_status = self.md_v(top);
                self.set_attr(3, true)?;
            }
            47 => {
                let t2 = self.tree.make_node(op("pointerTC") as usize, 1);
                let t1 = self.tree.pop();
                self.tree.push(t2);
                self.set_attr_v(1, top)?;
                self.set_attr_v(2, top + 1)?;
                self.set_attr_v(3, top + 2)?;
                if t1 != NULL { self.tree.push(t1); self.push_node("subrangeTC", 2); }
            }
            48 => { self.push_node("varTC", 1); self.set_attrs(false, false, false)?; self.push_node("longTC", 1); }
            49 => { self.push_node("arrayTC", 2); self.set_attr_v(3, top)?; }
            50 => { self.push_node("arraydescTC", 1); self.set_attr_v(3, top + 2)?; }
            51 => { self.push_node_v(top + 1, 2); self.set_attr_v(3, top)?; }
            52 => { let s = self.safety; self.set_bool_v(top, s); self.l[top] = self.input_loc; }
            53 => { self.push_hash_v(top); self.push_node("relativeTC", -2); }
            54 => self.push_node("relativeTC", 2),
            55 => { self.push_node("zoneTC", 0); self.set_attr_v(1, top)?; self.set_attr(2, false)?; }
            56 => self.push_node("longTC", 1),
            57 => { self.push_hash_v(top + 2); self.push_node("frameTC", 1); }
            58 => {
                self.tree.push(Link::Symbol("LOCK"));
                let t = self.tree.pop();
                let h = self.id_of_lock();
                self.push_field(h, t, NULL, top)?;
                self.set_bool_v(top, true);
            }
            59..=62 => {
                // MDStatus: machineDep 0x8000, bitOption 0x4000, unitOption 0x3000
                let save = self.md_status;
                let (bit, unit) = match rule {
                    59 => (self.md_v(top) & 0x4000, self.md_v(top + 1) & 0x3000),
                    60 => (self.md_v(top + 1) & 0x4000, self.md_v(top) & 0x3000),
                    61 => (self.md_v(top) & 0x4000, 0x1000),
                    _ => (0x4000, self.md_v(top) & 0x3000),
                };
                self.md_status = (self.md_status & !0x7000) | 0x8000 | bit | unit;
                self.v[top].s = save;
            }
            63 => { self.v[top].s = self.md_status; self.md_status = DEFAULT_MD; }
            64 => { self.v[top].s = self.md_status; if self.md_status != NOT_MD { self.md_status = DEFAULT_MD; } }
            65 => self.v[top].s = 0x8000 | 0x4000,
            66 => self.v[top].s = 0x8000,
            67 => self.v[top].s = 0x8000,
            68 => self.v[top].s = 0x8000 | 0x1000,
            69 => self.v[top].s = 0x8000 | 0x2000,
            70 => { let m = self.machine_dep; self.set_bool_v(top, m); self.machine_dep = true; }
            71 => { let m = self.machine_dep; self.set_bool_v(top, m); }
            72 => { self.tree.push_list(0); self.set_bool_v(top, false); }
            73 => { self.push_list_v(top + 1); self.set_bool_v(top, false); }
            74 => { let n = self.v[top + 1].s + 1; self.tree.push_list(n); self.set_bool_v(top, true); }
            75 => { let t1 = self.tree.pop(); let t = self.tree.pop(); self.anon_field(t, t1, top)?; self.set_bool_v(top, true); }
            76 => {
                self.push_node("decl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(false, p, false)?;
                self.public = self.bool_v(top + 1);
            }
            77 => self.push_node("void", 0),
            78 => { self.push_node("void", 0); self.tree.push_list(2); }
            79 => {
                self.push_list_v(top + 3);
                self.push_node("unionTC", 2);
                let m = self.machine_dep;
                self.set_attr(1, m)?;
                self.set_attr_v(2, top + 1)?;
            }
            80 => {
                self.push_node("sequenceTC", 2);
                let m = self.machine_dep;
                self.set_attr(1, m)?;
                self.set_attr_v(2, top + 2)?;
                self.set_attr_v(3, top)?;
            }
            81 => {
                self.tree.push(NULL);
                self.push_node("decl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(false, p, false)?;
                self.public = self.bool_v(top + 1);
                self.set_bool_v(top, false);
            }
            82 => { let t = self.tree.pop(); self.anon_field(t, NULL, top)?; self.set_bool_v(top, false); }
            83 => { let t = self.tree.pop(); self.anon_field(t, NULL, top)?; self.set_bool_v(top, true); }
            84 => self.push_node("implicitTC", 0),
            85 => {
                self.push_node("variantTC", 1);
                let m = self.machine_dep;
                self.set_attr(1, m)?;
                self.set_attr_v(2, top + 2)?;
                self.set_attr(3, true)?;
                self.tree.push(NULL);
                self.push_node("typedecl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(true, p, false)?;
            }
            86 => { let t1 = self.tree.pop(); let t = self.tree.pop(); self.anon_field(t, t1, top)?; self.v[top].s = -1; }
            87 => { self.push_hash_v(top); let t = self.tree.pop(); self.anon_field(t, NULL, top)?; self.v[top].s = -1; }
            88 => { let t1 = self.tree.pop(); self.push_hash_v(top); let t = self.tree.pop(); self.anon_field(t, t1, top)?; self.v[top].s = -1; }
            89 => {
                let n = -(self.v[top + 3].s - 1) as usize;
                let t1 = self.tree.extract(n);
                let t = self.tree.extract(n);
                self.anon_field(t, t1, top)?;
                self.v[top].s = self.v[top + 3].s - 1;
            }
            90 => { self.push_hash_v(top); let t = self.tree.pop(); self.anon_field(t, NULL, top)?; self.v[top].s = self.v[top + 2].s - 1; }
            91 => {
                let n = -(self.v[top + 4].s - 1) as usize;
                let t1 = self.tree.extract(n);
                self.push_hash_v(top);
                let t = self.tree.pop();
                self.anon_field(t, t1, top)?;
                self.v[top].s = self.v[top + 4].s - 1;
            }
            92 => { self.tree.push(Link::Symbol("UNSPECIFIED")); self.set_bool_v(top, false); }
            93 => { let b = self.bool_v(top + 2); self.set_bool_v(top, b); }
            94 => self.set_op_v(top, "procTC"),
            95 => self.set_op_v(top, "portTC"),
            96 => self.set_op_v(top, "signalTC"),
            97 => self.set_op_v(top, "errorTC"),
            98 => self.set_op_v(top, "processTC"),
            99 => self.set_op_v(top, "programTC"),
            100 => { self.tree.push(NULL); self.set_bool_v(top, false); }
            101 => {
                if !self.bool_v(top + 4) { self.tree.insert(NULL, 2); }
                self.tree.push(NULL);
                self.push_node("body", 4);
                self.set_attr_v(3, top + 3)?;
                let (c, t) = (self.checked, self.trusted);
                self.set_attr(1, c)?;
                self.set_attr(2, t)?;
                self.trusted = self.bool_v(top + 1);
                self.checked = self.bool_v(top + 2);
                self.public = self.bool_v(top);
            }
            102 => self.push_node("signalinit", 0),
            103 => {
                self.push_proper_list_v(top + 6);
                self.push_node("inline", 1);
                let (c, t) = (self.checked, self.trusted);
                self.set_attr(1, c)?;
                self.set_attr(2, t)?;
                self.trusted = self.bool_v(top + 1);
                self.checked = self.bool_v(top + 2);
                self.public = self.bool_v(top);
            }
            104 => { let t = self.trusted; self.set_bool_v(top, t); }
            105 => { self.push_list_v(top); self.v[top].s = 1; }
            106 => { self.push_list_v(top + 2); self.v[top].s += 1; }
            107 => { self.tree.push(NULL); self.push_node("if", 3); self.link_to_source(top); }
            108 => { self.push_node("if", 3); self.link_to_source(top); }
            109 => {
                let t1 = self.tree.pop();
                self.push_proper_list_v(top + 1);
                self.tree.push(t1);
                if self.bool_v(top) { self.push_node("bind", 4) } else { self.push_node("case", 3) }
                self.link_to_source(top);
            }
            110 => {
                let t1 = self.tree.pop();
                self.tree.push(t1.clone());
                if self.tree.op_name(&t1) != op("apply") as usize {
                    self.tree.push(NULL);
                    self.push_node("apply", 2);
                    self.set_attr(1, false)?;
                }
                self.link_to_source(top);
            }
            111 => { self.push_node("assign", 2); self.link_to_source(top); }
            112 => { self.push_node("extract", 2); self.link_to_source(top); }
            113 => {
                if self.bool_v(top + 2) {
                    self.push_node("block", 2);
                    let (c, t) = (self.checked, self.trusted);
                    self.set_attr(1, c)?;
                    self.set_attr(2, t)?;
                    self.link_to_source(top + 2);
                } else if self.checked != self.bool_v(top + 1) || (!self.checked && self.trusted) {
                    self.push_node("checked", 1);
                    let (c, t) = (self.checked, self.trusted);
                    self.set_attr(1, c)?;
                    self.set_attr(2, t)?;
                    self.link_to_source(top + 2);
                }
                self.trusted = self.bool_v(top);
                self.checked = self.bool_v(top + 1);
                let t1 = self.tree.extract(2);
                if t1 != NULL { self.tree.push(t1); self.push_node("open", -2); self.link_to_source(top + 2); }
            }
            114 => {
                self.push_proper_list_v(top + 1);
                self.tree.push(NULL);
                if self.bool_v(top) { self.push_node("bind", 4) } else { self.push_node("case", 3) }
                self.link_to_source(top);
            }
            115 => {
                if self.bool_v(top + 3) {
                    let t1 = self.tree.pop();
                    let t2 = self.tree.pop();
                    self.push_node("block", 2);
                    let (c, t) = (self.checked, self.trusted);
                    self.set_attr(1, c)?;
                    self.set_attr(2, t)?;
                    self.link_to_source(top + 2);
                    self.tree.push(t2);
                    self.tree.push(t1);
                }
                self.push_node("do", 6);
                self.link_to_source(top);
            }
            116 => { self.push_node("exit", 0); self.link_to_source(top); }
            117 => { self.push_node("loop", 0); self.link_to_source(top); }
            118 => { self.push_hash_v(top + 1); self.push_node("goto", 1); self.link_to_source(top); }
            119 => { self.push_hash_v(top + 2); self.push_node("goto", 1); self.link_to_source(top); }
            120 => { self.push_node("return", 1); self.set_attr_v(3, top + 1)?; self.link_to_source(top); }
            121 => { self.push_node_v(top, 1); self.link_to_source(top); }
            122 => {
                if self.bool_v(top + 3) {
                    let t1 = self.tree.pop();
                    self.tree.push(NULL);
                    self.tree.push(t1);
                    self.push_node("free", 4);
                } else {
                    self.tree.push(NULL);
                    self.push_node("free", 3);
                }
                self.link_to_source(top);
            }
            123 => { self.push_node("wait", 1); self.link_to_source(top); }
            124 => { self.push_node("syserror", 0); self.link_to_source(top); }
            125 => { self.push_node("stop", 0); self.link_to_source(top); }
            126 => { self.push_node("null", 0); self.link_to_source(top); }
            127 => { self.push_node("resume", 1); self.set_attr_v(3, top + 1)?; self.link_to_source(top); }
            128 => { self.push_node("reject", 0); self.link_to_source(top); }
            129 => { self.push_node("continue", 0); self.link_to_source(top); }
            130 => { self.push_node("retry", 0); self.link_to_source(top); }
            131 => { self.push_node("dsk", 1); self.link_to_source(top); }
            132 => { self.push_node("lsk", 1); self.link_to_source(top); }
            133 => {
                if self.bool_v(top + 2) {
                    if self.bool_v(top + 1) {
                        let t1 = self.tree.pop();
                        self.push_node("block", 2);
                        let (c, t) = (self.checked, self.trusted);
                        self.set_attr(1, c)?;
                        self.set_attr(2, t)?;
                        self.link_to_source(top + 1);
                        self.tree.push(t1);
                    }
                    self.set_bool_v(top, false);
                    self.push_node("label", 2);
                    self.link_to_source(top);
                } else {
                    let b = self.bool_v(top + 1);
                    self.set_bool_v(top, b);
                }
            }
            134 => {
                self.push_list_v(top + 2);
                self.set_bool_v(top, false);
                if self.bool_v(top + 1) { self.push_node("enable", 2); self.link_to_source(top + 1); }
            }
            135 => {
                self.push_list_v(top + 4);
                let t1 = self.tree.pop();
                self.push_list_v(top + 2);
                self.tree.push(t1);
                if self.bool_v(top + 1) {
                    self.push_node("block", 2);
                    let c = self.checked;
                    self.set_attr(1, c)?;
                    self.set_attr(2, c)?;
                    self.link_to_source(top + 2);
                    self.push_node("enable", 2);
                    self.link_to_source(top + 1);
                    self.set_bool_v(top, false);
                } else {
                    self.set_bool_v(top, true);
                }
            }
            136 => { self.tree.push(Link::Hash(0)); self.push_node("item", -2); self.link_to_source(top); }
            137 => { self.push_hash_v(top); self.push_node("item", -2); self.link_to_source(top); }
            138 => { self.push_list_v(top + 1); self.set_bool_v(top, true); }
            139 => { self.push_node("item", 2); self.link_to_source(top); }
            140 => { self.tree.push(NULL); self.push_node_v(top, -2); }
            141 => { self.tree.push(NULL); self.push_node("relE", -2); }
            142 => {
                self.tree.push(NULL);
                self.push_node("cast", 1);
                self.push_node("decl", 3);
                self.link_to_source(top);
                let p = self.public;
                self.set_attrs(false, p, false)?;
            }
            143 => self.push_node("forseq", 3),
            144 => { self.tree.push(NULL); self.push_node_v(top + 2, 3); }
            145 => { self.tree.insert(NULL, 2); self.tree.push(NULL); self.push_node("upthru", -3); }
            146 => self.set_op_v(top, "downthru"),
            147 => self.set_op_v(top, "upthru"),
            148 => self.push_node("not", 1),
            149 => { self.tree.push(NULL); self.tree.push(NULL); }
            150 => { self.push_list_v(top + 1); self.tree.push(NULL); }
            151 => { let t1 = self.tree.pop(); self.push_list_v(top + 1); self.tree.push(t1); }
            _ => self.rule_cont(rule, top)?,
        }
        Ok(())
    }

    fn rule_cont(&mut self, rule: u16, top: usize) -> Result<()> {
        match rule {
            152 => { self.tree.push(NULL); self.push_node("catch", 2); self.set_bool_v(top, true); }
            153 => { self.tree.push(NULL); self.push_node("catch", -2); self.set_bool_v(top, true); }
            154 => {
                let t1 = self.tree.pop();
                self.push_list_v(top + 2);
                self.tree.push(t1);
                self.push_node("catch", 2);
                self.set_bool_v(top, true);
            }
            155 => self.tree.push(NULL),
            156 => { self.v[top].s += 1; self.tree.push(NULL); }
            157 => {
                let t1 = self.tree.pop();
                self.push_list_v(top);
                self.tree.push(t1);
                self.push_node("item", 2);
                self.link_to_source(top);
            }
            158 => {
                let t1 = self.tree.pop();
                if t1 == NULL { self.tree.push_proper_list(0) } else { self.tree.push(t1) }
                self.set_bool_v(top, false);
            }
            159 => { self.tree.push(NULL); self.l[top] = self.input_loc; self.set_bool_v(top, false); }
            160 => self.set_op_v(top, "signal"),
            161 => self.set_op_v(top, "error"),
            162 => self.set_op_v(top, "xerror"),
            163 => self.set_op_v(top, "start"),
            164 => self.set_op_v(top, "restart"),
            165 => self.set_op_v(top, "join"),
            166 => self.set_op_v(top, "notify"),
            167 => self.set_op_v(top, "broadcast"),
            168 => self.set_op_v(top, "xe"),
            169 => self.set_op_v(top, "xf"),
            170 => { self.push_hash_v(top); self.push_node("item", -2); }
            171 => self.push_node("void", 0),
            172 => self.push_node_v(top, 1),
            173 => self.push_node("ifx", 3),
            174 => {
                let t1 = self.tree.pop();
                self.push_proper_list_v(top + 1);
                self.tree.push(t1);
                if self.bool_v(top) { self.push_node("bindx", 4) } else { self.push_node("casex", 3) }
                self.link_to_source(top);
            }
            175 => self.push_node("assignx", 2),
            176 => self.push_node("extractx", 2),
            177 => self.push_node("syserrorx", 0),
            178 => self.push_node("or", 2),
            179 => self.push_node("and", 2),
            180 => self.push_node("not", 1),
            181 => self.push_node_v(top + 1, 2),
            182 => { self.v[top].s = self.negated_v(top + 1); }
            183 => self.set_op_v(top, "in"),
            184 => self.set_op_v(top, "relE"),
            185 => self.set_op_v(top, "relN"),
            186 => self.set_op_v(top, "relL"),
            187 => self.set_op_v(top, "relLE"),
            188 => self.set_op_v(top, "relG"),
            189 => self.set_op_v(top, "relGE"),
            190 => self.set_op_v(top, "plus"),
            191 => self.set_op_v(top, "minus"),
            192 => self.set_op_v(top, "times"),
            193 => self.set_op_v(top, "div"),
            194 => self.set_op_v(top, "mod"),
            195 => if self.op_v(top) == op("minus") { self.push_node("uminus", 1) },
            196 => self.push_lit_v(top),
            197 => { self.push_lit_v(top); self.push_node("mwconst", 1); self.set_attr(1, false)?; }
            198 => { self.push_lit_v(top); self.push_node("mwconst", 1); self.set_attr(1, true)?; }
            199 => self.push_string_lit_v(top),
            200 => { self.push_string_lit_v(top); self.push_node("llit", 1); }
            201 => { self.push_hash_v(top); self.push_node("atom", 1); }
            202 => { self.tree.push(NULL); self.push_node("nil", 1); }
            203 => { self.tree.push(NULL); self.push_node("apply", -2); self.set_attr(1, false)?; }
            204 => { self.push_list_v(top + 2); self.push_node_v(top, 1); }
            205 => { self.push_list_v(top + 2); self.push_node("val", 1); }
            206 => { self.push_list_v(top + 2); self.push_node("all", 1); }
            207 => { let n = if self.bool_v(top + 4) { 4 } else { 3 }; self.push_node("new", n); self.set_attr_v(1, top + 3)?; }
            208 => self.push_node_v(top, 1),
            209 => self.push_node_v(top + 1, 1),
            210 => { self.tree.push(NULL); self.push_node("size", 2); }
            211 => self.push_node("size", 2),
            212 => self.push_node("istype", 2),
            213 => self.push_node("addr", 1),
            214 => self.push_node("arraydesc", 1),
            215 => self.push_hash_v(top),
            216 => { self.push_lit_v(top); self.push_node("clit", 1); }
            217 => { let n = if self.bool_v(top + 4) { 3 } else { 2 }; self.push_node("narrow", n); }
            218 => self.push_node("loophole", 2),
            219 => { let n = if self.bool_v(top + 5) { 3 } else { 2 }; self.push_node("apply", n); self.set_attr(1, true)?; }
            220 => { let n = if self.bool_v(top + 2) { 3 } else { 2 }; self.push_node("apply", n); self.set_attr(1, false)?; }
            221 => { self.push_hash_v(top + 1); self.push_node("dot", 2); }
            222 => self.push_node("uparrow", 1),
            223 => {
                let t1 = self.tree.pop();
                self.push_list_v(top + 1);
                self.tree.push(t1);
                self.push_node("catch", 2);
                self.set_bool_v(top, true);
            }
            224 => self.set_op_v(top, "signalx"),
            225 => self.set_op_v(top, "errorx"),
            226 => self.set_op_v(top, "startx"),
            227 => self.set_op_v(top, "joinx"),
            228 => self.set_op_v(top, "create"),
            229 => self.set_op_v(top, "fork"),
            230 => self.set_op_v(top, "lengthen"),
            231 => self.set_op_v(top, "abs"),
            232 => self.set_op_v(top, "pred"),
            233 => self.set_op_v(top, "succ"),
            234 => self.set_op_v(top, "ord"),
            235 => self.set_op_v(top, "min"),
            236 => self.set_op_v(top, "max"),
            237 => self.set_op_v(top, "base"),
            238 => self.set_op_v(top, "length"),
            239 => self.set_op_v(top, "first"),
            240 => self.set_op_v(top, "last"),
            241 => self.set_op_v(top, "nil"),
            242 => self.tree.push_list(3),
            243 => self.tree.push(NULL),
            244 => self.tree.push_proper_list(0),
            245 => self.v[top].s = 0,
            246 => self.v[top].s = 1,
            247 => self.v[top].s += 1,
            248 => self.push_list_v(top),
            249 => self.push_list_v(top + 1),
            250 => self.set_bool_v(top, false),
            251 => self.set_bool_v(top, true),
            252 => { self.set_bool_v(top, false); self.l[top] = self.input_loc; }
            253 => {}
            254 => { self.tree.push(NULL); self.l[top] = self.input_loc; }
            255 => { let c = self.checked; self.set_bool_v(top, c); self.trusted = c; }
            r => bail!("Pass1T: no action for rule {r}"),
        }
        Ok(())
    }
}

// ------------------------------------------------------------------ syntax error recovery (Parser)

const ERROR_LIMIT_MIN_SCAN: usize = 4;
const MAX_SCAN_LIMIT: usize = 12;
const INSERT_LIMIT: usize = 2;
const DISCARD_LIMIT: usize = 10;
const TREE_SIZE: usize = 256;
const CHECK_SIZE: usize = MAX_SCAN_LIMIT + INSERT_LIMIT + 2;
const HASH_SIZE: usize = 256;

#[derive(Clone, Copy, Default)]
struct StackNode { father: usize, last: usize, state: u16, symbol: u16, a_leaf: bool, b_leaf: bool, link: usize }

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode { ATree, BTree, Checking }

#[derive(Clone, Copy)]
struct StackRep { leaf: usize, extension: u16 }

#[derive(Clone, Copy)]
struct Best { n_accepted: usize, n_passed: usize, node: usize, mode: Mode, n_discards: usize }

struct TreeFull;

struct Recovery {
    tree: Vec<StackNode>,
    next_node: usize,
    max_node: usize,
    tree_limit: usize,
    hash_table: Vec<usize>,
    mode: Mode,
    new_text: [Token; 1 + INSERT_LIMIT],
    insert_count: usize,
    source_text: Vec<Token>,
    scan_base: usize,
    scan_limit: usize,
    best: Best,
    level_start: [[usize; INSERT_LIMIT + 1]; 2],
    level_end: [[usize; INSERT_LIMIT + 1]; 2],
    r_top: usize,
}

impl Default for Recovery {
    fn default() -> Recovery {
        Recovery {
            tree: vec![StackNode::default(); TREE_SIZE], next_node: 1, max_node: 1, tree_limit: TREE_SIZE,
            hash_table: vec![0; HASH_SIZE], mode: Mode::Checking, new_text: [Token::default(); 3], insert_count: 0,
            source_text: vec![Token::default(); 1 + DISCARD_LIMIT + MAX_SCAN_LIMIT + INSERT_LIMIT], scan_base: 0, scan_limit: 0,
            best: Best { n_accepted: 0, n_passed: 1, node: 0, mode: Mode::ATree, n_discards: 0 },
            level_start: [[0; 3]; 2], level_end: [[0; 3]; 2], r_top: 0,
        }
    }
}

const AFTER: usize = 0;
const BEFORE: usize = 1;

impl P1 {
    fn allocate(&mut self, parent: usize, pred: usize, terminal: u16, state: u16) -> Result<usize, TreeFull> {
        let r = &mut self.rec;
        let index = r.next_node;
        if index >= r.tree_limit { return Err(TreeFull); }
        r.max_node = r.max_node.max(index);
        r.tree[index] = StackNode { father: parent, last: pred, state, symbol: terminal, a_leaf: false, b_leaf: false, link: 0 };
        r.next_node += 1;
        Ok(index)
    }

    fn link_hash(&mut self, n: usize) {
        let r = &mut self.rec;
        let h = r.tree[n].state as usize % HASH_SIZE;
        r.tree[n].link = r.hash_table[h];
        r.hash_table[h] = n;
    }

    fn existing_configuration(&self, stack: StackRep) -> usize {
        let r = &self.rec;
        let a_tree = match r.mode { Mode::ATree => true, Mode::BTree => false, Mode::Checking => return 0 };
        let mut n = r.hash_table[stack.extension as usize % HASH_SIZE];
        while n != 0 {
            if if a_tree { r.tree[n].a_leaf } else { r.tree[n].b_leaf } {
                let (mut s1, mut s2) = (stack.extension, r.tree[n].state);
                let (mut n1, mut n2) = (stack.leaf, r.tree[n].father);
                loop {
                    if s1 != s2 { break; }
                    if n1 == n2 { return n; }
                    s1 = r.tree[n1].state;
                    s2 = r.tree[n2].state;
                    n1 = r.tree[n1].father;
                    n2 = r.tree[n2].father;
                }
            }
            n = r.tree[n].link;
        }
        0
    }

    fn find_node(&mut self, parent: usize, pred: usize, state: u16) -> Result<usize, TreeFull> {
        let mut index = self.existing_configuration(StackRep { leaf: parent, extension: state });
        if index == 0 {
            index = self.allocate(parent, pred, 0, state)?;
            match self.rec.mode {
                Mode::ATree => { self.rec.tree[index].a_leaf = true; self.link_hash(index); }
                Mode::BTree => { self.rec.tree[index].b_leaf = true; self.link_hash(index); }
                Mode::Checking => {}
            }
        }
        Ok(index)
    }

    fn act_on_stack(&mut self, mut stack: StackRep, mut action: Action, n_scanned: usize) -> Result<StackRep, TreeFull> {
        let mut current_node = stack.leaf;
        let thread = stack.leaf;
        let mut count = n_scanned;
        let mut current_state;
        if stack.extension == NULL_STATE { current_state = self.rec.tree[current_node].state; } else { current_state = stack.extension; count += 1; }
        while action.tag() != SCAN {
            if count > action.p_length() as usize {
                current_node = self.find_node(current_node, thread, current_state)?;
                count -= 1;
            }
            while count != action.p_length() as usize { current_node = self.rec.tree[current_node].father; count += 1; }
            current_state = self.rec.tree[current_node].state;
            count = 1;
            let lhs = self.t.lhs(action.transition());
            action = self.t.nt_entry(current_state, lhs);
        }
        if count > 1 { current_node = self.find_node(current_node, thread, current_state)?; }
        stack.leaf = current_node;
        stack.extension = action.transition();
        Ok(stack)
    }

    fn parse_step(&mut self, mut stack: StackRep, input: u16) -> Result<StackRep, TreeFull> {
        let mut current_state = if stack.extension == NULL_STATE { self.rec.tree[stack.leaf].state } else { stack.extension };
        let mut scanned = false;
        while !scanned {
            let start = self.t.t_start(current_state);
            let found = (start..start + self.t.t_length(current_state)).find(|&k| { let s = self.t.t_symbol(k); s == input || s == DEFAULT_MARKER });
            let Some(t_i) = found else { return Ok(StackRep { leaf: 0, extension: NULL_STATE }) };
            let action = self.t.t_action(t_i);
            let count = if !action.reduce() { scanned = true; 1 } else { 0 };
            stack = self.act_on_stack(stack, action, count)?;
            current_state = stack.extension;
        }
        Ok(stack)
    }

    fn advance(&mut self) {
        let t = self.input();
        let r = &mut self.rec;
        if r.scan_limit < r.source_text.len() { r.source_text[r.scan_limit] = t; }
        r.scan_limit += 1;
    }

    fn recover_input(&mut self) -> Token {
        let r = &mut self.rec;
        if r.insert_count <= INSERT_LIMIT {
            let t = r.new_text[r.insert_count];
            r.insert_count += 1;
            t
        } else {
            let t = r.source_text.get(r.scan_base).copied().unwrap_or_default();
            r.scan_base += 1;
            if r.scan_base == r.scan_limit { self.recovering = false; }
            t
        }
    }

    fn right_scan(&mut self, node: usize) -> Result<bool, TreeFull> {
        let saved_next = self.rec.next_node;
        let saved_mode = self.rec.mode;
        let saved_limit = self.rec.tree_limit;
        let mut stack = StackRep { leaf: node, extension: NULL_STATE };
        let mut state = self.rec.tree[node].state;
        let mut n_accepted = 0;
        self.rec.mode = Mode::Checking;
        self.rec.tree_limit = TREE_SIZE;
        for i in self.rec.scan_base..self.rec.scan_limit {
            if state == FINAL_STATE {
                n_accepted = if self.rec.source_text[i].class == END_MARKER { self.rec.scan_limit - self.rec.scan_base } else { 0 };
                break;
            }
            let class = self.rec.source_text[i].class;
            stack = self.parse_step(stack, class)?;
            if stack.leaf == 0 { break; }
            n_accepted += 1;
            state = stack.extension;
        }
        let r = &mut self.rec;
        r.next_node = saved_next;
        r.tree_limit = saved_limit;
        r.mode = saved_mode;
        match saved_mode {
            Mode::ATree => if n_accepted + 1 > r.best.n_accepted + r.best.n_passed {
                r.best = Best { n_accepted, n_passed: 1, node, mode: Mode::ATree, n_discards: r.scan_base - 1 };
            },
            Mode::BTree => if n_accepted > r.best.n_accepted + r.best.n_passed {
                r.best = Best { n_accepted, n_passed: 0, node, mode: Mode::BTree, n_discards: r.scan_base };
            },
            Mode::Checking => {}
        }
        Ok(n_accepted >= MAX_SCAN_LIMIT)
    }

    fn add_leaf(&mut self, stack: StackRep, s: u16, thread: usize) -> Result<bool, TreeFull> {
        let save = self.rec.next_node;
        let stack = self.parse_step(stack, s)?;
        if stack.leaf == 0 || self.existing_configuration(stack) != 0 {
            self.rec.next_node = save;
            return Ok(false);
        }
        let leaf = self.allocate(stack.leaf, thread, s, stack.extension)?;
        match self.rec.mode { Mode::ATree => self.rec.tree[leaf].a_leaf = true, Mode::BTree => self.rec.tree[leaf].b_leaf = true, Mode::Checking => {} }
        self.link_hash(leaf);
        self.right_scan(leaf)
    }

    fn grow_tree(&mut self, p: usize, n: usize) -> Result<bool, TreeFull> {
        // (index, limit, stack)
        for i in self.rec.level_start[p][n - 1]..self.rec.level_end[p][n - 1] {
            if self.rec.tree[i].symbol == 0 && n != 1 { continue; }
            let mut rows: Vec<(usize, usize, StackRep)> = Vec::new();
            let mut stack = StackRep { leaf: i, extension: NULL_STATE };
            let mut state = self.rec.tree[i].state;
            loop {
                let t_i = self.t.t_start(state);
                let t_limit = t_i + self.t.t_length(state);
                rows.insert(0, (t_i, t_limit, stack));
                if t_i == t_limit || self.t.t_symbol(t_limit - 1) != DEFAULT_MARKER { break; }
                rows[0].1 -= 1;
                stack = self.act_on_stack(stack, self.t.t_action(t_limit - 1), 0)?;
                state = stack.extension;
            }
            loop {
                // NextRow: the row whose next symbol is smallest (first in list order on ties)
                let mut best: Option<(usize, u16)> = None;
                for (k, r) in rows.iter().enumerate() {
                    if r.0 < r.1 {
                        let s = self.t.t_symbol(r.0);
                        if best.is_none_or(|(_, t)| s < t) { best = Some((k, s)); }
                    }
                }
                let Some((k, s)) = best else { break };
                if self.add_leaf(rows[k].2, s, i)? { return Ok(true); }
                rows[k].0 += 1;
            }
        }
        Ok(false)
    }

    fn check_tree(&mut self, p: usize, n: usize) -> bool {
        for i in self.rec.level_start[p][n]..self.rec.level_end[p][n] {
            match self.right_scan(i) { Ok(true) => return true, Ok(false) | Err(TreeFull) => {} }
        }
        false
    }

    fn accept(&mut self) -> bool {
        let discard_base = self.rec.best.n_passed;
        self.rec.insert_count = 1 + INSERT_LIMIT;
        let mut p = self.rec.best.node;
        while p > self.rec.r_top {
            let s = self.rec.tree[p].symbol;
            if s != 0 {
                self.rec.insert_count -= 1;
                let ic = self.rec.insert_count;
                self.rec.new_text[ic] = Token { class: s, value: Value::default(), index: self.input_loc };
            }
            p = self.rec.tree[p].last;
        }
        self.rec.scan_base = discard_base;
        if self.rec.best.n_discards != 0 {
            self.log.push_str("Text deleted is: ");
            for _ in 1..=self.rec.best.n_discards {
                let c = self.rec.source_text[self.rec.scan_base].class;
                let s = format!(" {}", self.t.sym_text(c));
                self.log.push_str(&s);
                self.rec.scan_base += 1;
            }
        }
        if self.rec.insert_count <= INSERT_LIMIT {
            if self.rec.scan_base != discard_base { self.log.push('\n'); }
            self.log.push_str("Text inserted is: ");
            for j in self.rec.insert_count..=INSERT_LIMIT {
                let s = format!(" {}", self.t.sym_text(self.rec.new_text[j].class));
                self.log.push_str(&s);
            }
        }
        if discard_base == 1 {
            self.rec.insert_count -= 1;
            let ic = self.rec.insert_count;
            self.rec.new_text[ic] = self.rec.source_text[0];
        }
        let r = &self.rec;
        let success = if r.scan_base + r.best.n_accepted < r.scan_limit {
            let idx = r.source_text[r.scan_base + r.best.n_accepted].index;
            self.reset_scan_index(idx)
        } else { true };
        self.rec.scan_limit = self.rec.scan_base + self.rec.best.n_accepted;
        self.recovering = true;
        success
    }

    fn recover(&mut self) -> Result<(), TreeFull> {
        self.rec.tree_limit = TREE_SIZE - CHECK_SIZE;
        self.rec.hash_table.iter_mut().for_each(|h| *h = 0);
        self.rec.r_top = 0;
        self.rec.next_node = 1;
        self.rec.max_node = 1;
        self.rec.best.n_accepted = 0;
        self.rec.best.n_passed = 1;
        self.rec.best.mode = Mode::ATree;
        self.rec.source_text[0] = self.last_token;
        self.rec.source_text[1] = Token { class: self.input_symbol, value: self.input_value, index: self.input_loc };
        self.rec.scan_base = 1;
        self.rec.scan_limit = 2;
        for _ in 1..MAX_SCAN_LIMIT { self.advance(); }
        for i in 0..self.top {
            let r = self.rec.r_top;
            let st = self.s[i];
            self.rec.r_top = self.allocate(r, r, 0, st)?;
        }
        self.rec.mode = Mode::BTree;
        let r = self.rec.r_top;
        let st = self.s[self.top];
        self.rec.r_top = self.find_node(r, r, st)?;
        self.rec.level_start[BEFORE][0] = self.rec.r_top;
        let rt = self.rec.r_top;
        self.rec.tree[rt].b_leaf = true;
        self.rec.level_end[BEFORE][0] = self.rec.next_node;
        self.rec.mode = Mode::ATree;
        let lt = self.last_token.class;
        let stack = self.parse_step(StackRep { leaf: rt, extension: NULL_STATE }, lt)?;
        self.rec.r_top = self.find_node(stack.leaf, rt, stack.extension)?;
        let rt = self.rec.r_top;
        self.rec.tree[rt].symbol = lt;
        self.rec.tree[rt].a_leaf = true;
        self.rec.tree[rt].b_leaf = true;
        self.rec.level_start[AFTER][0] = rt;
        self.rec.level_end[AFTER][0] = self.rec.next_node;

        let mode_map = [Mode::ATree, Mode::BTree];
        let mut found = false;
        'levels: for level in 1..=INSERT_LIMIT {
            for place in [AFTER, BEFORE] {
                self.rec.mode = mode_map[place];
                if place == BEFORE { self.rec.scan_base -= 1; }
                self.rec.level_start[place][level] = self.rec.next_node;
                if let Ok(true) = self.grow_tree(place, level) { found = true; break 'levels; }
                self.rec.level_end[place][level] = self.rec.next_node;
                for _ in 1..level {
                    self.rec.scan_base += 1;
                    if self.check_tree(place, level) { found = true; break 'levels; }
                }
                self.rec.scan_base += 1;
                if place == AFTER { self.advance(); }
                for inserts in 0..=level {
                    if self.check_tree(place, inserts) { found = true; break 'levels; }
                }
                for _ in 1..=level { self.rec.scan_base -= 1; }
                if place == BEFORE { self.rec.scan_base += 1; }
            }
        }
        if !found {
            let mut threshold = (ERROR_LIMIT_MIN_SCAN + MAX_SCAN_LIMIT) / 2;
            for _ in 1..=INSERT_LIMIT { self.rec.scan_base += 1; self.advance(); }
            let mut done = false;
            'outer: while self.rec.scan_base <= DISCARD_LIMIT {
                if self.rec.best.n_accepted >= threshold { done = true; break; }
                self.rec.scan_base += 1;
                for inserts in 0..=INSERT_LIMIT {
                    for place in [AFTER, BEFORE] {
                        self.rec.mode = mode_map[place];
                        if place == BEFORE { self.rec.scan_base -= 1; }
                        if self.check_tree(place, inserts) { done = true; break 'outer; }
                        if place == BEFORE { self.rec.scan_base += 1; }
                    }
                }
                self.advance();
                threshold = if threshold > ERROR_LIMIT_MIN_SCAN { threshold - 1 } else { ERROR_LIMIT_MIN_SCAN };
            }
            if !done && self.rec.best.n_accepted < ERROR_LIMIT_MIN_SCAN {
                self.rec.best.mode = Mode::ATree;
                self.rec.best.n_passed = 1;
            }
        }
        Ok(())
    }

    /// Parser.SyntaxError.
    fn syntax_error(&mut self, abort: bool) -> bool {
        let success;
        if abort {
            let ctx = self.error_context("Syntax Error", self.input_loc);
            self.log.push_str(&ctx);
            self.log.push_str("... Parse abandoned.\n");
            success = false;
        } else {
            self.rec = Recovery::default();
            let _ = self.recover();
            let idx = self.rec.source_text[if self.rec.best.mode == Mode::BTree { 0 } else { 1 }].index;
            let ctx = self.error_context("Syntax Error", idx);
            self.log.push_str(&ctx);
            success = self.rec.best.n_accepted >= ERROR_LIMIT_MIN_SCAN && self.accept();
            if !success { self.log.push_str("No recovery found."); }
            self.log.push('\n');
        }
        self.log.push('\n');
        success
    }

    // ---------------------------------------------------------------- Debug.PrintTree

    fn print_tree(&self, root: &Link) -> String {
        let mut out = String::new();
        self.print_sub_tree(&mut out, root, 0);
        out.push_str("\n\n");
        out
    }

    fn print_sub_tree(&self, out: &mut String, t: &Link, n_blanks: usize) {
        out.push('\n');
        for _ in 0..n_blanks / 8 { out.push('\t'); }
        for _ in 0..n_blanks % 8 { out.push(' '); }
        match t {
            Link::Hash(h) => out.push_str(if *h == 0 { "(anon)" } else { &self.hash[*h as usize] }),
            Link::Symbol(name) => { let _ = write!(out, "{name}[?]"); }
            Link::Word(i) => {
                let w = &self.lits[*i as usize].words;
                if w.len() != 1 { out.push('['); }
                for (k, &v) in w.iter().enumerate() {
                    if v < 1000 { let _ = write!(out, "{}", v as i16); } else { let _ = write!(out, "{v:o}B"); }
                    if k + 1 != w.len() { out.push(','); }
                }
                if w.len() != 1 { out.push(']'); }
            }
            Link::Str(i) => { let _ = write!(out, "\"{}\"", self.strings[*i as usize]); }
            Link::End => {}
            Link::Subtree(0) => out.push_str("<empty>"),
            Link::Subtree(i) => {
                let n = &self.tree.nodes[*i];
                let _ = write!(out, "{}[{}] ", print_name(n.name), n.index as i16);
                if n.info != 0 { let _ = write!(out, "  info={}", n.info as i16); }
                if n.attr.iter().any(|&a| a) {
                    if n.info == 0 { out.push(' '); }
                    out.push('(');
                    for (k, &a) in n.attr.iter().enumerate() { if a { out.push((b'1' + k as u8) as char); } }
                    out.push(')');
                }
                for s in &n.sons { self.print_sub_tree(out, s, n_blanks + 2); }
            }
        }
    }
}

/// Run pass 1 on a source file.
pub fn compile(source: &[u8], o: &Options) -> Result<Outcome> {
    let mut p = P1::new(source.to_vec());
    // PrefillMesaSymbols enters the predeclared identifiers before the source.
    for id in ["UNSPECIFIED", "INTEGER", "CHARACTER", "BOOLEAN", "FALSE", "TRUE", "CARDINAL", "WORD", "NAT", "REAL",
        "STRING", "StringBody", "LOCK", "CONDITION", "MONITORLOCK", "ATOM", "TEXT", "UNWIND", "ABORTED", "first", "rest",
        "BOOL", "CHAR", "INT", "NATURAL"] { p.enter_string(id); }
    let (complete, errors) = p.parse()?;
    let root = if complete && errors == 0 { Some(p.tree.pop()) } else { None };
    let tree = match (&root, o.tree) { (Some(r), true) => Some(p.print_tree(r)), _ => None };
    Ok(Outcome { log: p.log, tree, errors: errors + (!complete && errors == 0) as u32, lines: p.n_lines })
}

/// Pass 1 for the compiler port (`mesac::adapter`): enter the hash names
/// `prefilled` (HTIndex 1, 2, ...), parse `source`, and return what pass 1
/// made, each table in creation order: (log, errors, source lines, complete,
/// hash names from HTIndex 0, literals (words), string literals (one per
/// occurrence), tree nodes from node 1 as (name, attrs, info, nSons, sons),
/// root). A link is (tag, value): 0 subtree (node number, 0 null), 1 hash, 2
/// symbol (0 UNSPECIFIED, 1 INTEGER, 2 LOCK), 3 literal, 4 string, 5 end mark.
#[allow(clippy::type_complexity)]
pub fn export_pass1(source: &[u8], prefilled: &[String]) -> Result<(String, u32, u32, bool, Vec<String>, Vec<Vec<u16>>,
        Vec<Vec<u8>>, Vec<(u32, [bool; 3], i32, u32, Vec<(u8, u32)>)>, (u8, u32))> {
    fn link(l: &Link) -> (u8, u32) {
        match l {
            Link::Subtree(i) => (0, *i as u32),
            Link::Hash(h) => (1, *h),
            Link::Symbol(s) => (2, match *s { "UNSPECIFIED" => 0, "INTEGER" => 1, _ => 2 }),
            Link::Word(i) => (3, *i),
            Link::Str(i) => (4, *i),
            Link::End => (5, 0),
        }
    }
    let mut p = P1::new(source.to_vec());
    for id in prefilled { p.enter_string(id); }
    let (complete, errors) = p.parse()?;
    let root = if complete && errors == 0 { link(&p.tree.pop()) } else { (0, 0) };
    let nodes = p.tree.nodes.iter().skip(1)
        .map(|n| (n.name as u32, n.attr, n.info, n.n_sons as u32, n.sons.iter().map(link).collect())).collect();
    Ok((p.log, errors, p.n_lines, complete, p.hash, p.lits.into_iter().map(|l| l.words).collect(),
        p.strings.iter().map(|s| s.chars().map(|c| c as u8).collect()).collect(), nodes, root))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_shape() {
        let t = Table::load();
        assert_eq!(t.sym_text(1), "id");
        assert_eq!(t.sym_text(END_MARKER - 1).is_empty(), false);
    }

    #[test]
    fn parses_a_module() {
        let src = b"DIRECTORY Foo USING [Bar];\nTest: PROGRAM = BEGIN\n  x: INTEGER _ 3;\n  P: PROC [a: CARDINAL] RETURNS [CARDINAL] = {RETURN [a+1]};\nEND.\n";
        let r = compile(src, &Options { tree: true }).unwrap();
        assert_eq!(r.errors, 0, "{}", r.log);
        let t = r.tree.unwrap();
        assert!(t.contains("module["), "{t}");
        assert!(t.contains("plus["), "{t}");
    }

    #[test]
    fn reports_syntax_error() {
        let src = b"Test: PROGRAM = BEGIN\n  x: INTEGER _ ;\nEND.\n";
        let r = compile(src, &Options { tree: false }).unwrap();
        assert!(r.errors > 0);
        assert!(r.log.contains("Syntax Error"), "{}", r.log);
    }
}
