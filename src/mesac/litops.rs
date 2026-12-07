//! LiteralPack: word and string literals (lt and st tables).

use super::alloc::{LT, ST};
use super::symtab::*;

const LT_MAX: u32 = 8191; // FIRST[OrderedIndex] + (LAST[LTIndex] - FIRST[LTIndex])
const ST_MAX: u32 = 8191;

impl SymTab {
    pub fn lit_initialize(&mut self) {
        self.forget_entries();
        self.lit_shash_vec = [ST_NULL; SLIT_HV_LENGTH];
        self.st_limit = 0;
        self.local_start = 0;
        self.local_strings = false;
        self.strings_mark_bit = false;
    }

    /// Find: the short literal with value `v`, entered if new.
    pub fn lit_find(&mut self, v: u16) -> LTIndex {
        let hvi = v as usize % LIT_HV_LENGTH;
        let mut lti = self.lit_hash_vec[hvi];
        while lti != LT_NULL {
            if self.lt_kind(lti) == lit::SHORT && self.lt_value(lti) == v as u32 { return lti }
            lti = self.lt_link(lti);
        }
        let ti = self.a.words(LT, SIZE_LT_SHORT);
        if ti >= LT_MAX { panic!("literal table full") }
        self.set_lt_link(ti, self.lit_hash_vec[hvi]);
        self.set_lt_kind(ti, lit::SHORT);
        self.set_lt_value(ti, v as u32);
        self.lit_hash_vec[hvi] = ti;
        ti
    }

    /// FindMultiWord: the long literal with these words, entered if new.
    pub fn lit_find_multi_word(&mut self, words: &[u16]) -> LTIndex {
        let mut v: u16 = 0;
        for &w in words { v = v.wrapping_add(w) }
        let hvi = v as usize % LIT_HV_LENGTH;
        let mut lti = self.lit_hash_vec[hvi];
        while lti != LT_NULL {
            if self.lt_kind(lti) == lit::LONG && self.lt_length(lti) == words.len() as u32
                && (0..words.len()).all(|i| self.lt_long_value(lti, i as u32) == words[i]) { return lti }
            lti = self.lt_link(lti);
        }
        let ti = self.a.words(LT, SIZE_LT_LONG + words.len() as u32);
        if ti >= LT_MAX { panic!("literal table full") }
        self.set_lt_link(ti, self.lit_hash_vec[hvi]);
        self.set_lt_kind(ti, lit::LONG);
        self.set_lt_code_index(ti, 0);
        self.set_lt_length(ti, words.len() as u32);
        for (i, &w) in words.iter().enumerate() { self.set_lt_long_value(ti, i as u32, w) }
        self.lit_hash_vec[hvi] = ti;
        ti
    }

    /// Value of a one-word literal.
    pub fn lit_value(&self, lti: LTIndex) -> u16 {
        match self.lt_kind(lti) {
            lit::SHORT => self.lt_value(lti) as u16,
            lit::LONG if self.lt_length(lti) == 1 => self.lt_long_value(lti, 0),
            _ => panic!("LiteralOps.Value: not one word"),
        }
    }
    /// FindDescriptor.
    pub fn lit_find_descriptor(&mut self, words: &[u16]) -> LTIndex {
        if words.len() == 1 { self.lit_find(words[0]) } else { self.lit_find_multi_word(words) }
    }
    /// DescriptorValue: (word offset in the lt table, length).
    pub fn lit_descriptor_value(&self, lti: LTIndex) -> (u32, u32) {
        match self.lt_kind(lti) {
            lit::SHORT => (lti + 1, 1),
            lit::LONG => (lti + 3, self.lt_length(lti)),
            _ => panic!("DescriptorValue"),
        }
    }
    /// The words of a literal.
    pub fn lit_words(&self, lti: LTIndex) -> Vec<u16> {
        let (off, len) = self.lit_descriptor_value(lti);
        (0..len).map(|i| self.word(LT, off + i)).collect()
    }
    /// ForgetEntries: clear the hash vector; returns the lt table size.
    pub fn forget_entries(&mut self) -> u32 {
        self.lit_hash_vec = [LT_NULL; LIT_HV_LENGTH];
        self.a.top(LT)
    }

    /// LitFindString: the master string with these characters, entered if new.
    pub fn lit_find_string(&mut self, s: &[u8]) -> STIndex {
        let mut hash: u16 = 0;
        for &c in s { hash = hash.wrapping_add(c as u16) }
        let hvi = hash as usize % SLIT_HV_LENGTH;
        let mut sti = self.lit_shash_vec[hvi];
        while sti != ST_NULL {
            if self.st_string(sti) == s { return sti }
            sti = self.st_master_link(sti);
        }
        let nw = SIZE_STRING_BODY0 + (s.len() as u32 + 1) / 2;
        let ti = self.a.words(ST, SIZE_ST_PREFIX + nw);
        if ti >= ST_MAX { panic!("string table full") }
        self.zero(ST, ti, SIZE_ST_PREFIX + nw);
        self.set_st_kind(ti, lit::MASTER);
        self.set_st_master_link(ti, self.lit_shash_vec[hvi]);
        self.set_st_local(ti, false);
        self.set_st_info(ti, 0);
        self.set_st_code_index(ti, 0);
        self.set_st_maxlength(ti, ((s.len() as u32 + 1) / 2) * 2);
        for (k, &c) in s.iter().enumerate() { self.set_st_char(ti, k as u32, c) }
        self.set_st_length(ti, s.len() as u32);
        self.st_limit += SIZE_ST_PREFIX + nw;
        self.lit_shash_vec[hvi] = ti;
        ti
    }
    /// The text of a master string.
    pub fn st_string(&self, msti: STIndex) -> Vec<u8> {
        (0..self.st_length(msti)).map(|k| self.st_char(msti, k)).collect()
    }
    pub fn master_string(&self, sti: STIndex) -> STIndex {
        match self.st_kind(sti) {
            lit::MASTER => sti,
            lit::COPY => self.st_copy_link(sti),
            lit::HEAP => self.st_heap_link(sti),
            _ => ST_NULL,
        }
    }
    pub fn string_reference(&mut self, sti: STIndex) {
        if self.st_kind(sti) == lit::MASTER { let i = self.st_info(sti); self.set_st_info(sti, i + 1) }
    }
    /// StringValue: the text of any string entry.
    pub fn string_value(&self, sti: STIndex) -> Vec<u8> { self.st_string(self.master_string(sti)) }
    pub fn text_type(&self, sti: STIndex) -> SEIndex {
        if self.st_kind(sti) == lit::HEAP { self.st_heap_type(sti) } else { panic!("TextType") }
    }
    pub fn reset_local_strings(&mut self) -> STIndex {
        let key = if !self.local_strings { ST_NULL } else { self.strings_mark_bit = !self.strings_mark_bit; self.local_start };
        self.local_strings = false;
        self.local_start = self.a.top(ST);
        key
    }
    /// The size of the st entry at `sti`.
    pub fn st_entry_size(&self, sti: STIndex) -> u32 {
        match self.st_kind(sti) {
            lit::MASTER => SIZE_ST_PREFIX + SIZE_STRING_BODY0 + (self.st_maxlength(sti) + 1) / 2,
            lit::COPY => SIZE_ST_COPY,
            lit::HEAP => SIZE_ST_HEAP,
            k => panic!("st entry kind {k}"),
        }
    }
    pub fn find_heap_string(&mut self, key: STIndex, typ: SEIndex) -> STIndex {
        let master = self.master_string(key);
        let mut sti = 0;
        while sti != self.st_limit {
            if self.st_kind(sti) == lit::HEAP && self.st_heap_type(sti) == typ && self.st_heap_link(sti) == master { return sti }
            sti += self.st_entry_size(sti);
        }
        let ti = self.a.words(ST, SIZE_ST_HEAP);
        if ti >= ST_MAX { panic!("string table full") }
        self.zero(ST, ti, SIZE_ST_HEAP);
        self.set_st_kind(ti, lit::HEAP);
        self.set_st_heap_link(ti, master);
        self.set_st_heap_type(ti, typ);
        self.set_st_heap_info(ti, 0);
        self.st_limit += SIZE_ST_HEAP;
        ti
    }
    pub fn find_local_string(&mut self, key: STIndex) -> STIndex {
        let master = self.master_string(key);
        let mut sti = self.local_start;
        while sti != self.st_limit {
            if self.st_kind(sti) == lit::COPY && self.st_copy_link(sti) == master { return sti }
            sti += self.st_entry_size(sti);
        }
        let ti = self.a.words(ST, SIZE_ST_COPY);
        if ti >= ST_MAX { panic!("string table full") }
        self.zero(ST, ti, SIZE_ST_COPY);
        self.set_st_kind(ti, lit::COPY);
        self.set_st_mark(ti, self.strings_mark_bit);
        self.set_st_copy_link(ti, master);
        self.st_limit += SIZE_ST_COPY;
        self.local_strings = true;
        ti
    }
    pub fn heap_strings(&self) -> Vec<STIndex> {
        let mut v = Vec::new();
        let mut sti = 0;
        while sti != self.st_limit { if self.st_kind(sti) == lit::HEAP { v.push(sti) } sti += self.st_entry_size(sti) }
        v
    }
    /// EnumerateLocalStrings: the masters of the copies from `key` with the same mark.
    pub fn local_strings_from(&self, key: STIndex) -> Vec<STIndex> {
        let mut v = Vec::new();
        if key == ST_NULL { return v }
        let mut mark = None;
        let mut sti = key;
        while sti != self.st_limit {
            if self.st_kind(sti) == lit::COPY {
                let m = self.st_mark(sti);
                match mark { None => mark = Some(m), Some(x) if x != m => break, _ => {} }
                v.push(self.st_copy_link(sti));
            }
            sti += self.st_entry_size(sti);
        }
        v
    }
    pub fn master_strings(&self) -> Vec<STIndex> {
        let mut v = Vec::new();
        let mut sti = 0;
        while sti != self.st_limit { if self.st_kind(sti) == lit::MASTER { v.push(sti) } sti += self.st_entry_size(sti) }
        v
    }
}
