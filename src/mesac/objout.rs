//! ObjectOut: writing the object file (BCD, code, symbol segment), and the
//! CompilerUtil object-output procedures it implements.
//!
//! Stub signatures until the port lands.

#![allow(unused_variables)]

#[allow(unused_imports)]
use super::symtab::*;
use super::Compiler;

#[derive(Clone, Debug, Default)]
pub struct State {
    /// The byte index in the object stream where the BCD starts.
    pub bcd_index: u32,
    /// The word offset in the BCD of the next word to append.
    pub bcd_offset: u32,
    /// litBias (TableOut).
    pub lit_bias: u32,
}

impl Compiler {
    pub fn start_object_file(&mut self) { todo!("StartObjectFile") }
    pub fn table_out(&mut self) { todo!("TableOut") }
    pub fn end_object_file(&mut self, update: bool) { todo!("EndObjectFile {update}") }

    /// CompilerUtil.NextFilePage: pad to a page boundary; the result is the
    /// page number (from 1) of the next page.
    pub fn next_file_page(&mut self) -> u32 { todo!("NextFilePage") }
    pub fn start_bcd(&mut self) { todo!("StartBCD") }
    pub fn read_bcd_offset(&mut self) -> u32 { self.objout.bcd_offset }
    /// The byte index in the stream of the BCD's next word.
    pub fn read_bcd_index(&mut self) -> u32 { todo!("ReadBCDIndex") }
    pub fn append_bcd_word(&mut self, word: u32) { todo!("AppendBCDWord") }
    pub fn append_bcd_words(&mut self, words: &[u16]) { todo!("AppendBCDWords") }
    pub fn append_bcd_string(&mut self, s: &[u8]) { todo!("AppendBCDString") }
    pub fn fill_bcd_page(&mut self) { todo!("FillBCDPage") }
    pub fn update_bcd_words(&mut self, offset: u32, words: &[u16]) { todo!("UpdateBCDWords") }
    pub fn end_bcd(&mut self) { todo!("EndBCD") }
}
