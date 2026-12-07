//! Copier (FilePack, SymbolCache, SymbolCopierA/B): reading other modules'
//! symbol tables and copying their entries into the own table.
//!
//! OWNER: agent A.
//!
//! The SymbolTable.Handle of an included table (h.iHandle) is an `H`: the
//! own table when the module is OwnMdi, else `H::Ext(i)`, a symbol segment
//! read into `self.ext[i]`. The signals the Copier raises are handled here
//! the way Pass3 and Pass3B handled them (see `filepack`).

mod filepack;
mod copier_a;
mod copier_b;
#[cfg(test)]
pub(crate) mod tests;

#[allow(unused_imports)]
pub use filepack::{read_symbol_segment, symtab_from_segment, SYMBOL_VERSION_ID};

use super::symtab::*;
use super::H;

/// Copier.SEToken: PRIVATE RECORD [ISEIndex].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SEToken(pub ISEIndex);
/// Copier.NullSEToken.
pub const NULL_SE_TOKEN: SEToken = SEToken(ISE_NULL);

/// CopierPrivateDefs.MemoCacheSize.
pub const MEMO_CACHE_SIZE: u32 = 509;
/// SymbolCopierA.TypeCacheSize.
pub const TYPE_CACHE_SIZE: u32 = 83;

/// The Copier's fields of SymbolTable.Object, and FilePack's file lookup.
#[derive(Clone, Debug)]
pub struct State {
    /// h.iHandle: the included table now open.
    pub i_handle: Option<H>,
    pub in_debugger: bool,
    pub use_memo: bool,
    /// h.memoCache: (hti, ctx) of searches that failed.
    pub memo_cache: Option<Vec<(HTIndex, CTXIndex)>>,
    /// h.typeCache: (mdi, iSei) -> sei.
    pub type_cache: Option<Vec<(MDIndex, SEIndex, SEIndex)>>,
    /// h.fileTable: the symbol segment of each file, as an index into `ext`.
    pub file_table: Option<Vec<Option<usize>>>,
    /// h.lastFile.
    pub last_file: i32,
    /// File names (lower case) in the search directories, built on first use.
    pub dir_index: Option<std::collections::HashMap<String, std::path::PathBuf>>,
}

impl Default for State {
    fn default() -> State {
        State {
            i_handle: None, in_debugger: false, use_memo: true, memo_cache: None, type_cache: None,
            file_table: None, last_file: -1, dir_index: None,
        }
    }
}
