//! Agent B's stubs for procedures (and two types) agent A owns: the Copier
//! (Copier.mesa: SymbolCopier, FilePack) and Types (TypePack). Deleted at merge.

#![allow(unused_variables)]

use super::super::symtab::*;
use super::super::Compiler;

/// Copier.SEToken: PRIVATE RECORD [ISEIndex].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SEToken(pub ISEIndex);
/// Copier.NullSEToken.
pub const NULL_SE_TOKEN: SEToken = SEToken(ISE_NULL);

pub mod types {
    use super::super::super::symtab::CSEIndex;
    use super::super::super::H;
    /// Types.Handle: RECORD [stb: SymbolTable.Handle, sei: CSEIndex].
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Handle { pub stb: H, pub sei: CSEIndex }
}

impl Compiler {
    // Copier (SymbolCopier)
    pub fn copier_copier_init(&mut self, co_pilot: bool) { todo!("Copier.CopierInit") }
    pub fn copier_copier_reset(&mut self) { todo!("Copier.CopierReset") }
    pub fn copier_complete_context(&mut self, ctx: CTXIndex, depth: u32) { todo!("Copier.CompleteContext") }
    pub fn copier_copy_union(&mut self, ctx: CTXIndex, depth: u32) { todo!("Copier.CopyUnion") }
    pub fn copier_ctx_first(&mut self, ctx: CTXIndex) -> SEToken { todo!("Copier.CtxFirst") }
    pub fn copier_ctx_next(&mut self, ctx: CTXIndex, token: SEToken) -> SEToken { todo!("Copier.CtxNext") }
    pub fn copier_ctx_value(&mut self, ctx: CTXIndex, value: u32) -> SEToken { todo!("Copier.CtxValue") }
    pub fn copier_delink(&mut self, sei: ISEIndex) { todo!("Copier.Delink") }
    pub fn copier_fill_module(&mut self, sei: ISEIndex, type_id: HTIndex, mdi: MDIndex) { todo!("Copier.FillModule") }
    pub fn copier_search_file_ctx(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) { todo!("Copier.SearchFileCtx") }
    pub fn copier_token_hash(&mut self, ctx: CTXIndex, token: SEToken) -> HTIndex { todo!("Copier.TokenHash") }
    pub fn copier_token_value(&mut self, ctx: CTXIndex, token: SEToken) -> u32 { todo!("Copier.TokenValue") }
    // Copier (FilePack)
    pub fn copier_create_file_table(&mut self, size: u32) { todo!("Copier.CreateFileTable") }
    pub fn copier_enter_file(&mut self, id: HTIndex, name: &[u8]) -> MDIndex { todo!("Copier.EnterFile") }
    pub fn copier_get_symbol_table(&mut self, mdi: MDIndex) -> Option<usize> { todo!("Copier.GetSymbolTable") }
    pub fn copier_free_symbol_table(&mut self, h: usize) { todo!("Copier.FreeSymbolTable") }
    // Types (TypePack)
    pub fn types_assignable(&mut self, type_l: types::Handle, type_r: types::Handle) -> bool { todo!("Types.Assignable") }
    pub fn types_equivalent(&mut self, type1: types::Handle, type2: types::Handle) -> bool { todo!("Types.Equivalent") }
}
