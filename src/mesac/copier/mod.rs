//! Copier (SymbolCopierA/B, FilePack, SymbolCache): reading other modules' symbol tables.
//!
//! OWNER: agent A.

#![allow(unused_variables)]

use super::symtab::*;
use super::Compiler;
use super::H;

/// Copier.SEToken: PRIVATE RECORD [ISEIndex].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SEToken(pub ISEIndex);
/// Copier.NullSEToken.
pub const NULL_SE_TOKEN: SEToken = SEToken(ISE_NULL);

#[derive(Clone, Debug, Default)]
pub struct State {}

impl Compiler {
    // FilePack
    pub fn copier_file_init(&mut self) { todo!("Copier.FileInit") }
    pub fn copier_file_reset(&mut self) { todo!("Copier.FileReset") }
    pub fn copier_create_file_table(&mut self, size: u32) { todo!("Copier.CreateFileTable") }
    pub fn copier_enter_file(&mut self, id: HTIndex, name: &[u8]) -> MDIndex { todo!("Copier.EnterFile") }
    pub fn copier_find_md_entry(&mut self, id: HTIndex, version: Stamp, file: HTIndex) -> MDIndex { todo!("Copier.FindMdEntry") }
    pub fn copier_get_symbol_table(&mut self, mdi: MDIndex) -> Option<usize> { todo!("Copier.GetSymbolTable") }
    pub fn copier_free_symbol_table(&mut self, h: usize) { todo!("Copier.FreeSymbolTable") }
    pub fn copier_table_for_module(&mut self, mdi: MDIndex) -> Option<usize> { todo!("Copier.TableForModule") }
    // SymbolCopier
    pub fn copier_copier_init(&mut self, co_pilot: bool) { todo!("Copier.CopierInit") }
    pub fn copier_copier_reset(&mut self) { todo!("Copier.CopierReset") }
    pub fn copier_augment_context(&mut self, ctx: CTXIndex, mdi: MDIndex) { todo!("Copier.AugmentContext") }
    pub fn copier_complete_context(&mut self, ctx: CTXIndex, depth: u32) { todo!("Copier.CompleteContext") }
    pub fn copier_copy_external_body(&mut self, mdi: MDIndex, bti: CBTIndex) -> CBTIndex { todo!("Copier.CopyExternalBody") }
    pub fn copier_copy_symbol(&mut self, mdi: MDIndex, i_sei: ISEIndex, depth: u32) -> SEIndex { todo!("Copier.CopySymbol") }
    pub fn copier_copy_union(&mut self, ctx: CTXIndex, depth: u32) { todo!("Copier.CopyUnion") }
    pub fn copier_ctx_first(&mut self, ctx: CTXIndex) -> SEToken { todo!("Copier.CtxFirst") }
    pub fn copier_ctx_next(&mut self, ctx: CTXIndex, token: SEToken) -> SEToken { todo!("Copier.CtxNext") }
    pub fn copier_ctx_value(&mut self, ctx: CTXIndex, value: u32) -> SEToken { todo!("Copier.CtxValue") }
    pub fn copier_delink(&mut self, sei: ISEIndex) { todo!("Copier.Delink") }
    pub fn copier_fill_module(&mut self, sei: ISEIndex, type_id: HTIndex, mdi: MDIndex) { todo!("Copier.FillModule") }
    pub fn copier_find_external_ctx(&mut self, mdi: MDIndex, i_ctx: CTXIndex) -> CTXIndex { todo!("Copier.FindExternalCtx") }
    pub fn copier_outer(&mut self, mdi: MDIndex, inner: &mut dyn FnMut(&mut Compiler, H)) { todo!("Copier.Outer") }
    pub fn copier_search_file_ctx(&mut self, hti: HTIndex, ctx: CTXIndex) -> (bool, ISEIndex) { todo!("Copier.SearchFileCtx") }
    pub fn copier_token_hash(&mut self, ctx: CTXIndex, token: SEToken) -> HTIndex { todo!("Copier.TokenHash") }
    pub fn copier_token_symbol(&mut self, ctx: CTXIndex, token: SEToken) -> ISEIndex { todo!("Copier.TokenSymbol") }
    pub fn copier_token_value(&mut self, ctx: CTXIndex, token: SEToken) -> u32 { todo!("Copier.TokenValue") }
}
