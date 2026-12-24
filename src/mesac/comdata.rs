//! ComData: the compiler's global data (dataPtr in Mesa).

use super::symtab::*;

/// One entry of a Fixup list (Fixup.PCHandle / JIHandle) is kept by pass 5.
/// BcdDefs.VersionStamp: net, host and time, like TimeStamp.Stamp.
pub type VersionStamp = Stamp;

/// BcdDefs.SGRecord: a segment of the object file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SgRecord {
    /// FTIndex of the file (FTSelf = 0x7FFF... see objout).
    pub file: u16,
    /// Base page of the segment in the file.
    pub base: u16,
    /// Pages (bits 0-7) and extra pages (bits 8-15).
    pub pages: u8,
    pub extra_pages: u8,
    /// SegClass (code 0, symbols 1, ...).
    pub class: u8,
}

/// SymbolSegment.FGTEntry: one word, normal [deltaObject (bits 1-7),
/// deltaSource (bits 8-15)] with tag bit 0 clear, or step [which (bit 1:
/// source 0, object 1), delta (bits 2-15)] with tag bit 0 set.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FgtEntry(pub u16);

#[derive(Clone, Debug, Default)]
pub struct ComData {
    /// Other bodies whose relOffset OutCode set (the others keep what the
    /// Xerox compiler left unspecified; the archive harness masks them).
    pub rel_offsets_set: Vec<u32>,
    pub type_int: CSEIndex,
    pub type_cardinal: CSEIndex,
    pub type_bool: CSEIndex,
    pub type_char: CSEIndex,
    pub type_real: CSEIndex,
    pub type_string: CSEIndex,
    pub type_long_string: CSEIndex,
    pub type_string_body: CSEIndex,
    pub type_atom: CSEIndex,
    pub type_atom_record: CSEIndex,
    pub type_ref_any: CSEIndex,
    pub type_list_any: CSEIndex,
    pub type_lock: CSEIndex,
    pub type_condition: CSEIndex,
    /// An interface (DEFINITIONS) module.
    pub interface: bool,
    pub monitored: bool,
    pub stopping: bool,
    pub outer_ctx: CTXIndex,
    pub module_ctx: CTXIndex,
    pub import_ctx: CTXIndex,
    pub export_ctx: CTXIndex,
    pub main_ctx: CTXIndex,
    pub n_bodies: u32,
    pub n_inner_bodies: u32,
    pub n_sig_codes: u32,
    pub def_body_limit: u32,
    pub link_count: u32,
    /// How often each import and global is named, see `Outcome`.
    pub mentions: Vec<(u32, String, u32)>,
    /// The same for the variables of each procedure, and of the blocks in it.
    pub locals: Vec<(String, Vec<(String, u32)>)>,
    pub catch_index: u32,
    pub id_any: ISEIndex,
    pub id_int: ISEIndex,
    pub id_cardinal: ISEIndex,
    pub id_char: ISEIndex,
    pub id_bool: ISEIndex,
    pub id_real: ISEIndex,
    pub id_string: ISEIndex,
    pub id_text: ISEIndex,
    pub id_lock: ISEIndex,
    pub id_atom: ISEIndex,
    pub se_anon: ISEIndex,
    pub t_c0: Link,
    pub t_c1: Link,
    pub id_unwind: ISEIndex,
    /// Compiler switches 'a..'z.
    pub switches: [bool; 26],
    pub source_file: String,
    pub source_lines: u32,
    pub source_version: Stamp,
    pub formatting: bool,
    /// The command line's file map (name pairs), e.g. interface name -> file.
    pub file_map: Vec<(String, String)>,
    pub n_errors: u32,
    pub n_warnings: u32,
    pub body_index: CBTIndex,
    pub text_index: u32,
    pub compiler_version: VersionStamp,
    pub object_file: String,
    pub object_version: VersionStamp,
    pub object_stamp: Stamp,
    /// The fixup lists (Fixup.PCHandle, Fixup.JIHandle), in the order pass 5
    /// made the entries (Mesa keeps a circular list whose head is the newest
    /// entry; ObjectOut walks it from head.next, the oldest). The PCs are
    /// byte PCs; a jump-indirect entry is [pc, tableSize].
    pub code_offset_list: Vec<u32>,
    pub code_byte_offset_list: Vec<u32>,
    pub jump_indirect_list: Vec<(u32, u32)>,
    pub global_frame_size: u32,
    pub object_bytes: u32,
    pub catch_bytes: u32,
    /// The entry vector (byte PCs of the entry points).
    pub entry_vector: Vec<u16>,
    pub fg_table: Vec<FgtEntry>,
    pub code_seg: SgRecord,
    pub sym_seg: SgRecord,
    /// The words of the module table entry (BcdDefs.MTRecord) of the BCD.
    pub mt_root: Vec<u16>,
    pub mt_root_size: u32,
    /// Word offset in the object file of the fixup area.
    pub fixup_loc: u32,
}

impl ComData {
    pub fn switch(&self, c: char) -> bool { self.switches[(c as u8 - b'a') as usize] }
    pub fn set_switch(&mut self, c: char, v: bool) { self.switches[(c as u8 - b'a') as usize] = v }
}
