//! BcdDefs (VersionID 6103): the word layout of the BCD records that pass 4
//! and ObjectOut write. Checked against `crate::bcd` and archive BCDs.

/// BcdDefs.VersionID.
pub const VERSION_ID: u32 = 6103;

/// SIZE[BcdDefs.BCD].
pub const BCD_SIZE: u32 = 48;

/// Word offsets in the BCD header.
pub mod hdr {
    pub const VERSION_IDENT: usize = 0;
    pub const VERSION: usize = 1; // 3 words
    pub const CREATOR: usize = 4; // 3 words
    pub const SOURCE_FILE: usize = 7;
    pub const UNPACKAGED_FILE: usize = 8;
    pub const N_CONFIGS: usize = 9;
    pub const N_MODULES: usize = 10;
    pub const N_IMPORTS: usize = 11;
    pub const N_EXPORTS: usize = 12;
    /// nPages (bits 0-7), definitions (8), repackaged (9), typeExported (10),
    /// tableCompiled (11), spare (12-15).
    pub const FLAGS: usize = 13;
    pub const FIRSTDUMMY: usize = 14;
    pub const N_DUMMIES: usize = 15;
    pub const SS_OFFSET: usize = 16;
    pub const SS_LIMIT: usize = 17;
    pub const CT_OFFSET: usize = 18;
    pub const CT_LIMIT: usize = 19;
    pub const MT_OFFSET: usize = 20;
    pub const MT_LIMIT: usize = 21;
    pub const IMP_OFFSET: usize = 22;
    pub const IMP_LIMIT: usize = 23;
    pub const EXP_OFFSET: usize = 24;
    pub const EXP_LIMIT: usize = 25;
    pub const EN_OFFSET: usize = 26;
    pub const EN_LIMIT: usize = 27;
    pub const SG_OFFSET: usize = 28;
    pub const SG_LIMIT: usize = 29;
    pub const FT_OFFSET: usize = 30;
    pub const FT_LIMIT: usize = 31;
    pub const SP_OFFSET: usize = 32;
    pub const SP_LIMIT: usize = 33;
    pub const NT_OFFSET: usize = 34;
    pub const NT_LIMIT: usize = 35;
    pub const TYP_OFFSET: usize = 36;
    pub const TYP_LIMIT: usize = 37;
    pub const TM_OFFSET: usize = 38;
    pub const TM_LIMIT: usize = 39;
    pub const FP_OFFSET: usize = 40;
    pub const FP_LIMIT: usize = 41;
    pub const LF_OFFSET: usize = 42;
    pub const LF_LIMIT: usize = 43;
    pub const AT_OFFSET: usize = 44;
    pub const AT_LIMIT: usize = 45;
    pub const AP_OFFSET: usize = 46;
    pub const AP_LIMIT: usize = 47;
}

/// Bits of the header's FLAGS word.
pub const HF_DEFINITIONS: u16 = 0x0080;
pub const HF_REPACKAGED: u16 = 0x0040;
pub const HF_TYPE_EXPORTED: u16 = 0x0020;
pub const HF_TABLE_COMPILED: u16 = 0x0010;

/// Null indexes (LAST[...Index]).
pub const FT_NULL: u32 = 0xFFFF;
pub const FT_SELF: u32 = 0xFFFE;
pub const CT_NULL: u32 = 0xFFFF;
pub const MT_NULL: u32 = 0xFFFF;
pub const EN_NULL: u32 = 0xFFFF;
pub const SG_NULL: u32 = 0xFFFF;
pub const LF_NULL: u32 = 0xFFFF;
pub const AT_NULL: u32 = 0xFFFF;
pub const TYP_NULL: u32 = 0xFFFF;
pub const NULL_NAME: u32 = 1;

/// Record sizes.
pub const MT_SIZE: u32 = 12;
pub const SG_SIZE: u32 = 3;
pub const FT_SIZE: u32 = 4;
pub const IMP_SIZE: u32 = 4;
pub const EXP_SIZE: u32 = 3; // + 2 * size words of links
pub const NT_SIZE: u32 = 3;
pub const TYP_SIZE: u32 = 4;
pub const TM_SIZE: u32 = 5;
pub const EN_SIZE: u32 = 1; // + nEntries words

/// Word offsets in an MTRecord.
pub mod mt {
    pub const NAME: usize = 0;
    pub const FILE: usize = 1;
    pub const CONFIG: usize = 2;
    pub const CODE_SGI: usize = 3;
    pub const CODE_OFFSET: usize = 4;
    pub const CODE_LENGTH: usize = 5;
    pub const SSEG: usize = 6;
    pub const LINKS: usize = 7;
    /// linkLoc (bits 0-1), namedInstance (2), initial (3), boundsChecks (4),
    /// nilChecks (5), tableCompiled (6), residentFrame (7), crossJumped (8),
    /// packageable (9), packed (10), linkspace (11), spare (12-15).
    pub const FLAGS: usize = 8;
    pub const FRAMESIZE: usize = 9;
    pub const ENTRIES: usize = 10;
    pub const ATOMS: usize = 11;
}

/// Bits of an MTRecord's FLAGS word.
pub const MF_LINK_LOC_SHIFT: u32 = 14; // frame 0, code 1, dontcare 2
pub const MF_NAMED_INSTANCE: u16 = 0x2000;
pub const MF_INITIAL: u16 = 0x1000;
pub const MF_BOUNDS_CHECKS: u16 = 0x0800;
pub const MF_NIL_CHECKS: u16 = 0x0400;
pub const MF_TABLE_COMPILED: u16 = 0x0200;
pub const MF_RESIDENT_FRAME: u16 = 0x0100;
pub const MF_CROSS_JUMPED: u16 = 0x0080;
pub const MF_PACKAGEABLE: u16 = 0x0040;
pub const MF_PACKED: u16 = 0x0020;
pub const MF_LINKSPACE: u16 = 0x0010;
/// spare[0]: NewMesaModule (OldMesaModule has it clear).
pub const MF_NEW_MESA: u16 = 0x0008;

/// LinkLocation.
pub const LINK_LOC_FRAME: u32 = 0;
pub const LINK_LOC_CODE: u32 = 1;
pub const LINK_LOC_DONTCARE: u32 = 2;

/// SegClass.
pub const SEG_CODE: u32 = 0;
pub const SEG_SYMBOLS: u32 = 1;
pub const SEG_ACMAP: u32 = 2;
pub const SEG_OTHER: u32 = 3;

/// BcdDefs.SGRecord [file, base, pages: [0..256), extraPages: [0..64), class: SegClass].
pub fn sg_words(file: u32, base: u32, pages: u32, extra_pages: u32, class: u32) -> [u16; 3] {
    [file as u16, base as u16, (((pages & 0xFF) << 8) | ((extra_pages & 0x3F) << 2) | (class & 3)) as u16]
}

/// Portable: module 0, interface 1.
pub const PORT_MODULE: u32 = 0;
pub const PORT_INTERFACE: u32 = 1;

/// IMPRecord [name, port (bit 0), namedInstance (bit 1), file, gfi].
pub fn imp_words(name: u32, port: u32, named_instance: bool, file: u32, gfi: u32) -> [u16; 4] {
    // namedInstance, the word's last field, fills bits 1-15
    [name as u16, (((port & 1) << 15) | named_instance as u32) as u16, file as u16, gfi as u16]
}

/// The first three words of an EXPRecord [name, size (bits 0-7), port (8),
/// namedInstance (9), typeExported (10-15), file]; its links follow.
pub fn exp_words(name: u32, size: u32, port: u32, named_instance: bool, type_exported: bool, file: u32) -> [u16; 3] {
    [
        name as u16,
        // typeExported, the word's last field, fills bits 10-15
        (((size & 0xFF) << 8) | ((port & 1) << 7) | ((named_instance as u32) << 6) | type_exported as u32) as u16,
        file as u16,
    ]
}

/// Namee tags.
pub const NAMEE_CONFIG: u32 = 0;
pub const NAMEE_MODULE: u32 = 1;
pub const NAMEE_IMPORT: u32 = 2;
pub const NAMEE_EXPORT: u32 = 3;

/// NTRecord [name, item: Namee]: the Namee tag fills its own word (it is the
/// last field there, as the binder and the Xerox BCDs have it), then the index.
pub fn nt_words(name: u32, tag: u32, index: u32) -> [u16; 3] { [name as u16, (tag & 3) as u16, index as u16] }

/// BcdDefs.Link tags.
pub const LINK_PROCEDURE: u32 = 0;
pub const LINK_SIGNAL: u32 = 1;
pub const LINK_VARIABLE: u32 = 2;
pub const LINK_TYPE: u32 = 3;

/// BcdDefs.Link (2 words): [tag (bits 0-1), gfi (2-15)] then
/// ep/index/offset/typeID.
pub fn link_words(tag: u32, gfi: u32, second: u32) -> [u16; 2] {
    [(((tag & 3) << 14) | (gfi & 0x3FFF)) as u16, second as u16]
}
pub const NULL_LINK: [u16; 2] = [0, 0];

/// procedure[gfi, ep].
pub fn proc_link(gfi: u32, ep: u32) -> [u16; 2] { link_words(LINK_PROCEDURE, gfi, ep) }
/// signal[gfi, index].
pub fn signal_link(gfi: u32, index: u32) -> [u16; 2] { link_words(LINK_SIGNAL, gfi, index) }
/// variable[gfi, offset].
pub fn frame_link(gfi: u32, offset: u32) -> [u16; 2] { link_words(LINK_VARIABLE, gfi, offset) }
/// type[typeID: index, fill: 0] (MakeTypeLink drops the top two bits of index).
pub fn type_link(index: u32) -> [u16; 2] { link_words(LINK_TYPE, 0, index) }

/// VersionStamp words [net/host, time low, time high] as Symbols and BcdDefs keep them.
pub fn stamp_words(s: &crate::mesac::symtab::Stamp) -> [u16; 3] { s.to_words() }
