//! SymLiteralPack: type and atom literals. Mesa 14 has no REF literals, so
//! only UTypeId and the empty enumerations do anything.

use super::symtab::*;
use super::Compiler;

impl Compiler {
    /// UTypeId: the module and index that identify a type.
    pub fn symlit_utype_id(&self, typ: SEIndex) -> (MDIndex, SEIndex) {
        let s = &self.own;
        let sei = s.cluster_se(typ);
        if !s.se_is_cons(sei) {
            let ctx = s.id_ctx(sei);
            if s.ctx_tag(ctx) == ctx_tag::INCLUDED {
                if s.ctx_level(ctx) == LZ { (OWN_MDI, sei) } else { (s.ctx_module(ctx), s.id_value(sei)) }
            } else {
                (if self.symlit_predeclared(sei) { MD_NULL } else { OWN_MDI }, sei)
            }
        } else {
            let std = |c: CTXIndex| (2..=12).contains(&c);
            let mdi = match s.cons_tag(sei) {
                tc::BASIC => MD_NULL,
                tc::ENUMERATED => if std(s.enum_value_ctx(sei)) { MD_NULL } else { OWN_MDI },
                tc::RECORD => if std(s.rec_field_ctx(sei)) { MD_NULL } else { OWN_MDI },
                tc::OPAQUE => if self.symlit_predeclared(s.opq_id(sei)) { MD_NULL } else { OWN_MDI },
                _ => OWN_MDI,
            };
            (mdi, sei)
        }
    }
    fn symlit_predeclared(&self, sei: SEIndex) -> bool {
        sei == SE_NULL || (!self.own.se_is_cons(sei) && { let c = self.own.id_ctx(sei); c > CTX_NULL && c <= 12 })
    }
    /// DescribeTypes: (offset, length) of the type table; always empty.
    pub fn symlit_describe_types(&self) -> (u32, u32) { (0, 0) }
    pub fn symlit_describe_ref_lits(&self) -> (u32, u32) { (0, 0) }
}
