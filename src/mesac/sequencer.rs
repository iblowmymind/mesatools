//! Sequencer.CompileAction: run the passes.

use super::alloc::{CODE, TREE};
use super::log::ec;
use super::{Compiler, Outcome};

/// The creator stamp mesatools writes into its BCDs and symbols (Xerox's
/// compiler wrote its own version stamp): net 0, host 0, 7 Dec 2026 in Pilot time.
pub const COMPILER_VERSION: super::symtab::Stamp = super::symtab::Stamp { net: 0, host: 0, time: 3974054400 };

impl Compiler {
    /// Initialize: the tables and the own symbol table.
    fn seq_initialize(&mut self) {
        self.own = super::SymTab::default();
        self.own.a.chunkify(TREE);
        self.own.a.chunkify(CODE);
        self.own.create();
    }

    pub fn compile_action(&mut self) -> anyhow::Result<Outcome> {
        let o = self.opts.clone();
        self.data.formatting = false;
        self.data.file_map = o.file_map.clone();
        self.data.source_file = o.source_name.clone();
        self.data.source_version = o.source_version;
        self.data.object_file = o.object_name.clone();
        self.data.object_version = if o.object_version == Default::default() { o.source_version } else { o.object_version };
        self.data.compiler_version = COMPILER_VERSION;
        self.data.switches = default_switches();
        if o.predates(super::compilers::MESA_14) { self.data.set_switch('o', true) }
        for &(c, v) in &o.switches { if c.is_ascii_lowercase() { self.data.set_switch(c, v) } }
        self.data.n_errors = 0;
        self.data.n_warnings = 0;
        self.seq_initialize();

        let mut wrote_object = false;
        'run: {
            self.data.outer_ctx = self.prefill_mesa_symbols();
            self.data.text_index = 0;
            let _parsed = self.p1_unit()?;
            let n_parse_errors = self.data.n_errors;
            if n_parse_errors != 0 { break 'run; }
            let mut root = self.own.pop_tree();
            self.own.tree_reset();
            if o.debug_pass.map_or(false, |p| p <= 1) { self.debug_print(root, 1) }

            root = self.p2_unit(root);
            if o.debug_pass.map_or(false, |p| p <= 2) { self.debug_print(root, 2) }
            self.copier_file_init();
            root = self.p3_unit(root);
            self.p3_postlude(self.data.n_errors <= n_parse_errors);
            if o.debug_pass.map_or(false, |p| p <= 3) { self.debug_print(root, 3) }
            if self.data.n_errors > n_parse_errors { self.copier_file_reset(); break 'run; }
            self.start_object_file();
            wrote_object = true;
            self.p4_unit(root);
            if o.debug_pass.map_or(false, |p| p <= 4) { self.debug_print(super::symtab::TREE_NULL, 4) }
            self.copier_file_reset();
            if self.data.n_errors != 0 { break 'run; }
            if !self.data.interface { self.p5_module(); }
            self.table_out();
        }
        // Finalize
        let mut out = Outcome {
            source_lines: self.data.source_lines,
            errors: self.data.n_errors,
            warnings: self.data.n_warnings,
            ..Default::default()
        };
        if wrote_object {
            out.object_bytes = self.data.object_bytes;
            out.object_frame_size = self.data.global_frame_size + 4;
            out.link_count = self.data.link_count;
            self.end_object_file(self.data.n_errors == 0);
            if self.data.n_errors == 0 { out.object = Some(std::mem::take(&mut self.obj.bytes)) }
        }
        out.errors = self.data.n_errors;
        out.warnings = self.data.n_warnings;
        out.log = self.log_text();
        out.debug = std::mem::take(&mut self.debug);
        out.mentions = std::mem::take(&mut self.data.mentions);
        out.locals = std::mem::take(&mut self.data.locals);
        out.unset_rel_offsets = self.unset_rel_offsets();
        let _ = ec::ABORTED;
        Ok(out)
    }

    fn unset_rel_offsets(&self) -> Vec<u32> {
        use super::symtab::{body, SIZE_BODY_CATCH, SIZE_BODY_INNER, SIZE_BODY_OTHER, SIZE_BODY_OUTER};
        let (mut v, mut i, top) = (Vec::new(), 0, self.own.a.top[super::alloc::BODY]);
        while i < top {
            let n = if self.own.bb_kind(i) == body::OTHER {
                if !self.data.rel_offsets_set.contains(&i) { v.push(i) }
                SIZE_BODY_OTHER
            } else {
                match self.own.bb_nesting(i) { body::CATCH => SIZE_BODY_CATCH, body::INNER => SIZE_BODY_INNER, _ => SIZE_BODY_OUTER }
            };
            i += n;
        }
        v
    }

    /// Debug[PrintTree, PrintSymbols] after a pass.
    fn debug_print(&mut self, root: super::Link, pass: u32) {
        use std::fmt::Write;
        let _ = writeln!(self.debug, "-- after pass {pass}");
        self.print_tree_root(root);
        self.print_symbols(true);
    }
}

/// The compiler's default switches (Interface.PermanentSwitchDefaults):
/// f floating point, i Interpress, j cross jumping, m (unused), s sort
/// globals and entries by use, t (formatter), w warnings.
pub fn default_switches() -> [bool; 26] {
    let mut s = [false; 26];
    for c in ['f', 'i', 'j', 'm', 's', 't', 'w'] { s[(c as u8 - b'a') as usize] = true }
    s
}
