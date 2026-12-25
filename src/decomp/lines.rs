//! Where the statements of a procedure are in its source.  A module's symbols
//! have a table for the debugger that says, body by body, at which byte of the
//! code each statement begins and at which character of the source text it is.
//! What an INLINE procedure expands to all has the place of its call.

use super::lift::{self, Kind};
use super::sym::*;
use crate::mesac::symtab::*;

/// The statements of the body of `k`, whose code starts at `start`: the pc and
/// the place in the source of each, in the order of the code.
pub fn lines(s: &Sym, k: Kind, start: usize) -> Vec<(usize, u32)> {
    let b = lift::body_of(s, k);
    if b == lift::NO_BODY || s.st.bb_info_mark(b) != body::EXTERNAL { return vec![]; }
    let first = s.st.bb_start_index(b) as usize;
    // (its catch phrases have theirs after it)
    let inner = lift::all_blocks(s, b).into_iter().filter(|&c| s.st.bb_kind(c) == body::CALLABLE && s.st.bb_info_mark(c) == body::EXTERNAL).map(|c| s.st.bb_start_index(c) as usize).filter(|&i| i > first).min();
    let end = (first + s.st.bb_index_length(b) as usize).min(inner.unwrap_or(usize::MAX)).min(s.st.fg_table.len());
    let (mut source, mut pc) = (s.st.bb_source_index(b), start);
    let mut v = vec![];
    for &e in s.st.fg_table.get(first..end).unwrap_or(&[]) {
        if e & 0x8000 == 0 { source += e as u32 & 0xFF; pc += e as usize >> 8; v.push((pc, source)); }
        else if e & 0x4000 == 0 { source += e as u32 & 0x3FFF; } else { pc += e as usize & 0x3FFF; }
    }
    v
}
