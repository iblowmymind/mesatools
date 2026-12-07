//! Alloc (AMesa/14.0/MesaBasics AllocsA/AllocsB): the compiler's tables.
//!
//! Each table is a vector of 16-bit words that grows from 0. `words` bumps
//! the top of a table. `get_chunk` and `free_chunk` manage free chunks in a
//! table that was chunkified, as the tree and code tables are: sizes 3..6 are
//! kept on singly linked small lists, other sizes on the doubly linked rover
//! ring, and adjacent free chunks on the ring are merged as the rover passes
//! them. A free chunk's header is word 0: free (bit 0) and size (bits 1-15),
//! word 1: fLink, word 2: bLink, exactly as in the original, so the indexes
//! that come back are the original compiler's.

pub const N_TABLES: usize = 13;

/// Table selectors (SymbolSegment.mesa).
pub const TREE: usize = 0;
pub const SE: usize = 1;
pub const HT: usize = 2;
pub const SS: usize = 3;
pub const CTX: usize = 4;
pub const MD: usize = 5;
pub const BODY: usize = 6;
pub const LT: usize = 7;
pub const ST: usize = 8;
pub const EXT: usize = 9;
pub const AT: usize = 10;
pub const CONST: usize = 11;
pub const CODE: usize = 12;

const NULL_CHUNK: u32 = 0xFFFF_FFFF;
const CHUNK_SIZE: u32 = 3; // SIZE[Chunk]

#[derive(Clone, Debug)]
pub struct Chunks {
    first_small: u32,
    small: Vec<u32>,
    rover: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Alloc {
    /// The words of each table. `t[sel].len()` may exceed `top[sel]`.
    pub t: Vec<Vec<u16>>,
    pub top: [u32; N_TABLES],
    pub chunks: Vec<Option<Chunks>>,
}

#[derive(Debug)]
pub struct Failure(pub usize);

impl Alloc {
    pub fn new() -> Alloc {
        Alloc { t: vec![Vec::new(); N_TABLES], top: [0; N_TABLES], chunks: vec![None; N_TABLES] }
    }

    /// Alloc.Chunkify[table] with the default firstSmall 3, nSmall 4.
    pub fn chunkify(&mut self, table: usize) {
        self.chunks[table] = Some(Chunks { first_small: 3, small: vec![NULL_CHUNK; 4], rover: NULL_CHUNK });
    }

    fn ensure(&mut self, table: usize, size: u32) {
        let v = &mut self.t[table];
        if v.len() < size as usize { v.resize(size as usize, 0); }
    }

    /// Alloc.Words: `size` more words at the top of `table`.
    pub fn words(&mut self, table: usize, size: u32) -> u32 {
        let index = self.top[table];
        let new_top = index + size;
        if new_top > 0xFFFF { panic!("Alloc.Failure: table {table} overflow"); }
        self.ensure(table, new_top);
        self.top[table] = new_top;
        index
    }

    /// Alloc.Top.
    pub fn top(&self, table: usize) -> u32 { self.top[table] }

    /// Alloc.Bounds: the base (the words) and size of a table.
    pub fn bounds(&self, table: usize) -> &[u16] { &self.t[table][..self.top[table] as usize] }

    /// Alloc.Trim: cut a table back to `size` words (and forget its chunks).
    pub fn trim(&mut self, table: usize, size: u32) {
        assert!(size <= self.top[table], "Alloc.Failure: Trim beyond top");
        self.top[table] = size;
        self.reset_chunks(table);
    }

    /// Alloc.ResetChunk / ResetChunkInternal.
    pub fn reset_chunks(&mut self, table: usize) {
        if let Some(ch) = &mut self.chunks[table] {
            for s in ch.small.iter_mut() { *s = NULL_CHUNK; }
            ch.rover = NULL_CHUNK;
        }
    }

    /// Alloc.Reset: empty every table.
    pub fn reset(&mut self) {
        for i in 0..N_TABLES { self.top[i] = 0; self.reset_chunks(i); }
    }

    #[inline] fn w(&self, table: usize, i: u32) -> u16 { self.t[table][i as usize] }
    #[inline] fn sw(&mut self, table: usize, i: u32, v: u16) { self.t[table][i as usize] = v; }
    #[inline] fn c_free(&self, t: usize, p: u32) -> bool { self.w(t, p) & 0x8000 != 0 }
    #[inline] fn c_size(&self, t: usize, p: u32) -> u32 { (self.w(t, p) & 0x7FFF) as u32 }
    #[inline] fn set_c_size(&mut self, t: usize, p: u32, s: u32) { let w = self.w(t, p); self.sw(t, p, (w & 0x8000) | (s as u16 & 0x7FFF)); }
    #[inline] fn set_c_free(&mut self, t: usize, p: u32, f: bool) { let w = self.w(t, p); self.sw(t, p, if f { w | 0x8000 } else { w & 0x7FFF }); }
    #[inline] fn flink(&self, t: usize, p: u32) -> u32 { let v = self.w(t, p + 1); if v == 0xFFFF { NULL_CHUNK } else { v as u32 } }
    #[inline] fn blink(&self, t: usize, p: u32) -> u32 { let v = self.w(t, p + 2); if v == 0xFFFF { NULL_CHUNK } else { v as u32 } }
    #[inline] fn set_flink(&mut self, t: usize, p: u32, v: u32) { self.sw(t, p + 1, if v == NULL_CHUNK { 0xFFFF } else { v as u16 }); }
    #[inline] fn set_blink(&mut self, t: usize, p: u32, v: u32) { self.sw(t, p + 2, if v == NULL_CHUNK { 0xFFFF } else { v as u16 }); }

    /// Alloc.GetChunk.
    pub fn get_chunk(&mut self, size: u32, table: usize) -> u32 {
        let size = size.max(CHUNK_SIZE);
        let (first_small, n_small) = {
            let ch = self.chunks[table].as_ref().expect("Alloc.Failure: table not chunkified");
            (ch.first_small, ch.small.len() as u32)
        };
        let mut q = NULL_CHUNK;
        if size >= first_small && size < first_small + n_small {
            let offset = (size - first_small) as usize;
            let head = self.chunks[table].as_ref().unwrap().small[offset];
            if head != NULL_CHUNK {
                let next = self.flink(table, head);
                self.chunks[table].as_mut().unwrap().small[offset] = next;
                q = head;
            }
        }
        if q == NULL_CHUNK { q = self.get_rover_chunk(size, table); }
        if q == NULL_CHUNK { q = self.words(table, size); }
        self.set_c_free(table, q, false);
        q
    }

    fn get_rover_chunk(&mut self, size: u32, table: usize) -> u32 {
        let mut p = self.chunks[table].as_ref().unwrap().rover;
        if p == NULL_CHUNK { return NULL_CHUNK; }
        loop {
            let mut node_size = self.c_size(table, p);
            loop {
                let next = p + node_size;
                if next == self.top[table] || !self.c_free(table, next) { break; }
                let (nb, nf) = (self.blink(table, next), self.flink(table, next));
                self.set_flink(table, nb, nf);
                self.set_blink(table, nf, nb);
                node_size += self.c_size(table, next);
                self.set_c_size(table, p, node_size);
                self.chunks[table].as_mut().unwrap().rover = p;
            }
            let n = node_size as i64 - size as i64;
            if n == 0 {
                if self.flink(table, p) == p {
                    self.chunks[table].as_mut().unwrap().rover = NULL_CHUNK;
                } else {
                    let (pb, pf) = (self.blink(table, p), self.flink(table, p));
                    self.set_flink(table, pb, pf);
                    self.chunks[table].as_mut().unwrap().rover = pf;
                    self.set_blink(table, pf, pb);
                }
                return p;
            }
            if n >= CHUNK_SIZE as i64 {
                self.set_c_size(table, p, n as u32);
                self.chunks[table].as_mut().unwrap().rover = p;
                return p + n as u32;
            }
            p = self.flink(table, p);
            if p == self.chunks[table].as_ref().unwrap().rover { return NULL_CHUNK; }
        }
    }

    /// Alloc.FreeChunk.
    pub fn free_chunk(&mut self, index: u32, size: u32, table: usize) {
        let size = size.max(CHUNK_SIZE);
        let (first_small, n_small) = {
            let ch = self.chunks[table].as_ref().expect("Alloc.Failure: table not chunkified");
            (ch.first_small, ch.small.len() as u32)
        };
        self.set_c_size(table, index, size);
        if size >= first_small && size < first_small + n_small {
            let offset = (size - first_small) as usize;
            let head = self.chunks[table].as_ref().unwrap().small[offset];
            self.set_flink(table, index, head);
            self.chunks[table].as_mut().unwrap().small[offset] = index;
            self.set_blink(table, index, NULL_CHUNK);
            return;
        }
        self.free_rover_chunk(index, size, table);
    }

    fn free_rover_chunk(&mut self, p: u32, size: u32, table: usize) {
        self.set_c_size(table, p, size);
        let rover = self.chunks[table].as_ref().unwrap().rover;
        if rover == NULL_CHUNK {
            self.chunks[table].as_mut().unwrap().rover = p;
            self.set_flink(table, p, p);
            self.set_blink(table, p, p);
        } else {
            let rf = self.flink(table, rover);
            self.set_flink(table, p, rf);
            self.set_blink(table, rf, p);
            self.set_blink(table, p, rover);
            self.set_flink(table, rover, p);
        }
        self.set_c_free(table, p, true);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn chunks_reuse() {
        let mut a = Alloc::new();
        a.chunkify(TREE);
        let n0 = a.get_chunk(2, TREE);
        assert_eq!(n0, 0);
        let n1 = a.get_chunk(4, TREE);
        assert_eq!(n1, 3);
        let n2 = a.get_chunk(10, TREE);
        assert_eq!(n2, 7);
        a.free_chunk(n1, 4, TREE);
        assert_eq!(a.get_chunk(4, TREE), 3);
        a.free_chunk(n2, 10, TREE);
        assert_eq!(a.get_chunk(7, TREE), 10);
        assert_eq!(a.get_chunk(3, TREE), 7);
    }
}
