//! `decompile`: Mesa source from a module's PrincOps code.

pub mod big;
pub mod check;
mod copies;
pub mod like;
pub mod emit;
pub mod inl;
pub mod input;
pub mod ir;
pub mod lift;
pub mod lines;
pub mod own;
pub mod nosym;
pub mod opt;
pub mod place;
pub mod render;
pub mod rows;
pub mod sym;
pub mod tree;
pub mod ways;
#[cfg(test)]
mod tests;
