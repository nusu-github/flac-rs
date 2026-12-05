#![no_std]
#![cfg_attr(verus_only, feature(proc_macro_hygiene))]
#![cfg_attr(verus_only, verifier::rlimit(20))]
#![allow(
    clippy::needless_else,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::manual_rotate
)]

extern crate alloc;

#[cfg(verus_only)]
#[allow(unused_imports)]
pub(crate) use vstd::prelude::*;

// Zero-dependency ghost-erasure shims for standard `cargo build` / `cargo test`.
// Never active during `verus` (Verus passes `--cfg verus_only` in both passes).
#[cfg(not(verus_only))]
#[allow(unused_macros)]
macro_rules! verus {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_only))]
#[allow(unused_macros)]
macro_rules! proof {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_only))]
#[allow(unused_macros)]
macro_rules! proof_decl {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_only))]
#[allow(unused_macros)]
macro_rules! proof_with {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_only))]
#[allow(unused_imports)]
pub(crate) use {proof, proof_decl, proof_with, verus};

/// Core error type for `flac-core` parsing, validation, and encoding primitives.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreError {
    UnexpectedEof,
    InvalidSync,
    ReservedField,
    BadHeader,
    BadMetadata,
    CrcMismatch,
    InvalidRiceParam,
    PartitionError,
    Overflow,
    OutOfBounds,
    InvalidUtf8Number,
    InvalidFormat(&'static str),
}

pub mod bitmath;
pub mod bitstream;
pub mod channels;
pub mod checksum;
#[cfg(all(feature = "ffi", not(verus_only)))]
pub mod ffi;
pub mod format;
pub mod fp_kernels;
pub mod predictors;
pub mod simd_f32;
pub mod simd_i32;
#[cfg(verus_only)]
pub mod verus_proofs;
