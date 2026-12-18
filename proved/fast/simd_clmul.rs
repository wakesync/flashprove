// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Stands in for src/simd_clmul.rs, and is trusted to compute the same. The product is one instruction.
//! SAFETY: the flags in this folder turn that instruction on for the whole program.
use std::simd::{simd_swizzle, u64x2};

#[derive(Clone, Copy)]
pub struct X(u64x2);

#[inline(always)]
pub fn load(x: u128) -> X { X(u64x2::from_array([x as u64, (x >> 64) as u64])) }

#[inline(always)]
pub fn store(a: X) -> u128 { a.0[0] as u128 | (a.0[1] as u128) << 64 }

#[inline(always)]
pub fn xor(a: X, b: X) -> X { X(a.0 ^ b.0) }

#[inline(always)]
pub fn left<const N: i32>(a: X) -> X { const { assert!(0 <= N && N < 64) }; X(a.0 << N as u64) }

#[inline(always)]
pub fn right<const N: i32>(a: X) -> X { const { assert!(0 <= N && N < 64) }; X(a.0 >> N as u64) }

/// The low words of a and b.
#[inline(always)]
pub fn lows(a: X, b: X) -> X { X(simd_swizzle!(a.0, b.0, [0, 2])) }

#[inline(always)]
pub fn highs(a: X, b: X) -> X { X(simd_swizzle!(a.0, b.0, [1, 3])) }

/// The carry-less product of a word of a, which bit 0 of WHICH picks, and a word of b, which bit 4 picks.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn clmul<const WHICH: i32>(a: X, b: X) -> X { X(unsafe { std::arch::x86_64::_mm_clmulepi64_si128::<WHICH>(a.0.into(), b.0.into()) }.into()) }

#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub fn clmul<const WHICH: i32>(a: X, b: X) -> X { load(unsafe { std::arch::aarch64::vmull_p64(a.0[WHICH as usize % 2], b.0[WHICH as usize / 16 % 2]) }) }

#[cfg(target_arch = "wasm64")]
#[inline(always)]
pub fn clmul<const WHICH: i32>(a: X, b: X) -> X { X(<[u64; 2]>::from(crate::clmul_soft::product(a.0[WHICH as usize % 2], b.0[WHICH as usize / 16 % 2])).into()) }
