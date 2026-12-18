// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Stands in for src/simd.rs, and is trusted to compute the same. It is safe Rust on the vectors of Rust's library.
use std::array::from_fn;
use std::simd::{ToBytes, i16x32, i32x16, num::SimdInt, num::SimdUint, simd_swizzle, u8x64, u32x4, u64x2, u64x4, u64x8};

#[derive(Clone, Copy)]
pub struct V(u64x8);

/// Lane l is x[l].
#[inline(always)]
pub fn load(x: [u64; 8]) -> V { V(u64x8::from_array(x)) }

#[inline(always)]
pub fn store(a: V) -> [u64; 8] { a.0.to_array() }

/// Lane l is bytes 8 l to 8 l + 7, the lowest first.
#[inline(always)]
pub fn load_bytes(x: [u8; 64]) -> V { V(u64x8::from_le_bytes(u8x64::from_array(x))) }

#[inline(always)]
pub fn store_bytes(a: V) -> [u8; 64] { a.0.to_le_bytes().to_array() }

#[inline(always)]
pub fn splat(x: u64) -> V { V(u64x8::splat(x)) }

#[inline(always)]
pub fn add(a: V, b: V) -> V { V(a.0 + b.0) }

#[inline(always)]
pub fn xor(a: V, b: V) -> V { V(a.0 ^ b.0) }

/// To the right.
#[inline(always)]
pub fn rotate<const R: i32>(a: V) -> V { const { assert!(0 < R && R < 64) }; V(a.0 >> R as u64 | a.0 << 64 - R as u64) }

/// Lane l is lane which[l] mod 16 of the lanes of a followed by those of b.
#[inline(always)]
pub fn permute2(a: V, which: V, b: V) -> V { load(store(which).map(|k| [a, b][k as usize / 8 % 2].0[k as usize % 8])) }

#[derive(Clone, Copy)]
pub struct P(u64x2);

#[inline(always)]
pub fn pair(a: u64, b: u64) -> P { P(u64x2::from_array([a, b])) }

#[inline(always)]
pub fn both(x: P) -> [u64; 2] { x.0.to_array() }

#[inline(always)]
pub fn add2(x: P, y: P) -> P { P(x.0 + y.0) }

#[inline(always)]
pub fn xor2(x: P, y: P) -> P { P(x.0 ^ y.0) }

#[inline(always)]
pub fn rotate2<const R: i32>(x: P) -> P {
    let bytes = x.0.to_le_bytes();
    P(match R {
        16 => u64x2::from_le_bytes(simd_swizzle!(bytes, [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9])),
        24 => u64x2::from_le_bytes(simd_swizzle!(bytes, [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10])),
        32 => u64x2::from_le_bytes(simd_swizzle!(bytes, [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11])),
        _ => x.0 >> R as u64 | x.0 << 64 - R as u64,
    })
}

#[inline(always)]
pub fn pair_of(x: u128) -> P { P(u64x2::from_le_bytes(x.to_le_bytes().into())) }

/// Half I of each word of x, times half word J of y.
#[inline(always)]
pub fn cross<const I: usize, const J: usize>(x: P, y: P) -> P {
    const { assert!(I < 2 && J < 4) };
    let [x, y] = [x, y].map(|v| u32x4::from_le_bytes(v.0.to_le_bytes()));
    let (x, y) = (x.rotate_elements_left::<I>(), y.rotate_elements_left::<J>());
    P(simd_swizzle!(x, [0, 2]).cast::<u64>() * simd_swizzle!(y, [0, 0]).cast())
}

#[inline(always)]
pub fn upper2(x: P) -> P { P(x.0 >> 32) }

#[inline(always)]
pub fn lower2(x: P, y: P) -> P { P(x.0 - (y.0 << 32)) }

#[derive(Clone, Copy)]
pub struct Q(u64x4);

#[inline(always)]
pub fn four(a: u64, b: u64, c: u64, d: u64) -> Q { Q(u64x4::from_array([a, b, c, d])) }

#[inline(always)]
pub fn all_four(x: Q) -> (u64, u64, u64, u64) { x.0.to_array().into() }

#[inline(always)]
pub fn add4(x: Q, y: Q) -> Q { Q(x.0 + y.0) }

/// A float's exponent and leading bits are the slot. Clearing a lower bit keeps it from rounding up. From an earlier verifier of this tree.
#[inline(always)]
pub fn slot(word: u32) -> u32 {
    let a = word.min(!word);
    let k = a.min(a ^ 0x7fff_ffff) as i32;
    (((k & !(k >> 12)) as f32).to_bits() >> 13).saturating_sub(126 << 10) | a >> 30 << 15
}

pub type Table = [u16; 65536];
/// The bytes of two weights by turns: the lowest of each digit, then the next.
pub struct Weights([i16x32; 64]);

pub fn lay(w: &[u128; 128]) -> Weights { Weights(from_fn(|p| i16x32::from_array(from_fn(|k| w[2 * p + k % 2].to_le_bytes()[k / 2 % 4 * 4 + k / 8] as i16)))) }

/// Multiplies by the halves of x, and adds neighbours.
#[cfg(not(target_arch = "wasm64"))]
#[inline(always)]
fn madd(a: i16x32, x: i32) -> i32x16 {
    let all = a.cast::<i32>() * i16x32::from_le_bytes(i32x16::splat(x).to_le_bytes()).cast();
    let (even, odd) = all.extract::<0, 16>().deinterleave(all.extract::<16, 16>());
    even + odd
}

#[cfg(target_arch = "wasm64")]
#[inline(always)]
fn madd(a: i16x32, x: i32) -> i32x16 {
    use std::arch::wasm64::{i16x8, i32x4_dot_i16x8 as dot, i32x4_extract_lane as lane, i32x4_splat};
    let four = |[a, b, c, d, e, f, g, h]: [i16; 8]| dot(i16x8(a, b, c, d, e, f, g, h), i32x4_splat(x));
    let all = [0, 1, 2, 3].map(|k| four(a.as_array().as_chunks().0[k])).map(|y| [lane::<0>(y), lane::<1>(y), lane::<2>(y), lane::<3>(y)]);
    i32x16::from_slice(all.as_flattened())
}

#[inline(never)]
pub fn weigh(table: &Table, slots: &[u32; 128], w: &Weights) -> [u64; 4] {
    let noise = |i: usize| table[slots[i] as u16 as usize] as i32;
    let one = |p: usize| madd(w.0[p], (noise(2 * p) | noise(2 * p + 1) << 16) & 0x7fff_7fff);
    let sums = (0..32).fold(i32x16::splat(0), |sums, p| sums + one(2 * p) + one(2 * p + 1));
    let [a, b, c, d] = [sums.extract::<0, 4>(), sums.extract::<4, 4>(), sums.extract::<8, 4>(), sums.extract::<12, 4>()].map(|x| x.cast::<u64>());
    (a + (b << 8) + (c << 16) + (d << 24)).to_array()
}
