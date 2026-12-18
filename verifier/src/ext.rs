// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The binary fields K and E, and their code (MACHINE.md, section 11). An element of K is a u64.

use crate::hash::number;
use long::{Long, carryless, reduce};
use std::array::from_fn;
use std::iter::{Product, Sum, once, successors};
use std::ops::{Add, Mul};
use std::sync::LazyLock;

/// Polynomials of up to 128 bits.
#[cfg(not(all(target_feature = "avx2", target_feature = "pclmulqdq")))]
mod long {
    pub type Long = u128;

    /// The product of the lower halves.
    pub fn carryless(a: Long, b: Long) -> Long {
        super::set_bits(b as u64).fold(0, |sum, i| sum ^ (a as u64 as u128) << i)
    }

    /// Products modulo x^64 + x^4 + x^3 + x + 1. Their bit 127 is clear.
    pub fn reduce(products: [Long; 2]) -> [u64; 2] {
        products.map(|product| {
            let high = (product >> 64) as u64;
            let high = high ^ high >> 60 ^ high >> 61;
            product as u64 ^ high ^ high << 1 ^ high << 3 ^ high << 4
        })
    }
}

/// The same in vector registers.
// SAFETY: the processor has these instructions, and the types are plain bits.
#[cfg(all(target_feature = "avx2", target_feature = "pclmulqdq"))]
mod long {
    use std::arch::x86_64::*;

    #[derive(Clone, Copy)]
    pub struct Long(__m128i);

    impl From<u64> for Long {
        #[inline(always)]
        fn from(x: u64) -> Long {
            Long(unsafe { _mm_cvtsi64_si128(x as i64) })
        }
    }

    impl std::ops::BitXor for Long {
        type Output = Long;
        #[inline(always)]
        fn bitxor(self, other: Long) -> Long {
            Long(unsafe { _mm_xor_si128(self.0, other.0) })
        }
    }

    #[inline(always)]
    pub fn carryless(a: Long, b: Long) -> Long {
        Long(unsafe { _mm_clmulepi64_si128::<0>(a.0, b.0) })
    }

    #[inline(always)]
    pub fn reduce([a, b]: [Long; 2]) -> [u64; 2] {
        unsafe {
            let (low, high, xor) =
                (_mm_unpacklo_epi64(a.0, b.0), _mm_unpackhi_epi64(a.0, b.0), |a, b| _mm_xor_si128(a, b));
            let high = xor(high, xor(_mm_srli_epi64::<60>(high), _mm_srli_epi64::<61>(high)));
            let high = xor(high, _mm_slli_epi64::<1>(high));
            std::mem::transmute(xor(low, xor(high, _mm_slli_epi64::<3>(high))))
        }
    }
}

fn set_bits(x: u64) -> impl Iterator<Item = usize> {
    (0..64 - x.leading_zeros() as usize).filter(move |i| x >> i & 1 == 1)
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct E(pub [u64; 2]);

impl E {
    pub const ZERO: E = E([0; 2]);
    pub const ONE: E = E([1, 0]);
    pub const Y: E = E([0, 1]);

    pub fn decode(bytes: &[u8]) -> E {
        E(from_fn(|h| number(&bytes[8 * h..][..8]) as u64))
    }

    pub fn coin(string: &[u8]) -> E {
        let E([a, b]) = E::decode(string);
        E([a, b | 1 << 63])
    }

    /// The power 2^128 - 2.
    pub fn inverse(self) -> E {
        successors(Some(self * self), |&x| Some(x * x)).take(127).product()
    }
}

impl Add for E {
    type Output = E;
    #[inline(always)]
    fn add(self, other: E) -> E {
        E(from_fn(|h| self.0[h] ^ other.0[h]))
    }
}

impl Mul for E {
    type Output = E;
    #[inline(always)]
    fn mul(self, other: E) -> E {
        dot(once((&self, &other)))
    }
}

impl Mul<u64> for E {
    type Output = E;
    #[inline(always)]
    fn mul(self, word: u64) -> E {
        let p = |h: usize| carryless(self.0[h].into(), word.into());
        E(reduce([p(0), p(1)]))
    }
}

impl Sum for E {
    fn sum<I: Iterator<Item = E>>(terms: I) -> E {
        terms.fold(E::ZERO, E::add)
    }
}

impl Product for E {
    fn product<I: Iterator<Item = E>>(factors: I) -> E {
        factors.fold(E::ONE, E::mul)
    }
}

/// The sum of a b over the pairs, by Karatsuba's method. It is reduced only at the end.
#[inline(always)]
pub fn dot<'a>(pairs: impl IntoIterator<Item = (&'a E, &'a E)>) -> E {
    short_dot(pairs.into_iter().map(|(a, b)| (a, &b.0)))
}

/// The same for columns of bits.
#[inline(always)]
pub fn short_dot<'a>(pairs: impl IntoIterator<Item = (&'a E, &'a [u64; 2])>) -> E {
    let mut sum = ShortDot::new();
    pairs.into_iter().for_each(|(a, b)| sum.add(a, b));
    sum.value()
}

pub struct ShortDot([Long; 3]);

impl ShortDot {
    #[inline(always)]
    pub fn new() -> ShortDot {
        ShortDot([0u64.into(); 3])
    }

    #[inline(always)]
    pub fn add(&mut self, a: &E, b: &[u64; 2]) {
        let ([a0, a1], [b0, b1], s) = (a.0.map(Long::from), b.map(Long::from), self.0);
        self.0 = [s[0] ^ carryless(a0, b0), s[1] ^ carryless(a0 ^ a1, b0 ^ b1), s[2] ^ carryless(a1, b1)];
    }

    /// y^2 is y + x^61.
    #[inline(always)]
    pub fn value(&self) -> E {
        let [high, upper] = reduce([self.0[2], self.0[0] ^ self.0[1]]);
        E([reduce([self.0[0] ^ carryless(high.into(), (1u64 << 61).into()), 0u64.into()])[0], upper])
    }
}

/// The even v with v^2 + v = c, by elimination. A row holds v^2 + v above v.
fn solve(c: u64) -> u64 {
    let clear = |rows: &[u128], row: u128| rows.iter().fold(row, |row, other| row.min(row ^ other));
    let mut rows = Vec::new();
    for v in (1..64).map(|i| 1 << i) {
        rows.push(clear(&rows, (((E([v, 0]) * v).0[0] ^ v) as u128) << 64 | v as u128));
    }
    clear(&rows, (c as u128) << 64).try_into().unwrap()
}

pub fn point(i: usize) -> E {
    static BETAS: LazyLock<Vec<u64>> = LazyLock::new(|| successors(Some(1), |&c| Some(solve(c))).take(32).collect());
    set_bits(i as u64).map(|l| E([BETAS[l], 0])).sum()
}

/// s_0(v), s_1(v), ...
pub fn steps(v: E) -> impl Iterator<Item = E> {
    successors(Some(v), |&s| Some(s * s + s))
}
