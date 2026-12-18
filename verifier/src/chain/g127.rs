// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The field G = GF(2)[T] / (T^127 + T^63 + 1) (LONG.md, section 1).
#![allow(clippy::suspicious_arithmetic_impl)]

use crate::field::{F, Field};
use crate::hash::number;
use crate::json::Json;
use std::iter::{Product, Sum};
use std::ops::{Add, Mul, Sub};

/// All coefficients set.
const ALL: u128 = (1 << 127) - 1;

#[inline(always)]
fn carryless(a: u64, b: u64) -> u128 {
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    // SAFETY: the processor has this instruction, and the types are plain bits.
    unsafe {
        use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi64_si128};
        std::mem::transmute(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0))
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "pclmulqdq")))]
    {
        let (mut product, mut rest) = (0, b);
        while rest != 0 {
            product ^= u128::from(a) << rest.trailing_zeros();
            rest &= rest - 1;
        }
        product
    }
}

/// An element. Bit i is the coefficient of T^i, and bit 127 is always 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct G(pub u128);

/// The low and high halves of the product as a polynomial.
#[inline(always)]
fn long_product(G(a): G, G(b): G) -> (u128, u128) {
    let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    let middle = carryless(a0, b1) ^ carryless(a1, b0);
    (carryless(a0, b0) ^ middle << 64, carryless(a1, b1) ^ middle >> 64)
}

/// Uses T^128 = T^64 + T, and then the modulus itself for bit 127.
#[inline(always)]
fn reduce((low, high): (u128, u128)) -> G {
    let high = high ^ high >> 64;
    let x = low ^ high << 64 ^ high << 1;
    G(x & ALL ^ (x >> 127) << 63 ^ x >> 127)
}

fn checked(bits: u128) -> G {
    ensure!(bits <= ALL, "an element of G has bit 127 set");
    G(bits)
}

impl G {
    #[inline(always)]
    pub fn square(self) -> G {
        let (a0, a1) = (self.0 as u64, (self.0 >> 64) as u64);
        reduce((carryless(a0, a0), carryless(a1, a1)))
    }
}

impl Field for G {
    const ZERO: G = G(0);
    const ONE: G = G(1);

    /// The number of elements.
    fn prime() -> u128 {
        1 << 127
    }

    fn decode(bytes: &[u8]) -> G {
        checked(number(bytes))
    }

    fn coin(string: &[u8]) -> G {
        G(string.chunks(16).map(|half| number(half) & ALL).find(|&x| x > 1).unwrap_or(2))
    }

    fn named(json: &Json) -> Option<G> {
        Some(checked(json.to()))
    }

    #[inline(always)]
    fn times(self) -> impl Fn(G) -> G + Copy + Send + Sync {
        move |x| self * x
    }

    fn from_halves(_: u128, _: u128) -> G {
        reject!("G has no integers")
    }

    fn dot(a: &[G], b: &[impl Copy + Into<G>]) -> G {
        reduce(a.iter().zip(b).map(|(&a, &b)| long_product(a, b.into())).fold((0, 0), |x, y| (x.0 ^ y.0, x.1 ^ y.1)))
    }
}

/// Only lines over G write its buffers.
impl From<F> for G {
    #[inline(always)]
    fn from(F(x): F) -> G {
        G(x)
    }
}

impl From<G> for F {
    #[inline(always)]
    fn from(G(x): G) -> F {
        F(x)
    }
}

impl Add for G {
    type Output = G;
    #[inline(always)]
    fn add(self, other: G) -> G {
        G(self.0 ^ other.0)
    }
}

impl Sub for G {
    type Output = G;
    #[inline(always)]
    fn sub(self, other: G) -> G {
        self + other
    }
}

impl Mul for G {
    type Output = G;
    #[inline(always)]
    fn mul(self, other: G) -> G {
        reduce(long_product(self, other))
    }
}

impl Sum for G {
    fn sum<I: Iterator<Item = G>>(terms: I) -> G {
        terms.fold(G(0), G::add)
    }
}

impl Product for G {
    fn product<I: Iterator<Item = G>>(factors: I) -> G {
        factors.fold(G(1), G::mul)
    }
}

#[test]
fn products_follow_the_modulus() {
    let times_t = |x: u128| x << 1 ^ ((x >> 126) * (1 << 127 | 1 << 63 | 1));
    let by_bits = |a: G, b: G| G((0..127).rev().fold(0, |x, i| times_t(x) ^ (a.0 * (b.0 >> i & 1))));
    let mut all: Vec<G> = crate::hash::Strings { seed: [0; 32], first: 0, tag: crate::hash::Tag::String }.coins(0..100);
    all.extend((0..127).map(|i| G(1 << i)).chain([G(ALL)]));
    for &a in &all {
        all.iter().for_each(|&b| assert_eq!(a * b, by_bits(a, b)));
        assert_eq!((a * a.inverse(), a.square()), (G(1), a * a));
    }
    assert_eq!(G::dot(&all, &all[1..]), all.windows(2).map(|x| by_bits(x[0], x[1])).sum());
}
