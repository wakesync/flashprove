// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Arithmetic modulo a drawn number q, which is odd and has 126 bits (MACHINE.md, section 14).

use crate::field::{Dot, F, Field, Total, wide_product};
use crate::hash::number;
use std::cell::Cell;
use std::iter::{Product, Sum};
use std::ops::{Add, Mul, Sub};

/// q, floor(2^253 / q) and 1 / q mod 2^64.
#[derive(Clone, Copy)]
pub struct Modulus(u128, u128, u64);

thread_local!(static MODULUS: Cell<Modulus> = const { Cell::new(Modulus(0, 0, 0)) });

/// This thread's modulus.
#[inline(always)]
pub fn modulus_now() -> Modulus {
    MODULUS.get()
}

pub fn adopt(modulus: Modulus) {
    MODULUS.set(modulus);
}

/// Long division of low + 2^128 high. Returns the quotient's lowest 128 bits, and the remainder.
pub fn divide(halves: [u128; 2], by: u128) -> (u128, u128) {
    (0..256).rfold((0, 0), |(quotient, rest), i| {
        let rest = 2 * rest + (halves[i / 128] >> (i % 128) & 1);
        if rest < by { (quotient << 1, rest) } else { (quotient << 1 | 1, rest - by) }
    })
}

pub fn work_modulo(q: u128) {
    assert!(q >> 125 == 1 && q % 2 == 1);
    let inverse = (0..6).fold(1u64, |x, _| x.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(q as u64))));
    adopt(Modulus(q, divide([0, 1 << 125], q).0, inverse));
}

/// A residue, always below q.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct R(u128);

/// For a number from -q to q, without a branch.
#[inline(always)]
fn lift(x: u128, q: u128) -> R {
    let sign = ((x >> 64) as i64 >> 63) as u64;
    R(x.wrapping_add((((q >> 64) as u64 & sign) as u128) << 64 | (q as u64 & sign) as u128))
}

/// For a number under 2q.
#[inline(always)]
fn settle(x: u128) -> R {
    lift(x.wrapping_sub(R::prime()), R::prime())
}

impl Field for R {
    const ZERO: R = R(0);
    const ONE: R = R(1);

    #[inline(always)]
    fn prime() -> u128 {
        modulus_now().0
    }

    fn decode(bytes: &[u8]) -> R {
        F(number(bytes)).into()
    }

    fn coin(string: &[u8]) -> R {
        F(2 + number(&string[..16]) % (1 << 125)).into()
    }

    /// Barrett's method. Each of the quotient's two cut factors loses under a half, so it is at most 1 too small.
    #[inline(always)]
    fn from_halves(low: u128, high: u128) -> R {
        let quotient = wide_product(high << 4 | low >> 124, modulus_now().1)[1] >> 1;
        settle(low.wrapping_sub(quotient.wrapping_mul(R::prime())))
    }

    /// Here the quotient has one word, and cutting the second factor further loses under a quarter.
    #[inline(always)]
    fn from_words(low: u128, high: u64) -> R {
        let quotient = ((high << 4 | (low >> 124) as u64) as u128 * (modulus_now().1 >> 64)) >> 65;
        settle(low.wrapping_sub(quotient.wrapping_mul(R::prime())))
    }

    /// With halves of 63 bits, 2^64 x w is a sum under 2^64 q. One step of Montgomery's method divides it by 2^64.
    fn times(self) -> impl Fn(R) -> R + Copy + Send + Sync {
        let (Modulus(q, _, inverse), R(a)) = (modulus_now(), R::from_halves(self.0 << 64, self.0 >> 64));
        let R(b) = R::from_halves(a << 63, a >> 65);
        #[inline(always)]
        move |R(x)| {
            let (x, y, word) = (x % (1 << 63), x >> 63, |x: u128| x as u64 as u128);
            let low = (x * word(a)).wrapping_add(word(y) * word(b));
            let high = (x * (a >> 64)).wrapping_add(word(y) * (b >> 64)).wrapping_add(low >> 64);
            let m = (low as u64).wrapping_mul(inverse) as u128;
            lift(high.wrapping_sub((m * (q >> 64)).wrapping_add((m * word(q)) >> 64)), q)
        }
    }

    #[inline(always)]
    fn total(terms: &[R]) -> R {
        let mut sum = Total::default();
        terms.iter().for_each(|x| sum.add(x.0));
        R::from_words(sum.0, sum.1)
    }

    fn dot(a: &[R], b: &[impl Copy + Into<R>]) -> R {
        R::inner(a.iter().zip(b).map(|(&a, &b)| (a, b.into())))
    }
}

impl R {
    #[inline(always)]
    pub fn inner(pairs: impl Iterator<Item = (R, R)>) -> R {
        let mut sum = Dot::default();
        pairs.for_each(|(a, b)| sum.add(a.into(), b.into()));
        let (low, high, top) = sum.words();
        let R(top) = R::from_halves(high << 64 | low >> 64, (top as u128) << 64 | high >> 64);
        R::from_halves(top << 64 | low as u64 as u128, top >> 64)
    }
}

impl From<F> for R {
    #[inline(always)]
    fn from(F(x): F) -> R {
        ensure!(x < R::prime(), "a late line reads an element that is not a residue");
        R(x)
    }
}

impl From<R> for F {
    #[inline(always)]
    fn from(R(x): R) -> F {
        F(x)
    }
}

impl Add for R {
    type Output = R;
    #[inline(always)]
    fn add(self, other: R) -> R {
        settle(self.0.wrapping_add(other.0))
    }
}

impl Sub for R {
    type Output = R;
    #[inline(always)]
    fn sub(self, other: R) -> R {
        lift(self.0.wrapping_sub(other.0), R::prime())
    }
}

impl Mul for R {
    type Output = R;
    #[inline(always)]
    fn mul(self, other: R) -> R {
        let [low, high] = wide_product(self.0, other.0);
        R::from_halves(low, high)
    }
}

impl Sum for R {
    fn sum<I: Iterator<Item = R>>(terms: I) -> R {
        terms.fold(R(0), R::add)
    }
}

impl Product for R {
    fn product<I: Iterator<Item = R>>(factors: I) -> R {
        factors.fold(R(1), R::mul)
    }
}

#[test]
fn products_agree_with_long_division() {
    use crate::field::dots;
    let mut x = F(3);
    let mut next = || {
        x = x * x + F(1);
        x.0
    };
    for i in 0..3000 {
        let q = [1 << 125 | i, (1 << 126) - i, 1 << 125 | next() >> 3][i as usize % 3] | 1;
        work_modulo(q);
        let values = [0, 1, q / 2, q - 1, q - 1 - (next() >> 70), next() % q, next() % q];
        for (a, b) in values.into_iter().flat_map(|a| values.map(|b| (a, b))) {
            assert_eq!((R(a) * R(b)).0, divide(wide_product(a, b), q).1);
            assert_eq!(
                [R(a).times()(R(b)).0, F(!a - q).times()(F(!b - q)).0],
                [(R(a) * R(b)).0, (F(!a - q) * F(!b - q)).0]
            );
            assert_eq!(R::from_words(!a, (!b >> 69) as u64).0, divide([!a, !b >> 69], q).1);
            let (mut r, mut f) = (vec![], vec![]);
            dots(&[[R(b); 37], [R(a); 37], [R(1); 37]].repeat(11).concat(), &[R(a); 37], &mut r);
            dots(&[F(0) - F(b); 32 * 37], &[F(0) - F(a); 37], &mut f);
            assert!(r == [R(b), R(a), R(1)].map(|x| R(a) * x * R(37)).repeat(11) && f == [F(a) * F(b) * F(37); 32]);
            assert_eq!(R::dot(&[R(a); 37], &[F(b); 50]).0, (R(a) * R(b) * R(37)).0);
        }
    }
}
