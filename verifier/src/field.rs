// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Arithmetic modulo p = 2^128 - 9 * 2^32 + 1 (MACHINE.md, section 1).

use std::array::from_fn;
use std::hint::select_unpredictable;
use std::iter::{Product, Sum};
use std::ops::{Add, Mul, Sub};
use std::sync::OnceLock;
#[cfg(target_feature = "avx2")]
use std::{arch::x86_64::*, mem::transmute};

/// 2^128 mod p.
const C: u128 = (9 << 32) - 1;
const P: u128 = C.wrapping_neg();
const LOW: u128 = u64::MAX as u128;

/// The numbers modulo p or modulo a smaller prime. Buffers hold both as F.
pub trait Field: 'static + Copy + Eq + Send + Sync + From<F> + Into<F> + Sum + Product
where
    Self: Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self>,
{
    const ZERO: Self;
    const ONE: Self;
    fn prime() -> u128;
    fn decode(bytes: &[u8]) -> Self;
    fn coin(string: &[u8]) -> Self;
    /// The element that a program names, if it isn't an integer's.
    fn named(_: &crate::json::Json) -> Option<Self> {
        None
    }
    /// low + 2^128 high, for high under 2^124.
    fn from_halves(low: u128, high: u128) -> Self;
    /// Multiplies many by this one.
    fn times(self) -> impl Fn(Self) -> Self + Copy + Send + Sync;
    /// The inner product, as far as the shorter of the two goes.
    fn dot(a: &[Self], b: &[impl Copy + Into<Self>]) -> Self;

    fn total(terms: &[Self]) -> Self {
        terms.iter().copied().sum()
    }

    fn pow(self, exponent: u128) -> Self {
        let bits = (0..128 - exponent.leading_zeros()).rev();
        bits.fold(Self::ONE, |x, bit| if exponent >> bit & 1 == 1 { x * x * self } else { x * x })
    }

    /// low + 2^128 high, for high under 2^59.
    #[inline(always)]
    fn from_words(low: u128, high: u64) -> Self {
        Self::from_halves(low, high.into())
    }

    /// 1 over the product of these coins.
    fn over(coins: &[Self]) -> Self {
        coins.iter().copied().product::<Self>().inverse()
    }

    fn inverse(self) -> Self {
        ensure!(self != Self::ZERO, "division by zero");
        self.pow(Self::prime() - 2)
    }
}

/// An element, always below p.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct F(pub u128);

/// x + 2^128 carry, for a number under 2p. Random elements hardly ever come here.
#[cold]
#[inline(always)]
fn settle(x: u128, carry: bool) -> F {
    F(if carry || x >= P { x.wrapping_add(C) } else { x })
}

impl Field for F {
    const ZERO: F = F(0);
    const ONE: F = F(1);

    fn prime() -> u128 {
        P
    }

    fn decode(bytes: &[u8]) -> F {
        F::reduce(u128::from_le_bytes(bytes.try_into().unwrap()), 0)
    }

    #[inline(always)]
    fn from_halves(low: u128, high: u128) -> F {
        F::reduce(low, high)
    }

    #[inline(always)]
    fn from_words(low: u128, high: u64) -> F {
        Total(low, high).value()
    }

    fn times(self) -> impl Fn(F) -> F + Copy + Send + Sync {
        let (F(a), F(b)) = (self, self * F(1 << 64));
        #[inline(always)]
        move |F(x)| {
            let words = |x: u64, a: u128| {
                let low = x as u128 * (a & LOW);
                let high = x as u128 * (a >> 64) + (low >> 64);
                [low as u64, high as u64, (high >> 64) as u64]
            };
            let (x, y) = (words(x as u64, a), words((x >> 64) as u64, b));
            let (low, carry) = x[0].overflowing_add(y[0]);
            let (middle, carry) = x[1].carrying_add(y[1], carry);
            let (high, carry) = x[2].carrying_add(y[2], carry);
            let more = high as u128 * C;
            let more = (((more >> 64) as u64 + (C as u64 & (carry as u64).wrapping_neg())) as u128) << 64 | more & LOW;
            let (x, carry) = more.overflowing_add((middle as u128) << 64 | low as u128);
            if carry || x >> 64 == LOW { settle(x, carry) } else { F(x) }
        }
    }

    fn coin(string: &[u8]) -> F {
        // 2 + the string's number mod (p - 2), where 2^128 is C + 2.
        let step = |x: u128, word: &[u8]| {
            let low = x << 64 | u64::from_le_bytes(word.try_into().unwrap()) as u128;
            let (x, carry) = low.overflowing_add((x >> 64) * (C + 2));
            x + carry as u128 * (C + 2)
        };
        let x = string.chunks_exact(8).rfold(0, step);
        F(2 + if x < P - 2 { x } else { x - (P - 2) })
    }

    fn dot(a: &[F], b: &[impl Copy + Into<F>]) -> F {
        let mut sum = Dot::default();
        a.iter().zip(b).for_each(|(&a, &b)| sum.add(a, b.into()));
        sum.value()
    }

    fn total(terms: &[F]) -> F {
        let mut sum = Total::default();
        terms.iter().for_each(|x| sum.add(x.0));
        sum.value()
    }
}

impl F {
    pub fn signed(x: i64) -> F {
        F(if x < 0 { P - x.unsigned_abs() as u128 } else { x as u128 })
    }

    /// low + 2^128 high, for any two numbers.
    #[inline(always)]
    pub fn reduce(low: u128, high: u128) -> F {
        let bottom = (high & LOW) * C;
        let middle = (high >> 64) * C + (bottom >> 64);
        let (x, carry) = low.overflowing_add(middle << 64 | bottom & LOW);
        let (x, carry) = x.overflowing_add(((middle >> 64) + carry as u128) * C);
        if carry || x >> 64 == LOW { settle(x, carry) } else { F(x) }
    }

    /// The point that a position stands for in a code word of length n.
    pub fn point(position: usize, n: usize) -> F {
        ensure!(n.is_power_of_two() && n <= 1 << 32 && position < n, "no position {position} among {n}");
        // Bit i of the position stands for a root of unity of order 2^(i + 1).
        let of = |at: usize| F(3).pow((P >> 32) * (at as u32).reverse_bits() as u128);
        static BYTES: OnceLock<[[F; 256]; 4]> = OnceLock::new();
        let bytes = BYTES.get_or_init(|| from_fn(|k| from_fn(|byte| of(byte << (8 * k)))));
        (0..4).map(|k| bytes[k][position >> (8 * k) & 255]).product()
    }
}

impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, other: F) -> F {
        let (x, carry) = self.0.overflowing_add(other.0);
        let x = x.wrapping_add(select_unpredictable(carry, C, 0));
        if x >> 64 == LOW { settle(x, false) } else { F(x) }
    }
}

impl Sub for F {
    type Output = F;
    #[inline(always)]
    fn sub(self, other: F) -> F {
        let (x, borrow) = self.0.overflowing_sub(other.0);
        F(x.wrapping_sub(select_unpredictable(borrow, C, 0)))
    }
}

/// Its lower and upper half.
#[inline(always)]
pub fn wide_product(a: u128, b: u128) -> [u128; 2] {
    let (a0, a1, b0, b1) = (a & LOW, a >> 64, b & LOW, b >> 64);
    let low = a0 * b0;
    let left = a1 * b0 + (low >> 64);
    let right = a0 * b1 + (left & LOW);
    [right << 64 | low & LOW, a1 * b1 + (left >> 64) + (right >> 64)]
}

impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, other: F) -> F {
        let [low, high] = wide_product(self.0, other.0);
        F::reduce(low, high)
    }
}

impl Sum for F {
    fn sum<I: Iterator<Item = F>>(terms: I) -> F {
        terms.fold(F(0), F::add)
    }
}

impl Product for F {
    fn product<I: Iterator<Item = F>>(factors: I) -> F {
        factors.fold(F(1), F::mul)
    }
}

/// A sum of 128-bit numbers that is reduced only at the end.
#[derive(Clone, Copy, Default)]
pub struct Total(pub u128, pub u64);

impl Total {
    #[inline(always)]
    pub fn add(&mut self, x: u128) {
        let (low, carry) = self.0.overflowing_add(x);
        *self = Total(low, self.1.wrapping_add(carry as u64));
    }

    #[inline(always)]
    pub fn value(self) -> F {
        let (x, carry) = self.0.overflowing_add(self.1 as u128 * C);
        if carry || x >> 64 == LOW { settle(x, carry) } else { F(x) }
    }
}

/// The same for products.
#[derive(Default)]
pub struct Dot([Total; 3]);

impl Dot {
    #[inline(always)]
    pub fn add(&mut self, F(a): F, F(b): F) {
        self.0[0].add((a & LOW) * (b & LOW));
        self.0[1].add((a & LOW) * (b >> 64));
        self.0[1].add((a >> 64) * (b & LOW));
        self.0[2].add((a >> 64) * (b >> 64));
    }

    /// The sum from bit 0, bit 128 and bit 256 on.
    #[inline(always)]
    pub fn words(self) -> (u128, u128, u64) {
        let [mut low, Total(middle, top), mut high] = self.0;
        low.add(middle << 64);
        high.add((middle >> 64) + ((top as u128) << 64) + low.1 as u128);
        (low.0, high.0, high.1)
    }

    #[inline(always)]
    pub fn value(self) -> F {
        let (low, high, top) = self.words();
        F::reduce(low, Total(high, top).value().0)
    }
}

/// The inner products of y with the rows of x.
#[cfg(not(target_feature = "avx2"))]
pub fn dots<T: Field>(x: &[T], y: &[T], out: &mut Vec<T>) {
    out.extend(x.chunks_exact(y.len()).map(|x| T::dot(x, y)));
}

/// The four digits of an x meet y times their places, in five digits of 26 bits. Sixteen such terms fit a word.
#[cfg(target_feature = "avx2")]
pub fn dots<T: Field>(x: &[T], y: &[T], out: &mut Vec<T>) {
    let pairs = x.chunks_exact(2 * y.len());
    if pairs.len() < 16 || y.len() > 1 << 20 || crate::parallel::over_g() {
        return out.extend(x.chunks_exact(y.len()).map(|x| T::dot(x, y)));
    }
    let next = T::from(F(1 << 32)).times();
    // SAFETY: the processor has these instructions, and the types are plain bits.
    let digits = |&y: &T| -> [__m256i; 5] {
        let [a, b, c, d] = [y, next(y), next(next(y)), next(next(next(y)))].map(|y| y.into().0);
        let digit = |y: u128, l: usize| (y >> (26 * l)) as i64 & ((1 << 26) - 1);
        let four = |l| unsafe { _mm256_setr_epi64x(digit(a, l), digit(b, l), digit(c, l), digit(d, l)) };
        [four(0), four(1), four(2), four(3), four(4)]
    };
    let (last, y) =
        (pairs.remainder().chunks_exact(y.len()).map(|x| T::dot(x, y)), Vec::from_iter(y.iter().map(digits)));
    for (u, v) in pairs.map(|x| x.split_at(y.len())) {
        let mut totals = [Total::default(); 2];
        for start in (0..y.len()).step_by(16) {
            let sums: [[u64; 2]; 5] = unsafe {
                let mut s = [[_mm256_setzero_si256(); 2]; 5];
                for i in start..y.len().min(start + 16) {
                    let (u, v) =
                        (_mm256_cvtepu32_epi64(transmute(u[i].into())), _mm256_cvtepu32_epi64(transmute(v[i].into())));
                    let more = |sum, x, l: usize| _mm256_add_epi64(sum, _mm256_mul_epu32(x, y[i][l]));
                    let more = |l: usize| [more(s[l][0], u, l), more(s[l][1], v, l)];
                    s = [more(0), more(1), more(2), more(3), more(4)];
                }
                let both = |[a, b]: [__m256i; 2]| {
                    let [a, b] = transmute(_mm256_add_epi64(_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b)));
                    _mm_add_epi64(a, b)
                };
                transmute([both(s[0]), both(s[1]), both(s[2]), both(s[3]), both(s[4])])
            };
            for (k, total) in totals.iter_mut().enumerate() {
                let at = |l: usize, bit: u32| (sums[l][k] as u128) << bit;
                let high = at(3, 0).wrapping_add(at(4, 26));
                total.add(at(0, 0).wrapping_add(at(1, 26)).wrapping_add(at(2, 52)));
                total.add(high << 78);
                total.1 = total.1.wrapping_add((high >> 50) as u64);
            }
        }
        out.extend([T::from_words(totals[0].0, totals[0].1), T::from_words(totals[1].0, totals[1].1)]);
    }
    out.extend(last);
}

/// The first n values of the Fourier transform, from bit-reversed order to natural order.
/// It is given the products by the first half of the roots of unity.
pub fn transform(values: &mut [F], roots: &[impl Fn(F) -> F], n: usize) {
    for level in 0..values.len().ilog2() {
        for block in values.chunks_exact_mut(2 << level) {
            let (left, right) = block.split_at_mut(1 << level);
            for (i, (a, b)) in left.iter_mut().zip(right).enumerate().take(n) {
                let turned = if i == 0 { *b } else { roots[i * (roots.len() >> level)](*b) };
                (*a, *b) = (*a + turned, *a - turned);
            }
        }
    }
}

/// Entry i is the product of r[a] for the bits a set in i, and of 1 - r[a] for the others.
pub fn eq_table<T: Field>(r: &[T]) -> Vec<T> {
    let mut table = vec![T::ONE];
    for &x in r {
        let times = x.times();
        for i in 0..table.len() {
            let upper = times(table[i]);
            table[i] = table[i] - upper;
            table.push(upper);
        }
    }
    table
}

/// Entry i is the sum of the terms whose bits are set in i.
pub fn subset_sums(terms: &[F], sums: &mut [F]) {
    sums[0] = F(0);
    (1..1usize << terms.len()).for_each(|i| sums[i] = sums[i & (i - 1)] + terms[i.trailing_zeros() as usize]);
}

/// For each of 32 columns of bits, the sum of w over the rows in which it has a 1. A row is a word of 32 bits.
/// The rows g, g + 16, g + 32, ... give a column one byte, which picks from table g.
#[cfg(not(target_feature = "avx512bw"))]
pub struct ColumnSums([[F; 256]; 16]);

#[cfg(not(target_feature = "avx512bw"))]
impl ColumnSums {
    pub fn new(w: &[F]) -> ColumnSums {
        let mut tables = [[F(0); 256]; 16];
        (0..16).for_each(|g| subset_sums(&from_fn::<_, 8, _>(|k| w[16 * k + g]), &mut tables[g]));
        ColumnSums(tables)
    }

    /// Squares of 8 x 8 bits are transposed side by side.
    #[cfg(not(target_feature = "avx2"))]
    pub fn of(&self, cells: &[[u8; 16]; 32], set: impl Fn(usize, F)) {
        let (words, _) = cells.as_flattened().as_chunks();
        let mut rows: [[u32; 16]; 8] = from_fn(|k| from_fn(|g| u32::from_le_bytes(words[16 * k + g])));
        for (step, mask) in [(1, 0x5555_5555), (2, 0x3333_3333), (4, 0x0f0f_0f0f)] {
            for (k, g) in (0..8).filter(|k| k & step == 0).flat_map(|k| (0..16).map(move |g| (k, g))) {
                let change = (rows[k][g] >> step ^ rows[k + step][g]) & mask;
                (rows[k][g], rows[k + step][g]) = (rows[k][g] ^ change << step, rows[k + step][g] ^ change);
            }
        }
        for j in 0..32 {
            let mut sum = Total::default();
            (0..16).for_each(|g| sum.add(self.0[g][(rows[j % 8][g] >> (j / 8 * 8)) as u8 as usize].0));
            set(j, sum.value());
        }
    }

    /// Here the sums have four digits with room for carries.
    #[cfg(target_feature = "avx2")]
    #[inline(always)]
    pub fn of(&self, cells: &[[u8; 16]; 32], set: impl Fn(usize, F)) {
        // SAFETY: the processor has these instructions, the types are plain bits, and an element is aligned to 16.
        unsafe {
            let mut rows: [__m256i; 16] = transmute(*cells);
            macro_rules! swap {
                ($step:literal, $mask:literal, $($k:literal)*) => { $(
                    let change = _mm256_xor_si256(_mm256_srli_epi32::<$step>(rows[$k]), rows[$k + 2 * $step]);
                    let change = _mm256_and_si256(change, _mm256_set1_epi8($mask));
                    rows[$k] = _mm256_xor_si256(rows[$k], _mm256_slli_epi32::<$step>(change));
                    rows[$k + 2 * $step] = _mm256_xor_si256(rows[$k + 2 * $step], change);
                )* };
            }
            swap!(1, 0x55, 0 4 8 12 1 5 9 13);
            swap!(2, 0x33, 0 2 8 10 1 3 9 11);
            swap!(4, 0x0f, 0 2 4 6 1 3 5 7);
            for (k, row) in transmute::<_, [[[u8; 4]; 16]; 8]>(rows).iter().enumerate() {
                let mut sums = [_mm256_setzero_si256(); 4];
                macro_rules! pick {
                    ($($g:literal)*) => { $(for (sum, byte) in sums.iter_mut().zip(row[$g]) {
                        let picked = _mm_load_si128((&self.0[$g][byte as usize] as *const F).cast());
                        *sum = _mm256_add_epi64(*sum, _mm256_cvtepu32_epi64(picked));
                    })* };
                }
                pick!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
                for (j, [a, b, c, d]) in transmute::<_, [[u64; 4]; 4]>(sums).into_iter().enumerate() {
                    let mut sum = Total((c as u128) << 64 | a as u128, d >> 32);
                    sum.add(((d as u128) << 64 | b as u128) << 32);
                    set(8 * j + k, sum.value());
                }
            }
        }
    }
}

/// Here five rows or four pick from a table that fits two registers, for 16 columns at once. It has digits of 26 bits.
#[cfg(target_feature = "avx512bw")]
pub struct ColumnSums([[[__m512i; 2]; 5]; 26]);

// SAFETY: the processor has these instructions, and the types are plain bits.
#[cfg(target_feature = "avx512bw")]
impl ColumnSums {
    pub fn new(w: &[F]) -> ColumnSums {
        // A column comes as four words. Each makes six picks, and two of them share one more.
        let row = |word: usize, bit: usize| w[bit % 8 * 16 + word * 4 + bit / 8];
        let last = |g: usize, k: usize| if k < 4 { row(g % 2 * 2 + k / 2, 30 + k % 2) } else { F(0) };
        ColumnSums(from_fn(|g| {
            let mut sums = [F(0); 32];
            subset_sums(
                &from_fn::<_, 5, _>(|k| if g < 24 { row(g / 6, g % 6 * 5 + k) } else { last(g, k) }),
                &mut sums,
            );
            from_fn(|l| unsafe { transmute(sums.map(|x| (x.0 >> (26 * l)) as u32 % (1 << 26))) })
        }))
    }

    #[inline(always)]
    pub fn of(&self, cells: &[[u8; 16]; 32], set: impl Fn(usize, F)) {
        let sums: [[[u32; 16]; 5]; 2] = unsafe {
            let mut x: [__m512i; 8] = transmute(*cells);
            macro_rules! swap {
                ($step:literal, $mask:literal, $($k:literal)*) => { $(
                    let (low, high, mask) = (x[$k], x[$k + $step], _mm512_set1_epi8($mask));
                    x[$k] = _mm512_ternarylogic_epi32::<0xca>(mask, low, _mm512_slli_epi32::<$step>(high));
                    x[$k + $step] = _mm512_ternarylogic_epi32::<0xca>(mask, _mm512_srli_epi32::<$step>(low), high);
                )* };
            }
            swap!(1, 0x55, 0 2 4 6);
            swap!(2, 0x33, 0 1 4 5);
            swap!(4, 0x0f, 0 1 2 3);
            let order = _mm512_set4_epi32(0x0f0b0703, 0x0e0a0602, 0x0d090501, 0x0c080400);
            macro_rules! deal {
                ($($a:literal $b:literal $c:literal $d:literal),*) => { $(
                    (x[$a], x[$b], x[$c], x[$d]) = (
                        _mm512_shuffle_i32x4::<0x88>(x[$a], x[$b]), _mm512_shuffle_i32x4::<0x88>(x[$c], x[$d]),
                        _mm512_shuffle_i32x4::<0xdd>(x[$a], x[$b]), _mm512_shuffle_i32x4::<0xdd>(x[$c], x[$d]),
                    );
                )* };
            }
            x.iter_mut().for_each(|x| *x = _mm512_shuffle_epi8(*x, order));
            deal!(0 1 2 3, 0 1 2 3, 4 5 6 7, 4 5 6 7);
            let mut sums = [[_mm512_setzero_si512(); 5]; 2];
            let mut pick = |g: usize, index: [__m512i; 2]| {
                for (l, &[a, b]) in self.0[g].iter().enumerate() {
                    sums[0][l] = _mm512_add_epi32(sums[0][l], _mm512_permutex2var_epi32(a, index[0], b));
                    sums[1][l] = _mm512_add_epi32(sums[1][l], _mm512_permutex2var_epi32(a, index[1], b));
                }
            };
            for word in 0..4 {
                for g in 0..6 {
                    pick(6 * word + g, [x[word], x[word + 4]]);
                    (x[word], x[word + 4]) = (_mm512_srli_epi32::<5>(x[word]), _mm512_srli_epi32::<5>(x[word + 4]));
                }
            }
            let both = |i: usize| _mm512_or_si512(x[i], _mm512_slli_epi32::<2>(x[i + 1]));
            pick(24, [both(0), both(4)]);
            pick(25, [both(2), both(6)]);
            transmute(sums)
        };
        for (half, [a, b, c, d, e]) in sums.iter().enumerate() {
            for i in 0..16 {
                let pair = |low: u32, high: u32| (low as u64).wrapping_add((high as u64) << 26) as u128;
                let mut sum = Total(pair(a[i], b[i]).wrapping_add(pair(c[i], d[i]) << 52), (e[i] >> 24).into());
                sum.add((e[i] as u128) << 104);
                set(i % 4 * 8 + half * 4 + i / 4, sum.value());
            }
        }
    }
}

#[test]
fn column_sums_agree_with_plain_sums() {
    let strings = crate::hash::Strings { seed: [3; 32], first: 0, tag: crate::hash::Tag::String };
    let (w, cells) = (strings.coins::<F>(16..144), strings.items(0..32, 16, |x| x.try_into().unwrap()));
    for cells in [cells.try_into().unwrap(), [[255; 16]; 32]] {
        let plain =
            |j: usize| (0..128).filter(|k| cells[k / 4][k % 4 * 4 + j / 8] >> (j % 8) & 1 == 1).map(|k| w[k]).sum();
        ColumnSums::new(&w).of(&cells, |j, x| assert_eq!(x, plain(j)));
    }
}

/// ceil(log2 n).
pub fn bits_for(n: usize) -> usize {
    n.next_power_of_two().ilog2() as usize
}
