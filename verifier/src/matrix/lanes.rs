// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sums whose digits are carried only at the end.

use crate::field::F;
pub use parts::*;

/// The most terms of a long_dot, and how many it is shown.
pub const TERMS: usize = 93;
pub const SHOWN: usize = 112;
/// Both are indexed by 16-bit numbers: the table by twice an entry's number, and the halves by four times.
pub type Table = [F; (1 << 15) + 1];
pub type Halves<T> = [T; (1 << 14) + 1];

#[cfg(not(target_feature = "avx2"))]
mod parts {
    use super::*;
    use crate::field::Dot;
    pub type Wide = F;
    pub type Digits = F;
    pub type Long = F;

    pub fn long_dot(
        n: usize,
        table: &Table,
        halves: &Halves<F>,
        places: &[u16; SHOWN],
        seats: &[[u16; 2]; SHOWN],
    ) -> F {
        let mut sum = Dot::default();
        for (&x, &[a, b]) in places[..n.min(TERMS)].iter().zip(seats) {
            sum.add(table[x as usize / 2], halves[a as usize / 4] + halves[b as usize / 4]);
        }
        sum.value()
    }

    /// With 128 x their sum.
    pub struct Sixteen([F; 16], F);

    impl From<[F; 16]> for Sixteen {
        fn from(x: [F; 16]) -> Sixteen {
            Sixteen(x, F(128) * x.into_iter().sum())
        }
    }

    pub fn small_dot(a: &[i16; 16], x: &Sixteen) -> F {
        let terms = a.iter().zip(x.0).map(|(&a, x)| ((a + 128) as u8 as u128, x.0));
        let (low, high) =
            terms.fold((0, 0), |(low, high), (a, x)| (low + a * (x as u64 as u128), high + a * (x >> 64)));
        F::reduce(high << 64, high >> 64) + F(low) - x.1
    }
}

// SAFETY: the processor has these instructions, and the types are plain bits.
#[cfg(target_feature = "avx2")]
mod parts {
    use super::*;
    use std::arch::x86_64::*;
    use std::array::from_fn;
    use std::mem::transmute;
    use std::ops::Add;

    /// even + 2^shift odd, as its lower and upper half.
    #[inline(always)]
    fn join(even: [u64; 2], odd: [u64; 2], shift: u32) -> (u128, u128) {
        let [even, odd] = [even, odd].map(|x| (x[1] as u128) << 64 | x[0] as u128);
        let (low, carry) = even.overflowing_add(odd << shift);
        (low, (odd >> (128 - shift)) + carry as u128)
    }

    /// Four digits of 32 bits, with room for 2^32 terms.
    #[derive(Clone, Copy)]
    pub struct Wide(__m256i);

    impl From<F> for Wide {
        #[inline(always)]
        fn from(x: F) -> Wide {
            Wide(unsafe { _mm256_cvtepu32_epi64(transmute(x)) })
        }
    }

    impl From<Wide> for F {
        #[inline(always)]
        fn from(x: Wide) -> F {
            let x: [u64; 4] = unsafe { transmute(x) };
            let (low, high) = join([x[0], x[2]], [x[1], x[3]], 32);
            F::reduce(low, high)
        }
    }

    impl Add for Wide {
        type Output = Wide;
        #[inline(always)]
        fn add(self, other: Wide) -> Wide {
            Wide(unsafe { _mm256_add_epi64(self.0, other.0) })
        }
    }

    /// Each word in digits of 22, 21 and 21 bits. The first comes twice.
    #[derive(Clone, Copy)]
    pub struct Digits(__m256i);

    impl From<F> for Digits {
        #[inline(always)]
        fn from(F(x): F) -> Digits {
            let digits = |x: u64| [x % (1 << 22), (x >> 22) % (1 << 21), x % (1 << 22), x >> 43].map(|x| x as u32);
            Digits(unsafe { transmute([x as u64, (x >> 64) as u64].map(digits)) })
        }
    }

    impl Add for Digits {
        type Output = Digits;
        #[inline(always)]
        fn add(self, other: Digits) -> Digits {
            Digits(unsafe { _mm256_add_epi32(self.0, other.0) })
        }
    }

    /// Register i is 32 i bits up, and its lanes are 0, 64, 64 and 128 bits above that. It has room for 500 long_dots.
    #[derive(Clone, Copy)]
    pub struct Long([__m256i; 4]);

    impl From<F> for Long {
        fn from(F(x): F) -> Long {
            Long(from_fn(|i| unsafe { _mm256_set_epi64x(0, 0, 0, (x >> (32 * i)) as u32 as i64) }))
        }
    }

    impl From<Long> for F {
        #[inline(always)]
        fn from(x: Long) -> F {
            let (x, mut words): ([[u64; 4]; 4], _) = (unsafe { transmute(x) }, [0u128; 4]);
            (0..16).for_each(|i| words[i / 8 + (i % 4 + 1) / 2] += (x[i / 4][i % 4] as u128) << (i / 4 % 2 * 32));
            let half = |i: usize| F::reduce(words[i + 1] << 64, words[i + 1] >> 64) + F(words[i]);
            F::reduce(half(0).0, half(2).0)
        }
    }

    impl Add for Long {
        type Output = Long;
        #[inline(always)]
        fn add(self, other: Long) -> Long {
            Long(from_fn(|i| unsafe { _mm256_add_epi64(self.0[i], other.0[i]) }))
        }
    }

    /// The sum of x (a + b), with x from the table, and a and b from the halves, together a sum of up to eleven elements.
    /// Here x has four digits of 32 bits.
    #[inline(always)]
    pub fn long_dot(
        n: usize,
        table: &Table,
        halves: &Halves<Digits>,
        places: &[u16; SHOWN],
        seats: &[[u16; 2]; SHOWN],
    ) -> Long {
        // SAFETY: both arrays reach far enough for any 16-bit number, and the loads need no alignment.
        unsafe {
            let mut sums = [[_mm256_setzero_si256(); 2]; 3];
            let x = |i: usize| table.as_ptr().byte_add(8 * places[i] as usize);
            let half = |i: usize, j: usize| halves.as_ptr().byte_add(8 * seats[i][j] as usize);
            (0..7).for_each(|i| _mm_prefetch::<_MM_HINT_T0>(seats.as_ptr().wrapping_add(256 + 16 * i).cast()));
            for i in 0..n.min(TERMS) {
                _ = [x(i + 8).cast(), half(i + 8, 0).cast(), half(i + 8, 1).cast()]
                    .map(|x| _mm_prefetch::<_MM_HINT_T0>(x));
                let x = _mm256_broadcastsi128_si256(_mm_loadu_si128(x(i).cast()));
                let y = _mm256_add_epi32(_mm256_loadu_si256(half(i, 0).cast()), _mm256_loadu_si256(half(i, 1).cast()));
                let x = [x, _mm256_srli_epi64::<32>(x)];
                let y = [y, _mm256_shuffle_epi32::<0x55>(y), _mm256_shuffle_epi32::<0xff>(y)];
                sums = from_fn(|i| from_fn(|j| _mm256_add_epi64(sums[i][j], _mm256_mul_epu32(y[i], x[j]))));
            }
            let low = |x| _mm256_blend_epi32::<0xaa>(x, _mm256_setzero_si256());
            let [a, b, c] = sums.map(|[x, y]| {
                [low(x), _mm256_add_epi64(_mm256_srli_epi64::<32>(x), low(y)), _mm256_srli_epi64::<32>(y)]
            });
            let a: [_; 3] = from_fn(|i| _mm256_add_epi64(a[i], _mm256_slli_epi64::<22>(b[i])));
            let c = c.map(|x| _mm256_slli_epi64::<11>(x));
            Long([a[0], _mm256_add_epi64(a[1], c[0]), _mm256_add_epi64(a[2], c[1]), c[2]])
        }
    }

    /// Sixteen elements in pairs, by signed digits of 16 bits, the even ones first.
    pub struct Sixteen([__m256i; 8]);

    impl From<[F; 16]> for Sixteen {
        fn from(x: [F; 16]) -> Sixteen {
            let half = u128::MAX / 0xffff * 0x8000;
            let x = x.map(|x| (x + F(half)).0 ^ half);
            let digit = |l: usize, i: usize| (x[2 * l + i % 2] >> (i / 2 % 4 * 32 + i / 8 * 16)) as u16;
            Sixteen(from_fn(|l| unsafe { transmute(from_fn::<_, 16, _>(|i| digit(l, i))) }))
        }
    }

    /// The inner product with numbers from -128 to 127.
    #[inline(always)]
    pub fn small_dot(a: &[i16; 16], x: &Sixteen) -> F {
        let value = |[even, odd]: [[u64; 2]; 2]| Some(join(even, odd, 16)).map(|x| F::reduce(x.0, x.1)).unwrap();
        unsafe {
            let (pairs, lift): ([i32; 8], _) = (transmute(*a), _mm256_set1_epi32(1 << 27));
            let add = |sum, (a, x)| _mm256_add_epi32(sum, _mm256_madd_epi16(_mm256_set1_epi32(a), x));
            value(transmute(pairs.into_iter().zip(x.0).fold(lift, add))) - value(transmute(lift))
        }
    }
}
