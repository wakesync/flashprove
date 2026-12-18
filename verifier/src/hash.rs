// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! BLAKE2b-512, the hash H, its trees and its strings (MACHINE.md, sections 1 and 5).

use crate::field::Field;
#[cfg(all(target_feature = "avx2", not(target_feature = "avx512f")))]
use std::arch::asm;
#[cfg(target_feature = "avx2")]
use std::arch::x86_64::*;
use std::array::from_fn;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::iter::successors;
use std::mem::transmute;
use std::ops::Range;

pub type Digest = [u8; 32];

#[derive(Clone, Copy)]
pub enum Tag {
    Leaf = 1,
    Chain,
    Sample,
    Request = 6,
    Id,
    String,
    File,
    Matrix = 11,
    Copy = 21,
    Slot,
    Reply,
    Verdict,
    Work = 44,
}

/// A little-endian number of at most 16 bytes.
#[inline(always)]
pub fn number(bytes: &[u8]) -> u128 {
    let mut padded = [0; 16];
    padded[..bytes.len()].copy_from_slice(bytes);
    u128::from_le_bytes(padded)
}

/// A word of one hash, or of several side by side.
trait Word: Copy {
    fn all(x: u64) -> Self;
    fn add(self, other: Self) -> Self;
    fn xor(self, other: Self) -> Self;
    /// C is 32, 24, 16 or 63.
    fn rotr64<const C: i32>(self) -> Self;
}

impl Word for u64 {
    #[inline(always)]
    fn all(x: u64) -> u64 {
        x
    }

    #[inline(always)]
    fn add(self, other: u64) -> u64 {
        self.wrapping_add(other)
    }

    #[inline(always)]
    fn xor(self, other: u64) -> u64 {
        self ^ other
    }

    #[inline(always)]
    fn rotr64<const C: i32>(self) -> u64 {
        self.rotate_right(C as u32)
    }
}

#[cfg(not(target_feature = "avx2"))]
type Wide = u64;
#[cfg(all(target_feature = "avx2", not(target_feature = "avx512f")))]
type Wide = __m256i;
#[cfg(target_feature = "avx512f")]
type Wide = __m512i;
const LANES: usize = size_of::<Wide>() / 8;

// SAFETY: the processor has these instructions.
#[cfg(all(target_feature = "avx2", not(target_feature = "avx512f")))]
impl Word for Wide {
    #[inline(always)]
    fn all(x: u64) -> Wide {
        unsafe { _mm256_set1_epi64x(x as i64) }
    }

    #[inline(always)]
    fn add(self, other: Wide) -> Wide {
        unsafe { _mm256_add_epi64(self, other) }
    }

    #[inline(always)]
    fn xor(self, other: Wide) -> Wide {
        unsafe { _mm256_xor_si256(self, other) }
    }

    #[inline(always)]
    fn rotr64<const C: i32>(self) -> Wide {
        roti_epi64::<C>(self)
    }
}

// SAFETY: as above.
#[cfg(target_feature = "avx512f")]
impl Word for Wide {
    #[inline(always)]
    fn all(x: u64) -> Wide {
        unsafe { _mm512_set1_epi64(x as i64) }
    }

    #[inline(always)]
    fn add(self, other: Wide) -> Wide {
        unsafe { _mm512_add_epi64(self, other) }
    }

    #[inline(always)]
    fn xor(self, other: Wide) -> Wide {
        unsafe { _mm512_xor_si512(self, other) }
    }

    #[inline(always)]
    fn rotr64<const C: i32>(self) -> Wide {
        unsafe { _mm512_ror_epi64::<C>(self) }
    }
}

/// Up to 128 bytes as the words of a block.
fn block(bytes: &[u8]) -> [u64; 16] {
    let padded = bytes.try_into().unwrap_or_else(|_| from_fn::<_, 128, _>(|i| bytes.get(i).map_or(0, |&x| x)));
    from_fn(|i| u64::from_le_bytes(padded.as_chunks().0[i]))
}

include!("../../third_party/blake2/verifier.rs");

/// H(bytes), which must not be empty.
pub fn plain(bytes: &[u8]) -> Digest {
    assert!(!bytes.is_empty());
    let (mut h, mut count) = (START, 0);
    for piece in bytes.chunks(128) {
        count += piece.len();
        let m = block(piece);
        h = compress(h, m, count, count == bytes.len())(m[4]);
    }
    h.map(u64::to_le_bytes).as_flattened()[..32].try_into().unwrap()
}

/// The first K words of BLAKE2b-512(seed | u64 counter | the byte last), for N counters a step apart.
/// Word k of hash i is at [k][i], which suits vector instructions.
#[inline(never)]
pub fn counted<const N: usize, const K: usize>(seed: &Digest, first: u64, step: u64, last: u64) -> [[u64; N]; K] {
    let (mut words, seed) = ([[0; N]; K], block(seed));
    let m = [seed[0], seed[1], seed[2], seed[3], 0, last, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let hash = compress::<_, K>(START, m, 41, true);
    for i in (0..N).step_by(LANES) {
        let counters: [u64; LANES] = from_fn(|j| first.wrapping_add(step.wrapping_mul((i + j) as u64)));
        // SAFETY: the types are plain bits.
        for (words, h) in words.iter_mut().zip(hash(unsafe { transmute::<[u64; LANES], Wide>(counters) })) {
            words[i..][..LANES].copy_from_slice(&unsafe { transmute::<Wide, [u64; LANES]>(h) });
        }
    }
    words
}

/// H(the pieces one after the other; tag).
pub fn hash(pieces: &[&[u8]], tag: Tag) -> Digest {
    let mut bytes = Vec::with_capacity(128);
    pieces.iter().for_each(|piece| bytes.extend_from_slice(piece));
    if bytes.len().is_multiple_of(2) {
        bytes.push(tag as u8)
    } else {
        bytes.extend([0, tag as u8 + 128])
    }
    plain(&bytes)
}

pub fn chain(state: &Digest, name: &str, pieces: &[&[u8]]) -> Digest {
    hash(&[state, &(name.len() as u32).to_le_bytes(), name.as_bytes(), &pieces.concat()], Tag::Chain)
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The root of a tree with n leaves, from some of them at distinct positions and the siblings that are missing.
pub fn climb<'a>(mut level: Vec<(usize, Digest)>, mut n: usize, mut sibling: impl FnMut() -> &'a [u8]) -> Digest {
    while n > 1 {
        let (known, mut seen) = (HashMap::<_, _>::from_iter(level.clone()), HashSet::new());
        level.retain(|(i, _)| seen.insert(i / 2));
        for (i, node) in &mut level {
            if *i | 1 < n {
                *node = plain(&[*i & !1, *i | 1].map(|j| known.get(&j).map_or_else(|| sibling(), |x| x)).concat());
            }
            *i /= 2;
        }
        n = n.div_ceil(2);
    }
    level[0].1
}

/// The same, with the siblings in one run.
pub fn top(level: Vec<(usize, Digest)>, n: usize, mut paths: &[u8]) -> Digest {
    climb(level, n, || paths.split_off(..32).unwrap())
}

/// How many siblings are missing.
pub fn siblings(places: impl Iterator<Item = usize>, mut n: usize) -> usize {
    let (mut level, mut count) = (Vec::from_iter(BTreeSet::from_iter(places)), 0);
    while n > 1 {
        let known = level.len() + level.last().is_some_and(|at| at ^ 1 == n) as usize;
        level.iter_mut().for_each(|at| *at /= 2);
        level.dedup();
        (n, count) = (n.div_ceil(2), count + 2 * level.len() - known);
    }
    count
}

/// A toss's strings, from one of them on.
#[derive(Clone, Copy)]
pub struct Strings {
    pub seed: Digest,
    pub first: usize,
    pub tag: Tag,
}

impl Strings {
    pub fn skip(self, n: usize) -> Strings {
        Strings { first: self.first + n, ..self }
    }

    /// Hands out the bytes in the range in pieces, each with its start. They have 16 strings while so many are left, and all cuts lie between strings.
    #[inline(always)]
    pub fn pieces(&self, Range { mut start, end }: Range<usize>, mut take: impl FnMut(usize, &[u8])) {
        fn some<const N: usize>(from: &Strings, first: usize) -> [[[u8; 8]; 4]; N] {
            let words = counted::<N, 4>(&from.seed, first as u64, 1, from.tag as u64);
            from_fn(|i| from_fn(|k| words[k][i].to_le_bytes()))
        }
        while start < end {
            let (many, few, first) = (some::<16>, some::<LANES>, self.first + start / 32);
            let strings: &[_] = if end - start > 384 { &many(self, first) } else { &few(self, first) };
            let bytes = &strings.as_flattened().as_flattened()[start % 32..];
            take(start, &bytes[..bytes.len().min(end - start)]);
            start += bytes.len();
        }
    }

    /// Cuts their bytes into items of a width that divides 32, and reads those in the range.
    #[inline(always)]
    pub fn items<T>(&self, range: Range<usize>, width: usize, mut read: impl FnMut(&[u8]) -> T) -> Vec<T> {
        let mut items = Vec::with_capacity(range.len());
        self.pieces(range.start * width..range.end * width, |_, x| items.extend(x.chunks_exact(width).map(&mut read)));
        items
    }

    pub fn coins<T: Field>(&self, range: Range<usize>) -> Vec<T> {
        self.items(range, 32, T::coin)
    }

    /// String i mod m.
    pub fn below(&self, i: usize, m: usize) -> usize {
        self.items(i..i + 1, 32, remainder(m))[0]
    }
}

/// A string mod m.
pub fn remainder(m: usize) -> impl Fn(&[u8]) -> usize {
    let powers = Vec::from_iter(successors(Some(1), |x| Some((x << 32) % m as u128)).take(8));
    let (m, reciprocal, powers) =
        (m as u64, u64::MAX / m as u64, [0, 1].map(|h| from_fn(|k| powers[2 * k + h] as u64)));
    #[inline(always)]
    move |string| {
        let words = <[[u8; 8]; 4]>::try_from(string.as_chunks().0).unwrap().map(u64::from_le_bytes);
        if m > 1 << 28 {
            return words.iter().rfold(0, |rest, &x| (rest << 64 | x as u128) % m as u128) as usize;
        }
        // The sum is under 2^63, so this quotient is at most 1 too small.
        let sum = weigh_halves(words, &powers);
        let rest = sum.wrapping_sub((((sum as u128 * reciprocal as u128) >> 64) as u64).wrapping_mul(m));
        rest.min(rest.wrapping_sub(m)) as usize
    }
}

#[cfg(not(target_feature = "avx2"))]
fn weigh_halves(words: [u64; 4], [low, high]: &[[u64; 4]; 2]) -> u64 {
    (0..4).map(|k| words[k] % (1 << 32) * low[k] + (words[k] >> 32) * high[k]).sum()
}

#[cfg(target_feature = "avx2")]
#[inline(always)]
fn weigh_halves(words: [u64; 4], by: &[[u64; 4]; 2]) -> u64 {
    // SAFETY: the processor has these instructions, and the types are plain bits.
    unsafe {
        let (x, [low, high]): (__m256i, [__m256i; 2]) = (transmute(words), transmute(*by));
        let [a, b]: [__m128i; 2] =
            transmute(_mm256_add_epi64(_mm256_mul_epu32(x, low), _mm256_mul_epu32(_mm256_srli_epi64::<32>(x), high)));
        let [a, b]: [u64; 2] = transmute(_mm_add_epi64(a, b));
        a.wrapping_add(b)
    }
}

#[test]
fn strings_agree_with_plain_hashes() {
    let strings = Strings { seed: [7; 32], first: 5, tag: Tag::String };
    let one = |i: u64| hash(&[&strings.seed, &(5 + i).to_le_bytes()], Tag::String);
    let bytes = Vec::from_iter((0..100).flat_map(one));
    for range in [0..0, 0..1, 3..4, 7..400, 127..129, 0..400] {
        assert_eq!(strings.items(range.clone(), 8, |x| x.to_vec()).concat(), bytes[8 * range.start..8 * range.end]);
    }
    for m in [1, 2, 33, 1 << 28, (1 << 28) - 1, (1 << 28) + 1, (1 << 32) + 1] {
        for x in bytes.chunks(32).chain([&[255; 32][..]]) {
            assert_eq!(remainder(m)(x), x.iter().rfold(0, |rest, &byte| (rest * 256 + byte as usize) % m));
        }
    }
}

/// tests/keyed.py has the number from Python's BLAKE2b.
#[test]
fn all_short_lengths_hash_alike() {
    let x = Vec::from_iter((0..1025).map(|i: usize| (i * 7 + i / 251) as u8));
    let all = Vec::from_iter((1..=x.len()).flat_map(|n| plain(&x[..n])));
    assert_eq!(hex(&plain(&all)), "8e6b16072ac97867dbdde3c3a497a15164f6df8ef2b7825077ce3bfe39e1f5d0");
}
