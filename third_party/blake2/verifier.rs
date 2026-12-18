/*
   BLAKE2 reference source code package - reference C implementations

   Copyright 2012, Samuel Neves <sneves@dei.uc.pt>.  You may use this under the
   terms of the CC0, the OpenSSL Licence, or the Apache Public License 2.0, at
   your option.  The terms of these licenses can be found at:

   - CC0 1.0 Universal : http://creativecommons.org/publicdomain/zero/1.0
   - OpenSSL license   : https://www.openssl.org/source/license.html
   - Apache 2.0        : http://www.apache.org/licenses/LICENSE-2.0

   More information about the BLAKE2 hash function can be found at
   https://blake2.net.
*/

/*
   BLAKE2 reference source code package - optimized C implementations

   Written in 2012 by Samuel Neves <sneves@dei.uc.pt>

   To the extent possible under law, the author(s) have dedicated all copyright
   and related and neighboring rights to this software to the public domain
   worldwide. This software is distributed without any warranty.

   You should have received a copy of the CC0 Public Domain Dedication along with
   this software. If not, see <http://creativecommons.org/publicdomain/zero/1.0/>.
*/

// Adapted from the BLAKE2 reference source code package, blake2b-ref.c (as Qt 6.4.2 bundles it), blake2b-round.h and blake2b.c (libb2 0.98.1).
// Licence: CC0 1.0, see LICENSE and LICENSE.libb2.
// Modified by Anthropic PBC, December 2026, under the licence above: in Rust, the compression alone, on words or vectors.
// For verifier/src/hash.rs and client/src/road/hash.rs, which include this file.

#[rustfmt::skip]
const BLAKE2B_IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

/// IV XOR ParamBlock. All other parameters are 0.
const START: [u64; 8] = {
    let digest_length = 64;
    let key_length = 0;
    let fanout = 1;
    let depth = 1;
    let mut h = BLAKE2B_IV;
    h[0] ^= u64::from_le_bytes([digest_length, key_length, fanout, depth, 0, 0, 0, 0]);
    h
};

#[rustfmt::skip]
const BLAKE2B_SIGMA: [[u8; 16]; 12] = [
    [  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 ],
    [ 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 ],
    [ 11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4 ],
    [  7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8 ],
    [  9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13 ],
    [  2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9 ],
    [ 12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11 ],
    [ 13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10 ],
    [  6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5 ],
    [ 10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0 ],
    [  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 ],
    [ 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 ],
];

/// Several calls of G side by side, line by line, as in G1 and G2 of blake2b-round.h.
macro_rules! G {
    ($m:ident: $(($r:expr, $i:literal, $a:expr, $b:expr, $c:expr, $d:expr))*) => {
        $($a = $a.add($m[BLAKE2B_SIGMA[$r][2 * $i + 0] as usize]).add($b);)*
        $($d = $d.xor($a).rotr64::<32>();)*
        $($c = $c.add($d);)*
        $($b = $b.xor($c).rotr64::<24>();)*
        $($a = $a.add($m[BLAKE2B_SIGMA[$r][2 * $i + 1] as usize]).add($b);)*
        $($d = $d.xor($a).rotr64::<16>();)*
        $($c = $c.add($d);)*
        $($b = $b.xor($c).rotr64::<63>();)*
    };
}

/// Round 0 comes without its first four calls, which compress makes.
macro_rules! ROUND {
    ($m:ident, $v:ident: $($r:literal)*) => { $(
        if $r > 0 {
            G!($m:($r, 0, $v[ 0], $v[ 4], $v[ 8], $v[12])
                  ($r, 1, $v[ 1], $v[ 5], $v[ 9], $v[13])
                  ($r, 2, $v[ 2], $v[ 6], $v[10], $v[14])
                  ($r, 3, $v[ 3], $v[ 7], $v[11], $v[15]));
        }
        G!($m:($r, 4, $v[ 0], $v[ 5], $v[10], $v[15])
              ($r, 5, $v[ 1], $v[ 6], $v[11], $v[12])
              ($r, 6, $v[ 2], $v[ 7], $v[ 8], $v[13])
              ($r, 7, $v[ 3], $v[ 4], $v[ 9], $v[14]));
    )* };
}

/// The first K words of the next state, for blocks that differ only in word 4.
/// Of the first four calls of G, only the third reads it.
#[inline(always)]
fn compress<W: Word, const K: usize>(h: [u64; 8], m: [u64; 16], count: usize, last: bool) -> impl Fn(W) -> [W; K] {
    let (t0, f0) = (count as u64, if last { u64::MAX } else { 0 });
    let mut v: [u64; 16] = from_fn(|i| h[i % 8]);
    v[8] = BLAKE2B_IV[0];
    v[9] = BLAKE2B_IV[1];
    v[10] = BLAKE2B_IV[2];
    v[11] = BLAKE2B_IV[3];
    v[12] = BLAKE2B_IV[4] ^ t0;
    v[13] = BLAKE2B_IV[5];
    v[14] = BLAKE2B_IV[6] ^ f0;
    v[15] = BLAKE2B_IV[7];
    G!(m:(0, 0, v[ 0], v[ 4], v[ 8], v[12])
         (0, 1, v[ 1], v[ 5], v[ 9], v[13])
         (0, 3, v[ 3], v[ 7], v[11], v[15]));
    // Written out, so that the compiler sees which words are 0.
    macro_rules! all {
        ($($i:literal)*) => { ([$(W::all(v[$i])),*], [$(W::all(m[$i])),*]) };
    }
    let (v, m) = all!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
    #[inline(always)]
    move |word| {
        let (mut v, mut m) = (v, m);
        m[4] = word;
        G!(m:(0, 2, v[ 2], v[ 6], v[10], v[14]));
        ROUND!(m, v: 0 1 2 3 4 5 6 7 8 9 10 11);
        from_fn(|i| W::all(h[i]).xor(v[i].xor(v[i + 8])))
    }
}

// SAFETY: the processor has these instructions, the types are plain bits, and the assembly reads only r.
#[cfg(all(target_feature = "avx2", not(target_feature = "avx512f")))]
#[inline(always)]
fn roti_epi64<const C: i32>(mut x: __m256i) -> __m256i {
    const R16: [u8; 16] = [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9];
    const R24: [u8; 16] = [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10];
    let r = &const { unsafe { transmute::<_, [u64; 4]>([if C == 24 { R24 } else { R16 }; 2]) } };
    const { assert!(matches!(C, 16 | 24 | 32 | 63)) };
    unsafe {
        match C {
            32 => x = _mm256_shuffle_epi32::<0xb1>(x),
            63 => x = _mm256_xor_si256(_mm256_srli_epi64::<63>(x), _mm256_add_epi64(x, x)),
            _ => asm!("vpshufb {0}, {0}, [{1}]", inout(ymm_reg) x, in(reg) r, options(pure, readonly, nostack)),
        }
    }
    x
}
