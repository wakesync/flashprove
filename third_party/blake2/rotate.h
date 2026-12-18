/*
   BLAKE2 reference source code package - optimized C implementations

   Written in 2012 by Samuel Neves <sneves@dei.uc.pt>

   To the extent possible under law, the author(s) have dedicated all copyright
   and related and neighboring rights to this software to the public domain
   worldwide. This software is distributed without any warranty.

   You should have received a copy of the CC0 Public Domain Dedication along with
   this software. If not, see <http://creativecommons.org/publicdomain/zero/1.0/>.
*/

// Adapted from the BLAKE2 reference source code package (libb2 0.98.1): _mm_roti_epi64 in blake2b-round.h,
// and r16 and r24 in blake2b.c.
// Licence: CC0 1.0, see LICENSE.libb2.
// Modified by Anthropic PBC, December 2026, under the licence above: rotations of four words.
// For prover/cpus.cpp, which includes this file.

template <int C> Four rotate(Four a) {
  const __m128i r16 = _mm_setr_epi8(2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9);
  const __m128i r24 = _mm_setr_epi8(3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10);
  static_assert(C == 32 || C == 24 || C == 16 || C == 63);
  return C == 32   ? _mm256_shuffle_epi32(a.x, _MM_SHUFFLE(2, 3, 0, 1))
         : C == 24 ? _mm256_shuffle_epi8(a.x, _mm256_broadcastsi128_si256(r24))
         : C == 16 ? _mm256_shuffle_epi8(a.x, _mm256_broadcastsi128_si256(r16))
                   : _mm256_xor_si256(_mm256_srli_epi64(a.x, C), _mm256_add_epi64(a.x, a.x));
}
