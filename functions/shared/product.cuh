// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products of wide integer matrices: one product of bytes for each of a few moduli, joined by the Chinese
// remainder theorem (cf. Ozaki, Uchino and Imamura, arXiv:2504.08009).
#pragma once
#include <type_traits>
#include <utility>

#include "planes.cuh"

namespace floats {

constexpr int MODULI = 15;

HD constexpr u32 modulus(int i) {
  constexpr u32 all[MODULI] = {256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197};
  return all[i];
}

HD constexpr u128 moduliProduct(int n) {
  u128 product = 1;
  for (int i = 0; i < n; i++) product *= modulus(i);
  return product;
}

// Calls f with the compile-time constants 0 to N - 1.
template <int N, int I = 0, class F> __device__ __forceinline__ void unrolled(F f) {
  if constexpr (I < N) {
    f(std::integral_constant<int, I>{});
    unrolled<N, I + 1>(f);
  }
}

// The residues for sums of at most 2^BITS in size. Of a product's two operands, exactly one is SCALED: its residues
// carry the inverses that join would otherwise have to apply.
template <int BITS> struct Residues {
  static constexpr int N = [] {
    int n = 1;
    while (moduliProduct(n) < (u128)129 << (BITS - 6)) n++;
    return n;
  }();
  using Sum = std::conditional_t<(BITS < 63), i64, i128>;

  static HD constexpr u128 cofactor(int i) { return moduliProduct(N) / modulus(i); }

  static HD constexpr u32 inverse(int i) {
    u32 w = 1;
    while (cofactor(i) % modulus(i) * w % modulus(i) != 1) w++;
    return w;
  }

  // The residues of four integers, which are under 2^51 when scaled. Each is its integer less a multiple of the modulus,
  // and at most the modulus, so all four can be made in one word.
  template <int I, bool SCALED, class F> static __device__ __forceinline__ u32 ofFour(F x) {
    constexpr u32 q = modulus(I), factor = SCALED ? inverse(I) : 1;
    u32 word = (x(0).low + (x(1).low << 8) + (x(2).low << 16) + (x(3).low << 24)) * factor;
#pragma unroll
    for (int j = 0; j < 4; j++) word -= (q << 8 * j) * __double2loint(__fma_rd(x(j).value, (double)factor / q, WHOLE));
    return word;
  }

  // A short integer with the residue of high x 2^SHIFT + low.
  template <int I, int SHIFT> static __device__ __forceinline__ Whole joined(Whole high, Whole low) {
    constexpr u32 up = (1u << SHIFT) % modulus(I);
    return {fma(high.value, (double)up, low.value), high.low * up + low.low};
  }

  // A sum is the total of each residue times its cofactor, less some multiples of the product. Limbs from 0 are the
  // cofactor's, and limb -1 counts those multiples in units of 2^-23.
  static constexpr int PAIRS = (N + 1) / 2;
  static HD constexpr u32 limb(int i, int l) { return i == N ? 0 : l < 0 ? (1 << 23) / modulus(i) : (u16)(cofactor(i) >> 16 * l); }

  // The residues lie two by two in the lower or the upper halves of these words.
  static __device__ __forceinline__ Sum joinPairs(const u32 (&pairs)[PAIRS], bool upper) {
    using Wide = Unsigned<8 * sizeof(Sum)>;
    constexpr int LIMBS = N / 2;
    u32 limbs[LIMBS + 2] = {1 << 22};
    unrolled<LIMBS + 1>([&](auto l) {
      constexpr int L = decltype(l)::value;
      unrolled<PAIRS>([&](auto p) {
        constexpr u32 P = decltype(p)::value, weights = limb(2 * P, L - 1) | limb(2 * P + 1, L - 1) << 16;
        limbs[L] = upper ? __dp2a_hi(weights, pairs[P], limbs[L]) : __dp2a_lo(weights, pairs[P], limbs[L]);
      });
      if (L) limbs[L + 1] = limbs[L] >> 16;
    });
    Wide sum = 0;
    UNROLL for (int l = 1; l <= LIMBS + 1; l += 2) sum |= (Wide)(l < LIMBS ? __byte_perm(limbs[l], limbs[l + 1], 0x5410) : limbs[l]) << 8 * (l - 1) << 8 * (l - 1);
    constexpr Wide minus = -(Wide)moduliProduct(N);
    return sum + minus * (limbs[0] >> 23);
  }

  // Four neighbouring sums, whose residues under modulus i are at in + i x stride.
  static __device__ __forceinline__ void joinFour(const u8 *in, i64 stride, Sum (&out)[4]) {
    u32 r[N + 1] = {}, pairs[2][PAIRS];
    UNROLL for (int i = 0; i < N; i++) r[i] = __ldcs((const u32 *)(in + i * stride));
    UNROLL for (int i = 0; i < 2 * PAIRS; i++) pairs[i % 2][i / 2] = __byte_perm(r[i & ~1], r[i | 1], i % 2 ? 0x7362 : 0x5140);
    UNROLL for (int j = 0; j < 4; j++) out[j] = joinPairs(pairs[j / 2], j % 2);
  }
};

template <int BITS, bool SCALED, int IN>
__global__ void __launch_bounds__(256) digitsResidues(Digits<IN> in, u8 *out, i64 stride, i64 count, i64 width, i64 pitch) {
  using R = Residues<BITS>;
  for (i64 at = blockIdx.x * width + 4 * threadIdx.x; at < min(count, (blockIdx.x + 1) * width); at += 1024) {
    Int<IN> x[4];
    Whole high[4], low[4];
    in.load(at + blockIdx.x * (pitch - width), x);
    UNROLL for (int j = 0; j < 4; j++) high[j] = Whole::of(x[j] >> 28), low[j] = Whole::of(IN < 40 ? x[j] : x[j] & 0xfffffff);
    unrolled<R::N>([&](auto i) {
      constexpr int I = decltype(i)::value;
      *(u32 *)(out + I * stride + at) = R::template ofFour<I, SCALED>([&](int j) { return IN < 40 ? low[j] : R::template joined<I, 28>(high[j], low[j]); });
    });
  }
}

// out[i x stride + j] = entry j under modulus i, for j < count. The buffer has n entries, and of every "pitch" only the
// first "width" count.
template <int BITS, int DIGITS, bool SCALED>
void toResidues(const i8 *in, i64 n, u8 *out, i64 stride, i64 count, cudaStream_t stream, i64 width = 2048, i64 pitch = 2048) {
  digitsResidues<BITS, SCALED><<<ceilDiv(count, width), 256, 0, stream>>>(Digits<8 * DIGITS - 1>((u8 *)in, n), out, stride, count, width, pitch);
}

// Byte matrices, "stride" apart. The address and both strides are multiples of 16.
struct Matrices {
  u8 *p;
  i64 row, stride;
  u8 *const *rows = nullptr;  // A result's rows may lie anywhere: this list then stands for p and row.
};

// out[i][j] = sum over l < k of a[i][l] b[j][l], reduced, for i < m and j < n. This is done for moduli x batch
// matrices, the first "batch" of them under the first modulus. n is a multiple of 16, and k at most 32,768.
class ResidueProduct {
  int moduli, batch, sms;

 public:
  ResidueProduct(Card &c, int moduli, int batch = 1) : moduli(moduli), batch(batch), sms(c.sms) {}
  void run(int m, int n, int k, Matrices a, Matrices b, Matrices out, cudaStream_t stream) const;
};

}  // namespace floats
