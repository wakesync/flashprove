// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products of bf16 matrices: one product of bytes for each of a few moduli, joined by the Chinese remainder
// theorem. The moduli are odd, so every power of two has a residue. Only a sum need be a small integer, not its terms.
#pragma once
#include "product.cuh"

namespace bf16 {

using floats::Matrices, floats::unrolled;

constexpr int MODULI = 16;

HD constexpr u32 modulus(int i) {
  constexpr u32 all[MODULI] = {255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191};
  return all[i];
}

HD constexpr u128 moduliProduct(int n) {
  u128 product = 1;
  for (int i = 0; i < n; i++) product *= modulus(i);
  return product;
}

// x 2^times under modulus i. The power may be negative.
HD constexpr u32 doubled(u32 x, int times, int i) {
  for (int k = times < 0 ? -times : times; k--;) x = x * (times < 0 ? modulus(i) / 2 + 1 : 2) % modulus(i);
  return x;
}

// The residues for sums of at most 2^BITS in size. Of a product's two operands, exactly one is scaled: its residues
// carry the inverses that join would otherwise have to apply.
template <int BITS> struct Residues {
  static constexpr int N = [] {
    int n = 1;
    while (moduliProduct(n) < (u128)129 << (BITS - 6)) n++;
    return n;
  }();

  static HD constexpr u128 cofactor(int i) { return moduliProduct(N) / modulus(i); }

  static HD constexpr u32 inverse(int i) {
    u32 w = 1;
    while (cofactor(i) % modulus(i) * w % modulus(i) != 1) w++;
    return w;
  }
};

// As floats::ResidueProduct.
class ResidueProduct {
  int moduli, batch, sms;
  bool narrow;  // for 64 columns

 public:
  ResidueProduct(Card &c, int moduli, int batch = 1, bool narrow = false) : moduli(moduli), batch(batch), sms(c.sms), narrow(narrow) {}
  void run(int m, int n, int k, Matrices a, Matrices b, Matrices out, cudaStream_t stream) const;
};

}  // namespace bf16
