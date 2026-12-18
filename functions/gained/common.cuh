// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the calls of this folder share.
#pragma once
#include "../super/gadgets.cuh"
#include "../super/linear.h"
#include "format.h"

namespace gained {

using super::Bits, super::Digits, super::Table, super::Rows, super::Starts, super::field, super::markers, super::optional, super::shifted, super::put, super::linear;

// A model's word. Single numbers come as text.
inline u128 number(const Json &text) {
  u128 n = 0;
  for (char digit : text.str()) n = 10 * n + (digit - '0');
  return n;
}

inline const i32 *numbers(Card &c, const Json &list) {
  const std::vector<i64> all = list.nums();
  return c.constant(std::vector<i32>(all.begin(), all.end()));
}

constexpr int planes(Root r) { return 3 * r.bits + 2 * r.cut + 2; }

DEVICE double nearly(u128 a) { return (double)(u64)(a >> 64) * 0x1p64 + (double)(u64)a; }

// As in functions/super/mamba.cu.
template <Root R> DEVICE Bits<planes(R)> rooted(u128 a, u64 &out) {
  const u128 high = a >> 2 * R.cut;
  u64 r = sqrt(nearly(high)) * (1 - 0x1p-50);
  r += (u64)(nearly(high - (u128)r * r) / (2.000001 * r + 2));
  r += high - (u128)r * r > 2 * r;
  const u128 over = a - ((u128)r * r << 2 * R.cut);
  out = r + 1;
  return field<R.bits>(r) + field<2 * R.cut + R.bits + 1>(over) + field<R.bits + 1>(2 * r - u64(over >> 2 * R.cut));
}

// The nearest integer to n / d.
template <int QUOTIENT, int DIVISOR> DEVICE Bits<QUOTIENT + 2 * DIVISOR + 2> nearest(u64 n, u64 d, u64 &out) {
  out = n / d;
  const u64 rest = n - out * d, up = rest >= d - rest;
  const u128 left = 2 * (u128)rest + d - 2 * up * (u128)d;
  out += up;
  return field<QUOTIENT>(out) + field<DIVISOR + 1>(left) + field<DIVISOR + 1>(2 * (u128)d - 1 - left);
}

// The features of each input.
inline const u32 *featureBook(Card &c, const char *name) {
  const Json &code = c.config()["codes"][name];
  const int bits = code["coefs"][0].nums().size();
  std::vector<u32> all(1 << bits);
  for (int k = 0; k < (int)code["constant"].nums().size(); k++) {
    const std::vector<i64> coefs = code["coefs"][k].nums();
    for (int n = 0; n < 1 << bits; n++) {
      u8 feature = code["constant"][k].num();
      for (int bit = 0; bit < bits; bit++) feature += (n >> bit & 1) * coefs[bit];
      all[n] |= feature << 8 * k;
    }
  }
  return c.constant(all);
}

constexpr int AT_ONCE = 8448;  // the tokens of one matrix product

}  // namespace gained
