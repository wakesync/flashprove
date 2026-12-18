// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products of tokens and lines of weights.
#pragma once
#include "gadgets.cuh"

namespace super {

// Rows of an int buffer.
struct Rows {
  const i8 *p;
  i64 next;  // from a digit to the next
  int digits;

  Rows(const void *p, i64 next, int digits) : p((const i8 *)p), next(next), digits(digits) {}
  Rows(Card &c, const Json &name) : Rows(c.at<i8>(name), c.buffer(name).n, c.buffer(name).digits) {}
  template <int BITS> Rows(const Digits<BITS> &x) : Rows(x.p, x.n, x.COUNT) {}
  Rows from(i64 entry) const { return {p + entry, next, digits}; }
};

// In a step: out[token * pitch + line] = x[token] . w[line], with pitch = lines unless it is given.
// Both have two digits. For 32-bit sums both may have one, and for 64-bit sums x may have three.
// Tokens and length are multiples of 32. It is made for lines in multiples of 128.
void linear(Card &c, Rows x, Rows w, int tokens, int lines, int length, i32 *out, i64 pitch = 0);
void linear(Card &c, Rows x, Rows w, int tokens, int lines, int length, i64 *out, i64 pitch = 0);

}  // namespace super
