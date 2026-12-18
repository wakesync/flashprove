// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The plain products of linear.h.
#include "../ints/linear.cuh"
#include "linear.cuh"

namespace super {
namespace {

template <class T> struct Keep {
  using Sum = T;
  T *out;
  i64 pitch;

  DEVICE void operator()(int token, int line, const T (&v)[32], u32 active) const {
    constexpr int EACH = sizeof(T) / 4;
    u32 words[32 * EACH];
    UNROLL for (int i = 0; i < 32 * EACH; i++) words[i] = floats::wordOf(v[i / EACH], i % EACH);
    storeTogether(out + token * pitch + line, words, active);
  }
};

// The same if the tokens have three digits, and so come second.
struct KeepTurned : Keep<i64> {
  DEVICE void operator()(int line, int token, const i64 (&v)[16], u32) const {
    UNROLL for (int i = 0; i < 16; i++) out[(token + i) * pitch + line] = v[i];
  }
};

// The same for single bytes.
struct KeepBytes : Keep<i32> {
  int lines;

  DEVICE KeepBytes tile(int, u32) const { return *this; }
  DEVICE void operator()(const i32 (&sums)[2][16], const ints::Turn &turn) const {
    uint4 bytes[8];
    UNROLL for (int q = 0; q < 8; q++) {
      u32 four[4];
      UNROLL for (int i = 0; i < 4; i++) four[i] = sums[q / 4][q % 4 * 4 + i];
      ::turnBytes(four);
      UNROLL for (int d = 0; d < 4; d++) (&bytes[q / 4 * 4 + d].x)[q % 4] = four[d];
    }
    turn.forth(bytes);
    UNROLL for (int q = 0; q < 8; q++) {
      u32 four[4];
      UNROLL for (int d = 0; d < 4; d++) four[d] = (&bytes[q / 4 * 4 + d].x)[q % 4];
      ::turnBytes(four);
      int line = turn.line + q / 4 * 128 + q % 4 * 4;
      if (turn.live && line < lines) *(uint4 *)(out + turn.token * pitch + line) = {four[0], four[1], four[2], four[3]};
    }
  }
};

template <class T> __global__ void anyShape(Rows x, Rows w, int lines, int length, Keep<T> keep) {
  auto entry = [](Rows r, i64 at) {
    i64 v = 0;
    for (int d = r.digits; d--;) v = 256 * v + r.p[d * r.next + at];
    return v;
  };
  for (i64 line = threadIdx.x, token = blockIdx.x; line < lines; line += blockDim.x) {
    i64 sum = 0;
    for (int k = 0; k < length; k++) sum += entry(x, token * length + k) * entry(w, line * length + k);
    keep.out[token * keep.pitch + line] = sum;
  }
}

template <class T> void product(Card &c, Rows x, Rows w, int tokens, int lines, int length, Keep<T> keep) {
  if (lines % 128 || keep.pitch % 4) anyShape<<<tokens, 64, 0, c.stream>>>(x, w, lines, length, keep);
  else if (x.digits == 2 || sizeof(T) == 4) Linear<2, Keep<T>>::run(c, c.stream, x, w, tokens, lines, length, keep);
  else Linear<3, KeepTurned>::run(c, c.stream, w, x, lines, tokens, length, {(i64 *)keep.out, keep.pitch});
}

}  // namespace

void linear(Card &c, Rows x, Rows w, int tokens, int lines, int length, i32 *out, i64 pitch) {
  const Keep<i32> keep{out, pitch ? pitch : lines};
  if (x.digits == 1 && lines % 128 == 0 && keep.pitch % 4 == 0) ints::linear(c, {x.p, w.p, tokens, lines, length}, KeepBytes{keep, lines});
  else product(c, x, w, tokens, lines, length, keep);
}

void linear(Card &c, Rows x, Rows w, int tokens, int lines, int length, i64 *out, i64 pitch) {
  product<i64>(c, x, w, tokens, lines, length, {out, pitch ? pitch : lines});
}

}  // namespace super
