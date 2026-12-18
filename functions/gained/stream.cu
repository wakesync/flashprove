// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls that take a token's whole row: the cuts, and the head's input. A warp has a block of the Hadamard matrix.
#include "common.cuh"

namespace gained {
namespace {

constexpr int RESCALE = CUT.shift - CUT.point - 8, ROOM = CUT.top + 14 + ceilLog2(CUT.grain);

template <class T> using Eight = T[2][4];  // entries k to k + 3, and those 128 further on

DEVICE int entry(int half) { return threadIdx.x / 32 * BLOCK + 128 * half + threadIdx.x % 32 * 4; }

template <class T> DEVICE void turn(Eight<T> &v) {
  auto pair = [](T &a, T &b) { b = a - b, a = 2 * a - b; };
  UNROLL for (int h = 0; h < 2; h++) {
    pair(v[h][0], v[h][1]), pair(v[h][2], v[h][3]), pair(v[h][0], v[h][2]), pair(v[h][1], v[h][3]);
    UNROLL for (int across = 1; across < 32; across *= 2) {
      UNROLL for (int i = 0; i < 4; i++) {
        const T other = __shfl_xor_sync(~0u, v[h][i], across);
        v[h][i] = threadIdx.x & across ? other - v[h][i] : other + v[h][i];
      }
    }
  }
  UNROLL for (int i = 0; i < 4; i++) pair(v[0][i], v[1][i]);
}

// The block's total, for its first thread.
DEVICE u128 total(u128 v) {
  __shared__ u128 parts[32];
  v = super::warpTotal(v);
  __syncthreads();
  if (threadIdx.x % 32 == 0) parts[threadIdx.x / 32] = v;
  __syncthreads();
  return super::warpTotal(threadIdx.x < blockDim.x / 32 ? parts[threadIdx.x] : 0);
}

DEVICE int4 four(const i32 *words, int k) { return __ldg((const int4 *)(words + k)); }

// What brings a stream to the model's own norm.
template <int BITS> struct TrueFactor {
  const i32 *weight;
  u64 target;
  Digits<TURNED> turned;
  Table<planes(TRUE_LENGTH)> root;
  Table<2 * TRUE_TARGET + 2 * TRUE_LENGTH.bits + 4 + BITS> words;
  Digits<15> note;
  u128 *squares;

  TrueFactor() = default;
  TrueFactor(Card &c, const Json &j, int tokens)
      : weight(numbers(c, j["args"]["true_weight"])), target(number(j["args"]["true_target"])), turned(c, j["bufs"]["turned"]), root(c, j["bufs"]["true_root"], tokens),
        words(c, j["bufs"]["true"], tokens), note(c, j["bufs"]["true_note"]), squares(c.scratch<u128>(tokens)) {}

  // Turns x, and returns the weighed squares to the first thread.
  DEVICE u128 measure(int token, int width, Eight<i32> &x) const {
    u128 sum = 0;
    turn(x);
    UNROLL for (int h = 0; h < 2; h++) {
      const int4 w = four(weight, entry(h));
      turned.store((i64)token * width + entry(h), x[h]);
      UNROLL for (int i = 0; i < 4; i++) sum += (u128)((i64)x[h][i] * x[h][i]) * (u32)(&w.x)[i];
    }
    sum = total(sum);
    if (threadIdx.x == 0) squares[token] = sum;
    return sum;
  }

  template <bool LAYS> DEVICE u32 factor(int token, u128 sum) const {
    u64 length, ratio;
    const auto first = rooted<TRUE_LENGTH>(sum, length);
    const auto second = nearest<TRUE_TARGET + 1, TRUE_LENGTH.bits>(target, length, ratio);
    const u64 held = min(ratio, (u64(1) << BITS) - 1);
    if (LAYS) root.store(token, first), words.store(token, second + field<BITS>(held) + field<TRUE_TARGET + 1>(ratio - held)), put(note, token, (i32)held);
    return held;
  }
};

enum Kind { START, MIXED, ENDED };

template <Kind K> struct RowCut {
  static constexpr int BITS = K == MIXED ? INNER : super::INPUT, BYTES = K == MIXED ? 2 : 3, ADDED = K == START ? LIFT : GROWTH;
  Digits<15> out, old;
  Digits<39> steps, oldSteps;
  int tokens, width;
  u64 grain, target;
  u128 epsilon;
  const i32 *keep, *gain, *weight;
  const u32 *book;
  Digits<23> first;
  Digits<TURNED> turned;
  Digits<UPDATE> sums;
  Digits<CUT.size> row;
  Digits<7> features;
  Table<CUT.shift + STREAM.held + STREAM.excess> rest;
  Table<STREAM.bits> value;
  Table<planes(LENGTH) + LENGTH.bits + 1> length;
  Table<GROWTH + 2 * LENGTH.bits + 2> factor;
  Table<CUT.cap + 1 + CUT.top + 2 * ROOM> root;
  Table<CUT.cap + RESCALE + 2 * CUT.top + 6> kept;
  Table<ADDED + RESCALE + 2 * CUT.top + 5> added;
  TrueFactor<FACTOR> next;
  u128 *squares;  // of the update, and of the row
  i64 *product;

  RowCut(Card &c, const Json &j, const Json &b, const std::string &key)
      : out(c, b["out"]), old(optional<15>(c, b, "x")), steps(c, b["step"]), oldSteps(optional<39>(c, b, "old_step")), tokens(steps.n), width(out.n / tokens),
        grain(CUT.grain * c.config()["count"].num()), first(optional<23>(c, b, "first")), turned(optional<TURNED>(c, b, K == MIXED ? "old" : "turned")),
        sums(optional<UPDATE>(c, b, "sums")), row(c, b["row"]), features(c, b["features"]), rest(c, b["rest"], out.n), value(c, b["value"], out.n),
        length(c, b["length"], tokens), factor(c, b["factor"], tokens), root(c, b["root"], tokens), kept(c, b["kept"], tokens), added(c, b["added"], tokens),
        squares(c.scratch<u128>(2 * tokens)) {
    const Json &a = j["args"];
    book = featureBook(c, K == MIXED ? "inner" : "outer"), target = number(a[K == START ? "lift" : key + "/target"]);
    if (K == MIXED) next = {c, j, tokens};
    if (K != START) {
      keep = numbers(c, a[key + "/keep"]), gain = numbers(c, a[key + "/gain"]), weight = numbers(c, a[key + "/weight"]), epsilon = number(a[key + "/epsilon"]);
      product = c.scratch<i64>((i64)std::min(tokens, AT_ONCE) * width);
    }
    REQUIRE(width % BLOCK == 0 && width <= 32 * BLOCK);
  }

  template <bool LAYS> DEVICE u64 growth(int token, u128 weighed) const {
    if constexpr (K == START) {
      return target;
    } else {
      u64 n, f;
      const auto first = rooted<LENGTH>(weighed + epsilon, n);
      const bool loud = (n - 1) >> LOUD;
      const auto second = nearest<GROWTH, LENGTH.bits>(loud ? 0 : target, n, f);
      if (LAYS) length.store(token, first + field<LENGTH.bits>(n - 1 - ((u64)loud << LOUD)) + field<1>(loud)), factor.store(token, second);
      return f;
    }
  }

  // The factors of the old stream and of the update, after the cut.
  template <bool LAYS> DEVICE void scales(int token, u128 sum, u64 f, u64 &a, u64 &b) const {
    auto bound = [&](u64 d) { return (u128)d * d * grain; };
    u64 d = sqrt(nearly(sum) / grain) * (1 - 0x1p-50);
    UNROLL for (int i = 0; i < 2; i++) d += bound(d) <= sum;
    const u64 step = min(d, (u64(2) << CUT.cap) - 1);
    const auto second = nearest<ADDED + RESCALE + 1, CUT.top + 1>(f << RESCALE, d, b);
    if constexpr (K != START) {
      const auto first = nearest<CUT.cap + RESCALE + 2, CUT.top + 1>((u64)oldSteps[token] << RESCALE, d, a);
      if (LAYS) kept.store(token, first);
    }
    if (LAYS) {
      root.store(token, field<CUT.cap + 1>(step) + field<CUT.top>(d - step) + field<ROOM>(bound(d) - 1 - sum) + field<ROOM>(sum - bound(d - 1)));
      added.store(token, second), put(steps, token, (i64)step);
    }
  }
};

template <Kind K> __global__ void __launch_bounds__(1024) cutRows(RowCut<K> c, int firstToken) {
  __shared__ u64 shared[3];
  const int token = firstToken + blockIdx.x;
  const i64 at = (i64)token * c.width;
  Eight<i32> u = {};
  Eight<i64> y;
  u128 sum = 0;
  UNROLL for (int h = 0; h < 2; h++) {
    const int k = entry(h);
    if constexpr (K == START) {
      i32 x[4];
      c.first.load(at + k, x);
      UNROLL for (int i = 0; i < 4; i++) y[h][i] = x[i];
    } else {
      const longlong2 *p = (const longlong2 *)(c.product + (i64)blockIdx.x * c.width + k);
      const int4 w = four(c.weight, k), g = four(c.gain, k);
      y[h][0] = p[0].x, y[h][1] = p[0].y, y[h][2] = p[1].x, y[h][3] = p[1].y;
      c.sums.store(at + k, y[h]);
      UNROLL for (int i = 0; i < 4; i++) {
        const u64 size = abs(y[h][i]);
        sum += (u128)size * size * (u32)(&w.x)[i], y[h][i] *= (&g.x)[i];
      }
      if (K == MIXED) c.old.load(at + k, u[h]);
      else c.turned.load(at + k, u[h]);
    }
  }
  if constexpr (K == MIXED) {
    turn(u);
    UNROLL for (int h = 0; h < 2; h++) c.turned.store(at + entry(h), u[h]);
  }
  if (K != START) sum = total(sum);
  if (threadIdx.x == 0) c.squares[token] = sum, shared[0] = c.template growth<false>(token, sum);
  __syncthreads();

  const i64 f = shared[0], step = K == START ? 0 : c.oldSteps[token];
  Eight<i64> kept;
  sum = 0;
  UNROLL for (int h = 0; h < 2; h++) {
    const int4 keep = K == START ? int4{} : four(c.keep, entry(h));
    i64 row[4];
    UNROLL for (int i = 0; i < 4; i++) {
      kept[h][i] = (i64)u[h][i] * (&keep.x)[i];
      const u64 size = abs(row[i] = step * kept[h][i] + f * y[h][i]);
      sum += (u128)size * size;
    }
    c.row.store(at + entry(h), row);
  }
  sum = total(sum);
  if (threadIdx.x == 0) c.squares[c.tokens + token] = sum, shared[1] = 0, c.template scales<false>(token, sum, f, shared[1], shared[2]);
  __syncthreads();

  Eight<u64> z;  // Its parts may wrap, but not their sums.
  UNROLL for (int i = 0; i < 8; i++) z[i / 4][i % 4] = shared[1] * kept[i / 4][i % 4] + shared[2] * y[i / 4][i % 4];
  turn(z);
  UNROLL for (int h = 0; h < 2; h++) {
    Bits<CUT.shift + STREAM.held + STREAM.excess> rest[4];
    Bits<STREAM.bits> value[4];
    u32 w[4];
    UNROLL for (int i = 0; i < 4; i++) {
      const auto remainder = shifted<CUT.shift>((i64)z[h][i], u[h][i]);
      rest[i] = remainder + super::boxed<STREAM>(u[h][i], u[h][i]);
      value[i] = field<STREAM.bits>(u[h][i] + STREAM.middle);
      w[i] = __ldg(c.book + ((u[h][i] + STREAM.middle) >> (STREAM.bits - c.BITS)));
    }
    c.out.store(at + entry(h), u[h]), c.rest.store(at + entry(h), rest), c.value.store(at + entry(h), value);
    floats::turnBytes(w);
    UNROLL for (int i = 0; i < c.BYTES; i++) *(u32 *)(c.features.p + ((i64)c.BYTES * token + i) * c.width + entry(h)) = w[i];
  }
  if constexpr (K == MIXED) c.next.measure(token, c.width, u);
}

template <Kind K> __global__ void cutWords(RowCut<K> c) {
  const int token = 32 * blockIdx.x + threadIdx.x;
  u64 a, b;
  c.template scales<true>(token, c.squares[c.tokens + token], c.template growth<true>(token, c.squares[token]), a, b);
  if constexpr (K == MIXED) c.next.template factor<true>(token, c.next.squares[token]);
}

template <Kind K> Step cutting(Card &c, const Json &j, const std::string &key = "", const char *input = "") {
  const Json &b = j["bufs"];
  const RowCut<K> cut(c, j, b, key);
  const Rows x = K == START ? Rows(nullptr, 0, 0) : Rows(c, b[input]), w = K == START ? x : Rows(c, b["w_" + key]);
  return [=, &c] {
    for (int first = 0, length = x.next / cut.tokens; first < cut.tokens; first += AT_ONCE) {
      const int tokens = std::min(AT_ONCE, cut.tokens - first);
      if (K != START) linear(c, x.from((i64)first * length), w, tokens, cut.width, length, cut.product);
      cutRows<<<tokens, cut.width / 8, 0, c.stream>>>(cut, first);
    }
    cutWords<<<cut.tokens / 32, 32, 0, c.stream>>>(cut);
  };
}

// Makes the features again from the planes. A thread has four entries.
template <int BITS, int BYTES> __global__ void featuresAgain(const u32 *book, Table<STREAM.bits> value, u8 *out, int width) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  u32 w[4] = {};
  UNROLL for (int b = 0; b < BITS; b++) {
    const u32 word = __ldg(value.p + at / 32 * value.width + STREAM.bits - BITS + b) >> at % 32;
    UNROLL for (int i = 0; i < 4; i++) w[i] |= (word >> i & 1) << b;
  }
  UNROLL for (int i = 0; i < 4; i++) w[i] = __ldg(book + w[i]);
  floats::turnBytes(w);
  UNROLL for (int i = 0; i < BYTES; i++) *(u32 *)(out + (BYTES * (at / width) + i) * width + at % width) = w[i];
}

struct HeadInput {
  Digits<15> x, out;
  Table<HEAD_SHIFT> table;
  TrueFactor<HEAD_FACTOR> own;
  int width;
};

__global__ void __launch_bounds__(1024) headRows(HeadInput c) {
  __shared__ u32 factor;
  const i64 at = (i64)blockIdx.x * c.width;
  Eight<i32> x, u;
  UNROLL for (int h = 0; h < 2; h++) c.x.load(at + entry(h), x[h]), c.x.load(at + entry(h), u[h]);
  const u128 sum = c.own.measure(blockIdx.x, c.width, u);
  if (threadIdx.x == 0) factor = c.own.factor<false>(blockIdx.x, sum);
  __syncthreads();
  UNROLL for (int h = 0; h < 2; h++) {
    Bits<HEAD_SHIFT> rest[4];
    UNROLL for (int i = 0; i < 4; i++) rest[i] = shifted<HEAD_SHIFT>(x[h][i] * (i32)factor, x[h][i]);
    c.table.store(at + entry(h), rest), c.out.store(at + entry(h), x[h]);
  }
}

__global__ void headWords(HeadInput c) {
  const int token = 32 * blockIdx.x + threadIdx.x;
  c.own.factor<true>(token, c.own.squares[token]);
}

}  // namespace

CALL(gained_start) { return cutting<START>(c, j); }
CALL(gained_mixed) { return cutting<MIXED>(c, j, "o", "o"); }
CALL(gained_ended) { return cutting<ENDED>(c, j, "down", "h"); }

CALL(gained_features) {
  const bool inner = j["args"]["code"].str() == "inner";
  const i64 entries = c.buffer(j["bufs"]["features"]).n / (inner ? 2 : 3);
  const Table<STREAM.bits> value(c, j["bufs"]["value"], entries);
  return [=, &c, book = featureBook(c, inner ? "inner" : "outer"), out = c.at<u8>(j["bufs"]["features"]), width = (int)c.config()["width"].num()] {
    (inner ? featuresAgain<INNER, 2> : featuresAgain<super::INPUT, 3>)<<<entries / 1024, 256, 0, c.stream>>>(book, value, out, width);
  };
}

CALL(gained_head) {
  const Json &b = j["bufs"];
  const int width = c.config()["width"].num(), tokens = c.buffer(b["x"]).n / width;
  const HeadInput head{{c, b["x"]}, {c, b["out"]}, {c, b["table"], (i64)tokens * width}, {c, j, tokens}, width};
  return [=, &c] {
    headRows<<<tokens, width / 8, 0, c.stream>>>(head);
    headWords<<<tokens / 32, 32, 0, c.stream>>>(head);
  };
}

}  // namespace gained
