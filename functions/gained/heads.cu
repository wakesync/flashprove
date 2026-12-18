// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// q, k and v.
#include "common.cuh"

namespace gained {
namespace {

constexpr int SCALED = SUM + HEAD_SCALE;
constexpr u64 target(int reach, int shift, int amplitude) { return ((u64)reach << shift) / amplitude; }
constexpr int bitLength(u64 n) { return ceilLog2(n + 1); }

template <u64 TARGET> struct Normed {
  static constexpr int QUOTIENT = bitLength(TARGET) + 1;
  Rows w;
  Digits<7> scale;
  Digits<SCALED> sums;
  Digits<47> note;
  Table<planes(HEAD_LENGTH) + QUOTIENT + 2 * HEAD_LENGTH.bits + 2> words;
  const i32 *weight;
  int size, heads, lines;
  u128 *squares;
  i32 *product;

  Normed(Card &c, const Json &j, const std::string &name, int tokens, i32 *product)
      : w(c, j["bufs"]["w_" + name]), scale(c, j["bufs"]["w_" + name + "_scale"]), sums(c, j["bufs"][name + "_sums"]), note(c, j["bufs"][name + "_note"]),
        words(c, j["bufs"][name + "_words"], note.n), weight(numbers(c, j["args"][name + "/head_weight"])), size(sums.n / note.n), heads(note.n / tokens),
        lines(size * heads), squares(c.scratch<u128>(note.n)), product(product) {}
};

// A warp has one head of one token.
template <class N> __global__ void __launch_bounds__(256) scaleSums(N c, int firstToken) {
  const int own = blockIdx.x * 8 + threadIdx.x / 32, head = own % c.heads;
  const i64 word = (i64)firstToken * c.heads + own;
  u128 sum = 0;
  for (int k = threadIdx.x % 32 * 4; k < c.size; k += 128) {
    const int4 given = __ldcs((const int4 *)(c.product + (i64)own * c.size + k)), w = __ldg((const int4 *)(c.weight + k));
    i32 y[4];
    c.scale.load(head * c.size + k, y);
    UNROLL for (int i = 0; i < 4; i++) y[i] *= (&given.x)[i], sum += (u128)((i64)y[i] * y[i]) * (u32)(&w.x)[i];
    c.sums.store(word * c.size + k, y);
  }
  sum = super::warpTotal(sum);
  if (threadIdx.x % 32 == 0) c.squares[word] = sum;
}

// A warp has one head of one span.
template <class N, u64 TARGET> __global__ void headWords(N c) {
  const int at = blockIdx.x * blockDim.x + threadIdx.x, run = at / 32, word = (run / c.heads * 32 + at % 32) * c.heads + run % c.heads;
  u64 length, factor;
  const auto first = rooted<HEAD_LENGTH>(c.squares[word], length);
  c.words.store(at, first + nearest<N::QUOTIENT, HEAD_LENGTH.bits>(TARGET, length, factor));
  put(c.note, word, (i64)factor);
}

template <u64 TARGET> Step projected(Card &c, const Json &j, const char *name, int tokens, i32 *product) {
  using N = Normed<TARGET>;
  const N own(c, j, name, tokens, product);
  const Rows x(c, j["bufs"]["features"]);
  return [=, &c] {
    for (int first = 0, length = x.next / tokens; first < tokens; first += AT_ONCE) {
      const int some = std::min(AT_ONCE, tokens - first);
      linear(c, x.from((i64)first * length), own.w, some, own.lines, length, product);
      scaleSums<<<some * own.heads / 8, 256, 0, c.stream>>>(own, first);
    }
    headWords<N, TARGET><<<own.note.n / 128, 128, 0, c.stream>>>(own);
  };
}

struct Input {
  Digits<SCALED> sums;
  Digits<47> factors;
  Digits<13> out;

  Input(Card &c, const Json &b, const std::string &name) : sums(c, b[name + "_sums"]), factors(c, b[name + "_note"]), out(optional<13>(c, b, name.c_str())) {}
};

struct Angles {
  const i32 *cos, *sin;
  int pairs, positions;
  Starts starts;

  // A warp has a part of a head. A pair's coordinates lie 64 apart.
  template <int SHIFT, bool TURNS> DEVICE void apply(const Input &in, i64 at, int lines, Bits<SHIFT> (&rest)[4]) const {
    const int size = in.sums.n / in.factors.n, token = at / lines, pair = at % size / PART * 64 + at % 64;
    const i64 factor = in.factors[at / size];
    i32 y[4], out[4];
    in.sums.load(at, y);
    UNROLL for (int i = 0; i < 4; i++) {
      i64 turned = y[i];
      if (TURNS) {
        const int other = __shfl_xor_sync(~0u, y[i], 16), angle = (token % positions - 32 * starts.first(token / 32)) * pairs + pair + i;
        turned = (i64)__ldg(cos + angle) * y[i] + (i64)__ldg(sin + angle) * (at % PART < 64 ? -other : other);
      }
      rest[i] = shifted<SHIFT>(factor * turned, out[i]);
    }
    if (in.out.p) in.out.store(at, out);
  }
};

__global__ void __launch_bounds__(256) layQueries(Angles angles, Input q, int lines, Table<Q_SHIFT> table) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  Bits<Q_SHIFT> rest[4];
  angles.apply<Q_SHIFT, true>(q, at, lines, rest);
  if (table.p) table.store(at, rest);
}

__global__ void __launch_bounds__(256) layKeys(Angles angles, Input k, Input v, int lines, Table<K_SHIFT + V_SHIFT> table) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  Bits<K_SHIFT> first[4];
  Bits<V_SHIFT> second[4];
  Bits<K_SHIFT + V_SHIFT> both[4];
  angles.apply<K_SHIFT, true>(k, at, lines, first), angles.apply<V_SHIFT, false>(v, at, lines, second);
  UNROLL for (int i = 0; i < 4; i++) both[i] = first[i] + second[i];
  if (table.p) table.store(at, both);
}

}  // namespace

CALL(gained_project) {
  const int tokens = c.buffer(j["bufs"]["features"]).n / 3 / c.config()["width"].num();
  i32 *product = c.scratch<i32>(c.buffer(j["bufs"]["q_sums"]).n / tokens * std::min(tokens, AT_ONCE));
  return [q = projected<target(REACH, Q_SHIFT, AMPLITUDE)>(c, j, "q", tokens, product), k = projected<target(REACH, K_SHIFT, AMPLITUDE)>(c, j, "k", tokens, product),
          v = projected<target(VALUE_REACH, V_SHIFT, 1)>(c, j, "v", tokens, product)] { q(), k(), v(); };
}

CALL(gained_normed) {
  const Json &b = j["bufs"], &own = c.config()["angles"][(int)j["args"]["angles"].num()];
  const int positions = c.config()["positions"].num(), tokens = positions * c.config()["slots"].num();
  const Angles angles{numbers(c, own[0]), numbers(c, own[1]), int(own[0].nums().size() / positions), positions, {c, b}};
  const Input q(c, b, "q"), k(c, b, "k"), v(c, b, "v");
  const Table<Q_SHIFT> queries(c, b["queries"], q.sums.n);
  const Table<K_SHIFT + V_SHIFT> keys(c, b["keys"], k.sums.n);
  return [=, &c] {
    if (queries.p || q.out.p) layQueries<<<q.sums.n / 1024, 256, 0, c.stream>>>(angles, q, q.sums.n / tokens, queries);
    if (keys.p || k.out.p || v.out.p) layKeys<<<k.sums.n / 1024, 256, 0, c.stream>>>(angles, k, v, k.sums.n / tokens, keys);
  };
}

}  // namespace gained
