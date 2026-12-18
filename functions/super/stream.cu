// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls that end in the cut of a token's whole row: the stream's start, its sums with an update, and the latent row.
#include "../shared/product.cuh"
#include "gadgets.cuh"
#include "neurons.h"

namespace super {
namespace {

constexpr int THREADS = 512, QUADS = 4;  // for a token; a thread's groups of four entries
constexpr int AT_ONCE = 8448;  // the tokens of one matrix product

// The bytes that stand for the highest bits of a row's entry.
template <Box B> struct Features {
  static constexpr bool OF_STREAM = B.bits == STREAM.bits;
  static constexpr int BITS = OF_STREAM ? INPUT : B.bits;
  int bytes;
  Digits<7> out{};
  const u32 *book = nullptr;

  Features(Card &c, const Json &b) {
    if (!b.has("features")) return;
    bytes = OF_STREAM ? CODE_BYTES : c.buffer(b["features"]).n / c.buffer(b["out"]).n;
    const Json &codes = c.config()["codes"], &code = OF_STREAM ? codes["stream"] : codes["latent"][bytes - 2];
    std::vector<u32> all(1 << BITS);
    for (int k = 0; k < bytes; k++) {
      const std::vector<i64> coefs = code["coefs"][k].nums();
      for (int n = 0, constant = code["constant"][k].num(); n < 1 << BITS; n++) {
        u8 feature = constant;
        for (int bit = 0; bit < BITS; bit++) feature += (n >> bit & 1) * coefs[bit];
        all[n] |= feature << 8 * k;
      }
    }
    out = {c, b["features"]}, book = c.constant(all);
  }

  DEVICE void store(i64 token, int k, int width, const i32 (&x)[4]) const {
    u32 w[4];
    UNROLL for (int i = 0; i < 4; i++) w[i] = __ldg(book + ((x[i] + B.middle) >> (B.bits - BITS)));
    floats::turnBytes(w);
    UNROLL for (int i = 0; i < CODE_BYTES && i < bytes; i++) *(u32 *)(out.p + (bytes * token + i) * width + k) = w[i];
  }
};

template <Cut C, Box B = STREAM> struct RowCut {
  Digits<B.bits - 1> out;
  Digits<39> steps;
  int tokens, width;
  Digits<C.size> sums;
  Table<C.shift + B.held + B.excess> rest;
  Table<B.bits> value;
  Features<B> features;
  CutWords<C> words;
  u128 *squares, epsilon = 0;
  Digits<23> least;

  RowCut(Card &c, const Json &b, const std::string &key = "")
      : out(c, b["out"]), steps(c, b["step"]), tokens(steps.n), width(out.n / tokens), sums(c, b["sums"]), rest(c, b["rest"], out.n),
        value(c, b["value"], out.n), features(c, b), words(c, b, tokens, width), squares(c.scratch<u128>(tokens)),
        least(optional<23>(c, b, ("w_" + key + "_least").c_str())) {
    REQUIRE(width % 128 == 0 && width <= 4 * THREADS * QUADS);
  }
};

// A block has one token. row(token, k, v) gives four of its entries.
template <Cut C, Box B, class Row> __global__ void __launch_bounds__(THREADS) cutRows(RowCut<C, B> cut, int first, Row row) {
  __shared__ u128 totals[THREADS / 32];
  __shared__ i64 factor;
  int token = first + blockIdx.x;
  i64 sums[QUADS][4];
  u128 squares = 0;
  UNROLL for (int q = 0; q < QUADS; q++) {
    int k = 4 * (q * blockDim.x + threadIdx.x);
    if (k >= cut.width) break;
    row(token, k, sums[q]);
    UNROLL for (int i = 0; i < 4; i++) {
      const u64 size = abs(sums[q][i]);
      squares += (u128)size * size;
    }
  }
  totals[threadIdx.x / 32] = warpTotal(squares);
  __syncthreads();
  if (threadIdx.x == 0) {
    squares = cut.epsilon;
    for (int i = 0; i < cut.least.n; i++) squares += (u128)cut.least[i] << C.point;
    for (int warp = 0; warp < blockDim.x / 32; warp++) squares += totals[warp];
    cut.squares[token] = squares, factor = (1ull << C.top) / cut.words.least(squares);
  }
  __syncthreads();

  UNROLL for (int q = 0; q < QUADS; q++) {
    int k = 4 * (q * blockDim.x + threadIdx.x);
    if (k >= cut.width) break;  // for whole warps
    i32 x[4];
    Bits<C.shift + B.held + B.excess> rest[4];
    Bits<B.bits> value[4];
    UNROLL for (int i = 0; i < 4; i++) {
      const auto remainder = shifted<C.shift>(sums[q][i] * factor, x[i]);
      rest[i] = remainder + boxed<B>(x[i], x[i]);
      value[i] = field<B.bits>(x[i] + B.middle);
    }
    i64 at = (i64)token * cut.width + k;
    cut.sums.store(at, sums[q]), cut.out.store(at, x), cut.rest.store(at, rest), cut.value.store(at, value);
    if (cut.features.book) cut.features.store(token, k, cut.width, x);
  }
}

template <Cut C, Box B> __global__ void cutWords(RowCut<C, B> cut) {
  int token = 32 * blockIdx.x + threadIdx.x;
  u64 step;
  cut.words.lay(token, cut.squares[token], step);
  put(cut.steps, token, step);
}

// Makes the stream's features again from its planes. A thread has four entries.
__global__ void featuresAgain(Features<STREAM> features, Table<STREAM.bits> value, int width, i64 quads) {
  const i64 quad = (i64)blockIdx.x * blockDim.x + threadIdx.x, at = 4 * quad;
  if (quad >= quads) return;
  i32 x[4] = {};
  UNROLL for (int b = STREAM.bits - INPUT; b < STREAM.bits; b++) {
    const u32 word = __ldg(value.p + at / 32 * value.width + b) >> at % 32;
    UNROLL for (int i = 0; i < 4; i++) x[i] |= (word >> i & 1) << b;
  }
  UNROLL for (int i = 0; i < 4; i++) x[i] -= STREAM.middle;
  features.store(at / width, at % width, width, x);
}

// One input's exact sums, for AT_ONCE tokens at a time.
template <class Sum> struct Product {
  Rows x, w;
  int length, lines;
  Sum *sums;

  Product(Card &c, const Json &input, const Json &weights, int tokens)
      : x(c, input), w(c, weights), length(c.buffer(input).n / tokens), lines(c.buffer(weights).n / length),
        sums(c.scratch<Sum>((i64)std::min(tokens, AT_ONCE) * lines)) {}

  void run(Card &c, i64 first, int tokens) const { linear(c, x.from(first * length), w, tokens, lines, length, sums); }

  struct alignas(16) Four {
    Sum v[4];
  };
  DEVICE Four load(int k) const { return *(const Four *)(sums + (i64)blockIdx.x * lines + k); }
};

// The same for three digits by three, where residues take fewer than nine products.
template <int SUM> struct WideProduct {
  using Residues = floats::Residues<SUM>;
  Rows x, w;
  int length, lines;
  floats::Matrices inputs, weights, sums;
  floats::ResidueProduct product;

  WideProduct(Card &c, const Json &input, const Json &matrix, int tokens)
      : x(c, input), w(c, matrix), length(x.next / tokens), lines(w.next / length), product(c, Residues::N) {
    auto room = [&](i64 rows, i64 n) { return floats::Matrices{c.scratch<u8>(Residues::N * rows * n), n, rows * n}; };
    inputs = room(std::min(tokens, AT_ONCE), length), weights = room(lines, length), sums = room(std::min(tokens, AT_ONCE), lines);
    REQUIRE(x.digits == 3 && w.digits == 3);
  }

  void run(Card &c, i64 first, int tokens) const {
    if (first == 0) floats::toResidues<SUM, 3, false>(w.p, w.next, weights.p, weights.stride, w.next, c.stream);
    floats::toResidues<SUM, 3, true>(x.p + first * length, x.next, inputs.p, inputs.stride, (i64)tokens * length, c.stream);
    product.run(tokens, lines, length, inputs, weights, sums, c.stream);
  }

  DEVICE auto load(int k) const {
    Product<i64>::Four four;
    Residues::joinFour(sums.p + (i64)blockIdx.x * lines + k, sums.stride, four.v);
    return four;
  }
};

template <class Base = Product<i64>> struct Update : Base {
  Update(Card &c, const Json &b, const std::string &key, int tokens) : Base(c, b["in_" + key], b["w_" + key], tokens) {}

  DEVICE void add(int k, i64 (&v)[4]) const {
    auto sums = this->load(k);
    UNROLL for (int i = 0; i < 4; i++) v[i] += sums.v[i];
  }
};

struct OldStream {
  Digits<15> x, keep;
  Digits<39> steps;
  int width;

  OldStream(Card &c, const Json &b, const std::string &key) : x(c, b["x"]), keep(c, b["w_" + key + "_keep"]), steps(c, b["old_step"]), width(x.n / steps.n) {}

  DEVICE void load(int token, int k, i64 (&v)[4]) const {
    i32 old[4];
    x.load((i64)token * width + k, old);
    i64 step = steps[token] * keep[8 * k / width];
    UNROLL for (int i = 0; i < 4; i++) v[i] = step * old[i];
  }
};

template <int EACH = AT_ONCE, Cut C, Box B, class Row, class... Products>
Step cutting(Card &c, const RowCut<C, B> &cut, Row row, Products... products) {
  return [=, &c] {
    for (int first = 0; first < cut.tokens; first += EACH) {
      int tokens = std::min(EACH, cut.tokens - first);
      (products.run(c, first, tokens), ...);
      cutRows<<<tokens, roundUp(cut.width / 4 / QUADS, 32), 0, c.stream>>>(cut, first, row);
    }
    cutWords<<<cut.tokens / 32, 32, 0, c.stream>>>(cut);
  };
}

template <Cut C, class Base> Step addMixer(Card &c, const Json &b, const char *key) {
  RowCut<C> cut(c, b, key);
  OldStream old(c, b, key);
  Update<Base> mixer(c, b, key, cut.tokens);
  return cutting(c, cut, [=] __device__(int token, int k, i64(&v)[4]) { old.load(token, k, v), mixer.add(k, v); }, mixer);
}

template <Cut C, Box B> Step cutLatent(Card &c, const Json &b) {
  RowCut<C, B> cut(c, b);
  Product<i32> latent(c, b["stream"], b["w_latent"], cut.tokens);
  auto row = [=] __device__(int, int k, i64(&v)[4]) {
    auto sums = latent.load(k);
    UNROLL for (int i = 0; i < 4; i++) v[i] = sums.v[i];
  };
  return cutting(c, cut, row, latent);
}

}  // namespace

CALL(super_start) {
  RowCut<AFTER_NARROW> cut(c, j["bufs"]);
  cut.epsilon = ((u128)cut.width << 2 * START) / c.config()["epsilon"].num(EPSILON);
  if (const auto word = c.config()["start_epsilon"].nums(); word.size()) {
    REQUIRE(word.size() == 2 && !(word[0] >> 48) && !(word[1] >> 21));
    cut.epsilon = (u128)word[1] << 48 | word[0];
  }
  Digits<23> first(c, j["bufs"]["first"]);
  int width = cut.width, shift = j["args"]["shift"].num();
  return cutting(c, cut, [=] __device__(int token, int k, i64(&v)[4]) {
    i32 x[4];
    first.load((i64)token * width + k, x);
    UNROLL for (int i = 0; i < 4; i++) v[i] = (i64)x[i] << shift;
  });
}

CALL(super_features) {
  const Json &b = j["bufs"];
  const i64 entries = c.buffer(b["features"]).n / CODE_BYTES;
  const int width = c.config()["width"].num();
  Features<STREAM> features(c, b);
  Table<STREAM.bits> value(c, b["value"], entries);
  return [=, &c] { featuresAgain<<<ceilDiv(entries / 4, 256), 256, 0, c.stream>>>(features, value, width, entries / 4); };
}

CALL(super_add) {
  const Json &b = j["bufs"];
  if (b.has("in_wide_out")) return addMixer<AFTER_WIDE, WideProduct<46>>(c, b, "wide_out");  // Six moduli hold its sums of 2^46.79.
  return addMixer<AFTER_NARROW, Product<i64>>(c, b, b.has("in_o") ? "o" : "out");
}

template <Cut C> Step addExperts(Card &c, const Json &b) {
  RowCut<C> cut(c, b, "shared_down");
  OldStream old(c, b, "shared_down");
  Update<> routed(c, b, "routed_out", cut.tokens);
  SharedExpert shared(c, b, cut.tokens);
  Digits<15> scales(c, b["w_shared_down_scale"]);
  auto row = [=] __device__(int token, int k, i64(&v)[4]) {
    i32 scale[4];
    i64 sums[4];
    shared.load(blockIdx.x, k, sums);
    old.load(token, k, v), routed.add(k, v), scales.load(k, scale);
    UNROLL for (int i = 0; i < 4; i++) v[i] += scale[i] * sums[i];
  };
  return cutting<SharedExpert::AT_ONCE>(c, cut, row, routed, shared);
}

CALL(super_after_experts) { return addExperts<AFTER_EXPERTS>(c, j["bufs"]); }

CALL(super_latent) { return cutLatent<LATENT, LATENT_BOX>(c, j["bufs"]); }

}  // namespace super
