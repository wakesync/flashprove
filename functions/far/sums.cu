// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls far_sums and far_fold (CALLS.md): a row's total and its sums of P v, from its words and o's codes.
//
#define MOD_Q
#include "../exact/parts.cuh"
#include "layout.cuh"
#include "words.cuh"

namespace far {
namespace {

using namespace exact;

constexpr int HEAD = 128, MEAN = 24, FULL = 179, GRID = -133, WORDS = 24;
constexpr u32 NO_SOURCE = 1 << 16, NO_INVERSE = 0x23;

struct Rows {
  AnyCodes mixed;
  RowWords words;
  const u32 *picks;
  u32 heads, count;
  Layout layout;

  Rows(Card &c, const Json &b) : mixed(c, b, "", RowWords::site(c)), words(c, b), picks(c.at<u32>(b["picks"])) {
    heads = c.config()["heads"].num(), count = mixed.n / HEAD, layout = {c, b};
  }
  DEVICE bool live(u32 row) const { return picks[row % heads] != NO_SOURCE && layout.alive(row / heads); }
};

__global__ void totals(const Rows rows, bool revived, Fe *out) {
  const u32 row = blockIdx.x * 128 + threadIdx.x;
  if (row >= rows.count) return;
  const Words<6> total = revived ? rows.words.revived(row) : rows.words.total(row);
  Fe x(0);
  UNROLL for (int l = 5; l >= 0; l--) x = reduceShort(wide(x) << 32 | total.w[l], x.hi >> 32);
  out[row] = rows.live(row) ? x * twoTo(-FULL) : Fe(0);
}

// 1 / f is (1 + k q) / f, for the k < f that makes this whole.
__global__ void inverses(const Rows rows, Fe *out, volatile u32 *fault) {
  const u32 row = blockIdx.x * 128 + threadIdx.x;
  if (row >= rows.count) return;
  const auto [f, zeros] = rows.words.odd(row);
  const u128 q = fieldSize();
  const u64 rest = ((u64(q >> 64) % f << 32 | u32(q >> 32)) % f << 32 | u32(q)) % f;
  i64 a = f, b = rest, x = 0, y = 1;
  while (b) {
    const i64 times = u32(a) / u32(b), c = a - times * b, z = x - times * y;
    a = b, b = c, x = y, y = z;
  }
  if (a != 1) *fault = NO_INVERSE;
  const u32 k = x > 0 ? f - x : -x;
  u64 carry = 1;
  u32 w[5];
  UNROLL for (int l = 0; l < 4; l++) w[l] = carry += (u64)u32(q >> 32 * l) * k, carry >>= 32;
  w[4] = carry, carry = 0;
  UNROLL for (int l = 4; l >= 0; l--) carry = carry << 32 | w[l], w[l] = carry / f, carry %= f;
  out[row] = Fe{w[0] | (u64)w[1] << 32, w[2] | (u64)w[3] << 32} * twoTo(MEAN - zeros);
}

__global__ void mixes(const Rows rows, const Fe *inverses, Fe *out) {
  const u32 i = blockIdx.x * 256 + threadIdx.x;
  if (i / HEAD < rows.count) out[i] = rows.live(i / HEAD) ? residueOf(Part{Part::SUM, rows.mixed}, i) * inverses[i / HEAD] : Fe(0);
}

// ---- The fold

struct Fold {
  Rows rows;
  const Fe *a, *c0, *c;
  u32 g, bands, firstBand;  // on all cards, and this card's first
  unsigned long long *sums;
};

DEVICE Words<4> wordsIn(Fe x) { return {{u32(x.lo), u32(x.lo >> 32), u32(x.hi), u32(x.hi >> 32)}}; }

// x / odd, if that is whole and fits.
template <int N> DEVICE Words<N> exactly(Words<N> x, u32 odd) {
  u32 inverse = odd;
  UNROLL for (int i = 0; i < 4; i++) inverse *= 2 - odd * inverse;
  u64 borrow = 0;
  UNROLL for (int l = 0; l < N; l++) {
    const u32 quotient = u32(x.w[l] - borrow) * inverse;
    borrow = ((u64)quotient * odd + borrow) >> 32, x.w[l] = quotient;
  }
  return x;
}

// The sum of c S over a row's entries, in units of the site's grid.
template <int L> __device__ __noinline__ Words<WORDS> slowly(const AnyCodes codes, u32 row, const Fe *c) {
  constexpr int SPARE = L + 1, BITS = 24, LIMBS = 6, FIRST = GRID - FULL - MEAN - 32 * SPARE;
  i64 parts[WORDS + SPARE][LIMBS] = {};
  for (u32 i = row * HEAD; i < (row + 1) * HEAD; i++) {
    const u128 weight = wide(c[i % HEAD]);
    // The number has these words, the highest first, and its lowest bit counts 2^e.
    auto add = [&](int count, auto word, int e) {
      const int at = (e - FIRST) / 32 + count, shift = (e - FIRST) % 32;
      for (int k = 0; k <= count; k++) {
        const u32 high = k ? word(k - 1) : (i32)word(0) >> 31, moved = __funnelshift_l(k < count ? word(k) : 0, high, shift);
        UNROLL for (int j = 0; j < LIMBS; j++) parts[at - k][j] += (k ? i64(moved) : (i32)moved) * i64(u32(weight >> BITS * j) % (1 << BITS));
      }
    };
    const int count = codes.size(i);
    const int edge = codes.cell(i).n + 1 >> 1;
    if (codes.top(i)) add(count, [&](int k) { return codes.word(i, k); }, 10 - 32 * count - codes.site.first - 4 * codes.level(i));
    add(1, [&](int) { return u32(edge); }, 4 * codes.cell(i).key - 134);
  }
  Words<WORDS + SPARE> sum = wordsOf<WORDS + SPARE>(0);
#pragma unroll 1
  for (int j = 0; j < LIMBS; j++) {
    Words<WORDS + SPARE> column;
    i128 carry = 0;
    UNROLL for (int l = 0; l < WORDS + SPARE; l++) column.w[l] = carry += parts[l][j], carry >>= 32;
    sum = sum + (column << BITS * j);
  }
  return (sum >> 32 * SPARE).template resized<WORDS>();
}

// The weights c, in limbs so short that 64 products with a word add up in 64 bits.
struct alignas(16) Weight {
  static constexpr int BITS = 26, LIMBS = 5;
  u32 limbs[8];

  static DEVICE void bring(Weight *to, const Fe *c) {
    UNROLL for (int j = 0; j < LIMBS; j++) to[threadIdx.x].limbs[j] = u32(wide(c[threadIdx.x]) >> BITS * j) % (1 << BITS);
    __syncthreads();
  }
};

// Calls use(x, e), where x 2^e is a live row's sum of c x mix. Usually its distances lie within two words of each other,
// and so do the cells' edges.
template <int L> DEVICE void weigh(const Rows &rows, u32 row, const Weight *weights, const Fe *c, auto use) {
  constexpr int RUN = 8, WIDE = L + 2, SUM = WIDE + 6;
  const Codes<L> codes(rows.mixed);
  int levels[2] = {4096, 0}, keys[2] = {63, 0};
  for (int i = 0; i < HEAD; i += 16) {
    const auto level = *(const Run<u8, 16> *)(codes.levels + row * HEAD + i), key = *(const Run<u8, 16> *)(codes.keys + row * HEAD + i);
    const auto tops = *(const Run<u32, 16> *)(codes.words + (L - 1) * codes.n + row * HEAD + i);
    const auto cells = *(const Run<u16, 16> *)(codes.cells + row * HEAD + i);
    UNROLL for (int v = 0; v < 16; v++) {
      const int own = tops.at[v] >= BOXED ? 8192 : level.at[v] + (codes.highs ? 256 * codes.highs[row * HEAD + i + v] : 0);
      if (tops.at[v]) levels[0] = min(levels[0], own), levels[1] = max(levels[1], own);
      if (u16(cells.at[v] + 1) > 1) keys[0] = min(keys[0], int(key.at[v])), keys[1] = max(keys[1], int(key.at[v]));
    }
  }
  const int low = 10 - 32 * L - codes.site.first - 4 * levels[1], apart = 4 * keys[0] - 134 - low;
  const bool usual = levels[1] - levels[0] < 16 && keys[1] - keys[0] < 10 && apart >= 0 && apart < 32 * SUM - 190;
  const auto [odd, zeros] = rows.words.odd(row);
  if (!usual) return use(exactly(slowly<L>(codes, row, c) >> zeros, odd), 0);

  Words<SUM> sum = wordsOf<SUM>(0);
#pragma unroll 1
  for (int half = 0; half < HEAD; half += 64) {
    u64 parts[WIDE][Weight::LIMBS] = {}, edges[2][Weight::LIMBS] = {};
#pragma unroll 1
    for (int i = half; i < half + 64; i += RUN) {
      Code<L> run[RUN];
      codes.read(row * HEAD + i, run);
      UNROLL for (int v = 0; v < RUN; v++) {
        const Weight w = weights[i + v];
        int shift = 4 * max(levels[1] - run[v].level, 0), up = 4 * max(run[v].cell.key - keys[0], 0), edge = run[v].cell.n + 1 >> 1;
        edge *= 1 << (up < 20 ? up : (up - 20) % 32);
        const int lower = up < 20 ? edge : 0;
        const Words<WIDE> x = run[v].x.template resized<WIDE>();
        u32 moved[WIDE + 1] = {0};
        UNROLL for (int l = 0; l < WIDE; l++) moved[l + 1] = shift & 32 ? (l ? x.w[l - !!l] : 0) : x.w[l];
        UNROLL for (int j = 0; j < Weight::LIMBS; j++) {
          UNROLL for (int l = 0; l < WIDE; l++) {
            const u32 word = __funnelshift_l(moved[l], moved[l + 1], shift);
            parts[l][j] += l + 1 < WIDE ? (u64)word * w.limbs[j] : (i64)(i32)word * (i32)w.limbs[j];
          }
          edges[0][j] += (i64)lower * (i32)w.limbs[j], edges[1][j] += i64(edge - lower) * (i32)w.limbs[j];
        }
      }
    }
    Words<SUM> ofEdges = wordsOf<SUM>(0);
    UNROLL for (int j = 0; j < Weight::LIMBS; j++) {
      Words<SUM> column;
      i128 carry = 0;
      UNROLL for (int l = 0; l < SUM; l++) {
        if (l < WIDE) carry += l + 1 < WIDE ? (i128)parts[l % WIDE][j] : (i128)(i64)parts[l % WIDE][j];
        column.w[l] = carry, carry >>= 32;
      }
      sum = sum + (column << Weight::BITS * j), ofEdges = ofEdges + (wordsOf<SUM>((i64)edges[0][j] + (i128)(i64)edges[1][j] * (1 << 20)) << Weight::BITS * j);
    }
    sum = sum + (ofEdges << apart);
  }
  use(exactly(sum, odd), low - (GRID - FULL - MEAN) - zeros);
}

// A thread has a row, and a block one head.
DEVICE u32 rowOf(const Rows &rows) { return (blockIdx.x / rows.heads * 128 + threadIdx.x) * rows.heads + blockIdx.x % rows.heads; }

template <int L> __global__ void __launch_bounds__(128) foldedMixes(const Rows rows, const Fe *c, Fe *out) {
  __shared__ Weight limbs[HEAD];
  Weight::bring(limbs, c);
  const u32 row = rowOf(rows);
  if (row >= rows.count) return;
  if (!rows.live(row)) return void(out[row] = Fe(0));
  weigh<L>(rows, row, limbs, c, [&]<int N>(const Words<N> &x, int e) {
    Fe sum = fromSigned((i32)x.w[N - 1]);
    UNROLL for (int l = N - 2; l >= 0; l--) sum = reduceShort(wide(sum) << 32 | x.w[l], sum.hi >> 32);
    out[row] = sum * twoTo(e + GRID - FULL);
  });
}

template <int L> __global__ void __launch_bounds__(128) foldRows(const Fold f) {
  __shared__ Weight limbs[HEAD];
  Weight::bring(limbs, f.c);
  const u32 row = rowOf(f.rows), token = row / f.rows.heads;
  if (row >= f.rows.count || !f.rows.live(row)) return;
  weigh<L>(f.rows, row, limbs, f.c, [&](const auto &x, int e) {
    const Words<4> a = wordsIn(f.a[row % f.rows.heads * f.bands + f.firstBand + token / f.g]);
    Words<10> totals = f.rows.words.total(row) * wordsIn(f.c0[0]);
    if (f.rows.words.all) totals = totals + f.rows.words.revived(row) * wordsIn(f.c0[1]);
    const Words<14> plain = totals * a;
    const auto product = x * a;
#pragma unroll 1
    for (int l = 0; l < WORDS; l++) {
      const u64 word = (u64)product.window(32 * l - e) + plain.window(32 * l);
      atomicAdd(f.sums + token % f.g * WORDS + l, l + 1 < WORDS ? word : (i32)word);
    }
  });
}

// The wide fold. A block takes one m in some bands, and a thread a feature. The first thread also takes the totals.
template <int L> __global__ void __launch_bounds__(HEAD) foldEntries(const Fold f, unsigned long long *wide) {
  constexpr int FRAME = L + 2;
  __shared__ i64 sums[WORDS][HEAD + 2];
  const Codes<L> codes(f.rows.mixed);
  const u32 d = threadIdx.x, bands = f.rows.count / f.rows.heads / f.g;
  auto add = [&](u32 to, const auto &x, int e) {
    const int first = max(e >> 5, 0), last = min(first + int(sizeof x / 4) + 1, WORDS - 1);
#pragma unroll 1
    for (int l = first; l <= last; l++) sums[l][to] += l < last ? (i64)x.window(32 * l - e) : (i32)x.window(32 * l - e);
  };
  for (int l = 0; l < WORDS; l++) sums[l][d] = sums[l][HEAD] = sums[l][HEAD + 1] = 0;
  __syncthreads();
  for (u32 k = blockIdx.y; k < bands * f.rows.heads; k += gridDim.y) {
    const u32 band = k / f.rows.heads, row = (band * f.g + blockIdx.x) * f.rows.heads + k % f.rows.heads, i = row * HEAD + d;
    if (!f.rows.live(row)) continue;
    const Words<4> a = wordsIn(f.a[row % f.rows.heads * f.bands + f.firstBand + band]);
    const auto [odd, zeros] = f.rows.words.odd(row);
    const Code<L> code = codes.read(i);
    const int edge = (code.cell.n + 1) >> 1, ofEdge = 4 * code.cell.key - 134, unit = code.x.w[L - 1] ? codes.distance(code).e : ofEdge, up = ofEdge - unit;
    if (code.boxed() || up > 32 * FRAME - 16 || (up < 0 && edge)) {
      Long S;
      codes.addDistance(S, i), addBoundary(S, STORE, codes.cell(i), 1);
      Words<WORDS> x;
      UNROLL for (int l = 0; l < WORDS; l++) x.w[l] = S.window(32 * l + GRID - FULL - MEAN + zeros);
      add(d, (exactly(x, odd) * a).template resized<WORDS>(), 0);
    } else {
      const Words<FRAME> S = code.x.template resized<FRAME>() + (wordsOf<FRAME>(edge) << max(up, 0));
      add(d, exactly(S, odd) * a, unit - (GRID - FULL - MEAN) - zeros);
    }
    if (!d) add(HEAD, f.rows.words.total(row) * a, 0);
    if (!d && f.rows.words.all) add(HEAD + 1, f.rows.words.revived(row) * a, 0);
  }
  __syncthreads();
  const u32 n = WORDS * (HEAD + 1 + f.rows.words.all);
  for (u32 i = d; i < n; i += HEAD) atomicAdd(wide + blockIdx.x * n + i, sums[i % WORDS][i / WORDS]);
}

__global__ void writeFold(const unsigned long long *sums, i8 *out, u32 g, int digits) {
  const u32 m = blockIdx.x * 32 + threadIdx.x;
  i128 carry = 0;
  for (u32 l = 0; l < WORDS && m < g; l++, carry >>= 32) {
    carry += (i64)sums[m * WORDS + l];
    i64 word = l + 1 < WORDS ? u32(carry) : carry;
    for (int d = 0; d < digits; d++, word = (word + 128) >> 8) out[d * g * WORDS + m * WORDS + l] = word;
  }
}

CALL(far_sums) {
  const Rows rows(c, j["bufs"]);
  Fe *out = c.at<Fe>(j["bufs"]["out"]);
  if (const bool revived = j["args"]["part"].text == "revived"; revived || j["args"]["part"].text == "total")
    return [=, &c] { totals<<<ceilDiv(rows.count, 128), 128, 0, c.stream>>>(rows, revived, out); };
  if (j["args"]["part"].text == "fold") {
    return [=, &c, weights = c.at<Fe>(j["bufs"]["c"])] {
      (rows.mixed.site.words == 3 ? foldedMixes<3> : foldedMixes<4>)<<<ceilDiv(rows.count / rows.heads, 128) * rows.heads, 128, 0, c.stream>>>(rows, weights, out);
    };
  }
  return [=, &c, room = c.scratch<Fe>(rows.count)] {
    inverses<<<ceilDiv(rows.count, 128), 128, 0, c.stream>>>(rows, room, c.fault);
    mixes<<<rows.count / 2 + 1, 256, 0, c.stream>>>(rows, room, out);
  };
}

CALL(far_fold) {
  const Json &b = j["bufs"];
  const u32 g = j["args"]["g"].num();
  Fold f{Rows(c, b), c.at<Fe>(b["a"]), c.at<Fe>(b["c0"]), c.at<Fe>(b["c"]), g, 0, 0, c.scratch<unsigned long long>(g * WORDS)};
  const u32 tokens = f.rows.count / f.rows.heads, words = f.rows.mixed.site.words;
  f.bands = tokens / g * c.cards, f.firstBand = tokens / g * c.id;
  REQUIRE(tokens % g == 0 && c.buffer(b["out"]).n == g * WORDS && (words == 3 || words == 4));
  const u32 entries = b.has("wide") * g * (HEAD + 1 + f.rows.words.all);
  auto *sums = c.scratch<unsigned long long>(entries * WORDS);
  return [=, &c, out = c.at<i8>(b["out"]), wide = entries ? c.at<i8>(b["wide"]) : nullptr, digits = c.buffer(b["out"]).digits] {
    if (wide) {
      CUDA(cudaMemsetAsync(sums, 0, entries * WORDS * 8, c.stream));
      (words == 3 ? foldEntries<3> : foldEntries<4>)<<<dim3(g, ceilDiv(16 * c.sms, g)), HEAD, 0, c.stream>>>(f, sums);
      writeFold<<<ceilDiv(entries, 32), 32, 0, c.stream>>>(sums, wide, entries, digits);
    }
    CUDA(cudaMemsetAsync(f.sums, 0, g * WORDS * 8, c.stream));
    (words == 3 ? foldRows<3> : foldRows<4>)<<<ceilDiv(tokens, 128) * f.rows.heads, 128, 0, c.stream>>>(f);
    writeFold<<<ceilDiv(g, 32), 32, 0, c.stream>>>(f.sums, out, g, digits);
  };
}

}  // namespace
}  // namespace far
