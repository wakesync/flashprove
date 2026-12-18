// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The head's margins, and the model's answer to a safeguard's question (ends.py).
//
// A first pass leaves each token's *depth*, which is minus its sum and its noise. The least of a row, rounded down, is
// minus the row's ceiling. A second pass takes that away, and writes the margins' codes over the depths.
#include "ends.cuh"
#include "product.cuh"

namespace exact::ends {
namespace {

using Ceiling = Words<CEILING_LIMBS>;
constexpr int THREADS = 256, TILE = 16384, FIXED = 82, LARGEST = 12, FAR = 1 << 30;

// A usual depth counts 2^-FIXED in three words. Any other lies in a box. Its top word is then a mark,
// plus 32 times its lowest bit's place over LOGIT_GRID, plus the count of its words.
struct Depths {
  static constexpr u32 MARK = 1u << 31;
  Codes<3> codes;
  int lines, used;
  int *least;  // of each row, in a logit's units, and at most FAR in size

  static DEVICE int boxed(u32 top) { return top - MARK < 65536 ? top % 32 : 0; }
  static DEVICE void addBox(Long &sum, Heap::Box box, u32 top) { sum.addWords(top % 32, [&](int l) { return box[l]; }, LOGIT_GRID + u16(top) / 32); }

  DEVICE Ceiling rounded(i64 i) const {
    Ceiling x = wordsOf<CEILING_LIMBS>((i32)codes.top(i) >> (FIXED - UNIT - 64));
    if (!boxed(codes.top(i))) return x;
    Long depth;
    addBox(depth, codes.box(i, codes.words[i]), codes.top(i));
    UNROLL for (int l = 0; l < CEILING_LIMBS; l++) x.w[l] = depth.window(32 * l - UNIT);
    return x;
  }
};

struct Noise {
  const i8 *values = nullptr;
  i64 digit;

  template <int V> DEVICE Run<int, V> at(i64 i) const {
    Run<int, V> out = {};
    if (!values) return out;
    const auto low = *(const Run<i8, V> *)(values + i), high = *(const Run<i8, V> *)(values + digit + i);
    UNROLL for (int v = 0; v < V; v++) out.at[v] = low.at[v] + 256 * high.at[v];
    return out;
  }
};

// The middle word is the rounded depth, as for least.
__device__ __noinline__ Words<3> longDepth(Heap heap, u32 entry, Sums<NORMED> sums, int row, int column, Number<1> factor, int noise) {
  Long depth(numberOf<1>(-noise, -UNIT));
  sums.addWhole(depth, row, column, factor);
  const int lowest = depth.zero() ? 0 : depth.lowest(), count = max(depth.length() - lowest, 0) / 32 + 1;
  const u32 name = heap.take(entry, count);
  for (int l = 0; l < count; l++) heap.box(entry, name)[l] = depth.window(lowest + 32 * l);
  return {{name, depth.length() + UNIT <= 30 ? depth.window(-UNIT) : u32(depth.fill() ? -FAR : FAR), Depths::MARK + 32 * (lowest - LOGIT_GRID) + count}};
}

__global__ void __launch_bounds__(THREADS, 4) depthsKernel(Depths d, Sums<NORMED> sums, const u32 *factors, Noise all, int first) {
  const int row = blockIdx.y, column = 4 * (blockIdx.x * THREADS + threadIdx.x);
  int least = FAR;
  if (column < sums.w.n) {
    const i64 i = (i64)row * d.lines + first + column;
    const Number<1> factor = numberOf<1>(-int(factors[row] & 65535), NORM_GRID + int(factors[row] >> 16));
    const auto noise = all.at<4>(i);
    Number<3> sum[4];
    Words<3> depth[4];
    const u32 lacking = sums.load(row, column, sum);
    UNROLL for (int v = 0; v < 4; v++) {
      const Number<3> S = (sum[v] * factor).resized<3>();
      UNROLL for (int l = 0; l < 3; l++) depth[v].w[l] = S.window(32 * l - FIXED);
      int rounded = i32(depth[v].w[2] -= noise.at[v] << (FIXED - UNIT - 64)) >> (FIXED - UNIT - 64);
      if (__builtin_expect(lacking >> v & 1 || S.length() > LARGEST || S.m.lowest() < min(-FIXED - S.e, 96), 0)) {
        depth[v] = longDepth(d.codes.heap, i + v, sums, row, column + v, factor, noise.at[v]);
        rounded = depth[v].w[1];
      }
      if (first + column + v < d.used) least = min(least, rounded);
    }
    UNROLL for (int l = 0; l < 3; l++) putRun<4>(d.codes.words + l * d.codes.n + i, [&](int v) { return depth[v].w[l]; });
  }
  least = __reduce_min_sync(~0u, least);
  if (threadIdx.x % 32 == 0) atomicMin(d.least + row, least);
}

Step prepareDepths(Card &c, const Json &weights, Rows rows, Noise noise, Depths d) {
  REQUIRE(0 < d.used && d.used <= d.lines && rows.count < 65536);
  const Matrix head(c, weights, rows.width, d.lines);
  const Product<NORMED> product(c, rows.count, rows.width, std::min(TILE, d.lines));
  std::vector<Weights> tiles;
  for (int first = 0; first < head.n; first += TILE) tiles.push_back(Weights(c, {head.lines(first, std::min(TILE, d.lines - first))}));
  return [=, &c] {
    CUDA(cudaMemsetAsync(d.least, 0x7f, 4 * rows.count, c.stream));
    for (const Weights &w : tiles) {
      product.prepare(w), product.multiply(w, rows.x, rows.gain, rows.count);
      const auto sums = product.sums(w, 0, rows.x, rows.gain);
      depthsKernel<<<dim3(ceilDiv(sums.w.n, 4 * THREADS), rows.count), THREADS, 0, c.stream>>>(d, sums, rows.factors, noise, (&w - &tiles[0]) * TILE);
    }
  };
}

struct Best {
  Ceiling depth;
  int token;

  DEVICE void offer(const Best &other) {
    if ((other.depth - depth - wordsOf<CEILING_LIMBS>(other.token < token)).fill()) *this = other;
  }
};

// The block searches its row's tokens under "end", for its first thread. Of equals the first wins.
__device__ Best search(const Depths &d, int end) {
  __shared__ Best found[THREADS];
  const i64 start = (i64)blockIdx.x * d.lines;
  Best best = {d.rounded(start), 0};
  for (int v = threadIdx.x; v < end; v += THREADS) best.offer({d.rounded(start + v), v});
  found[threadIdx.x] = best;
  __syncthreads();
  for (int i = 1; !threadIdx.x && i < min(end, THREADS); i++) best.offer(found[i]);
  return best;
}

// The three numbers of a row for ends_score need only give its noise, and its gap up to the clip.
__global__ void __launch_bounds__(THREADS) ceilingsKernel(Ceiling *out, i64 *numbers, Depths d, Noise all, const u32 *next, const u32 *chosen) {
  const i64 row = blockIdx.x;
  const bool far = abs(d.least[row]) == FAR;
  const Best best = search(d, far ? d.used : 0);
  if (threadIdx.x) return;
  Ceiling ceiling = far ? -best.depth : wordsOf<CEILING_LIMBS>(-d.least[row]);
  auto own = *(const Words<LOGIT_LIMBS - FINER> *)(chosen + row * LOGIT_LIMBS + FINER);
  const int noise = all.at<1>(row * d.lines + next[row]).at[0];
  const Ceiling gap = ceiling - flipped(own).resized<CEILING_LIMBS>() - wordsOf<CEILING_LIMBS>(noise);
  numbers[3 * row] = 0, numbers[3 * row + 1] = noise, numbers[3 * row + 2] = noise + (gap.length() > 30 ? FAR : gap.w[0]);
  out[row] = flipped(ceiling);
}

// A long margin takes over its depth's box if it fits.
__device__ __noinline__ Code<3> longMargin(Site site, Heap heap, u32 entry, Words<3> depth, const Ceiling *ceiling) {
  Long margin(Number<CEILING_LIMBS>{flipped(*ceiling), -UNIT});
  const Heap::Box box = heap.box(entry, depth.w[0]);
  const int held = Depths::boxed(depth.w[2]);
  if (held) Depths::addBox(margin, box, depth.w[2]);
  else margin.add(Number<3>{depth, -FIXED});
  const int level = site.levelOf(margin.length()), top = 10 - site.first - 4 * level, count = (top - margin.lowest() + 31) >> 5;
  if (count <= 3 || count > (held | 3)) return {encodeLong<3>(site, heap, entry, margin, false).x, level};
  for (int j = -1; j < count; j++) box[j] = j < 0 ? count : margin.window(top - 32 * (j + 1));
  return {{{0, 0, depth.w[0]}}, level};
}

__global__ void __launch_bounds__(THREADS, 4) marginsKernel(Depths d, const Ceiling *ceilings) {
  const int row = blockIdx.y, token = 4 * (blockIdx.x * THREADS + threadIdx.x), least = d.least[row];
  const i64 i = (i64)row * d.lines + token;
  if (token >= d.lines) return;
  Run<u32, 4> words[3] = {};
  UNROLL for (int l = 0; l < 3; l++) {
    if (token < d.used) words[l] = *(const Run<u32, 4> *)(d.codes.words + l * d.codes.n + i);
  }
  Code<3> code[4];
  UNROLL for (int v = 0; v < 4; v++) {
    const Words<3> depth = {{words[0].at[v], words[1].at[v], words[2].at[v]}};
    if (token + v >= d.used) code[v] = {wordsOf<3>(0), d.codes.site.last};
    else if (__builtin_expect(Depths::boxed(depth.w[2]) || abs(least) == FAR, 0)) code[v] = longMargin(d.codes.site, d.codes.heap, i + v, depth, ceilings + row);
    else code[v] = d.codes.encode<SIGN>(i + v, Number<4>{depth.resized<4>() - wordsOf<4>((i128)least << (FIXED - UNIT)), -FIXED});
  }
  d.codes.put(i, code);
}

__global__ void gatherKernel(u16 *x, u32 *factors, Rows all, const u32 *rows) {
  const i64 row = rows[blockIdx.x];
  factors[blockIdx.x] = all.factors[row];
  for (int i = threadIdx.x; i < all.width; i += blockDim.x) x[blockIdx.x * all.width + i] = all.x[row * all.width + i];
}

__global__ void __launch_bounds__(THREADS) answerKernel(u32 *next, Depths d, const u32 *rows, const u32 *steps, u32 step) {
  Best best = search(d, d.used);
  if (!threadIdx.x && steps[rows[blockIdx.x]] == step) next[rows[blockIdx.x]] = best.token;
}

}  // namespace

CALL(ends_exact_margins) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const i64 first = args["first"].num() * args["rows"].num();
  Rows rows(c, bufs);
  rows.x += first * rows.width, rows.factors += first, rows.count = args["slots"].num() * args["rows"].num();
  const Depths d{{c, bufs, "", "margin"}, (int)args["lines"].num(), (int)args["used"].num(), c.scratch<int>(rows.count)};
  const Noise noise{c.at<i8>(bufs["values"]), c.buffer(bufs["values"]).n};
  const u32 *next = c.at<u32>(bufs["next"]) + first, *chosen = c.at<u32>(bufs["chosen"]) + first * LOGIT_LIMBS;
  return [=, &c, depths = prepareDepths(c, bufs["weights"], rows, noise, d), ceilings = c.at<Ceiling>(bufs["ceiling"]), numbers = c.at<i64>(bufs["rows"])] {
    d.codes.clear(c), depths();
    ceilingsKernel<<<rows.count, THREADS, 0, c.stream>>>(ceilings, numbers, d, noise, next, chosen);
    marginsKernel<<<dim3(ceilDiv(d.lines, 4 * THREADS), rows.count), THREADS, 0, c.stream>>>(d, ceilings);
  };
}

CALL(ends_exact_answer) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const Rows all(c, bufs);
  const int count = c.buffer(bufs["rows"]).n, lines = c.buffer(bufs["weights"]).n / all.width, step = args["step"].num();
  u16 *x = c.scratch<u16>(count * all.width);
  u32 *factors = c.scratch<u32>(count), *rows = c.at<u32>(bufs["rows"]), *steps = c.at<u32>(bufs["steps"]), *next = c.at<u32>(bufs["next"]);
  Rows few = all;
  few.x = x, few.factors = factors, few.count = count;
  const Depths d{{c, (i64)count * lines, Site::named(c, "margin")}, lines, (int)args["used"].num(), c.scratch<int>(count)};
  return [=, &c, depths = prepareDepths(c, bufs["weights"], few, {}, d)] {
    gatherKernel<<<count, THREADS, 0, c.stream>>>(x, factors, all, rows);
    d.codes.clear(c), depths();
    answerKernel<<<count, THREADS, 0, c.stream>>>(next, d, rows, steps, step);
  };
}

}  // namespace exact::ends
