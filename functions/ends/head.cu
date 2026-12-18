// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The head for a few slots: noise, margins and the score (spec/ENDS.md).
#include <climits>
#ifdef LONG
#include <fstream>
#include <span>

#include "files.h"
#endif
#include <utility>

#include "noise.cuh"
#include "requests.h"

namespace {

constexpr int NOISE_BITS = 15;
constexpr u32 MARGIN_TOO_WIDE = 0xe0d5;

// A span's request. Rows count from the start of the slot.
struct Text {
  Digest seed;
  int temperature;
  int start;     // the row from which its positions count
  int from, to;  // the judged rows
  int finished;  // whether its last token is an end token
  int answer = -1, clear = -1;  // the row at which its question ends, if ties count there, and the all-clear word

  __device__ bool judged(int t) const { return from <= t && t < to; }
  __device__ bool tied(int t, int next) const { return judged(t) || t == answer && next == clear; }
};

std::vector<Text> textsOf(Card &c, const Json &args) {
  std::vector<Text> texts;
#ifdef LONG
  const int parts = args["parts"].num(1), rows = args["rows"].num();
  for (int i = args["first"].num(), end = i + args["slots"].num(); i < end; i++)
    for (const std::vector<Span> spans = spansOf(c, c.id, i / parts, args["spans"].num(1), parts * rows);
         auto [r, first] : std::span(spans).subspan(i % parts * rows / 32, rows / 32)) {
      const int start = 32 * first - i % parts * rows;
#else
  for (i64 i = 0; i < args["slots"].num(); i++)
    for (auto [r, first] : spansOf(c, c.id, args["first"].num() + i, args["spans"].num(1), args["rows"].num())) {
      const int start = 32 * first;
#endif
      texts.push_back(!r ? Text{.start = start}
                         : Text{r->seed, (int)r->temperature, start, start + (int)r->prompt - 1, start + (int)r->tokens.size() - 1, r->ended});
      if (r && args.has("asked")) texts.back().answer = texts.back().to + args["asked"].num(), texts.back().clear = args["clear"].num();
    }
  return texts;
}

// Afterwards bit l of x[b] is what bit b of x[l] was.
__device__ void transposeBits(u32 (&x)[32]) {
#pragma unroll
  for (int level = 4; level >= 0; level--) {
    const u32 s = 1 << level, low = ~0u / ((1u << s) + 1);
#pragma unroll
    for (int i = 0; i < 32; i++) {
      if (i & s) continue;
      const u32 a = x[i], b = x[i + s];
      if (s < 8) x[i] = a & low | b << s & ~low, x[i + s] = a >> s & low | b & ~low;
      else x[i] = __byte_perm(a, b, s == 8 ? 0x6240 : 0x5410), x[i + s] = __byte_perm(a, b, s == 8 ? 0x7351 : 0x7632);
    }
  }
}

// A row is one position of one slot. These are the next token's rounded logit, its noise, and the largest noisy logit.
struct Row {
  long long chosen, noise, best;

  __device__ i64 gap() const { return best - chosen - noise; }
};

template <class T, int N> struct alignas(16) Run {
  T x[N];
};

struct Head {
  int positions, lines, vocabulary, used, pieces, entries, width, low;  // low: the bits of a logit that the score leaves out
  i64 count;  // of rows
  Text *texts;
  const u32 *next;
  Row *rows;
  i8 *values;  // of the noise, in two digits
  i64 digit;   // that lie so far apart
  i64 skip;    // The outputs may hold further rows, and so many come first.

  Head(Card &c, const Json &args, const Json &bufs)
      : positions(args["rows"].num()), lines(args["lines"].num()), vocabulary(args["vocabulary"].num()), used(args["used"].num()),
        pieces(args["pieces"].num()), entries(args["entries"].num()), width(args["width"].num()), low(args["unit"].num() - SCORE_UNIT),
        count(args["slots"].num() * positions), texts(c.scratch<Text>(count / 32)),
        next(bufs.has("next") ? c.at<u32>(bufs["next"]) + args["first"].num() * positions : nullptr),
        rows(bufs.has("rows") ? c.at<Row>(bufs["rows"]) : nullptr),
        values(bufs.has("values") ? c.at<i8>(bufs["values"]) : nullptr), digit(bufs.has("values") ? c.buffer(bufs["values"]).n : 0),
        skip(args["skip"].num() * positions) {
    rows += skip, values += skip * lines;
    REQUIRE(vocabulary % 32 == 0 && pieces * entries <= 128 && width - low <= 30);
  }

  // A token that the model lacks loses half the width. Its logit isn't computed if it is narrow.
  template <class T> __device__ T counted(T logit, int v) const { return v < used ? logit : (T(-1) << width - 1) + (sizeof(T) > 4 ? logit : 0); }

  template <class T, int N> __device__ Run<T, N> counted(Run<T, N> logits, int v) const {
    if (v + N <= used) return logits;
#pragma unroll
    for (int i = 0; i < N; i++) logits.x[i] = counted(logits.x[i], v + i);
    return logits;
  }
};

template <class T> __global__ void rowKernel(Head h, const u32 *table, const T *logits) {
  const int row = blockIdx.x * 32 + threadIdx.x, t = row % h.positions;
  const Text &text = h.texts[row / 32];
  const u32 v = h.next[row], word = noiseWords(text.seed, t - text.start, v / 16).h[v % 16 / 2] >> v % 2 * 32;
  h.rows[row] = {h.counted(logits[(i64)row * h.lines + v], v) >> h.low, noiseOf(table, word, text.temperature * text.judged(t)), LLONG_MIN};
}

__device__ void toCache(const void *p) { asm volatile("prefetch.global.L2 [%0];" ::"l"(p)); }

// Writes the noise of 16 tokens of one row, which is 1 more ahead of the next token, and raises the row's best.
// Rows without noise are hashed too, so that the work is the same for all requests.
template <class T, bool LOGITS = true> __device__ void addNoise(const Head &h, const u32 *table, const T *all, int row, int t, int v, T &best) {
  const Text &text = h.texts[row / 32];
  const i64 at = (i64)row * h.lines + v;
  const bool live = text.judged(t) && v < h.vocabulary;
  if (LOGITS) toCache(all + at);
  const Blake words = noiseWords(text.seed, t - text.start, v / 16);
  const int temperature = text.temperature * live, before = (int)h.next[row] * text.tied(t, h.next[row]) - v, cut = h.low;
  const auto logits = LOGITS ? h.counted(*(const Run<T, 16> *)(all + at), v) : Run<T, 16>{};
  u32 noise[16];
  T most = best;
#pragma unroll
  for (int i = 0; i < 16; i++) {
    noise[i] = noiseOf(table, words.h[i / 2] >> i % 2 * 32, temperature) + (i < before);
    most = max(most, (logits.x[i] >> cut) + (T)noise[i]);
  }
  if (v < h.vocabulary) best = most;
#pragma unroll
  for (int d = 0; d < 2; d++) {
    auto two = [&](int i) { return noise[i] + 65536 * noise[i + 1] + 0x800080 * d; };
    auto four = [&](int i) { return __byte_perm(two(i), two(i + 2), 0x6420 + 0x1111 * d); };
    *(uint4 *)(h.values + d * h.digit + at) = {four(0), four(4), four(8), four(12)};
  }
}

__global__ void __launch_bounds__(128) plainNoiseKernel(Head h, const u32 *table) {
  const int t = blockIdx.y, v = 16 * (blockIdx.x * blockDim.x + threadIdx.x);
  int best = 0;
  if (v < h.lines) addNoise<int, false>(h, table, nullptr, blockIdx.z * h.positions + t, t, v, best);
}

// The places of a table that a block lays at a time, a run of 32 tokens to a thread.
struct Staged {
  u32 *table;
  int R, slots, width, first;  // the last counts words of shared memory

  __device__ void put(u32 *shared, u32 (&x)[32], int most) const {
    transposeBits(x);
#pragma unroll
    for (int i = 0; i < most; i++)
      if (i < width) shared[first + threadIdx.x / slots * R + threadIdx.x % slots * width + i] = x[i];
  }
  __device__ void flush(const u32 *shared, u32 run, u32 runs) const {
    uint4 *to = (uint4 *)(table + (i64)(run / slots) * R);
    for (int i = threadIdx.x, quads = runs / slots * R / 4; i < quads; i += blockDim.x) to[i] = ((const uint4 *)(shared + first))[i];
  }
};

// A block makes one row's noise and then both its tables, so that some blocks hash while others wait for memory.
constexpr int ROW_THREADS = 128;
__global__ void __launch_bounds__(ROW_THREADS, 8) wholeRowKernel(Head h, const u32 *table, const int *logits, Staged noise, Staged margins, int words, volatile u32 *fault) {
  extern __shared__ uint4 staged[];
  __shared__ int bests[ROW_THREADS / 32];
  const int row = blockIdx.x, runs = h.lines / 32, atOnce = ROW_THREADS / noise.slots * noise.slots;
  int best = INT_MIN;
  for (int v = 16 * threadIdx.x; v < h.lines; v += 16 * ROW_THREADS) addNoise(h, table, logits, row, row % h.positions, v, best);
  bests[threadIdx.x / 32] = __reduce_max_sync(~0u, best);
  for (int i = threadIdx.x; i < words / 4; i += ROW_THREADS) staged[i] = {};
  __syncthreads();
  for (int other : bests) best = max(best, other);
  if (!threadIdx.x) h.rows[row].best = best;

  const int cut = h.low, step = 1 << cut;
  u32 *shared = (u32 *)staged, rounded = 0;
  for (int first = 0; first < runs; first += atOnce) {
    const int count = min(atOnce, runs - first), v = 32 * (first + threadIdx.x);
    if (threadIdx.x < count) {
      const i64 at = (i64)row * h.lines + v;
      const auto low = *(const Run<i8, 32> *)(h.values + at), high = *(const Run<i8, 32> *)(h.values + h.digit + at);
      if (const i64 next = at + 32 * atOnce; v + 32 * atOnce < h.lines) toCache(logits + next), toCache(logits + next + 16), toCache(h.values + threadIdx.x % 2 * h.digit + next);
      u32 x[32] = {};
      if (v < h.vocabulary) {
        const auto own = h.counted(*(const Run<int, 32> *)(logits + at), v);
#pragma unroll
        for (int i = 0; i < 32; i++) {
          const u32 most = best - low.x[i] - 256 * high.x[i];
          x[i] = most * step + (step - 1) - own.x[i], rounded |= most - (own.x[i] >> cut);
        }
      }
      margins.put(shared, x, 32);
#pragma unroll
      for (int i = 0; i < 32; i++) {
        const u32 lows = ((const u32 *)low.x)[i / 4], highs = ((const u32 *)high.x)[i / 4] - (lows >> 7 & 0x01010101);
        x[i] = __byte_perm(lows, highs, 0x40 + i % 4 * 0x11);
      }
      noise.put(shared, x, NOISE_BITS);
    }
    __syncthreads();
    noise.flush(shared, row * runs + first, count), margins.flush(shared, row * runs + first, count);
    __syncthreads();
  }
  if (rounded >> h.width - cut) *fault = MARGIN_TOO_WIDE;
}

Step wholeRows(Card &c, const Head &h, const Json &bufs, const u32 *table) {
  REQUIRE(h.width <= 32);
  int words = 0;
  auto stage = [&](const Json &planes, int slots, int width) {
    const int R = c.buffer(planes).n / (h.digit / 32 / slots), runs = ROW_THREADS - ROW_THREADS % (h.pieces * h.entries);
    return Staged{c.at<u32>(planes) + h.skip * h.lines / 32 / slots * R, R, slots, width, std::exchange(words, words + runs / slots * R)};
  };
  const Staged noise = stage(bufs["noise"], h.pieces * h.entries, NOISE_BITS), margins = stage(bufs["margins"], h.entries, h.width);
  return [=, &c, logits = c.at<int>(bufs["logits"])] { wholeRowKernel<<<h.count, ROW_THREADS, 4 * words, c.stream>>>(h, table, logits, noise, margins, words, c.fault); };
}

// A thread lays the planes of one run of 32 tokens, and a block some whole places.
template <class Lay> __global__ void __launch_bounds__(128) layKernel(u32 *table, i64 places, int R, int width, Lay lay) {
  extern __shared__ uint4 staged[];
  const i64 first = (i64)blockIdx.x * blockDim.y, place = first + threadIdx.y;
  u32 *mine = (u32 *)staged + threadIdx.y * R;
  if (place < places) {
    lay(place * blockDim.x + threadIdx.x, mine + threadIdx.x * width);
    for (int i = blockDim.x * width + threadIdx.x; i < R; i += blockDim.x) mine[i] = 0;
  }
  __syncthreads();
  const int quads = min((i64)blockDim.y, places - first) * R / 4;
  for (int i = threadIdx.y * blockDim.x + threadIdx.x; i < quads; i += blockDim.x * blockDim.y) ((uint4 *)(table + first * R))[i] = staged[i];
}

template <class Lay> Step laying(Card &c, const Head &h, const Json &table, int runs, int width, Lay lay) {
  const i64 places = h.count * h.lines / 32 / runs, R = c.buffer(table).n / places;
  const dim3 block(runs, std::min<i64>(128 / runs, 12288 / R));
  return [=, &c, out = c.at<u32>(table)] { layKernel<<<ceilDiv(places, block.y), block, 4 * block.y * R, c.stream>>>(out, places, R, width, lay); };
}

struct LayNoise {
  Head h;

  __device__ void operator()(u32 run, u32 *planes) const {
    const auto low = ((const Run<i8, 32> *)h.values)[run], high = ((const Run<i8, 32> *)(h.values + h.digit))[run];
    u32 x[32];
#pragma unroll
    for (int i = 0; i < 32; i++) x[i] = low.x[i] + 256 * high.x[i];
    transposeBits(x);
#pragma unroll
    for (int i = 0; i < NOISE_BITS; i++) planes[i] = x[i];
  }
};

#ifdef LONG
struct Scored : Head {
  using Head::Head;
  const Fe *sums = nullptr;  // of spread requests, over all cards
  bool tells = true;
#ifdef CHAIN
  bool pads = true;  // Without, the rows are a piece of their request, and lay no pad or spare.
#else
  static constexpr bool pads = true;
#endif
};

// For spread requests, a card's share of a slot's gaps, of those over the clip, and of E. A block takes one slot.
__global__ void sharesKernel(Head h, Fe *shares) {
  constexpr u32 clip = 11 << SCORE_UNIT - 2, edge = 1 << SCORE_UNIT - 1;
  __shared__ unsigned long long totals[3];
  const Text text = h.texts[blockIdx.x * (h.positions / 32)];
  if (threadIdx.x < 3) totals[threadIdx.x] = 0;
  __syncthreads();
  for (int row = threadIdx.x; row < h.positions; row += blockDim.x) {
    const i64 gap = h.rows[blockIdx.x * h.positions + row].gap();
    const bool judged = text.judged(row);
    const u32 own[3] = {judged * u32(min(gap, (i64)clip)), judged && gap > clip, text.finished && row == text.to - 1 && gap < edge};
    for (int i = 0; i < 3; i++)
      if (const u32 sum = __reduce_add_sync(~0u, own[i]); threadIdx.x % 32 == 0) atomicAdd(totals + i, sum);
  }
  __syncthreads();
  if (threadIdx.x < 3) shares[3 * blockIdx.x + threadIdx.x] = {totals[threadIdx.x]};
}

#endif
// A warp takes one span, and adds up its whole request. The score has an entry for every so many spans.
#ifdef LONG
__global__ void scoreKernel(Scored h, u32 *planes, int R, Fe *score, int every, const u32 *margins, int marginRows, bool highest) {
#else
__global__ void scoreKernel(Head h, u32 *planes, int R, Fe *score, int every, const u32 *margins, int marginRows, bool highest) {
#endif
  constexpr int unit = SCORE_UNIT;
  const Text text = h.texts[blockIdx.x];
  const i64 clip = 11ll << unit - 2, edge = 1ll << unit - 1, m = text.to - text.from, number = 32 * blockIdx.x + threadIdx.x;
  const int row = number % h.positions, t = row - text.from, high = margins ? h.width - h.low : 0;
  const Row *rows = h.rows + number - row;
  planes += (i64)blockIdx.x * R;

  i64 total = 0, outliers = 0;
#ifdef LONG
  const Fe *sums = h.sums ? h.sums + blockIdx.x / every * 3 : nullptr;
  if (sums) total = sums[0].lo, outliers = sums[1].lo;
  else if (h.pads)
#endif
  for (int i = text.from + threadIdx.x; i < text.to; i += 32) total += min(rows[i].gap(), clip), outliers += rows[i].gap() > clip;
#ifdef LONG
  if (!sums)
#endif
  for (int s = 16; s; s /= 2) total += __shfl_xor_sync(~0u, total, s), outliers += __shfl_xor_sync(~0u, outliers, s);
  i64 G = total == 0 ? 0 : m * clip, K = outliers == 0 ? 0 : outliers <= 1 + m / 1024 ? 1 + m / 1024 : m;
  for (int shift = 4; shift <= 8; shift++)
    if (const i64 bound = (m + 128) << unit >> shift; total <= bound) G = min(G, bound);
  if (highest) G = m * clip, K = m;
#ifdef LONG
  const bool E = !highest && (sums ? sums[2].lo : text.finished && (h.pads || row == text.to - 1) && rows[text.to - 1].gap() < edge);
#else
  const bool E = !highest && text.finished && rows[text.to - 1].gap() < edge;
#endif
  if (blockIdx.x % every == 0 && threadIdx.x < 3)
#ifdef LONG
    score[blockIdx.x / every * 3 + threadIdx.x] = {h.tells * u64(threadIdx.x == 0 ? G : threadIdx.x == 1 ? K : E)};
#else
    score[blockIdx.x / every * 3 + threadIdx.x] = {u64(threadIdx.x == 0 ? G : threadIdx.x == 1 ? K : E)};
#endif

  int plane = 0;
  auto put = [&](u64 value, int bits) {
    for (; bits--; value /= 2) planes[plane++] = __ballot_sync(~0u, value & 1);
  };
  const i64 gap = rows[row].gap(), judged = text.judged(row), near = judged * min(gap, clip);
  const bool end = E && row == text.to - 1;
  put(near, unit + 2);
  put((end ? edge - 1 : clip) - near, unit + 2);                         // room
  put(gap - near, high);                                                 // rest
#ifdef CHAIN
  if (h.pads)
#endif
  put(judged * max((i64)0, min(G - total - t * clip, clip)), unit + 2);  // pad
  put(judged && gap <= clip, 1), put(judged && gap > clip, 1);           // close, far
#ifdef CHAIN
  if (!h.pads) put(end, 1);
  else
#endif
  put(end, 1), put(judged && t < K - outliers, 1);                       // end, spare
  put(rows[row].noise, NOISE_BITS);
  if (!margins) return put(0, R - plane);

  // The low bits of the next token's logit are those of its margin, complemented.
  const i64 v = h.next[number], run = (number * h.lines + v) / 32;
  margins += run / h.entries * marginRows + run % h.entries * h.width;
  for (int i = 0; i < h.low; i++) put(~margins[i] >> v % 32, 1);
  put(rows[row].chosen + (1ll << high), high + 1);
  put(0, R - plane);
}

}  // namespace

CALL(ends_noise) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const Head h(c, args, bufs);
  const int *logits = c.at<int>(bufs["logits"]);
  const Fe *given = c.at<Fe>(bufs["table"]);
  u32 *table = c.scratch<u32>(TABLE);
  return [=, &c, &args, rest = wholeRows(c, h, bufs, table)] {
    c.upload(h.texts, textsOf(c, args));
    tableKernel<<<TABLE / 256, 256, 0, c.stream>>>(table, given);
    rowKernel<<<h.count / 32, 32, 0, c.stream>>>(h, table, logits);
    rest();
  };
}

CALL(ends_plain_noise) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const Head h(c, args, bufs);
  const Fe *given = c.at<Fe>(bufs["table"]);
  u32 *table = c.scratch<u32>(TABLE);
  return [=, &c, &args, lay = laying(c, h, bufs["noise"], h.pieces * h.entries, NOISE_BITS, LayNoise{h})] {
    c.upload(h.texts, textsOf(c, args));
    tableKernel<<<TABLE / 256, 256, 0, c.stream>>>(table, given);
    plainNoiseKernel<<<dim3(ceilDiv(h.lines / 16, 128), h.positions, h.count / h.positions), 128, 0, c.stream>>>(h, table);
    lay();
  };
}

// Without margins, the words rest and chosen have no planes.
CALL(ends_score) {
  const Json &args = j["args"], &bufs = j["bufs"];
#ifdef LONG
  Scored h(c, args, bufs);
#else
  const Head h(c, args, bufs);
#endif
  const View words = c.view(bufs["words"]), margins = bufs.has("margins") ? c.view(bufs["margins"]) : View{};
  const int every = h.positions / 32 / args["spans"].num(1), marginRows = margins.b ? margins.b->n / (h.count * h.lines / 32 / h.entries) : 0;
#ifdef LONG
#ifdef CHAIN
  h.pads = !args.has("pads") || args["pads"].flag();
#endif
  const i64 slots = c.config()["spread"].flag() && h.pads ? h.count / h.positions : 0;
  Fe *shares = slots ? c.scratch<Fe>(3 * slots) : nullptr, *sums = slots ? c.scratch<Fe>(3 * slots) : nullptr;
  h.sums = sums, h.tells = h.pads && (!slots || c.id == 0);
#endif
  return [=, &c, &args, score = c.at<Fe>(bufs["score"])] {
    c.upload(h.texts, textsOf(c, args));
#ifdef LONG
    if (const std::string path = c.path("gaps"); !path.empty()) {
      std::string rows(h.count * sizeof(Row), 0);
      CUDA(cudaMemcpyAsync(rows.data(), h.rows, rows.size(), cudaMemcpyDeviceToHost, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
      std::ofstream(mine(path + "." + std::to_string(args["first"].num()) + "." + std::to_string(c.id))) << rows;
    }
    if (slots) sharesKernel<<<slots, 1024, 0, c.stream>>>(h, shares), c.sumOverCards(sums, shares, 3 * slots);
#endif
    scoreKernel<<<h.count / 32, 32, 0, c.stream>>>(h, (u32 *)words.p, words.b->n / (h.count / 32), score, every, (u32 *)margins.p, marginRows, args.has("highest"));
  };
}
