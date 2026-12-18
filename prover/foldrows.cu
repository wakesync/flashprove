// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction foldrows: two folds of all cards' committed rows, of which each card keeps one run.
//
// The runs go by in chunks. In each launch a card folds one chunk of every run straight into its owner's inbox,
// and adds up what the launch before left in its own. Rows that lie across the cards need no inbox.
#include <cuda_pipeline.h>

#include "blocks.cuh"
#include "commit.h"
#include "halves.cuh"
#include "padding.h"

namespace {

constexpr int THREADS = 128, AHEAD = 4;  // rows
constexpr i64 CHUNK = 1 << 19;

// Up to 32 rows of integers, and of each entry up to four digits, or all of a bfloat16 number.
struct Slab {
  const u8 *entries;
  i64 origin, stride, digitStride;  // in entries
  u32 firstRow, rows, len, digits;
  Fe scale;
  Bf16 bf16;
  Live live;

  // Whether a row has anything but padding in the 128 entries from "first" on.
  __device__ bool counts(u32 row, u32 first) const {
    if (row >= rows || first >= len || !live.known) return row < rows && first < len;
    i64 entry = origin + row * stride + first;
    u32 line = entry / live.columns.room, column = entry - (i64)line * live.columns.room;
    return column + 128 > live.columns.room || (column < live.columns.own && live.rows.find(line) >= 0);
  }
};

struct Job {
  const Row *rows;
  const Fe *w;
  Fe *out;
  const Slab *slabs;
  SignedWords *weights;  // on (slab, row, fold)
  int4 *steps;           // or for wide numbers, on (slab, row, fold, step)
  uint4 *limbs;          // or for single digits, on (slab, fold, row)
  Peers<Fe> inbox;       // on (launch mod 2, sender, fold, column)
  int count, slabCount, id, cards, add;
  i64 tails, run, chunk;

  __device__ Fe *slot(int owner, int launch, int sender) const { return inbox.p[owner] + (launch % 2 * cards + sender) * 2 * chunk; }
};

__global__ void weighSlabs(const Job job) {
  const Slab &s = job.slabs[blockIdx.x];
  const u32 row = threadIdx.x % 32, fold = threadIdx.x / 32, at = 64 * blockIdx.x + 2 * row + fold;
  const Fe weight = row < s.rows ? job.w[fold * job.count + s.firstRow + row] * s.scale : Fe{};
  job.limbs[64 * blockIdx.x + threadIdx.x] = paired(weight);
  if (s.bf16.is) storeSteps(job.steps + at * STEPS, 1, weight);
  else job.weights[at] = SignedWords::of(weight);
}

__shared__ SignedWords warpWeights[THREADS / 32][64];
__device__ u32 noDigits;  // stands for the entries past a row's end

// Adds the rows in the mask. load(row) fetches four entries, and decode(them, i) gives one.
__device__ __forceinline__ void addSlab(WordSums (&sums)[2][4], u32 mask, const SignedWords *given, auto load, auto decode) {
  decltype(load(0)) x[AHEAD];
  u32 unread = mask;
  auto refill = [&](int k) {
    if (unread) x[k] = load(__ffs(unread) - 1);
    unread &= unread - 1;
  };
#pragma unroll
  for (int k = 0; k < AHEAD; k++) refill(k);
  SignedWords *weights = warpWeights[threadIdx.x / 32];
  __syncwarp();
#pragma unroll
  for (int i = 0; i < sizeof warpWeights[0] / 16; i += 32) ((uint4 *)weights)[i + threadIdx.x % 32] = __ldg((const uint4 *)given + i + threadIdx.x % 32);
  __syncwarp();
#pragma unroll 1
  while (mask) {
#pragma unroll
    for (int k = 0; k < AHEAD && mask; k++, mask &= mask - 1) {
      const Whole entries[4] = {decode(x[k], 0), decode(x[k], 1), decode(x[k], 2), decode(x[k], 3)};
      refill(k);
#pragma unroll
      for (int f = 0; f < 2; f++) {
        const SignedWords w = weights[2 * (__ffs(mask) - 1) + f];
#pragma unroll
        for (int i = 0; i < 4; i++) sums[f][i].add(entries[i], w);
      }
    }
  }
}

__device__ __forceinline__ void addSlab(SteppedSums (&sums)[2][4], u32 mask, const int4 *steps, auto load) {
  uint2 x[2 * AHEAD];
  u32 unread = mask;
  auto refill = [&](int k) {
    if (unread) x[k] = load(__ffs(unread) - 1);
    unread &= unread - 1;
  };
#pragma unroll
  for (int k = 0; k < 2 * AHEAD; k++) refill(k);
#pragma unroll 1
  while (mask) {
#pragma unroll
    for (int k = 0; k < 2 * AHEAD && mask; k++, mask &= mask - 1) {
      const int4 *own = steps + 2 * STEPS * (__ffs(mask) - 1);
#pragma unroll
      for (int i = 0; i < 4; i++) {
        const Stepped entry(x[k], i);
        sums[0][i].add(entry.integer, __ldg(own + entry.step)), sums[1][i].add(entry.integer, __ldg(own + entry.step + STEPS));
      }
      refill(k);
    }
  }
}

__device__ __forceinline__ void addSlab(Limbs (&sums)[2][4], u32 mask, const uint4 *given, const u8 *from, i64 stride) {
  if (!mask) return;  // Nothing would wait for the copy, which could then overtake the next slab's.
  uint4 *limbs = (uint4 *)warpWeights[threadIdx.x / 32];
  __syncwarp();
  for (int i : {0, 32}) __pipeline_memcpy_async(limbs + i + threadIdx.x % 32, given + i + threadIdx.x % 32, 16);
  __pipeline_commit();
#pragma unroll 1
  for (; mask; mask >>= 16, limbs += 16) {
    u32 x[16] = {};
#pragma unroll
    for (int k = 0; k < 16; k++, from += stride)
      if (mask >> k & 1) asm volatile("ld.global.nc.L2::256B.u32 %0, [%1];" : "=r"(x[k]) : "l"(from));
    __pipeline_wait_prior(0), __syncwarp();
#pragma unroll
    for (int k = 0; k < 16; k += 2) {
      if (k % 4 == 0 && u16(mask) >> k == 0) break;
#pragma unroll
      for (int i = 0; i < 8; i++)
        sums[i / 4][i % 4].add(limbs[i / 4 * 32 + k], limbs[i / 4 * 32 + k + 1], __byte_perm(x[k], x[k + 1], i & 2 ? 0x7362 : 0x5140), i & 1);
    }
  }
}

// A thread folds four entries from "first" on. The totals change lanes, so that neighbours write neighbours.
template <class Sums> __device__ __forceinline__ void foldIntegers(const Job &job, u32 first, Fe *to, i64 pitch, int width, bool add) {
  __shared__ Fe totals[2][4 * THREADS];
  auto total = [&](int f, int i) -> Fe & { return totals[f][i ^ i / 8 % 4]; };
  const u32 mine = 4 * threadIdx.x, lane = threadIdx.x % 32;
  auto column = [&](int k) { return int(mine - 3 * lane + k % 4 * 32); };
#pragma unroll
  for (int k = 0; k < 8; k++) total(k / 4, column(k)) = add && column(k) < width ? to[k / 4 * pitch + column(k)] : Fe{};
  __syncwarp();
#pragma unroll 1
  for (int next = 0; next < job.slabCount;) {
    Sums sums[2][4];
#pragma unroll 1
    for (u32 taken = 0; next < job.slabCount && taken <= 256 - 32; next++) {
      const Slab &s = job.slabs[next];
      const u32 mask = __ballot_sync(~0u, s.counts(lane, first + mine - 4 * lane)), at = first + mine, digits = at < s.len ? s.digits : 0;
      const i64 stride = s.stride, digitStride = s.digitStride;
      const u8 *entries = s.entries;
      const SignedWords *weights = job.weights + 64 * next;
      taken += s.rows;
      auto halves = [&](int row) { return digits ? loadFourHalves((const u16 *)entries + row * stride + at) : uint2{}; };
      auto bytes = [&](int row) {
        uint4 x{};
        const u8 *p = entries + at + row * stride;
#pragma unroll
        for (int d = 0; d < 4; d++, p += digitStride)
          if (d < digits) asm volatile("ld.global.nc.L2::256B.u32 %0, [%1];" : "=r"((&x.x)[d]) : "l"(p));
        return x;
      };
      auto ofBytes = [](const uint4 &x, int i) {
        constexpr u32 BIAS = 0x80808080;  // makes four signed digits one unsigned number
        u32 biased = byteOfEach(&x.x, i) ^ BIAS;
        return Whole{__hiloint2double(0x43300000, biased) - (0x1p52 + BIAS), biased - BIAS};
      };
      if constexpr (std::is_same_v<Sums, SteppedSums>) {
        addSlab(sums, mask, job.steps + 64 * STEPS * next, halves);
      } else if constexpr (std::is_same_v<Sums, Limbs>) {
        addSlab(sums, mask, job.limbs + 64 * next, digits ? entries + at : (const u8 *)&noDigits, digits ? stride : 0);
      } else {
        addSlab(sums, mask, weights, bytes, ofBytes);
      }
    }
#pragma unroll
    for (int i = 0; i < 8; i++) total(i % 2, mine + i / 2) += sums[i % 2][i / 2].value();
  }
  __syncwarp();
#pragma unroll
  for (int k = 0; k < 8; k++)
    if (column(k) < width) to[k / 4 * pitch + column(k)] = total(k / 4, column(k));
}

// With sums of the type Acc, a thread takes one column of any rows.
template <class Sums> constexpr bool INTEGERS = !std::is_same_v<Sums, Acc>;
template <class Sums> constexpr int BLOCKS = std::is_same_v<Sums, WordSums> ? 3 : INTEGERS<Sums> ? 4 : 6;

// A block folds "width" coefficients from this column on.
template <class Sums> __device__ __forceinline__ void foldTile(const Job &job, i64 column, Fe *to, i64 pitch, int width, bool add) {
  if constexpr (INTEGERS<Sums>) {
    if (column >= job.tails) return foldIntegers<Sums>(job, column - job.tails, to, pitch, width, add);
  }
#pragma unroll 1
  for (int i = threadIdx.x; i < width; i += THREADS) {
    Acc sums[2];
#pragma unroll 1
    for (int r = 0; r < job.count; r++) {
      Fe x = job.rows[r].coefficient(column + i);
      for (int f = 0; f < 2; f++) sums[f].add(x, job.w[f * job.count + r]);
    }
    for (int f = 0; f < 2; f++) to[f * pitch + i] = sums[f].value() + (add ? to[f * pitch + i] : Fe{});
  }
}

template <class Sums> __global__ void __launch_bounds__(THREADS, BLOCKS<Sums>) foldOwnRuns(const Job job) {
  constexpr i64 TILE = INTEGERS<Sums> ? 4 * THREADS : THREADS;
  i64 column = blockIdx.x * TILE;
  foldTile<Sums>(job, column, job.out + column, job.run, min(TILE, job.run - column), job.add);
}

// A block takes a tile of columns, for one owner or for the card's own total.
template <class Sums> __global__ void __launch_bounds__(THREADS, BLOCKS<Sums>) foldChunk(const Job job, int launch) {
  constexpr int TILE = INTEGERS<Sums> ? 4 * THREADS : THREADS;
  int role = blockIdx.x % (job.cards + 1), left = blockIdx.x / (job.cards + 1) * TILE;
  launch -= role == job.cards;
  i64 column = launch * job.chunk + left;
  int width = min((i64)TILE, job.run - column), owner = (job.id + role) % job.cards;
  if (launch < 0 || width <= 0) return;

  if (role == job.cards) {
    for (int i = threadIdx.x; i < 2 * width; i += THREADS) {
      int f = i >= width, at = i - f * width;
      Fe x[MAX_CARDS] = {}, *to = job.out + f * job.run + column + at, sum = job.add ? *to : Fe{};
#pragma unroll
      for (int k = 0; k < MAX_CARDS; k++)
        if (k < job.cards) x[k] = job.slot(job.id, launch, k)[f * job.chunk + left + at];
      for (Fe y : x) sum += y;
      *to = sum;
    }
    return;
  }

  foldTile<Sums>(job, column + owner * job.run, job.slot(owner, launch, job.id) + left, job.chunk, width, false);
}

// ---- Rows of blocks, whose lines are looked up first. Each digit counts as a row, and the longest come first.

struct DigitRow {
  u32 len, number, digit;
};

// On (32 rows, fold, row).
__global__ void weighDigits(uint4 *limbs, const DigitRow *rows, u32 size, const Fe *w, int count) {
  const DigitRow row = rows[min(32 * blockIdx.x + threadIdx.x % 32, size - 1)];
  Fe weight = w[threadIdx.x / 32 * count + row.number];
  for (u32 d = 0; d < row.digit; d++) weight = times256(weight);
  limbs[64 * blockIdx.x + threadIdx.x] = paired(weight);
}

constexpr int LOOKED_UP = 256, MOST_LINES = 1 << 21;
__device__ uint4 noLine[THREADS / 4];

__global__ void lookUp(i64 *lines, u32 first, u32 places, u32 run, const DigitRow *digits, const Gathering *from, u32 rows) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x, k = i % rows;
  if (i >= places * rows) return;
  const Gathered *block;
  const i8 *line = from[k].find(digits[k].number * run + first + i / rows, block);
  lines[i] = line && digits[k].digit < block->digits ? line + digits[k].digit * block->digitStride - (const i8 *)noLine : 0;
}

// A thread has four columns.
__global__ void __launch_bounds__(THREADS, 4) foldLines(Fe *out, i64 run, u32 width, const i64 *lines, const uint4 *limbs, int rows) {
  __shared__ i64 places[LOOKED_UP];
  for (int k = threadIdx.x; k < LOOKED_UP; k += THREADS) places[k] = k < rows ? lines[blockIdx.x * rows + k] : 0;
  __syncthreads();
  if (4 * threadIdx.x >= width) return;
  Limbs sums[2][4];
#pragma unroll 1
  for (int first = 0; first < rows; first += 8) {
    u32 x[8];
#pragma unroll
    for (int k = 0; k < 8; k++) x[k] = __ldg((const u32 *)((const i8 *)noLine + places[first + k]) + threadIdx.x);
#pragma unroll
    for (int j = 0; j < 8; j++) {
      const int k = j / 2 * 2, at = first / 32 * 64 + j % 2 * 32 + first % 32 + k;
      const uint4 low = __ldg(limbs + at), high = __ldg(limbs + at + 1);
#pragma unroll
      for (int i = 0; i < 4; i++) sums[j % 2][i].add(low, high, __byte_perm(x[k], x[k + 1], i & 2 ? 0x7362 : 0x5140), i & 1);
    }
  }
#pragma unroll
  for (int i = 0; i < 8; i++) out[i / 4 * run + (i64)blockIdx.x * width + 4 * threadIdx.x + i % 4] += sums[i / 4][i % 4].value();
}

Step prepareBlocks(Card &c, const Json &j) {
  Blocks part(c, j["parts"][0]);
  const i64 run = j["n"].num() / c.cards, width = part.width;
  REQUIRE(j["across"].flag() && j["add"].flag() && part.len == run && width <= 4 * THREADS);
  const Step fill = part.fillLines(c);
  std::vector<DigitRow> rows;
  std::vector<Gathering> found;
  for (u32 row = 0; row < part.rows.size(); row++)
    for (u32 d = 0; d < part.rows[row].digits; d++) rows.push_back({u32(part.rows[row].len / width), row, d});
  if (rows.empty()) return [] {};
  std::ranges::stable_sort(rows, std::greater(), &DigitRow::len);
  for (const Gathered *all = c.constant(part.blocks); DigitRow row : rows) found.push_back(part.within(all, row.number * (run / width), (row.number + 1) * (run / width)));
  uint4 *weights = c.scratch<uint4>(2 * roundUp(rows.size(), 32));
  i64 *lines = c.scratch<i64>(std::min<i64>(MOST_LINES, rows.size() * rows[0].len));
  return [=, &c, out = c.at<Fe>(j["out"]), w = c.at<Fe>(j["w"]), table = c.constant(rows), found = c.constant(found), count = part.rows.size()] {
    fill();
    weighDigits<<<ceilDiv(rows.size(), 32), 64, 0, c.stream>>>(weights, table, rows.size(), w, count);
    for (u32 start = 0; start < rows.size(); start += LOOKED_UP)
      for (u32 end = std::min<u32>(start + LOOKED_UP, rows.size()), done = 0; end > start; done = rows[--end].len)
        for (u32 some = end - start, places; (places = std::min(rows[end - 1].len - done, MOST_LINES / some)); done += places) {
          lookUp<<<ceilDiv(places * some, THREADS), THREADS, 0, c.stream>>>(lines, done, places, run / width, table + start, found + start, some);
          foldLines<<<places, THREADS, 0, c.stream>>>(out + done * width, run, width, lines, weights + 2 * start, some);
        }
  };
}

// None unless all parts are integers that can be read four at a time, and all or none are wide.
std::vector<Slab> cutIntoSlabs(Card &c, const Json &parts, int digits) {
  std::vector<Slab> slabs;
  for (u32 first = 0; const Json &part : parts) {
    const View v = c.view(part);
    const Buffer &b = *v.b;
    const u32 rows = part["rows"].num(), len = part["len"].num();
    const i64 stride = part["stride"].num();
    if (len && (b.kind != Buffer::Int || (v.o | v.c | b.n | stride | len) % 4 || (slabs.size() && slabs[0].bf16.is != b.bf16.is))) return {};
    auto add = [&](int digit, Bf16 piece, int shift) {
      const Fe scale = power(shift < 0 ? inverse(Fe{2}) : Fe{2}, std::abs(shift));
      for (u32 row = 0; len && row < rows; row += 32)
        slabs.push_back({(u8 *)v.p + (digit * b.n + row * stride) * b.entryBytes(), v.o + v.c * c.id + row * stride, stride, b.n, first + row,
                         std::min(32u, rows - row), len, u32(b.digits - digit), scale, piece, c.slot<Live>(&b)});
    };
    if (b.bf16.is) add(0, b.bf16, Bf16::POWER - 134);
    else
      for (int digit = 0; digit < b.digits; digit += digits) add(digit, b.bf16, 8 * digit);
    first += rows;
  }
  return slabs;
}

}  // namespace

INSTRUCTION(foldrows) {
  REQUIRE(j["out"]["o"].num() + 2 * (j["n"].num() / c.cards) <= c.buffer(j["out"]).n);
  if (j["parts"].size() == 1 && j["parts"][0].has("blocks")) return prepareBlocks(c, j);
  std::vector<Row> rows = parseRows(c, j);
  i64 excess = 0;  // over two digits an entry. Up to there the digits are taken singly.
  for (const Row &row : rows) excess += row.len * (row.digits - 2);
  const bool singly = excess <= 0 && std::ranges::none_of(rows, [](const Row &row) { return bool(row.bf16); });
  std::vector<Slab> slabs = cutIntoSlabs(c, j["parts"], singly ? 1 : 4);
  Job job{c.constant(rows), c.at<Fe>(j["w"]), c.at<Fe>(j["out"]), c.constant(slabs), c.scratch<SignedWords>(64 * slabs.size())};
  job.steps = c.scratch<int4>(64 * STEPS * slabs.size()), job.limbs = c.scratch<uint4>(64 * slabs.size());
  job.count = rows.size(), job.slabCount = slabs.size(), job.id = c.id, job.cards = c.cards, job.add = j["add"].flag();
  job.tails = j["tails"].num(), job.run = j["n"].num() / c.cards, job.chunk = std::min(roundUp(job.run, 4 * THREADS), CHUNK);
  const bool integers = job.slabCount && (job.tails | job.run) % 4 == 0, across = j["across"].flag();
  const int tile = integers ? 4 * THREADS : THREADS, launches = across ? 0 : ceilDiv(job.run, job.chunk);
  job.inbox = c.peers(c.scratch<Fe>(std::min(launches, 2) * c.cards * 2 * job.chunk));

  const bool wide = integers && slabs[0].bf16.is;
  const auto ownRuns = !integers ? foldOwnRuns<Acc> : wide ? foldOwnRuns<SteppedSums> : singly ? foldOwnRuns<Limbs> : foldOwnRuns<WordSums>;
  const auto chunk = !integers ? foldChunk<Acc> : wide ? foldChunk<SteppedSums> : singly ? foldChunk<Limbs> : foldChunk<WordSums>;
  return [=, &c] {
    if (integers) weighSlabs<<<job.slabCount, 64, 0, c.stream>>>(job);
    if (across) return ownRuns<<<ceilDiv(job.run, tile), THREADS, 0, c.stream>>>(job);
    for (int launch = 0; launch <= launches; launch++) {
      c.barrier();
      chunk<<<job.chunk / tile * (c.cards + 1), THREADS, 0, c.stream>>>(job, launch);
    }
  };
}
