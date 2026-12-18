// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The link's calls in the total program (CALLS.md), plainly. A look is a u32 here, in the order of the entries.
//
#include "total.h"

#include "sum.cuh"

namespace far {
namespace {

constexpr int BITS = 19, PLANES = 112, TOP_BITS = 258, QUARTERS = 66, ROW_RANKS = 272, KEY_RANKS = 264, EXACT = 277;

// A warp lays a run of 32 entries.
struct Runs {
  u32 *words, width, abreast;

  DEVICE void lay(u64 run, auto bit) const {
    const u32 rows = roundUp(abreast * width, 4), own = run % abreast, end = own + 1 == abreast ? rows - own * width : width;
    for (u32 first = 0; first < end; first += 32) {
      u32 word = 0;
      for (u32 i = first; i < min(first + 32, width); i++)
        if (const u32 all = __ballot_sync(~0u, bit(i)); i % 32 == threadIdx.x % 32) word = all;
      if (first + threadIdx.x % 32 < end) words[run / abreast * rows + own * width + first + threadIdx.x % 32] = word;
    }
  }
  DEVICE u32 number(u64 run) const {
    u32 x = 0;
    for (u32 i = 0; i < width; i++) x |= (words[run / abreast * roundUp(abreast * width, 4) + run % abreast * width + i] >> threadIdx.x % 32 & 1) << i;
    return x;
  }
};

DEVICE void putDigits(u8 *to, u64 n, int x) { to[0] = x, to[n] = x + 128 >> 8; }

__global__ void reachKernel(const u32 *tops, u32 heads, u32 sources, const u16 *hot, const u16 *far, const Runs rows, u32 *copies) {
  const u32 *top = tops + ((blockIdx.x / heads * 32ull + threadIdx.x) * heads + blockIdx.x % heads) * 9;
  rows.lay(blockIdx.x, [&](u32 i) { return top[i / 32] >> i % 32 & 1; });
  const u32 width = roundUp(2 * sources, 4);
  for (u32 i = threadIdx.x; blockIdx.x < heads && i < width; i += 32)
    copies[blockIdx.x * width + i] = i < 2 * sources && (i % 2 ? far[0] : hot[blockIdx.x * sources + i / 2]) & 0x7fff ? ~0u : 0;
}

__global__ void codesKernel(const u16 *in, const u32 *carries, const Runs bits, u8 *mantissa, u8 *power, u64 n) {
  const u64 i = blockIdx.x * 128ull + threadIdx.x;
  const u32 x = in[i], exponent = x >> 7 & 255, up = exponent ? 0 : __clz(x & 127) - 24, isZero = !(x & 0x7fff);
  const u32 size = isZero ? 0 : (x & 127) << up | 128, sign = !isZero & x >> 15, rank = isZero ? 0 : exponent ? exponent + 7 : 8 - up;
  const u32 p = exponent ? rank - 4 * ((exponent - 1) / 4 - (carries[i / 32] >> i % 32 & 1)) : rank;
  const u32 code = size % 128 | sign << 7 | p << 8 | rank / 4 << 12;
  bits.lay(i / 32, [&](u32 bit) { return code >> bit & 1; });
  if (mantissa) putDigits(mantissa + i, n, sign ? -size : size);
  if (power) putDigits(power + i, n, 1 << p >> 1);
}

__global__ void layKernel(const Runs bits, const Runs table, u32 *looks) {
  const u64 i = blockIdx.x * 128ull + threadIdx.x;
  const u32 code = bits.number(i / 32), p = code >> 8 & 15, high = p ? 1 + (code >> 4 & 15) : 0;
  if (looks) looks[i] = code % 256 | (code >> 12 << 2 | p % 4) << 8;
  if (!table.words) return;
  table.lay(i / 32, [&](u32 plane) {
    return plane < 16 ? high == plane + 1 : plane < 31 ? code % 16 == plane - 15 : plane < 35 ? code >> 7 & code >> plane - 31 & 1 : plane < 47 ? p == plane - 34 : code >> 12 == plane - 46;
  });
}

// ---- Histograms. A block takes a vector.

struct Counting {
  Frame f;
  const u32 *looks[8];
  u32 inPass, width, live, ranks;
  const u32 *picks;  // null for keys
  const Fe *onHead, *onStrip, *fine, *coarse;
  Requests layout;
  u32 firstSlot;
  Fe *out;
  unsigned long long *limbs;  // three sums for each entry of the live sources

  DEVICE void add(u64 entry, Fe x) const {
    atomicAdd(limbs + 3 * entry, x.lo % (1ull << 43)), atomicAdd(limbs + 3 * entry + 1, u64(wide(x) >> 43) % (1ull << 43)), atomicAdd(limbs + 3 * entry + 2, x.hi >> 22);
  }
};

__global__ void countKernel(const Counting job) {
  const u32 token = blockIdx.x / job.live, vector = blockIdx.x % job.live, source = job.picks ? job.picks[vector] : vector, length = job.f.length;
  const u32 look = job.looks[token / job.inPass][(u64(token % job.inPass) * job.width + vector) * 128 + threadIdx.x], rank = look >> 8, strip = token / length;
  const u32 positions = job.f.strips * length;
  if (source >= job.f.liveSources || !rank) return;
  const u64 out = (u64(strip * job.f.liveSources + source) * 128 + threadIdx.x) * job.ranks * 128 + mantissaOf(look);
  Fe w = signOf(look) ? -Fe(1) : Fe(1);
  if (!job.picks) return job.add(out + rank * 128, w * job.fine[token % length]);
  if (!job.layout.alive(job.firstSlot + token / positions, token % positions, positions)) return;
  w *= job.onHead[vector] * job.onStrip[strip];
  job.add(out + (rank + 7) * 128, w * job.fine[token % length]);
  for (u32 l = 0; l <= min(rank / 4, 64u); l++) job.add(out + (rank - 4 * l) * 128, w * job.coarse[l * length + token % length]);
}

__global__ void joinKernel(const Counting job) {
  const u64 i = blockIdx.x * 128ull + threadIdx.x, each = 128 * 128 * job.ranks, source = i / each % job.f.sources;
  const unsigned long long *x = job.limbs + 3 * ((i / each / job.f.sources * job.f.liveSources + source) * each + i % each);
  const u128 high = source < job.f.liveSources ? (u128)x[2] << 22 : 0;
  job.out[i] = source < job.f.liveSources ? reduceShort(high << 64, high >> 64) + reduceShort(x[0] + ((u128)x[1] << 43), 0) : Fe(0);
}

// An entry takes up to 2^21 numbers.
Step counting(Card &c, const Json &b, const Passes &passes, Counting job) {
  const u64 strips = job.f.slots * job.f.strips, bytes = 24 * strips * job.f.liveSources * 128 * 128 * job.ranks;
  std::copy_n(passes.looks, 8, job.looks), job.inPass = 8 * passes.tiles, job.layout = {c, b}, job.firstSlot = c.id * job.f.slots;
  job.limbs = (unsigned long long *)c.scratchApart(bytes + 24);
  REQUIRE(job.f.length * job.width <= 1 << 20);
  return [=, &c] {
    CUDA(cudaMemsetAsync(job.limbs, 0, bytes, c.stream));
    if (job.picks) checkPicks<<<1, job.width, 0, c.stream>>>(job.picks, job.f.liveSources, c.fault);
    if (job.live) countKernel<<<job.f.tokens() * job.live, 128, 0, c.stream>>>(job);
    joinKernel<<<strips * job.f.sources * 128 * job.ranks, 128, 0, c.stream>>>(job);
  };
}

// Each strip adds up those that it sees. Strips count on from card to card.
__global__ void seenKernel(const Peers<Fe> K, const Fe *onStrip, const u32 *far, const Frame f, const Requests layout, u32 card, u32 cards, u64 size, Fe *out) {
  const u64 i = blockIdx.x * 256ull + threadIdx.x;
  const u32 strips = f.slots * f.strips, own = card * strips + blockIdx.y, slot = own / f.strips;
  Acc sum;
  for (u32 s = 0; s < cards * strips; s++) {
    const u32 other = s / f.strips;
    const bool before = *far & 1 && layout.request(other) == layout.request(slot) && layout.chunks[other] < layout.chunks[slot];
    if (other == slot ? s <= own : before) sum.add(onStrip[s], K.p[s / strips][s % strips * size + i]);
  }
  out[blockIdx.y * size + i] = sum.value();
}

// exact[a] is the sum of M' 2^(a + b - EXACT) W[b][M'] over the ranks b whose products with rank a aren't rounded.
__global__ void __launch_bounds__(ROW_RANKS) exactKernel(const Fe *W, Fe *exact) {
  __shared__ Fe sizes[KEY_RANKS];
  if (threadIdx.x < KEY_RANKS) {
    WordAcc sum;
    for (u32 m = 0; m < 128; m++) sum.add(W[(blockIdx.x * u64(KEY_RANKS) + threadIdx.x) * 128 + m], 128 + m);
    sizes[threadIdx.x] = sum.value();
  }
  __syncthreads();
  Fe sum(0);
  for (int b = KEY_RANKS; b-- > EXACT - int(threadIdx.x);) sum = sum + sum + sizes[b];
  exact[blockIdx.x * ROW_RANKS + threadIdx.x] = sum;
}

// A block takes one rank of a live vector, and a thread a mantissa.
__global__ void __launch_bounds__(128) tableKernel(const Fe *W, const Fe *exact, const Frame f, Fe *out) {
  __shared__ Fe row[128];
  const int a = blockIdx.x % ROW_RANKS;
  const u32 number = blockIdx.x / ROW_RANKS, vector = number / (f.liveSources * 128) * f.sources * 128 + number % (f.liveSources * 128), size = 128 + threadIdx.x;
  WordAcc sum;
  sum.add(exact[vector * ROW_RANKS + a], size);
  for (int b = max(EXACT - 16 - a, 0); b < min(EXACT - a, KEY_RANKS); b++) {
    __syncthreads(), row[threadIdx.x] = W[(u64(vector) * KEY_RANKS + b) * 128 + threadIdx.x], __syncthreads();
#pragma unroll 8
    for (u32 m = 0; m < 128; m++) sum.add(row[m], (size * (128 + m) >> EXACT - a - b - 1) + 1 >> 1);
  }
  out[(u64(vector) * ROW_RANKS + a) * 128 + threadIdx.x] = sum.value();
}

// ---- Looks

struct Reader {
  enum Part { HIGH, LOW, MANTISSA, RANK, ABOVE, BELOW, STEPPED } part;
  const u32 *looks;
  u32 row, length;
  const Fe *high, *low, *up, *down, *above, *below, *stepped, *fine, *coarse;

  DEVICE Fe at(u32 rank) const { return up[rank / 4] * down[rank % 4]; }
  DEVICE Fe operator()(u64 i) const {
    const u32 look = looks[i], rank = look >> 8, place = i / row % length;
    if (part == ABOVE) return above[rank / 4];
    if (part == BELOW) return below[rank % 4];
    if (part == STEPPED) return stepped[place * QUARTERS + rank / 4];
    if (part == LOW) return low[look % 16];
    if (part != RANK) return !rank ? Fe(0) : (part == HIGH ? high[look >> 4 & 7] : high[look >> 4 & 7] * low[look % 16]) * (signOf(look) ? -Fe(1) : Fe(1));
    if (!fine) return at(rank);
    Acc sum;
    sum.add(fine[place], at(rank + 7));
    for (u32 l = 0; l <= min(rank / 4, 64u); l++) sum.add(coarse[l * length + place], at(rank - 4 * l));
    return sum.value();
  }
};

__global__ void lookKernel(const Reader reader, Fe *out) { out[blockIdx.x * 128ull + threadIdx.x] = reader(blockIdx.x * 128ull + threadIdx.x); }

__global__ void tallyKernel(const u32 *looks, u32 row, const Fe *onChunk, const Fe *onLane, Fe *out) {
  __shared__ Fe sums[QUARTERS];
  if (threadIdx.x < QUARTERS) sums[threadIdx.x] = Fe(0);
  __syncthreads();
  for (u32 i = threadIdx.x; i < row; i += 128) tasks::scatter(sums + (looks[u64(blockIdx.x) * row + i] >> 10), onChunk[i / 32] * onLane[i % 32]);
  __syncthreads();
  if (threadIdx.x < QUARTERS) out[u64(blockIdx.x) * QUARTERS + threadIdx.x] = sums[threadIdx.x];
}

u32 widthOf(Card &c, const Json &args) { return c.config()[args["side"].text == "k" ? "sources" : "heads"].num(); }
template <class T> T *atOrNull(Card &c, const Json &bufs, const char *role) { return bufs.has(role) ? c.at<T>(bufs[role]) : nullptr; }

}  // namespace

Step totalReach(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const u32 heads = c.config()["heads"].num(), runs = c.buffer(b["tops"]).n / 9 / 32;
  return [=, &c, tops = c.at<u32>(b["tops"]), sources = c.config()["sources"].num(), hot = c.at<u16>(b["sources"]), far = c.at<u16>(b["far"]),
          rows = Runs{c.at<u32>(b["rows"]), TOP_BITS, u32(j["args"]["abreast"]["rows"].num())}, copies = c.at<u32>(b["copies"])] {
    reachKernel<<<runs, 32, 0, c.stream>>>(tops, heads, sources, hot, far, rows, copies);
  };
}

Step totalCodes(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  return [&c, n = c.buffer(b["in"]).n, in = c.at<u16>(b["in"]), carries = c.at<u32>(b["carries"]), bits = Runs{c.at<u32>(b["bits"]), BITS, u32(j["args"]["abreast"].num())},
          mantissa = atOrNull<u8>(c, b, "mantissa"), power = atOrNull<u8>(c, b, "power")] { codesKernel<<<n / 128, 128, 0, c.stream>>>(in, carries, bits, mantissa, power, n); };
}

Step totalLay(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const u32 abreast = j["args"]["abreast"].num(), blocks = c.buffer(b["bits"]).n / roundUp(abreast * BITS, 4) * abreast / 4;
  return [=, &c, bits = Runs{c.at<u32>(b["bits"]), BITS, abreast}, table = Runs{atOrNull<u32>(c, b, "table"), PLANES, abreast}, looks = atOrNull<u32>(c, b, "looks")] {
    layKernel<<<blocks, 128, 0, c.stream>>>(bits, table, looks);
  };
}

Step totalRows(Card &c, const Json &b, const Frame &f, const Passes &looks) {
  const u32 heads = f.heads;
  c.attached<Idle>(b["out"]) = {f.liveSources, f.sources, 128 * 128 * ROW_RANKS};
  return counting(c, b, looks, {f, {}, 0, heads, liveVectors(c, b["looks"], heads), ROW_RANKS, c.at<u32>(b["picks"]), c.at<Fe>(b["on_head"]),
                         c.at<Fe>(b["on_strip"]) + c.id * f.slots * f.strips, c.at<Fe>(b["fine"]), c.at<Fe>(b["coarse"]), {}, 0, c.at<Fe>(b["out"])});
}

Step totalKeys(Card &c, const Json &b, const Frame &f, const Passes &looks) {
  c.attached<Idle>(b["out"]) = {f.liveSources, f.sources, 128 * 128 * ROW_RANKS};
  const u32 strips = f.slots * f.strips, vectors = strips * f.sources * 128;
  const u64 size = f.sources * 128 * 128 * KEY_RANKS;
  Fe *K = c.at<Fe>(b["K"]), *W = (Fe *)c.scratchApart(sizeof(Fe) * strips * size), *exact = c.scratch<Fe>(vectors * ROW_RANKS);
  const Step count = counting(c, b, looks, {f, {}, 0, f.sources, f.liveSources, KEY_RANKS, nullptr, nullptr, nullptr, c.at<Fe>(b["on_key"]), nullptr, {}, 0, K});
  return [=, &c, onStrip = c.at<Fe>(b["on_strip"]), far = c.at<u32>(b["copies"]) + 1, out = c.at<Fe>(b["out"]), layout = Requests(c, b)] {
    count(), c.barrier();
    seenKernel<<<dim3(size / 256, strips), 256, 0, c.stream>>>(c.peers(K), onStrip, far, f, layout, c.id, c.cards, size, W), c.barrier();
    exactKernel<<<vectors, ROW_RANKS, 0, c.stream>>>(W, exact);
    CUDA(cudaMemsetAsync(out, 0, sizeof(Fe) * vectors * 128 * ROW_RANKS, c.stream));
    if (f.liveSources) tableKernel<<<strips * f.liveSources * 128 * ROW_RANKS, 128, 0, c.stream>>>(W, exact, f, out);
  };
}

Step totalLook(Card &c, const Json &args, const Json &bufs, const Json &looks, Fe *out, i64 n) {
  static const std::string_view names[] = {"high", "low", "mantissa", "rank", "above", "below", "stepped"};
  auto at = [&](const char *role) { return atOrNull<Fe>(c, bufs, role); };
  Reader reader{Reader::Part(std::ranges::find(names, args["part"].text) - names), c.at<u32>(looks), 128 * widthOf(c, args), 1,
                at("high"), at("low"), at("up"), at("down"), at("above"), at("below"), at("stepped"), at("fine"), at("coarse")};
  for (const char *role : {"fine", "stepped"})
    if (bufs.has(role)) reader.length = c.buffer(bufs[role]).n / (*role == 's' ? QUARTERS : 1);
  return [=, &c] { lookKernel<<<n / 128, 128, 0, c.stream>>>(reader, out); };
}

CALL(far_tally) {
  const Json &b = j["bufs"];
  const u32 row = 128 * widthOf(c, j["args"]);
  return [=, &c, tokens = c.buffer(b["out"]).n / QUARTERS, looks = c.at<u32>(b["looks"]), onChunk = c.at<Fe>(b["on_chunk"]), onLane = c.at<Fe>(b["on_lane"]), out = c.at<Fe>(b["out"])] {
    tallyKernel<<<tokens, 128, 0, c.stream>>>(looks, row, onChunk, onLane, out);
  };
}

}  // namespace far
