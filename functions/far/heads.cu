// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call far_heads: from the tokens' cards to those of the heads. Dead heads' q and unused seats of k aren't written.
//
#include "../transpose.cuh"

namespace far {
namespace {

constexpr int HEAD = 128, CODE_BITS = 20, ROW_BITS = 128, NO_SOURCE = 1 << 16;

struct Runs {
  const u32 *words;
  u32 abreast, width;

  DEVICE u32 plane(u32 run, u32 i) const { return words[i64(run / abreast) * roundUp(abreast * width, 4) + run % abreast * width + i]; }
};

struct Job {
  Runs q, k, rows;
  const u32 *copies;
  Peers<uint4> qOut, kOut;
  Peers<u32> tops;
  u32 *picks, *far;
  int *seatOf;  // by card and source: its place among the card's own, or -1; then whether each head is live
  u32 cards, id, heads, sources, tokens;  // the last on one card
  bool total;
};

__global__ void seatSources(const Job job) {
  const u32 card = threadIdx.x, R = roundUp(2 * job.sources, 4);
  int *seats = job.seatOf + card * job.sources, count = 0;
  for (u32 s = 0; s < job.sources; s++) seats[s] = -1;
  for (u32 head = card; head < job.heads; head += job.cards) {
    u32 source = 0;
    while (source < job.sources && !(job.copies[head * R + 2 * source] & 1)) source++;
    const bool live = job.seatOf[job.cards * job.sources + head] = source < job.sources;
    if (live && seats[source] < 0) seats[source] = count++;
    if (card == job.id) job.picks[head / job.cards] = live ? seats[source] : NO_SOURCE;
  }
  if (card == 0) *job.far = job.copies[1] & 1;
}

// A block takes 32 tokens of one head or source.
__global__ void __launch_bounds__(128) send(const Job job) {
  __shared__ uint4 staged[32 * HEAD / 8];
  const bool isQ = blockIdx.y < job.heads;
  const u32 own = isQ ? blockIdx.y : blockIdx.y - job.heads, count = isQ ? job.heads : job.sources, lane = threadIdx.x % 32;
  const i64 all = i64(job.cards) * job.tokens, first = i64(job.id) * job.tokens + 32 * blockIdx.x;
  for (u32 word = threadIdx.x / 32; isQ && job.total && word < 9; word += 4)
    job.tops.p[own % job.cards][(own / job.cards * all + first + lane) * 9 + word] = turnBits(32 * word + lane < job.rows.width ? job.rows.plane(blockIdx.x * count + own, 32 * word + lane) : 0);
  if (isQ && !job.total && threadIdx.x < 32) {
    const u32 n = 7, x = turnBits(lane < 2 * n ? job.rows.plane(blockIdx.x * count + own, lane) : 0);
    job.tops.p[own % job.cards][own / job.cards * all + first + lane] = x % (1 << n) - (x >> n) + (1 << 16);
  }
  bool wanted = isQ && job.seatOf[job.cards * job.sources + own];
  for (u32 card = 0; !isQ && card < job.cards; card++) wanted |= job.seatOf[card * job.sources + own] >= 0;
  if (!wanted) return;

  const Runs &codes = isQ ? job.q : job.k;
#pragma unroll 4
  for (u32 run = threadIdx.x / 32; run < HEAD; run += 4) {
    const u32 x = turnBits(lane < codes.width ? codes.plane(4 * ((32 * blockIdx.x + run / 4) * count + own) + run % 4, lane) : 0);
    ((u16 *)staged)[32 * run + lane] = x >> 19 ? (x & 128) << 8 | ((x >> 11 & 63) + 127 - (isQ ? 14 : 28)) << 7 | (x & 127) : 0;
    if (const u32 rank = x >> 12 << 2 | x >> 8 & 3; job.total) ((u16 *)staged)[32 * run + lane] = (x & 128) << 8 | (rank > 7 ? rank - 7 << 7 | x & 127 : (x & 127 | 128) >> 8 - rank);
  }
  __syncthreads();
  for (u32 card = 0; card < job.cards; card++) {
    const int seat = isQ ? card == own % job.cards ? int(own / job.cards) : -1 : job.seatOf[card * job.sources + own];
    if (seat < 0) continue;
    uint4 *out = (isQ ? job.qOut : job.kOut).p[card] + (seat * all + first) * (HEAD / 8);
    for (u32 i = threadIdx.x; i < 32 * HEAD / 8; i += 128) out[i] = staged[i];
  }
}

}  // namespace

CALL(far_heads) {
  const Json &b = j["bufs"], &abreast = j["args"]["abreast"];
  auto runs = [&](const char *role, const char *key, u32 width) { return Runs{c.at<u32>(b[role]), (u32)abreast[key].num(), width}; };
  Job job{runs("q_bits", "q", CODE_BITS), runs("k_bits", "k", CODE_BITS), runs("rows", "rows", ROW_BITS), c.at<u32>(b["copies"])};
  if ((job.total = c.config()["total"].flag())) job.q.width = job.k.width = 19, job.rows.width = 258;
  job.qOut = c.peers(c.at<uint4>(b["q"])), job.kOut = c.peers(c.at<uint4>(b["k"])), job.tops = c.peers(c.at<u32>(b["tops"]));
  job.picks = c.at<u32>(b["picks"]), job.far = c.at<u32>(b["far"]);
  job.cards = c.cards, job.id = c.id, job.heads = c.config()["heads"].num(), job.sources = c.config()["sources"].num();
  job.tokens = c.config()["slots"].num() * c.config()["positions"].num();
  job.seatOf = c.scratch<int>(job.cards * job.sources + job.heads);
  REQUIRE(job.heads % job.cards == 0 && c.buffer(b["q"]).n == 2ll * HEAD * job.heads * job.tokens && c.buffer(b["k"]).n == c.buffer(b["q"]).n);
  return [=, &c] {
    seatSources<<<1, job.cards, 0, c.stream>>>(job);
    c.barrier();
    send<<<dim3(job.tokens / 32, job.heads + job.sources), 128, 0, c.stream>>>(job);
    c.barrier();
  };
}

}  // namespace far
