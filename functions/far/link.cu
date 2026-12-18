// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls far_rows and far_keys (CALLS.md).
//
#include "link.cuh"

#include "sum.cuh"
#include "sum.h"
#include "total.h"

namespace far {
namespace {

Frame frameOf(Card &c, const Json &positions, u32 liveSources) {
  auto number = [&](const char *key) { return u32(c.config()[key].num()); };
  const u32 length = c.buffer(positions).n;
  REQUIRE(number("positions") % length == 0 && length % 8 == 0 && length <= 2 * MOST_ROWS && number("heads") <= 128);
  return {number("slots"), number("positions") / length, length, number("heads"), number("sources"), liveSources};
}

Passes passesOf(Card &c, const Json &bufs) {
  Passes all{{c.at<u32>(bufs["looks"])}};
  int count = 1;
  for (; count < 8 && bufs.has("looks" + std::to_string(count)); count++) all.looks[count] = c.at<u32>(bufs["looks" + std::to_string(count)]);
  return all.tiles = c.config()["slots"].num() * c.config()["positions"].num() / 8 / count, all;
}

// Zeros for idle sources, unless all readers skip them.
Step idleZeros(Card &c, const Frame &f, const Json &buffer) {
  const size_t pitch = sizeof(Fe) * 128 * BINS;
  c.attached<Idle>(buffer) = {f.liveSources, f.sources, 128 * BINS};
  return [=, &c, from = (char *)c.at<Fe>(buffer) + f.liveSources * pitch, &idle = c.attached<Idle>(buffer)] {
    if (f.liveSources < f.sources && !idle.skipped) CUDA(cudaMemset2DAsync(from, f.sources * pitch, 0, (f.sources - f.liveSources) * pitch, f.slots * f.strips, c.stream));
  };
}

// Folds each strip's histograms over sources and coordinates, so many rows at a time. A second launch adds up the parts.
__global__ void __launch_bounds__(128) foldKernel(const Fe *in, const Fe *weights, u32 rows, u64 pitch, Fe *out) {
  const Fe *from = in + blockIdx.z * pitch + (u64)blockIdx.y * rows * BINS + blockIdx.x * 128 + threadIdx.x;
  Acc sum;
#pragma unroll 8
  for (u32 i = 0; i < rows; i++) sum.add(from[i * BINS], weights ? weights[blockIdx.y * rows + i] : Fe(1));
  out[(blockIdx.z * gridDim.y + blockIdx.y) * BINS + blockIdx.x * 128 + threadIdx.x] = sum.value();
}

}  // namespace

SUM_PATH(histograms) {
  if (s.in.size() != 2 || s.add || s.scale != Fe(1) || s.dims.size() != 3 || s.dims[2] != BINS || s.in[0].l || s.in[0].form) return {};
  Idle &idle = c.attached<Idle>(*s.in[1].b);
  const i64 rows = idle.sources * 128;
  if (!idle.sources || s.dims[1] != rows || volume(s.dims) != s.in[1].b->n || s.in[0].b->kind != Buffer::Field) return {};
  if (s.in[1].s != Dims{rows * BINS, BINS, 1} || s.out.s != Dims{BINS, 0, 1} || s.in[0].stride(0) || s.in[0].stride(1) != 1 || s.in[0].stride(2) || s.out.l) return {};
  idle.skipped = true;
  const u32 parts = 2 * idle.live, strips = s.dims[0];
  return [=, &c, in = (const Fe *)s.in[1].p, weights = (const Fe *)s.in[0].p, out = (Fe *)s.out.p, room = c.scratch<Fe>(strips * parts * BINS)] {
    if (parts) foldKernel<<<dim3(RANKS, parts, strips), 128, 0, c.stream>>>(in, weights, 64, rows * BINS, room);
    foldKernel<<<dim3(RANKS, 1, strips), 128, 0, c.stream>>>(room, nullptr, parts, parts * BINS, out);
  };
}

CALL(far_rows) {
  const Json &b = j["bufs"];
  std::string keys = b["looks"].str();
  if (const size_t at = keys.rfind("q_codes"); at != keys.npos) keys[at] = 'k';
  Rows job{frameOf(c, b["fine"], liveVectors(c, {Json::String, "", keys}, c.config()["sources"].num())), passesOf(c, b), c.at<u32>(b["picks"])};
  const Frame &f = job.frame;
  if (isTotal(c)) return totalRows(c, b, f, job.looks);
  job.onStrip = c.at<Fe>(b["on_strip"]) + c.id * f.slots * f.strips, job.onHead = c.at<Fe>(b["on_head"]);
  job.coarse = c.at<Fe>(b["coarse"]), job.fine = c.at<Fe>(b["fine"]), job.out = c.at<Fe>(b["out"]), job.weights = c.scratch<uint4>(2ll * f.tokens() * f.heads);
  job.layout = {c, b}, job.firstSlot = c.id * f.slots;
  CUDA(cudaFuncSetAttribute(rowsKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Bins)));
  return [=, &c, zeros = idleZeros(c, f, b["out"])] {
    zeros();
    if (!f.liveSources) return;
    checkPicks<<<1, f.heads, 0, c.stream>>>(job.picks, f.liveSources, c.fault);
    rowWeightsKernel<<<ceilDiv(f.tokens() * f.heads, 256), 256, 0, c.stream>>>(job);
    rowsKernel<<<c.sms, 32 * WARPS, sizeof(Bins), c.stream>>>(job);
  };
}

CALL(far_keys) {
  const Json &b = j["bufs"];
  Keys job{frameOf(c, b["on_key"], liveVectors(c, b["looks"], c.config()["sources"].num())), passesOf(c, b), c.at<u32>(b["copies"]) + 1};
  const Frame &f = job.frame;
  if (isTotal(c)) return totalKeys(c, b, f, job.looks);
  const u64 vectors = f.slots * f.strips * f.liveSources * 128, ofSlot = f.liveSources * 128 * BINS;
  std::vector<Fe> powers{Fe(1)};
  while (powers.size() < 2 * RANKS) powers.push_back(powers.back() + powers.back());
  job.onStrip = c.at<Fe>(b["on_strip"]) + c.id * f.slots * f.strips, job.onKey = c.at<Fe>(b["on_key"]), job.powers = c.constant(powers);
  job.weights = c.scratch<uint4>(2 * f.tokens()), job.out = c.at<Fe>(b["K"]), job.halves = c.scratch<Fe>(vectors * 2 * RANKS), job.exact = c.scratch<Fe>(vectors * 32);
  job.digits = (u32 *)c.scratchApart(vectors * DIGITS * BINS);

  const Chunks chunks(c);
  const u32 parts = std::ranges::max(chunks.parts) + 1;
  std::vector<u32> order(chunks.parts.size()), lastParts;
  std::vector<Chain> chains;
  for (u32 s = 0; s < order.size(); s++) order[chunks.requests[s] * parts + chunks.parts[s]] = s;
  for (u32 s = 0; s < f.slots; s++) lastParts.push_back(chunks.parts[c.id * f.slots + s] + 1 == parts);
  for (u32 first = 0; first < order.size(); first += parts) {
    u32 holders = 0;
    for (u32 k = first; k < first + parts; k++) holders |= 1 << order[k] / f.slots;
    const u64 share = ceilDiv(ofSlot, std::popcount(holders)), from = share * std::popcount(holders % (1 << c.id));
    if (holders >> c.id & 1) chains.push_back({first, parts, u32(from), u32(std::min(from + share, ofSlot))});
  }
  if (parts > 1) job.before = c.scratch<Fe>(f.slots * ofSlot), job.lastParts = c.constant(lastParts);

  static const std::vector<i8> lines = tableLines();
  const TableEnd end{f.liveSources, f.sources, job.exact, c.at<Fe>(b["out"])};
  CUDA(cudaFuncSetAttribute(keysKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Bins)));
  return [=, &c, zeros = std::array{idleZeros(c, f, b["K"]), idleZeros(c, f, b["out"])}, table = c.constant(lines), count = chains.size(),
          chains = c.constant(chains), order = c.constant(order), barrier = chunks.barrier(c), layout = Requests(c, b)] {
    const u32 blocks = f.slots * f.liveSources * 64;
    zeros[0](), zeros[1]();
    if (!blocks) return;
    keyWeightsKernel<<<ceilDiv(f.tokens(), 256), 256, 0, c.stream>>>(job);
    if (job.before) {
      Keys summing = job;
      summing.summing = true;
      keysKernel<<<blocks, 32 * WARPS, sizeof(Bins), c.stream>>>(summing), barrier();
      beforeKernel<<<dim3(ceilDiv(4 * c.sms, count), count), 256, 0, c.stream>>>(c.peers(job.before), job.far, chains, order, f.slots, ofSlot, layout), barrier();
    }
    keysKernel<<<blocks, 32 * WARPS, sizeof(Bins), c.stream>>>(job), exactKernel<<<vectors / 8, 256, 0, c.stream>>>(job);
    Squares<TableEnd>::run(c, end, vectors * DIGITS / SIDE * PAIRS, table, 2 * PAIRS * SIDE, (const i8 *)job.digits, vectors * DIGITS, BINS);
  };
}

}  // namespace far
