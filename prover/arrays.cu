// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions copy, index, eq and bitweights (MACHINE.md section 3), and coins, coinbits and random (section 4).
// Also spell and tobits (section 14), and clear (section 12).
#include "arrays.cuh"
#include "binary.h"

#include "padding.h"
#include "sum.h"
#ifdef CHAIN
#include "chain/units.h"
#endif

using namespace tasks;

namespace {

// A shared output may take different entries from each card.
bool goesToAll(const View &out) { return !out.b->each && out.dependsOnCard(); }

template <class Job> Step write(Card &c, Job job, void *out, bool toAll) {
  job.out = toAll ? c.peers(out) : Peers<void>{out}, job.cards = toAll ? c.cards : 1;
  Step step = launch(c, job, ceilDiv(job.threads, BLOCK) * job.cards);
  return toAll ? inOrder([=, &c] { c.barrier(), step(), c.barrier(); }) : step;
}

template <class Piece> Step copyPieces(Card &c, const CopyJob &job, void *out, bool toAll) { return write(c, Copy<Piece>{job}, out, toAll); }

Step readStream(Card &c, const Json &j, Coins::Use use) {
  const Buffer &out = c.buffer(j["out"]);
  Coins job{use, c.at<void>(j["out"]), out.n, (u64)j["first"].num(), (u64)j["n"].num()};
  if (out.each) job.first += c.id * job.strings();
  return launch(c, job, ceilDiv(job.strings(), BLOCK));
}

__global__ void randomKernel(Secrets stream, Fe *out, i64 n) {
  const i64 first = (i64)blockIdx.x * BLOCK + threadIdx.x;
  bool fits = 4 * first >= n;
#pragma unroll 1
  for (u64 attempt = 0; !fits && attempt < 1 << 16; attempt++) {
    const Blake b = stream.block(first + (attempt << 48));
    fits = true;
#pragma unroll
    for (int k = 0; k < 4; k++) {
      Fe x = {b.h[2 * k], b.h[2 * k + 1]};
#ifdef MOD_G
      x = reduceShort(wide(x), 0);
#endif
      fits &= reduceShort(wide(x), 0) == x;
      if (4 * first + k < n) out[4 * first + k] = x;
    }
  }
}

#ifdef LONG
__global__ void digitsKernel(i8 *out, i64 stride, int digits, const u32 *in, i64 n, Paths paths, Path to, Path from) {
  const i64 i = (i64)blockIdx.x * BLOCK + threadIdx.x;
  if (i >= n) return;
  i64 x = in[paths.follow(from, i)];
  for (out += paths.follow(to, i); digits--; out += stride, x = (x + 128) >> 8) *out = x;
}

#endif
}  // namespace

Step prepareCopy(Card &c, Dims dims, View out, View in, bool toAll, i64 bound) {
  REQUIRE(in.b->kind == out.b->kind && in.b->kind != Buffer::Bits);
  if (!volume(dims)) return {};
  auto rescale = [&](int except, auto f) {
    for (View *v : {&out, &in}) {
      v->s.resize(dims.size());
      v->ls = f(v->ls);
      for (int d = 0; d < (int)dims.size(); d++)
        if (d != except) v->s[d] = f(v->s[d]);
    }
  };
  auto strided = [&](int d) { return !listHas(out, d) && !listHas(in, d); };

  // Count in bytes. An entry's bytes, or its digits, become one more dim.
  rescale(-1, [&](i64 stride) { return stride * in.b->entryBytes(); });
  bool ints = in.b->kind == Buffer::Int && !in.b->bf16;
  REQUIRE((!ints || in.b->digits == out.b->digits) && in.b->bf16 == out.b->bf16);
  dims.push_back(ints ? in.b->digits : in.b->entryBytes());
  for (View *v : {&out, &in}) v->s.push_back(ints ? v->b->n : 1);
  simplify(dims, {&out, &in});

  // Then count in the widest pieces that keep their alignment.
  i64 width = 1;
  for (int d = 0; d < (int)dims.size(); d++) {
    if (out.s[d] != 1 || in.s[d] != 1 || !strided(d)) continue;
    i64 offsets = 16 | dims[d] | (i64)out.p | (i64)in.p;
    rescale(d, [&](i64 stride) { return offsets |= stride, stride; });
    width = offsets & -offsets;
    rescale(d, [&](i64 stride) { return stride / width; });
    dims[d] /= width;
    break;
  }

  Walk walk{dims, memoryOrder(dims, out)};
  int tile = -1;
  for (int d : walk.order)
    if (strided(d) && volume(dims) >= 1 << 18 && (tile < 0 || dims[d] >= dims[tile])) tile = d;
  CopyJob job{};
  job.in = in.p;
  if (bound >= 0) job.end = (bound - in.o - in.c * c.id) * in.b->entryBytes() / width;
  if ((ints || in.b->kind == Buffer::Planes) && width == 16 && !in.o && !in.c && in.b->bytes >> 36 == 0)
    job.written = {c, sourcesOf(c, in.b->n * in.b->entryBytes() / width, {in.b})};
  if (tile >= 0) {
    i64 sector = tile == walk.order[0] ? 32 / width : 1;
    job.size = dims[tile];
    job.gap = walk.dims[tile] = std::min(job.size, roundUp(ceilDiv(job.size, CopyJob::PIECES), sector));
    job.outStride = out.s[tile] * job.gap, job.inStride = in.s[tile] * job.gap;
  }
  job.threads = volume(walk.dims);
  job.first = job.paths.add(walk, tile), job.to = job.paths.add(walk, out), job.from = job.paths.add(walk, in);
  const std::array widths = {copyPieces<u8>, copyPieces<u16>, copyPieces<u32>, copyPieces<u64>, copyPieces<uint4>};
  return widths[ceilLog2(width)](c, job, out.p, toAll);
}

INSTRUCTION(copy) {
  View out = c.view(j["out"]), in = c.view(j["in"]);
  Dims dims = j["dims"].nums();
#ifdef CHAIN
  if (hasUnits(out)) {
    const Picks picks(c, dims, {out, in});
    std::vector<Step> steps{fillOnes(c, *in.b)};
    for (const auto &piece : picks.pieces(picks.liveIn(0))) {
      dims = picks.dims, dims.push_back(piece.size());
      steps.push_back(prepareCopy(c, dims, picks.on(c, piece)[0], picks.on(c, piece)[1]));
    }
    return sequence(steps);
  }
  REQUIRE(!hasUnits(in));
#endif
#ifdef LONG
  if (in.b->kind == Buffer::List && out.b->kind == Buffer::Int) {
    simplify(dims, {&out, &in});
    const Walk walk{dims, memoryOrder(dims, out)};
    Paths paths;
    const Path to = paths.add(walk, out), from = paths.add(walk, in);
    return [=, &c, n = volume(dims)] { digitsKernel<<<n / BLOCK + 1, BLOCK, 0, c.stream>>>((i8 *)out.p, out.b->n, out.b->digits, (u32 *)in.p, n, paths, to, from); };
  }
#endif
  return prepareCopy(c, dims, out, in, goesToAll(out), j["bound"].num(-1));
}

INSTRUCTION(index) {
  Dims dims = j["dims"].nums();
  if (!volume(dims)) return {};
  View out = c.view(j["out"]);
  Walk walk{dims, memoryOrder(dims, out)};
  Index job{};
  job.threads = volume(dims), job.offset = j["o"].num();
  job.to = job.paths.add(walk, out);
  job.linear = job.paths.add(walk, listView(nullptr, j["s"].nums()));
  for (const Json &term : j["in"]) {
    View v = c.view(term["view"]);
    i64 div = term["div"].num(1), mod = term["mod"].num();
    if (div >> 32) continue;
    REQUIRE(job.count < Index::CAPACITY);
    job.terms[job.count++] = {(u32 *)v.p, (u32)div, mod >> 32 ? 0 : (u32)mod, (u32)term["mul"].num(1), job.paths.add(walk, v)};
  }
  return write(c, job, out.p, goesToAll(out));
}

INSTRUCTION(eq) {
  i64 n = j["n"].num();
  int rows = std::clamp<i64>(2 * ceilDiv(n, BLOCK * c.sms), 8, Eq::SIDE);
  return launch(c, Eq{c.at<Fe>(j["out"]), c.at<Fe>(j["r"]), n, ceilLog2(n), rows}, ceilDiv(n, rows * Eq::SIDE));
}

static __global__ void weighBytes(Fe *out, const u8 *bytes, i64 n, const Fe *r, int rounds, const Fe *y, int bits) {
  const i64 i = blockIdx.x * i64(BLOCK) + threadIdx.x;
  if (i >= n) return;
  Fe x{1};
  for (int b = 0; b < rounds; b++) x *= i >> b & 1 ? r[b] : Fe{1} - r[b];
  for (int b = 0; b < bits; b++) x *= bytes[i] >> b & 1 ? y[b] : Fe{1} - y[b];
  out[i] = x;
}

// Only for --check.
INSTRUCTION(clear) {
  i64 most = 0;
#ifdef CHAIN
  // An input may be a part of a buffer (o, n), as the CPU's clear reads it (cpu/clear.cpp): its own n counts, and at() starts at o.
  const auto length = [&](const Json &name) { return name.has("n") ? name["n"].num() : c.buffer(name).n; };
  for (const Json &name : j["in"]) most = std::max(most, length(name));
#else
  for (const Json &name : j["in"]) most = std::max(most, c.buffer(name).n);
#endif
  Fe *all = c.scratch<Fe>(most), *out = c.at<Fe>(j["out"]);
  std::vector<Step> steps;
  for (const Json &name : j["in"]) {
    const i64 n = name["n"].num(c.buffer(name).n);
    REQUIRE(n && ceilLog2(n) <= j["rounds"].num() && name["o"].num() + n <= c.buffer(name).n);
    steps.push_back([=, &c, bytes = c.at<u8>(name), r = c.at<Fe>(j["r"]), y = c.at<Fe>(j["y"]), bits = j["bits"].num()] {
      weighBytes<<<ceilDiv(n, BLOCK), BLOCK, 0, c.stream>>>(all, bytes, n, r, ceilLog2(n), y, bits);
    });
    steps.push_back(prepareGeneralSum(c, {{n}, fieldView(out++, {0}), {fieldView(all, {1})}}));
  }
  return sequence(steps);
}

INSTRUCTION(bitweights) {
  const i64 n = j["n"].num(), period = j["period"].num(n), periods = n ? ceilDiv(n, period) : 1, blocks = std::min(ceilDiv(period, BLOCK), ceilDiv(4 * c.sms, periods));
  return launch(c, BitWeights{c.at<Fe>(j["out"]), c.at<u32>(j["bits"]), c.at<Fe>(j["w"]), n, blocks, period}, blocks * periods);
}

INSTRUCTION(spell) {
  const i64 n = j["n"].num(), width = j["width"].num();
  REQUIRE(width >= 8 && 64 % width == 0);
  const u128 bias = j["signed"].flag() ? ~u128(0) / ((u128(1) << width) - 1) << (width - 1) : 0;
  return launch(c, Spell{narrow(bias), c.at<Fe>(j["out"]), c.at<Fe>(j["in"]), c.at<Fe>(j["w"]), n, width}, ceilDiv(n, BLOCK));
}

INSTRUCTION(tobits) {
  const i64 columns = c.buffer(j["out"]).n;
  return launch(c, ToBits{c.at<u32>(j["out"]), c.at<u32>(j["in"]), j["n"].num(), columns}, ceilDiv(columns, BLOCK));
}

INSTRUCTION(coins) {
  if (c.buffer(j["out"]).kind == Buffer::Ext) return binary::prepareCoins(c, j);
  return readStream(c, j, Coins::Elements);
}

#ifdef CHAIN
INSTRUCTION(coinbits) { return readStream(c, j, c.buffer(j["out"]).kind == Buffer::List ? Coins::Flips : Coins::Columns); }
#else
INSTRUCTION(coinbits) { return readStream(c, j, Coins::Columns); }
#endif

static __global__ void unpackSixes(u32 *out, const u32 *in, i64 words) {
  const i64 i = blockIdx.x * i64(BLOCK) + threadIdx.x;
  if (i >= words) return;
  const u32 *x = in + i / 32 * 24 + i % 8, HIGH = 0xc0c0c0c0;
  out[i] = i % 32 < 24 ? x[i & 24] & ~HIGH : (x[0] & HIGH) >> 6 | (x[8] & HIGH) >> 4 | (x[16] & HIGH) >> 2;
}

INSTRUCTION(bytes) {
  if (!j.has("packed")) return readStream(c, j, Coins::Bytes);
  const i64 words = c.buffer(j["out"]).n / 4;
  REQUIRE(words && c.buffer(j["out"]).n % 128 == 0);
  u32 *in = c.scratch<u32>(words), *out = c.at<u32>(j["out"]);
  const Coins job{Coins::Bytes, in, 3 * words, (u64)j["first"].num()};
  return sequence({launch(c, job, ceilDiv(job.strings(), BLOCK)), [=, &c] { unpackSixes<<<ceilDiv(words, BLOCK), BLOCK, 0, c.stream>>>(out, in, words); }});
}

#ifdef CHAIN
INSTRUCTION(draw) {
  REQUIRE(c.buffer(j["out"]).n <= j["n"].num() && j["n"].num() < 1ll << 32);
  return readStream(c, j, Coins::Draws);
}

#endif
INSTRUCTION(random) {
  const Buffer &out = c.buffer(j["out"]);
  u64 label = j["label"].num(), card = out.each ? c.id : 0;
  if (out.kind != Buffer::Field && out.kind != Buffer::G127) return binary::prepareSecretBytes(c, c.at<u8>(j["out"]), out.bytes, j["key"].str(), label, card);
  return [=, &c, key = j["key"].str(), to = c.at<Fe>(j["out"]), n = out.n] {
    if (n) randomKernel<<<ceilDiv(n, 4 * BLOCK), BLOCK, 0, c.stream>>>(c.secrets(key, label, card), to, n);
  };
}
