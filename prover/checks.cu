// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Lines of the verifier that --check runs, since a proof that fails would not be zero knowledge
// (spec/MACHINE.md, sections 4 and 12).
#include "commit.h"
#include "rounds.h"
#include "runtime.h"

namespace {

thread_local size_t markPlace;

__global__ void checkKernel(const Fe *in, i64 n, volatile u32 *fault) {
  i64 i = blockIdx.x * 256l + threadIdx.x;
  if (i < n && in[i] != Fe{}) *fault = CHECK_FAILS;
}

// ---- A public operand at a sum-check's point

constexpr int LOW = 7, MIDDLE = 6;  // the bits of an index that count a block's threads, and a thread's entries

struct Operand {
  const Fe *entries;
  int dims, bits;
  struct {
    i64 n, stride;
    int bits;
  } dim[12];
  u8 round[64];  // of each bit of an index
};

__device__ Fe eqAt(const Operand &x, const Fe *r, i64 index, int from, int to) {
  Fe product{1};
#pragma unroll 1
  for (int b = from; b < min(to, x.bits); b++) product *= index >> b & 1 ? r[x.round[b]] : Fe{1} - r[x.round[b]];
  return product;
}

__global__ void __launch_bounds__(1 << LOW) evaluateKernel(const Operand *operand, const Fe *r, Fe *partial) {
  __shared__ Fe high[1 << MIDDLE];
  const Operand &x = *operand;
  const i64 first = i64(blockIdx.x) << (LOW + MIDDLE);
  if (threadIdx.x < 1 << MIDDLE) high[threadIdx.x] = eqAt(x, r, first + (threadIdx.x << LOW), LOW, 64);
  __syncthreads();
  Acc sum;
  for (int k = 0; k < 1 << MIDDLE; k++) {
    i64 index = first + (k << LOW) + threadIdx.x, entry = 0;
    if (index >> x.bits) break;
    bool inside = true;
    for (int d = 0; d < x.dims; index >>= x.dim[d++].bits) {
      i64 i = index & ((1l << x.dim[d].bits) - 1);
      inside &= i < x.dim[d].n, entry += i * x.dim[d].stride;
    }
    if (inside) sum.add(x.entries[entry], high[k]);
  }
  Fe total = blockSum(sum.value() * eqAt(x, r, threadIdx.x, 0, LOW));
  if (threadIdx.x == 0) partial[blockIdx.x] = total;
}

// Weighs the total by the card's bits.
__global__ void addBlocksKernel(const Fe *partial, int blocks, const Fe *r, int card, int cards, Fe *out) {
  Fe sum{};
  for (int b = threadIdx.x; b < blocks; b += blockDim.x) sum += partial[b];
  sum = blockSum(sum);
  for (int b = 0; cards >> b > 1; b++) sum *= card >> b & 1 ? r[b] : Fe{1} - r[b];
  if (threadIdx.x == 0) *out = sum;
}

void readDims(Operand &x, const Json &summand, const Json &in) {
  for (int d = in["s"].size(); d--;) {
    const i64 n = summand["dims"][d]["n"].num(), stride = in["s"][d].num();
    if (!stride) continue;
    REQUIRE(x.dims < std::size(x.dim));
    x.dim[x.dims++] = {n, stride, ceilLog2(n)};
    for (int b = 0; b < ceilLog2(n); b++) x.round[x.bits++] = summand["dims"][d]["at"].num() + b;
  }
}

}  // namespace

INSTRUCTION(at) {
  const Json &summand = j["summands"][0], &in = summand["in"][0];
  Operand x{.entries = c.at<Fe>(in)};
  REQUIRE(!j.has("prime") && (!c.view(in).dependsOnCard() || j["rounds"].num() >= ceilLog2(c.cards)));
  readDims(x, summand, in);
  const int blocks = ceilDiv(1l << x.bits, 1 << (LOW + MIDDLE));
  Fe *partial = c.scratch<Fe>(blocks), *share = c.scratch<Fe>(1);
  return [=, &c, operand = c.constant(&x, 1), r = c.at<Fe>(j["r"]), out = c.at<Fe>(j["out"]), cardAt = j["rounds"].num() - ceilLog2(c.cards), shared = !c.view(in).dependsOnCard()] {
    evaluateKernel<<<blocks, 1 << LOW, 0, c.stream>>>(operand, r, partial);
    if (shared) return addBlocksKernel<<<1, 128, 0, c.stream>>>(partial, blocks, r, 0, 1, out);
    addBlocksKernel<<<1, 128, 0, c.stream>>>(partial, blocks, r + cardAt, c.id, c.cards, share);
    c.sumOverCards(out, share, 1);
  };
}

INSTRUCTION(mark) {
  return [&c] { markPlace = proofSoFar().size(); };
}

INSTRUCTION(rewind) {
  return [&c] { c.hostBarrier(), rewindProof(markPlace); };
}

INSTRUCTION(check) {
  return [&c, in = c.at<Fe>(j["in"]), n = j["n"].num()] {
    if (!marks->any) checkKernel<<<n / 256 + 1, 256, 0, c.stream>>>(in, n, c.fault);
  };
}

INSTRUCTION(turns) {
  return [&c, n = j["n"].num(), fill = j["fill"].num(), work = j["work"].num()] {
    for (i64 i = 0; i < n; i++) sendTurns(c, {}, fill, work);
  };
}

// Reads the columns that an open has just written.
INSTRUCTION(reopen) {
  return [&c, &j, pos = c.at<void>(j["pos"]), out = c.at<Fe>(j["out"])] {
    const Opening opening(c, j);
    opening.setPos(c, j, pos);
    if (opening.sets < c.cards) c.barrier();  // Woven columns come from the first card.
    opening.move(c, c.reserve(opening.bytes), out, opening.slots.size(), 1, true);
  };
}
