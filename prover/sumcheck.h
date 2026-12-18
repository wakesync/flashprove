// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A summand of the instruction "sumcheck" (spec/MACHINE.md, section 6).
#pragma once
#include "machine.h"

struct PER_FIELD Summand {
  struct Dim {
    i64 n;
    int at, bits = 0;  // bits of its room, if it has one
  };
  struct Operand {
    View view;
    bool secret;
    int pow;
    bool later;
    i64 live = -1;  // If known, it is 0 from this index of its first dim on.
  };
  std::vector<Dim> dims;  // the last is bound first
  std::vector<Operand> operands;
  bool slopes;

  Summand(Card &c, const Json &j) : slopes(j["slopes"].flag()) {
    for (auto &dim : j["dims"]) dims.push_back({dim["n"].num(), (int)dim["at"].num(), (int)dim["bits"].num()});
    for (auto &in : j["in"]) operands.push_back({c.view(in), in["secret"].flag(), (int)in["pow"].num(1), in["later"].flag()});
    for (auto &x : operands)
      if (x.view.b->name.starts_with("nothing.")) x.live = 0;  // spec/HIDING.md, section 6
  }
};

__device__ inline bool lastToArrive(u32 *counter, u32 blocks) {
  bool last = false;
  __syncthreads();
  if (threadIdx.x == 0) {
    __threadfence();
    last = atomicInc(counter, blocks - 1) == blocks - 1;
    __threadfence();
  }
  return __syncthreads_or(last);
}

// Blocks add their grids to the totals, and the last block of all hands those to the host.
struct Totals {
  static constexpr int LIMB = 43;
  unsigned long long *limbs;  // three for each of n elements, all 0 between trips
  u32 *counter;
  Fe *out;
  int n, blocks;

  __device__ void add(int i, Fe x) const {
    u64 mask = (1ull << LIMB) - 1;
    atomicAdd(limbs + i, x.lo & mask);
    atomicAdd(limbs + n + i, (x.lo >> LIMB | x.hi << (64 - LIMB)) & mask);
    atomicAdd(limbs + 2 * n + i, x.hi >> (2 * LIMB - 64));
  }

  __device__ void leave(Mail mail) const {
    if (!lastToArrive(counter, blocks)) return;
    for (int i = threadIdx.x; i < n; i += blockDim.x) {
      u64 low = __ldcg(limbs + i), middle = __ldcg(limbs + n + i), high = __ldcg(limbs + 2 * n + i);
      out[i] = mulAdd(Fe{high}, narrow(u128(1) << 2 * LIMB), narrow(low + (u128(middle) << LIMB)));
      limbs[i] = limbs[n + i] = limbs[2 * n + i] = 0;
    }
    __syncthreads();
    if (threadIdx.x == 0) mail.post();
  }
};

// While loading. All sum-checks of a card share the memory, but summands that run beside one another get other limbs.
PER_FIELD Totals totalsFor(Card &c, int n);
