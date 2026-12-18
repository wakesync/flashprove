// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Buffers of which the prover holds only the live runs ("units" in spec/LONG.md, section 1). These lie one after the
// other. A buffer of G has one more run, of ones.
//
#pragma once
#include "views.h"

struct Units {
  i64 size, runs;
  std::vector<u32> before;  // for each run and for the end, the live runs before it

  i64 live() const { return before.back(); }
  bool isLive(i64 run) const { return before[run + 1] > before[run]; }
  // Where an entry lies. One of a dead run lies among the ones.
  i64 place(i64 entry) const { return (isLive(entry / size) ? before[entry / size] : live()) * size + entry % size; }
};

inline i64 wholeBytes(const Buffer &b) { return (b.units ? b.units->size * b.units->runs : b.n) * b.digits * b.entryBytes(); }

// For kernels that count in groups of some entries.
struct Runs32 {
  const u32 *before = nullptr;
  u32 size = 1;

  Runs32() = default;
  Runs32(Card &c, const Buffer &b, i64 group) {
    if (!b.units) return;
    REQUIRE(b.units->size % group == 0);
    before = c.constant(b.units->before), size = b.units->size / group;
  }
#ifdef __CUDACC__
  // Where a group lies, or ~0 if its run is dead.
  __device__ __forceinline__ u32 find(u32 i) const {
    if (!before) return i;
    const u32 slot = __ldg(before + i / size);
    return __ldg(before + i / size + 1) > slot ? slot * size + i % size : ~0u;
  }
#endif
};

// Some views, with the dims that lead from run to run made into one. Its indices are called *picks*.
struct Picks {
  Dims dims;                // the others; the views' strides follow
  std::vector<View> views;  // at the first index
  std::vector<Dims> at;     // for each view and pick, the distance from there
  std::vector<bool> dead;   // whether all views with units name a dead run

  Picks(Card &c, Dims dims, std::vector<View> views);
  i64 count() const { return dead.size(); }
  bool moves(int v) const { return std::ranges::count(at[v], at[v][0]) < count(); }
  bool isDead(int v, u32 pick) const { return views[v].b->units && at[v][pick] >= views[v].b->units->live() * views[v].b->units->size; }
  std::vector<u32> liveIn(int v) const;
  // Cuts a list into pieces in which all views take even steps.
  std::vector<std::vector<u32>> pieces(const std::vector<u32> &picks) const;
  // The views on these picks, which become the last dim. Dead runs lead to the ones.
  std::vector<View> on(Card &c, const std::vector<u32> &picks) const;
};

inline bool hasUnits(const View &v) { return v.b->units != nullptr; }
void findUnits();
void findLeaves();
// Whoever reads the ones writes them first.
Step fillOnes(Card &c, const Buffer &b);
