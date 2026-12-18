// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// One launch for many small tasks (fuse.cu).
#include "arrays.cuh"
#include "sum.cuh"

using namespace tasks;

namespace {

struct Bundle {
  struct Entry {
    u32 firstBlock = ~0u;
    Kind kind;
    u16 start, masks;
  } entries[IN_BUNDLE];
  const u32 *jobs;
};

template <class... Jobs> __global__ void __launch_bounds__(BLOCK, 4) bundleKernel(const Bundle bundle, const Digest s) {
  constexpr int WORDS = std::max({sizeof(Jobs)...}) / 8;
  __shared__ alignas(16) u64 job[WORDS];
  // The job is fetched while the kernel before this one still runs.
  cudaTriggerProgrammaticLaunchCompletion();
  int k = 0;
  for (int step = IN_BUNDLE / 2; step; step /= 2) k += bundle.entries[k + step].firstBlock <= blockIdx.x ? step : 0;
  const Bundle::Entry entry = bundle.entries[k];
  // Every 32 half words have a mask of those that aren't 0, and where these begin.
  const u32 *own = bundle.jobs + entry.start;
  for (int i = threadIdx.x; i < WORDS; i += BLOCK) {
    const u32 group = min(i / 16, entry.masks - 1), mask = i / 16 == group ? own[2 * group] : 0, bits = mask >> i % 16 * 2;
    const u32 *halves = own + own[2 * group + 1] + __popc(mask) - __popc(bits);
    job[i] = (bits & 1 ? halves[0] : 0) | u64(bits & 2 ? halves[bits & 1] : 0) << 32;
  }
  cudaGridDependencySynchronize();
  __syncthreads();
  ((entry.kind == Jobs::KIND ? ((const Jobs *)job)->run(blockIdx.x - entry.firstBlock, s) : void()), ...);
}

}  // namespace

Step tasks::bundled(Card &c, std::span<const Task *> some) {
  if (some.size() == 1 && some[0]->blocks > 4 * c.sms) return some[0]->alone;
  Bundle bundle;
  std::vector<u32> jobs;
  u32 blocks = 0;
  for (int k = 0; const Task *task : some) {
    const size_t start = jobs.size(), masks = ceilDiv(task->job.size(), 16);
    REQUIRE(masks);
    bundle.entries[k++] = {blocks, task->kind, (u16)start, (u16)masks};
    jobs.resize(start + 2 * masks);
    for (size_t i = 0; i < 2 * task->job.size(); i++) {
      if (i % 32 == 0) jobs[start + i / 16 + 1] = jobs.size() - start;
      if (const u32 half = task->job[i / 2] >> i % 2 * 32) jobs[start + i / 32 * 2] |= 1u << i % 32, jobs.push_back(half);
    }
    blocks += task->blocks;
  }
  REQUIRE(jobs.size() <= 1 << 16);
  bundle.jobs = c.jobs(jobs);
  return [=, &c] {
    auto kernel = bundleKernel<Product<1>, Product<4>, Total<1, false>, Total<1, true>, Copy<u32>, Copy<uint4>, Index, Eq, BitWeights, Spell, ToBits, Coins>;
    c.launchEarly(kernel, blocks, BLOCK, 0, bundle, c.transcript.seed);
  };
}
