// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Steps that can be taken apart, so that small kernels can share a launch (fuse.cu).
#pragma once
#include <cstring>
#include <span>

#include "machine.h"

namespace tasks {

constexpr int BLOCK = 256;

// A *job* is a kernel's arguments, with its kind as KIND and a method run(block, s) for a block of threads.
// s is the toss's seed. A job of the kind Alone never shares its launch.
enum class Kind { Alone, Product, TiledProduct, Total, TotalOfRuns, CopyWords, CopyElements, Index, Eq, BitWeights, Spell, ToBits, Coins };

struct Task {
  Step alone;
  Kind kind = Kind::Alone;
  u32 blocks = 0;
  std::vector<u64> job;  // without the zeros at its end
  using Bundler = Step (*)(Card &, std::span<const Task *>);
  Bundler bundler = nullptr;
  bool commutes = false;  // it adds atomically
  bool ordered = false;
};

constexpr int IN_BUNDLE = 64;
PER_FIELD Step bundled(Card &c, std::span<const Task *> some);

// One after the other.
struct Sequence : std::vector<Task> {
  void operator()() const {
    for (const Task &task : *this) task.alone();
  }
};

#ifdef __CUDACC__
template <class Job> __global__ void __launch_bounds__(BLOCK, Job::KIND == Kind::Alone ? 2 : 4) kernel(const Job job, const Digest s) {
  job.run(blockIdx.x, s);
}

template <class Job> Step launch(Card &c, const Job &job, u32 blocks) {
  if (!blocks) return {};
  std::vector<u64> words(ceilDiv(sizeof job, 8));
  memcpy(words.data(), &job, sizeof job);
  while (!words.back()) words.pop_back();
  Step alone = [=, &c] { kernel<<<blocks, BLOCK, 0, c.stream>>>(job, c.transcript.seed); };
  Task task{alone, Job::KIND, blocks, words, bundled};
  if constexpr (requires { job.commutes(); }) {
    task.commutes = job.commutes();
  }
  return Sequence{{task}};
}
#endif

}  // namespace tasks

// For a step with barriers, in an instruction whose other steps may go to the sides.
inline Step inOrder(Step step) { return tasks::Sequence{{tasks::Task{.alone = step, .ordered = true}}}; }

inline bool commutes(const Step &step) {
  auto *some = step.target<tasks::Sequence>();
  return !step || (some && (some->empty() || some->back().commutes));
}

// Runs those of the steps that aren't empty. The last task speaks for all, so it's told if an earlier one adds plainly.
inline Step sequence(const std::vector<Step> &steps, bool commute = true) {
  tasks::Sequence all;
  for (const Step &step : steps) {
    if (auto *some = step.target<tasks::Sequence>()) all.insert(all.end(), some->begin(), some->end());
    else if (step) all.push_back({step});
  }
  if (!commute) all.back().commutes = false;
  return all;
}
