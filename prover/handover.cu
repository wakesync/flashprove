// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "handover" (spec/MACHINE.md, section 17). Every card runs the whole tape, level by level.
#include <mutex>

#include "files.h"
#include "care.h"
#include "runtime.h"

namespace {

constexpr int BLOCK = 256;

struct Shape {
  u32 twos, ones, inputs, end;  // where a card's blocks begin
  u32 gates, bits, cardBits;

  Shape(const Json &j, int cards) {
    auto block = [&](int k) { return j["blocks"][k].num() << j["unit"].num(); };
    twos = block(0), ones = twos + block(1), inputs = ones + block(2), end = inputs + block(3);
    gates = firstGate(inputs), bits = ceilLog2(end), cardBits = ceilLog2(cards);
  }

  HD u32 fanIn(u32 cell) const { return cell < twos ? 16 : cell < ones ? 2 : cell < inputs; }
  HD u32 firstGate(u32 cell) const { return 14 * std::min(cell, twos) + std::min(cell, ones) + cell; }
  HD u32 cellOf(u32 address) const { return address % (1u << bits); }
  // Records count through all blocks.
  HD u32 address(u32 record) const { return record % (1u << cardBits) << bits | record >> cardBits; }
  // Where the file has the first factor of this cell's first gate.
  HD i64 reads(u32 address) const { return 2l * gates * (address >> bits) + firstGate(cellOf(address)); }
};

// Those of 32 neighbouring records that are on one level.
struct alignas(8) Group {
  u32 first, lanes;
};

// By address. An input's is 1.
std::vector<u32> levelsOf(const Shape &s, const u32 *addresses) {
  std::vector<u32> levels(1ul << (s.bits + s.cardBits)), path;
  for (u32 record = 0; record < s.end << s.cardBits; record++) {
    if (!levels[s.address(record)]) path.push_back(s.address(record));
    while (!path.empty()) {
      const u32 own = path.back(), *reads = addresses + s.reads(own), count = 2 * s.fanIn(s.cellOf(own));
      u32 k = 0, highest = 0, other;
      for (; k < count; k++) {
        other = reads[k % 2 * s.gates + k / 2];
        if (other >= levels.size() || s.cellOf(other) >= s.end || path.size() > levels.size()) fail("the tape isn't well formed");
        if (!levels[other]) break;
        highest = std::max(highest, levels[other]);
      }
      if (k < count) path.push_back(other);
      else levels[own] = highest + 1, path.pop_back();
    }
  }
  return levels;
}

// In pinned memory.
struct Schedule {
  Group *groups;
  Fe *inputs;
  std::vector<u32> starts{0};  // of the levels' groups

  Schedule(const Shape &s, const File &file) {
    const std::vector<u32> levels = levelsOf(s, (const u32 *)file.map());
    std::vector<std::vector<Group>> byLevel(std::ranges::max(levels) - 1);
    for (u32 record = 0; record < s.inputs << s.cardBits; record++) {
      auto &some = byLevel[levels[s.address(record)] - 2];
      if (some.empty() || some.back().first + 32 <= record) some.push_back({record / 32 * 32, 0});
      some.back().lanes |= 1u << record % 32;
    }
    for (auto &some : byLevel) starts.push_back(starts.back() + some.size());
    CUDA(cudaHostAlloc(&groups, starts.back() * sizeof(Group), cudaHostAllocPortable));
    CUDA(cudaHostAlloc(&inputs, (s.end - s.inputs) * sizeof(Fe) << s.cardBits, cudaHostAllocPortable));
    for (size_t k = 0; k < byLevel.size(); k++) std::ranges::copy(byLevel[k], groups + starts[k]);
    std::fill_n(inputs, (s.end - s.inputs) << s.cardBits, Fe{});
    REQUIRE((u64)program.header["tape"]["inputs"].num() <= (s.end - s.inputs) << s.cardBits);
    wantInputs({inputs, inputs + program.header["tape"]["inputs"].num()});
    TELL("the tape has %zu levels and %u groups\n", byLevel.size(), starts.back());
  }
};

// Each card reads a share from the host, and gives it to all.
template <class T> __global__ void shareKernel(Peers<T> to, const T *from, u32 n, int card, Shape s) {
  const u32 i = (card * gridDim.x + blockIdx.x) * BLOCK + threadIdx.x;
  if (i >= n) return;
  const T entry = from[i];
  const u32 at = std::is_same_v<T, Fe> ? s.address((s.inputs << s.cardBits) + i) : i;
#pragma unroll
  for (int k = 0; k < MAX_CARDS; k++)
    if (to.p[k]) to.p[k][at] = entry;
}

// A warp takes a group. It looks up its first addresses while the level before is still running.
__global__ void __launch_bounds__(BLOCK, 4) gatesKernel(Fe *cells, const u32 *addresses, const Group *groups, u32 n, Shape s) {
  cudaTriggerProgrammaticLaunchCompletion();
  const u32 number = (blockIdx.x * BLOCK + threadIdx.x) / 32, lane = threadIdx.x % 32;
  if (number >= n) return;
  const Group group = groups[number];
  if (~group.lanes >> lane & 1) return;
  const u32 own = s.address(group.first + lane), *reads = addresses + s.reads(own), fanIn = s.fanIn(s.cellOf(own));
  const u32 left = reads[0], right = reads[s.gates], nextLeft = reads[fanIn > 1], nextRight = reads[s.gates + (fanIn > 1)];
  cudaGridDependencySynchronize();
  Acc sum;
  if (fanIn == 1) sum.add(cells[left], cells[right]);
  else sum.add(cells[left], cells[right]), sum.add(cells[nextLeft], cells[nextRight]);
  if (fanIn == 16) {
#pragma unroll
    for (int k = 2; k < 16; k++) sum.add(cells[reads[k]], cells[reads[s.gates + k]]);
  }
  cells[own] = sum.value();
}

}  // namespace

INSTRUCTION(handover) {
  const Shape s(program.header["tape"], c.cards);
  const Buffer &list = c.buffer(j["addresses"]);
  REQUIRE(!list.each && list.n == 2l * c.cards * s.gates && c.buffer(j["cells"]).n == (i64)c.cards << s.bits && s.bits + s.cardBits < 32);
  const auto fetch = std::ranges::find_if(program.lines, [&](const Line &line) { return std::ranges::count(line.writes, &list); });
  REQUIRE(fetch != program.lines.end() && fetch->op == "call fetch");
  static const Schedule schedule(s, File(c.option("weights", ".") + "/" + fetch->json["args"]["file"].str()));

  Fe *cells = c.at<Fe>(j["cells"]);
  const u32 *addresses = c.at<u32>(j["addresses"]);
  const size_t told = program.header["tape"]["words"].num() << program.header["tape"]["unit"].num(), pitch = sizeof(Fe) << s.bits;
  const Fe *words = told ? c.at<Fe>(j["words"]) : nullptr;
  Group *groups = c.scratch<Group>(schedule.starts.back());
  const Step run = c.recorded([=, &c] {
    for (size_t k = 0; k + 1 < schedule.starts.size(); k++) {
      const u32 first = schedule.starts[k], n = schedule.starts[k + 1] - first;
      if (k) c.launchEarly(gatesKernel, ceilDiv(n, BLOCK / 32), BLOCK, 0, cells, addresses, groups + first, n, s);
      else gatesKernel<<<ceilDiv(n, BLOCK / 32), BLOCK, 0, c.stream>>>(cells, addresses, groups, n, s);
    }
  });
  auto share = [=, &c](auto *to, const auto *from, u32 n) { shareKernel<<<ceilDiv(n, c.cards * BLOCK), BLOCK, 0, c.stream>>>(c.peers(to), from, n, c.id, s); };

  return [=, &c] {
    c.fetch(nullptr, 0, false);  // All cards are here, and the proof so far is final.
    share(groups, schedule.groups, schedule.starts.back());
    CUDA(cudaMemset2DAsync(cells + s.end, pitch, 0, pitch - s.end * sizeof(Fe), c.cards, c.stream));
    awaitInputs(c);
    share(cells, schedule.inputs, (s.end - s.inputs) * c.cards);
    c.barrier();
    if (const size_t n = told * sizeof(Fe)) CUDA(cudaMemcpy2DAsync(cells + s.end - told, pitch, words, n, n, c.cards, cudaMemcpyDeviceToDevice, c.stream));
    run();
  };
}
