// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Buffers of a kind that a layer lacks are the same for all texts, and repeat a few bytes (spec/MIXED.md). Their addresses lie
// behind the arena. Pages with equal contents are one page, so all writes to it agree.
#include <cuda.h>

#include <mutex>
#include <numeric>
#include <ranges>

#include "padding.h"
#include "runtime.h"

namespace {

constexpr i64 PAGE = 2 << 20, APART = 32, FEW = 8;  // Mappings are few and large.

// These pages show a piece of memory again and again.
struct Window {
  i64 first, pages;
  std::string piece;
  bool shared;
};
std::map<const Block *, std::vector<Same>> marked;
std::vector<Window> windows;
std::map<std::string, i64> pieces;  // their pages

void check(CUresult result) {
  if (const char *name; result) cuGetErrorName(result, &name), fail("the driver answers %s", name);
}

// Pages that don't lie within a run have memory of their own. A piece is mapped whole. Returns the count of all pages.
i64 cover(i64 start, const Block &b) {
  const i64 end = ceilDiv(b.bytes, PAGE);
  i64 at = 0, first = 0;
  auto add = [&](i64 pages, std::string piece, i64 cycle) {
    if (pages > 0) windows.push_back({start + at, pages, piece += "/" + std::to_string(cycle), !(b.name.find("/distances") + 1)}), pieces[piece] = cycle, at += pages;
  };
  for (const Same &run : marked[&b]) {
    const i64 from = ceilDiv(first, PAGE), to = (first += run.bytes) == (i64)b.bytes ? end : first / PAGE;
    i64 cycle = roundUp(run.name == ZEROS ? APART : FEW, std::lcm(run.period, PAGE) / PAGE);
    if (from >= to) continue;
    add(from - at, std::to_string(start + at), from - at);
    if (PAGE % run.period) REQUIRE(!from && to == end), cycle = std::min(cycle, end), add(roundUp(end, cycle), run.name, cycle);
    for (; at < to; cycle /= 2) add((to - at) / cycle * cycle, run.name, cycle);
  }
  add(end - at, std::to_string(start + at), end - at);
  return at;
}

}  // namespace

void hollow(const Card &c, const Buffer &buffer, std::vector<Same> runs) {
  static std::mutex marking;
  const std::lock_guard lock(marking);
  Block &b = (Block &)buffer;
  for (Same &run : runs)
    if (const size_t slash = b.name.find('/'); run.name.empty()) run.name = b.name.substr(slash, b.name.rfind('.') - slash) + " " + std::to_string(run.period);
  if (c.sizing && (b.bytes >= 4 * PAGE || c.toy()) && !b.room && !b.fixed && !given("solid") && !given("trace") && !given("dump")) b.hollow = true, marked[&b] = runs;
}

size_t placeHollow() {
  std::map<std::string, i64> starts;
  std::vector<Block *> all;
  i64 end = APART;
  windows.clear(), pieces.clear(), hollowBytes = 0;
  std::set<const Block *> secret;  // all that a secret stream reaches
  for (const Line &line : program.lines)
    if (line.op == "random" || line.json.has("salt") || line.json.has("signs") || std::ranges::any_of(line.uses, [&](const Block *b) { return secret.count(b); }))
      for (const Block *b : line.writes) secret.insert(b), REQUIRE(!b->hollow);
  for (Block &b : program.buffers)
    if (b.hollow && b.first >= 0) all.push_back(&b);
  std::ranges::stable_sort(all, std::greater(), &Block::bytes);
  for (Block *b : all) {  // One that only repeats lies at the start of a longer one.
    std::string key = marked[b][0].bytes < (i64)b->bytes ? std::to_string(b->bytes) : "";
    for (const Same &run : marked[b]) key += run.name;
    auto [own, isNew] = starts.try_emplace(key, end);
    if (isNew) end += cover(end, *b);
    b->offset = roundUp(program.arenaBytes, PAGE) + own->second * PAGE;
  }
  for (i64 pages : pieces | std::views::values) hollowBytes += pages * PAGE;
  return starts.empty() ? 0 : end * PAGE;
}

void mapHollow(int device, char *arena, const std::set<int> &readers) {
  const CUmemAllocationProp kind{CU_MEM_ALLOCATION_TYPE_PINNED, CU_MEM_HANDLE_TYPE_NONE, {CU_MEM_LOCATION_TYPE_DEVICE, device}};
  std::vector<CUmemAccessDesc> access{{kind.location, CU_MEM_ACCESS_FLAGS_PROT_READWRITE}};
  for (int reader : readers)
    if (reader != device) access.push_back({{CU_MEM_LOCATION_TYPE_DEVICE, reader}, CU_MEM_ACCESS_FLAGS_PROT_READWRITE});
  std::map<std::string, CUmemGenericAllocationHandle> handles;
  for (auto &[name, pages] : pieces) check(cuMemCreate(&handles[name], pages * PAGE, &kind, 0));
  for (const Window &w : windows) {
    const CUdeviceptr start = (CUdeviceptr)arena + roundUp(program.arenaBytes, PAGE) + w.first * PAGE;
    const i64 cycle = pieces.at(w.piece);
    for (i64 at = 0; at < w.pages; at += cycle) check(cuMemMap(start + at * PAGE, cycle * PAGE, 0, handles[w.piece], 0));
    check(cuMemSetAccess(start, w.pages * PAGE, access.data(), w.shared ? access.size() : 1));
    CUDA(cudaMemset((char *)start, 0, cycle * PAGE));
  }
  for (auto handle : handles | std::views::values) check(cuMemRelease(handle));  // The mappings hold them.
  CUDA(cudaDeviceSynchronize());
}

void clearHollow(char *arena, bool unmap) {
  for (const Window &w : windows) {
    char *start = arena + roundUp(program.arenaBytes, PAGE) + w.first * PAGE;
    const i64 bytes = pieces.at(w.piece) * PAGE;
    cudaMemset(start, 0, bytes), cudaDeviceSynchronize();
    for (i64 at = 0; unmap && at < w.pages * PAGE; at += bytes) check(cuMemUnmap((CUdeviceptr)start + at, bytes));
  }
}
