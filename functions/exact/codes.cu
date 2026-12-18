// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Buffers of codes and their heap.
#include "codes.cuh"

#include <cstring>
#include <deque>

#include "care.h"
#include "padding.h"

namespace exact {
namespace {

using Life = std::pair<int, int>;  // the first and last line

constexpr i64 ROW_BYTES = sizeof(uint4[Heap::STRANDS]);

// Where the strands stood when some codes began.
using Mark = u32[2][Heap::STRANDS];

// A block has a ring. Without an older mark the heap is empty.
__global__ void markKernel(Heap heap, Mark *mark, const Mark *oldest, u32 code) {
  const u32 strand = threadIdx.x;
  Heap::Ring &ring = heap.rings[blockIdx.x];
  if (!oldest) ring.used[strand] = ring.oldest[strand] = ring.peak = 0;
  const u32 held = min(ring.used[strand] - ring.oldest[strand], ring.room);
  const bool higher = held > ring.peak && atomicMax(&ring.peak, held) < held;
  if (__syncthreads_or(higher || !oldest) && !strand) *ring.shown = ceilDiv(__ldcg(&ring.peak) * ROW_BYTES, 1000000);
  if (mark) (*mark)[blockIdx.x][strand] = ring.used[strand];
  ring.oldest[strand] = oldest ? (*oldest)[blockIdx.x][strand] : 0, ring.code = code;
}

// The sizing pass finds the heap's users.
class Users {
  static constexpr int MARKS = 256;
  struct User {
    Life life;
    i64 entries;  // of a strand
  };
  std::vector<User> all;
  std::map<std::pair<const void *, size_t>, u32> numbers;
  Heap shared{};
  i64 batch = -1;
  Mark *marks = nullptr;
  u32 count = 0;
  std::deque<int> lasts;  // the lines until which the latest marks are needed

  void allocate(const Card &c) {
    i64 sum = 0, most = 0;
    for (auto oldest = all.begin(); const User &u : all) {
      while (oldest->life.second < u.life.first) sum -= oldest++->entries;
      most = std::max(most, sum += u.entries);
    }
    const double asked[2] = {std::max<i64>(most, 1 << 20) * std::stod(c.option("heap", "0.25")) / sizeof(uint4),  // Small batches get more.
                             1e9 * std::stod(c.option("host-heap", "8")) / ROW_BYTES};
    Heap::Ring rings[2] = {};
    for (int onHost : {0, 1}) {
      Heap::Ring &ring = rings[onHost];
      ring.room = std::min<i64>({i64(asked[onHost]), most * Heap::MOST_UNITS, Heap::ON_HOST});
      const i64 bytes = (ring.room + 2 * Heap::MOST_UNITS) * ROW_BYTES;
      bool far = false;
#ifdef CHAIN
      far = c.config().has("chunks");
#endif
      if (onHost) ring.units = (uint4 *)roomInParts(c, bytes, far ? 0 : 1l << 31);
      else CUDA(cudaMalloc(&ring.units, bytes)), alsoWipe(c, ring.units, bytes, far);
      if (onHost && !far) wipeOnHost(c.id, [=, units = ring.units, card = c.id] { std::exchange(spilled[card], false) ? explicit_bzero(units, bytes) : void(); });
      ring.fault = c.fault, ring.shown = heapFills[onHost].peaks + c.id;
      heapFills[onHost].room = ceilDiv(ring.room * ROW_BYTES, 1000000);
    }
    CUDA(cudaMalloc(&shared.rings, sizeof rings)), CUDA(cudaMalloc(&marks, MARKS * sizeof(Mark)));
    CUDA(cudaMemcpy(shared.rings, rings, sizeof rings, cudaMemcpyDefault)), shared.units = rings->units;
  }

 public:
  // Without a buffer, the codes are the line's latest scratch.
  void join(Card &c, AnyCodes &codes, const Buffer *buffer) {
    User own{c.life(buffer), ceilDiv(codes.n, Heap::STRANDS) * (codes.live || !c.config().has("hollow"))};
    codes.user = numbers.try_emplace({buffer ? buffer : (const void *)(size_t)own.life.first, buffer ? 0 : c.scratchUsed}, all.size()).first->second;
    if (codes.user == all.size()) {
      if (all.push_back(own); !c.id) heapUsers.push_back(buffer ? buffer->name : "line " + std::to_string(own.life.first));
    }
    all[codes.user].life = own.life;
    if (!c.sizing && !marks) allocate(c);
    codes.heap = shared;
  }

  void begin(Card &c, u32 number) {
    const User &own = all[number];
    const u32 code = HEAP_IS_FULL + 256 * number;
    const bool fresh = std::exchange(batch, c.batch) != c.batch || !count;
    while (!lasts.empty() && (fresh || lasts.front() < own.life.first)) lasts.pop_front();
    const bool outlives = lasts.empty() || lasts.back() < own.life.second;
    if (outlives) lasts.push_back(own.life.second), count++;
    REQUIRE(lasts.size() <= MARKS);
    auto back = [&](u32 n) { return n ? marks + (count - n) % MARKS : nullptr; };
    markKernel<<<2, Heap::STRANDS, 0, c.stream>>>(shared, back(outlives), back(fresh ? 0 : lasts.size()), code);
  }
};

}  // namespace

Site Site::named(const Card &c, std::string_view name) {
  static const std::string_view kinds[] = {"sign", "fraction", "store", "exp", "gate", IF_HYBRID("square", "sigmoid", "either", "whole")};
  const Json &j = c.config()["sites"][name];
  const auto kind = std::ranges::find(kinds, j["cell"].text);
  REQUIRE(kind != std::end(kinds) && MORE == c.hybrid());
  return {Kind(kind - kinds), (int)j["first"].num(), (int)j["last"].num(), (int)j["words"].num()};
}

AnyCodes::AnyCodes(Site site, i64 n, u8 *distances, u8 *keys, Heap heap)
    : site(site), n(n), words((u32 *)distances), levels(words ? distances + 4 * site.words * n : nullptr),
      highs(levels && site.last > 255 ? levels + n : nullptr), keys(keys), cells(keys ? (u16 *)(keys + n) : nullptr), heap(heap), row(128), live(128), user(0), span(0) {
  REQUIRE(n % 32 == 0 && n < 1ll << 32);
}

AnyCodes::AnyCodes(Card &c, const Json &bufs, const std::string &prefix, std::string_view name) : site(Site::named(c, name)) {
  const Json &ofDistances = bufs[bufs.has(prefix) ? prefix : prefix + "distances"], &ofCells = bufs[prefix + "cells"];
  keys = site.kind != SIGN && ofCells.type != Json::Null ? c.at<u8>(ofCells) : nullptr;
  const bool bare = ofDistances.type == Json::Null;
  const Buffer &buffer = c.buffer(bare ? ofCells : ofDistances);
  *this = {site, buffer.n / (bare ? 3 : site.bytes()), bare ? nullptr : c.at<u8>(ofDistances), keys, {}};
#ifdef CHAIN
  i64 tokens = 0;
  if (name == "bare_sums") {
    i64 &known = c.attached<i64>(ofDistances);  // from the call that writes them
    tokens = known = known ? known : c.config()["slots"].num(1) * c.config()["positions"].num();
  }
  const i64 bytes = buffer.n + sizeof(Fe) * tokens;
#else
  const i64 tokens = name == "bare_sums" ? c.config()["slots"].num(1) * c.config()["positions"].num() : 0, bytes = buffer.n + sizeof(Fe) * tokens;
#endif
  if (tokens) span = n / tokens, factors = (Fe *)((u8 *)words + buffer.n);

  const std::string stem = buffer.name.substr(0, buffer.name.rfind('/'));
  for (const Json &entry : c.config()[c.option("padding") == "skip" ? "alike" : ""])
    if (std::ranges::count(entry["buffers"], stem, &Json::text)) {
      row = entry["row"].num(), live = entry["live"].num();
      if (!entry["hollow"].flag()) continue;
      auto named = [](const char *what, int number) { return what + std::to_string(number); };
      if (words) hollow(c, buffer, {{4 * site.words * n, 4, ZEROS}, {n, 4, named("byte ", site.last % 256)}, {highs ? n : 0, 4, named("byte ", site.last / 256)}});
      if (keys) hollow(c, c.buffer(ofCells), {{n, 4, named(name == "scan_gated" ? "raised keys " : "keys ", site.kind)}, {2 * n, 4, named("cells ", site.kind)}});
    }
  if (words) c.hold(ofDistances, bytes), c.state<Users>().join(c, *this, &buffer);
}

AnyCodes::AnyCodes(Card &c, i64 n, Site site) : AnyCodes(site, n, c.scratch<u8>(n * site.bytes()), nullptr, {}) {
  c.state<Users>().join(c, *this, nullptr);
}

void AnyCodes::clear(Card &c) const {
  if (words) c.state<Users>().begin(c, user);
}

static __global__ void surveyKernel(AnyCodes codes, u32 *counts) {
  const i64 i = (blockIdx.x * 32ll + threadIdx.x) * 61 % codes.n;
  int bits = 0;
  for (int j = 0; i % codes.row < codes.live && j < codes.size(i); j++) bits = codes.word(i, j) ? 32 * j + 33 - __ffs(codes.word(i, j)) : bits;
  for (int k = 0; k < 17 && bits > 32 + 8 * k; k++) atomicAdd(counts + k, 1);
}

Step AnyCodes::survey(Card &c, const std::string &name) const {
  if (c.option("boxes") != "1") return [] {};
  return [&c, name, codes = *this, blocks = ceilDiv(n, 32 * 61), room = c.scratch<u32>(17)] {
    if (c.id) return;
    u32 counts[17];
    CUDA(cudaMemsetAsync(room, 0, sizeof counts, c.stream));
    surveyKernel<<<blocks, 32, 0, c.stream>>>(codes, room);
    CUDA(cudaMemcpyAsync(counts, room, sizeof counts, cudaMemcpyDefault, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
    printf("bits of %s:", name.c_str());
    for (u32 count : counts) printf(" %.2g", count / (32.0 * blocks));
    puts("");
  };
}

// For tests. A record is an exponent, a count of words and these. Records repeat until the site is full.
constexpr int RECORD = 44;

template <int L> static __global__ void encodeKernel(Codes<L> codes, const u32 *records, u32 count) {
  const u32 i = blockIdx.x * 32 + threadIdx.x, *r = records + i % count * RECORD;
  if (codes.span) codes.factors[i / codes.span] = i / codes.span * 1234567 % (1 << 22);
  auto put = [&](auto &&S) {
    const Kind kind = codes.site.kind;
    codes.put(i, kind == STORE ? codes.template encode<STORE>(i, S) : kind == GATE ? codes.template encode<GATE>(i, S) :
#ifdef HYBRID
                 kind == SQUARE ? codes.template encode<SQUARE>(i, S) : kind == WHOLE ? codes.template encode<WHOLE>(i, S) :
                 kind == SIGMOID ? codes.template encode<SIGMOID>(i, S) : kind == EITHER ? codes.template encode<EITHER>(i, S) :
#endif
                 kind == EXP ? codes.template encode<EXP>(i, S, S.fill() || i % 8 == 0) : codes.template encode<SIGN>(i, S));
  };
  const u32 words = codes.site.kind == FRACTION ? RECORD : r[1];  // which only a Long serves here
  if (words == 1) return put(Number<1>{*(Words<1> *)(r + 2), (int)r[0]});
  if (words == 2) return put(Number<2>{*(Words<2> *)(r + 2), (int)r[0]});
  if (words <= 5) return put(Number<5>{*(Words<5> *)(r + 2), (int)r[0]});
  Long S;
  S.addWords(r[1], [&](int k) { return r[2 + k]; }, r[0]), put(S);
}

CALL(exact_encode) {
  const AnyCodes codes(c, j["bufs"], "", j["args"]["site"].text);
  const u32 *records = c.at<u32>(j["bufs"]["in"]), count = c.buffer(j["bufs"]["in"]).n / RECORD;
  return withWords(codes.site, [&]<int L> {
    return [=, &c] { codes.clear(c), encodeKernel<<<codes.n / 32, 32, 0, c.stream>>>(Codes<L>(codes), records, count); };
  });
}

}  // namespace exact
