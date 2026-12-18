// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Holds the total program's pushes against their definition on made-up values, and times them.
// Arguments: layers (every fourth is far), tokens, length, chunk, g, rows to check, rows to time, and options as "name value".
#include "../../functions/far/rungs.cuh"
#include "far/bare.h"
#include "far/bell.h"

using namespace far;
constexpr int SEATS = 6, PUSHES = Total::RUNGS + 2, ROOM = 1 << 17;

// Seat 2 is dead. Some rows have a huge entry or any reference.
struct World {
  int layers, tokens, length, chunk, g, rare, large;

  HD static u16 bell(u64 x, float size) { return __builtin_bit_cast(u32, float(quarters(x)) / SPREAD * size) >> 16; }
  HD bool odd(int how, i64 row) const { return noise(how, row) % rare == 0; }
  HD bool isLarge(i64 row) const { return noise(5, row) % large == 0; }
  HD u16 q(int layer, i64 row, int d) const { return bell(noise(10 + layer, row * 128 + d), d == 3 && odd(3, row) ? 1e12f : d == 5 && isLarge(row) ? 3000 : 1.5f); }
  HD u16 k(int layer, i64 row, int d) const { return bell(noise(110 + layer, row * 128 + d), d == 7 ? 1e-39f : 2.3f); }
  HD u32 top(i64 row, int word) const { return odd(4, row) || odd(3, row) ? (word == 8 ? 3 : noise(word, row)) : word == 8 ? 2 : word ? 0 : isLarge(row) ? 1300 : 6; }
};
struct Lot {
  const int2 *tiles;
  const int *units;
  int count, unitCount;
  Bin *states;
  u32 *last;
};

int main(int argc, char **argv) {
  REQUIRE(argc >= 8);
  for (int i = 8; i + 1 < argc; i += 2) given[argv[i]] = argv[i + 1];
  const int checked = atoi(argv[6]), timed = atoi(argv[7]);
  const World w{atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), given.count("rare") ? std::stoi(given["rare"]) : checked ? 12 : 1 << 30,
                given.count("large") ? std::stoi(given["large"]) : checked ? 5 : 1 << 30};
  Card &c = *new Card{.cards = 1};
  CUDA(cudaHostAlloc((void **)&c.fault, 4, cudaHostAllocPortable)), *c.fault = 0;
  CUDA(cudaDeviceGetAttribute(&c.sms, cudaDevAttrMultiProcessorCount, 0));
  std::string live[2], chunks;
  std::vector<int> units[2];
  for (int i = 0; i < w.tokens / w.chunk; i++) chunks += (i ? "," : "") + std::to_string(i);
  for (int unit = 0; unit < SEATS * w.layers; unit++)
    for (int far = 0; far <= (unit % w.layers % 4 == 3) && unit / w.layers != 2; far++) live[far] += (live[far].empty() ? "" : ",") + std::to_string(unit), units[far].push_back(unit);
  settings = parse(R"({"total":true,"layers":%d,"heads":%d,"slots":%d,"positions":%d,"length":%d,"chunks":[%s],"own_sources":1,"live":{"near":[%s],"far":[%s]}})", w.layers, SEATS,
                   w.tokens / w.chunk, w.chunk, w.length, chunks.c_str(), live[0].c_str(), live[1].c_str());
  auto call = [&](const char *name, const Json &j) { return instruction(std::string("call far_") + name)(c, j); };

  const i64 rows = i64(SEATS) * w.tokens;
  u16 *q = declare<u16>("q", rows * 128), *k = declare<u16>("k", rows * 128);
  u32 *tops = declare<u32>("tops", rows * 9), *picks = declare<u32>("picks", SEATS), *far = declare<u32>("far", 1);
  for (int layer = 0; layer < w.layers; layer++) {
    each(rows * 128, [=] __device__(i64 i) {
      q[i] = w.q(layer, i / 128, i % 128), k[i] = w.k(layer, i / 128, i % 128);
      if (i < rows * 9) tops[i] = w.top(i / 9, i % 9);
      if (i < SEATS) picks[i] = i == 2 ? 1 << 16 : 0, *far = layer % 4 == 3;
    });
    call("hold", parse(R"({"args":{"layer":%d,"g":%d},"bufs":{"store":"store","q":"q","k":"k","tops":"tops","picks":"picks","far":"far"}})", layer, w.g))();
  }

  std::vector<Lot> lots;
  double cells = 0;
  Bin *states = declare<Bin>("states", i64(units[0].size()) * 300 * w.g);
  for (int far = 0; far < 2; far++) {
    Units held{.before = std::vector<u32>(SEATS * w.layers + 1)};
    for (int unit : units[far]) std::for_each(held.before.begin() + unit + 1, held.before.end(), [](u32 &n) { n++; });
    buffers["states"].units = std::make_shared<Units>(held);
    std::vector<int2> tiles;
    for (int row = 0; row < w.tokens; row += w.g)
      for (int key = row - row % w.length; key <= row; key += w.g)
        if ((key / w.chunk < row / w.chunk) == far) tiles.push_back({row / w.g, key / w.g});
    for (size_t first = 0; first < tiles.size(); first += 300) {
      std::vector<int2> some(tiles.begin() + first, tiles.begin() + std::min(first + 300, tiles.size()));
      std::string bands, blocks;
      for (int2 tile : some) bands += (bands.empty() ? "" : ",") + std::to_string(tile.x), blocks += (blocks.empty() ? "" : ",") + std::to_string(tile.y);
      const i64 n = some.size() * w.g * units[far].size();
      cells += n, each(n, [=, seed = 20 + lots.size()] __device__(i64 i) { states[i] = element(seed, i); });
      call("take", parse(R"({"args":{"key":"%s","bands":[%s],"blocks":[%s]},"bufs":{"store":"store","states":"states","cells":"cells"}})", far ? "far" : "near", bands.c_str(), blocks.c_str()))();
      lots.push_back({c.constant(some), c.constant(units[far]), (int)some.size(), (int)units[far].size(), checked ? onCard<Bin>(n) : nullptr, checked ? onCard<u32>(n) : nullptr});
      if (checked) CUDA(cudaMemcpy(lots.back().states, states, n * sizeof(Bin), cudaMemcpyDeviceToDevice));
    }
  }

  Bin *factor = declare<Bin>("factor", ROOM), *out = declare<Bin>("out", ROOM);
  buffers["factor"].bytes = ROOM * sizeof(Bin);
  std::vector<Step> rounds;
  for (int i = 0; i < PUSHES * (checked + timed); i++)
    buffers["out"].bytes = (i % PUSHES ? 16896 : ROOM) * sizeof(Bin), rounds.push_back(call("push", parse(R"({"args":{"m":%d,"i":%d},"bufs":{"store":"store","cells":"cells","rings":"rings","out":"out"%s}})", i / PUSHES, i % PUSHES, i ? ",\"factor\":\"factor\"" : "")));

  u16 *lines = onCard<u16>(i64(!!checked) * w.layers * w.tokens * CutProduct::DEPTH);
  if (checked) each(i64(w.layers) * w.tokens * CutProduct::DEPTH, [=] __device__(i64 i) {
    const int slot = i % CutProduct::DEPTH, line = i / CutProduct::DEPTH;
    lines[i] = slot < 273 ? w.k(line / w.tokens, line % w.tokens, std::min((slot / 16 * 15 + slot % 16) / 2, 127)) : 0;
  });
  std::vector<Bin> left(ROOM);
  for (int i = 0; i < PUSHES * checked; i++) {
    each(ROOM, [=] __device__(i64 x) { factor[x] = element(1000 + i, x); });
    rounds[i]();
    for (const Lot &lot : lots)
      each(i64(lot.unitCount) * lot.count * w.g, [=, m = i / PUSHES, push = i % PUSHES] __device__(i64 cell) {
        const int2 tile = lot.tiles[cell / w.g % lot.count];
        const int unit = lot.units[cell / w.g / lot.count], layer = unit % w.layers;
        const i64 row = i64(unit / w.layers) * w.tokens + tile.x * w.g + m, key = tile.y * w.g + cell % w.g;
        u16 x[HEAD];
        u32 top[9];
        for (int d = 0; d < HEAD; d++) x[d] = w.q(layer, row, d);
        for (int d = 0; d < 9; d++) top[d] = w.top(row, d);
        const Total::Rests all(lines + (layer * w.tokens + key) * CutProduct::DEPTH, x);
        const bool later = tile.x == tile.y && cell % w.g > m;
        const int first = all.label(top, 0) - (all.rest + Total::MID + 127 >> 7) + later * (Total::OFFSET + Total::FIRST_CLASS);
        if (i) lot.states[cell] *= factor[lot.last[cell]];
        const u32 label = push == 0 ? first : push == 1 ? all.rest + Total::MID : all.label(top, push - 1);
        if (label >= ROOM) printf("off the table: %d\n", label);
        addAtomically(out + (lot.last[cell] = label % ROOM), lot.states[cell]);
      });
    CUDA(cudaMemcpy(left.data(), out, left.size() * sizeof(Bin), cudaMemcpyDeviceToHost));
    int wrong = 0;
    for (int x = 0; x < (i % PUSHES ? 16896 : ROOM); x++)
      if (left[x] != Bin{0} && wrong++ < 4) printf("entry %d is off\n", x);
    if (wrong || *c.fault) fail("round %d has %d wrong entries, fault %d", i, wrong, *c.fault);
  }
  printf("%d rows are right\n", checked);
  each(ROOM, [=] __device__(i64 x) { factor[x] = element(5, x); });
  std::vector<double> spent(PUSHES);
  for (int i = PUSHES * checked; i < PUSHES * (checked + timed); i++) {
    CUDA(cudaDeviceSynchronize());
    const auto start = std::chrono::steady_clock::now();
    rounds[i](), CUDA(cudaGetLastError()), CUDA(cudaDeviceSynchronize());
    spent[i % PUSHES] += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
  }
  for (int i = 0; timed && i < 10; i++) printf("%.2f%s", 1e12 * spent[i] / timed / cells, i < 9 ? " " : " ps a pair\n");
}
