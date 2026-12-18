// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Holds far_hold, far_take and far_push against their definitions on made-up values, and times them. Link it with
// prover/json.cpp and functions/far/rounds.cu. Arguments: layers (every fourth is far), tokens, length, chunk, g,
// rows to check, rows to time, the size of q.k in octaves, and options as "name value".
#include "far/bare.h"
#include "far/bell.h"

// Made-up values. Seat 2 is dead, and the others take two sources in turn.
constexpr int SEATS = 6, GAPS = 130560, RESTS = 16896, MID = 8448, OFFSET = 49152, RUNS = 168, LIFTS[] = {1 << 18, 1};

struct World {
  int layers, tokens, length, chunk, g, sources, rare;
  float size;
  int pads;
  bool edges;

  HD static float bell(u64 x) { return float(quarters(x)) / SPREAD; }
  HD static u16 cut(float x) { return fabsf(x) < 0x1p-13f ? 0 : __builtin_bit_cast(u32, x) >> 16; }
  HD static float value(u16 x) { return __builtin_bit_cast(float, u32(x) << 16); }
  HD bool odd(int how, i64 row) const { return noise(how, row) % rare == 0; }  // a long query, or deep gaps
  HD i64 same(i64 row) const { return row % length >= length - pads ? row / tokens * tokens : row; }
  HD u16 anyQ(int layer, i64 row, int d) const { return cut(d == 0 && odd(3, row) ? 8000 : bell(noise(10 + layer, same(row) * 128 + d)) * size * 3); }
  HD u16 anyK(int layer, i64 row, int d) const { return cut(d ? bell(noise(110 + layer, same(row) * 128 + d)) / 4.3f : 0); }
  HD int anyTop(i64 row) const { return int(size / 2 + 3) + 28 * odd(4, row); }
  HD int pick(int seat) const { return seat == 2 ? 1 << 16 : seat % sources; }

  // Edges. In layer 1 all keys are 1/2. In layer 2 they have a few such entries, and in layer 3 they are 0 or -0.
  HD static u16 word(float x) { return __builtin_bit_cast(u32, x) >> 16; }
  HD int kind(i64 row) const { return (row / g + row % g + row / tokens * 3) % 12; }
  HD bool opens(i64 row) const { return row % chunk < g; }
  HD int label(i64 row) const { return std::array{43007, 43008, 65534, 65535, 65536, 130559, 2048, 2048, 2048, 0, 0, 0}[kind(row)]; }
  HD u16 k(int layer, i64 row, int d) const {
    if (!edges || !layer) return anyK(layer, row, d);
    if (layer == 2) return word(d < 2 || (d == 2 && row % g) || (d < 5 && d > 2 && row % g >= 32) ? .5f : d == 5 ? .9921875f : 0);
    return layer == 1 ? word(.5f) : row % 2 << 15;
  }
  HD u16 q(int layer, i64 row, int d) const {
    if (!edges || !layer || layer == 3) return anyQ(layer, row, d);
    const int i = kind(row), under = -label(row) & 2047;
    if (layer == 1) return word(std::array{62.25f, -62.25f, 62.5f, -62.5f, 1 / 32.f, -1 / 32.f, 0.f, -0.f, 1 / 64.f, 3 / 32.f, -3 / 32.f, 1.f}[i]);
    if (i > 8) return word(d == 5 ? std::array{3968.f, 4000.f, -3968.f}[i - 9] : 0);
    if (i > 5) return word(!opens(row) ? 0 : d == 3 ? (i == 8 ? 3200 : 1152) : d == 4 && i == 6 ? 1 / 16.f : 0);
    return word(d == 0 ? under / 16 : d == 1 ? under % 16 / 16.f : d == 2 && i > 1 ? 3200 : 0);
  }
  HD int top(int layer, i64 row) const {
    if (!edges || !layer || layer == 3) return anyTop(row);
    const int i = kind(row);
    if (layer == 1) return i == 0 || i == 2 ? 63 : i == 1 || i == 3 ? -30 : i == 11 ? 2 : 1;
    return i == 9 || i == 10 ? 63 : i == 11 ? -30 : std::max((label(row) + 2047) / 2048, 1);
  }

  // With a layout every third band is dead, and the second chunk of each length begins a request.
  HD int entry(int band) const { return (band * g % length >= chunk ? band * g / length * length + chunk : band * g / length * length) / g + (band % 3 == 1); }
  HD bool far(int layer) const { return layer % 4 == 3; }
};

struct Lot {
  const int2 *tiles;
  const int *units;
  int count, unitCount;
  Bin *states;
};

int main(int argc, char **argv) {
  REQUIRE(argc >= 9);
  for (int i = 9; i + 1 < argc; i += 2) given[argv[i]] = argv[i + 1];
  const int checked = atoi(argv[6]), timed = atoi(argv[7]);
  auto option = [](const char *name, const char *otherwise) { return given.count(name) ? given[name] : otherwise; };
  const World w{atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), checked ? 2 : 1, std::stoi(option("rare", checked ? "20" : "1000000")), (float)atof(argv[8]), std::stoi(option("pads", "0")), !!given.count("edges")};
  Card &c = *new Card{.cards = 1, .batch = 0};
  CUDA(cudaHostAlloc((void **)&c.fault, 4, cudaHostAllocPortable)), *c.fault = 0;
  CUDA(cudaDeviceGetAttribute(&c.sms, cudaDevAttrMultiProcessorCount, 0));
  // Each request's chunks lie in reverse.
  const int parts = w.length / w.chunk, across = w.chunk / w.g;
  auto placeOf = [=](int band) { return (band / across / parts * parts + parts - 1 - band / across % parts) * across + band % across; };
  std::string curve, live[2], chunks;
  for (int i = 0; i < w.tokens / w.chunk; i++) chunks += (i ? "," : "") + std::to_string(placeOf(i * across) / across);
  for (int i = 0; i < 256; i++) curve += (i ? "," : "") + std::to_string(noise(8, i) % 4096);
  std::vector<int> units[2];
  for (int unit = 0; unit < SEATS * w.layers; unit++)
    for (int far = 0; far <= w.far(unit % w.layers) && unit / w.layers != 2; far++) live[far] += (live[far].empty() ? "" : ",") + std::to_string(unit), units[far].push_back(unit);
  settings = parse(R"({"layers":%d,"heads":%d,"slots":%d,"positions":%d,"length":%d,"chunks":[%s],"own_sources":%d,"offset":%d,"mid":%d,"curve":[%s],
      "pushes":[{"labels":%d,"lift":%d},{"labels":%d,"lift":%d}],"live":{"near":[%s],"far":[%s]}})", w.layers, SEATS, w.tokens / w.chunk, w.chunk, w.length,
      chunks.c_str(), w.sources, OFFSET, MID, curve.c_str(), GAPS, LIFTS[0], RESTS, LIFTS[1], live[0].c_str(), live[1].c_str());
  auto call = [&](const char *name, const Json &j) { return instruction(std::string("call far_") + name)(c, j); };

  c.arenas[0] = (char *)roundUp((i64)onCard<char>(1 << 22), 256) - (1ll << 38);
  const i64 rows = i64(SEATS) * w.tokens;
  u16 *q = declare<u16>("q", rows * 128), *k = declare<u16>("k", rows * 128);
  u32 *tops = declare<u32>("tops", rows), *picks = declare<u32>("picks", SEATS), *far = declare<u32>("far", 1);
  const bool laid = given.count("layout");
  each(w.tokens / w.g, [=, layout = declare<u32>("layout", w.tokens / w.g + 4)] __device__(i64 i) { layout[i] = w.entry(i); });
  for (int layer = 0; layer < w.layers; layer++) {
    each(rows * 128, [=] __device__(i64 i) {
      q[i] = w.q(layer, i / 128, i % 128), k[i] = w.k(layer, i / 128, i % 128);
      if (i < rows) tops[i] = w.top(layer, i) + (1 << 16);
      if (i < SEATS) picks[i] = w.pick(i), *far = w.far(layer);
    });
    call("hold", parse(R"({"args":{"layer":%d,"g":%d},"bufs":{"store":"store","q":"q","k":"k","tops":"tops","picks":"picks","far":"far"%s}})", layer, w.g, laid ? ",\"layout\":\"layout\"" : ""))();
  }

  // A lot has up to 300 tiles, and one that doesn't exist.
  std::vector<Lot> lots;
  double cells = 0;
  const bool inPlace = given.count("in_place");
  Bin *states = declare<Bin>("states", i64(units[0].size()) * 301 * w.g);
  std::string roles;
  for (int far = 0; far < 2; far++) {
    Units held{.before = std::vector<u32>(SEATS * w.layers + 1)};
    for (int unit : units[far]) std::for_each(held.before.begin() + unit + 1, held.before.end(), [](u32 &n) { n++; });
    buffers["states"].units = std::make_shared<Units>(held);
    std::vector<int2> tiles;
    for (int row = 0; row < w.tokens; row += w.g)
      for (int key = row - row % w.length; key <= row; key += w.g)
        if ((key / w.chunk < row / w.chunk) == far) tiles.push_back({placeOf(row / w.g), placeOf(key / w.g)});
    for (size_t first = 0; first < tiles.size(); first += 300) {
      std::vector<int2> some(tiles.begin() + first, tiles.begin() + std::min(first + 300, tiles.size()));
      cells += 1. * some.size() * w.g * units[far].size(), some.push_back({-1, -1});
      std::string bands, blocks;
      for (int2 tile : some) bands += (bands.empty() ? "" : ",") + std::to_string(tile.x), blocks += (blocks.empty() ? "" : ",") + std::to_string(tile.y);
      const i64 n = some.size() * w.g * units[far].size();
      if (const std::string name = "states" + std::to_string(lots.size()); inPlace) {
        states = declare<Bin>(name, n), buffers["states"].offset = (size_t)states, roles += ",\"" + name + "\":\"" + name + "\"";
      }
      each(n, [=, seed = 20 + lots.size()] __device__(i64 i) { states[i] = element(seed, i); });
      call("take", parse(R"({"args":{"in_place":%s,"key":"%s","bands":[%s],"blocks":[%s]},"bufs":{"store":"store","states":"states","cells":"cells"}})", inPlace ? "true" : "false", far ? "far" : "near", bands.c_str(), blocks.c_str()))();
      lots.push_back({c.constant(some), c.constant(units[far]), (int)some.size(), (int)units[far].size(), checked ? onCard<Bin>(n) : nullptr});
      if (checked) CUDA(cudaMemcpy(lots.back().states, states, n * sizeof(Bin), cudaMemcpyDeviceToDevice));
    }
  }

  Bin *z = declare<Bin>("z", 4 * w.g), *undo = declare<Bin>("undo", RUNS * w.g), *out = declare<Bin>("out", 2 * GAPS);
  each(RUNS * w.g, [=] __device__(i64 i) {
    undo[i] = element(9, i);
    if (i < 4 * w.g) z[i] = element(7, i);
  });
  std::vector<Step> rounds;
  for (int i = 0; i < 2 * (checked + timed); i++)
    rounds.push_back(call("push", parse(R"({"args":{"m":%d,"i":%d},"bufs":{"store":"store","cells":"cells","rings":"rings","z":"z","undo":"undo","out":"out"%s}})", i / 2, i % 2, roles.c_str())));

  std::vector<Bin> left(2 * GAPS);
  for (int i = 0; i < 2 * checked; i++) {
    rounds[i]();
    for (const Lot &lot : lots)
      each(i64(lot.unitCount) * lot.count * w.g, [=, m = i / 2, second = i % 2, lifts = make_int2(LIFTS[0], LIFTS[1])] __device__(i64 cell) {
        const int2 tile = lot.tiles[cell / w.g % lot.count];
        const int unit = lot.units[cell / w.g / lot.count], layer = unit % w.layers, seat = unit / w.layers;
        if (tile.x < 0) return;
        const int band = (tile.x / across / parts * parts + parts - 1 - tile.x / across % parts) * across + tile.x % across;
        const int block = (tile.y / across / parts * parts + parts - 1 - tile.y / across % parts) * across + tile.y % across;
        if (laid && (w.entry(band) % across || w.entry(band) / across != w.entry(block) / across)) return;
        const i64 row = i64(seat) * w.tokens + tile.x * w.g + m, key = i64(w.pick(seat)) * w.tokens + tile.y * w.g + cell % w.g;
        const bool masked = tile.x == tile.y && cell % w.g > m;
        int fine = 0, coarse = 0;
        for (int d = 0; d < 128; d++) {
          const double product = (double)w.value(w.q(layer, row, d)) * w.value(w.k(layer, key, d));
          fine += round(product * 4096), coarse += round(product * 32);
        }
        const int rest = fine - 128 * coarse + MID, phi = (rest + 127) / 128, gap = 2048 * w.top(layer, row) - coarse + MID / 128 - phi + masked * OFFSET;
        if (gap < 0 || gap >= GAPS || rest < 0 || rest >= RESTS) return (void)printf("off the table: %d %d\n", gap, rest);
        addAtomically(out + (second ? rest : gap + masked * GAPS), lot.states[cell]);
        if (second) lot.states[cell] *= power(z[4 * m + 2], rest + lifts.y) * power(z[4 * m], phi);
        else lot.states[cell] *= power(z[4 * m], gap + lifts.x) * (masked ? z[4 * m + 1] : gap < 256 * RUNS ? power(undo[m * RUNS + gap / 256], noise(8, gap % 256) % 4096) : Bin{1});
      });
    CUDA(cudaMemcpy(left.data(), out, left.size() * sizeof(Bin), cudaMemcpyDeviceToHost));
    int wrong = 0;
    for (int x = 0; x < (i % 2 ? RESTS : 2 * GAPS); x++)
      if (left[x] != Bin{0} && wrong++ < 4) printf("entry %d is off\n", x);
    if (wrong || *c.fault) fail("round %d has %d wrong entries, fault %d", i, wrong, *c.fault);
  }
  CUDA(cudaDeviceSynchronize());
  for (int i = 0; timed > 8 && i < 18; i++) {
    const auto start = std::chrono::steady_clock::now();
    rounds[i](), CUDA(cudaDeviceSynchronize());
    printf("%.2f%s", 1e12 * std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() / cells, i < 17 ? " " : " ps\n");
  }
  const auto start = std::chrono::steady_clock::now();
  for (int i = 2 * checked; i < 2 * (checked + timed); i++) rounds[i]();
  CUDA(cudaGetLastError()), CUDA(cudaDeviceSynchronize());
  const double time = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
  printf("%d rows are right\n", checked);
  if (timed) printf("%.3g cells, %.1f GB of rings; %.3f ms a row, %.2f ps a pair; fault %d\n", cells, buffers["rings"].bytes / 1e9, 1e3 * time / timed, 1e12 * time / timed / cells, *c.fault);
}
