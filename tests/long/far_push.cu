// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Holds the two pushes against their definition on made-up labels, and times them under many laws. far_push [windows | blind]
#include <cstdarg>
#include <cstdio>
#include <string>

#include "../../functions/far/push.cuh"
#include "../../third_party/splitmix64/mix.h"
#include "far/bell.h"

using namespace far;

void fail(const char *format, ...) {
  va_list rest;
  va_start(rest, format), vprintf(format, rest), puts("");
  cudaDeviceSynchronize();
  exit(1);
}
template <class T> T *onCard(size_t n) {
  T *p;
  return CUDA(cudaMalloc(&p, n * sizeof(T))), CUDA(cudaMemset(p, 0, n * sizeof(T))), p;
}
template <class F> __global__ void eachKernel(i64 n, F f) {
  if (i64 i = blockIdx.x * 256ll + threadIdx.x; i < n) f(i);
}
template <class F> void each(i64 n, F f) { eachKernel<<<ceilDiv(n, 256), 256>>>(n, f), CUDA(cudaGetLastError()); }

HD u64 noise(u64 seed, u64 i) { return mix(seed << 40 ^ i); }
HD Bin element(int seed, i64 i) { return {noise(seed, 2 * i), noise(seed, 2 * i + 1) >> 1}; }
HD int bell(u64 x, int deviation) { return quarters(x) * deviation / SPREAD; }

constexpr int PITCH = 256, MID = 8448;
constexpr Tables TABLES{130560, 168 * 256, 192 * 256, 2 * MID, 127, {1 << 18, 1}};
const char *LAWS[] = {"usual", "wide", "wider", "equal", "two", "16", "by eights", "by 256", "by heads", "even", "long", "edges"};

struct Law {
  int law;
  i64 first[Round::PARTS];

  HD Labels operator()(int part, i64 cell, int m) const {
    cell += first[part];
    const bool masked = part == 0 && cell % PITCH > m;
    const u64 x = noise(100 + m, cell), y = noise(200 + m, cell), row = noise(300 + m, cell >> 13), head = noise(3, cell >> 21);
    int gap = 256 * 24 + bell(row, 600) + bell(x, 256 * (law == 1 ? 8 : law == 2 ? 12 : 5)), rest = MID + bell(y, law == 2 ? 1500 : 420);
    if (law == 3) gap = 777, rest = MID;
    if (law == 4) gap = 777 + x % 2, rest = MID + y % 2;
    if (law == 5) gap = noise(5, x % 16) % 8000, rest = 3000 + noise(6, y % 16) % 2000;
    if (law == 6) gap &= ~7, rest &= ~7;
    if (law == 7) gap &= ~255, rest &= ~127;
    if (law == 8) gap += head % (256 * 40);
    if (law == 9) gap = x % 49000, rest = 450 + y % 16000;
    if (law == 10) gap = x % (row % 2 ? TABLES.gaps - TABLES.offset : 49000), rest = y % TABLES.rests;
    if (law == 11 && y % 10000 == 0) rest = TABLES.rests - 1 - x % 300;
    return {masked ? gap - 1000 * (law == 10) + int(MASKED) : abs(gap), rest + int(TABLES.shift)};
  }
};

struct Bench {
  Card &c = *new Card{};
  int diagonal, bundles;
  Bin *states, *h = onCard<Bin>(2 * TABLES.gaps), *coins = onCard<Bin>(64), *undo = onCard<Bin>(168);
  u32 *curve = onCard<u32>(256), *fault = onCard<u32>(2);
  u16 *gaps, *rests;
  u32 *tiles;
  Bin *ofGaps = onCard<Bin>(ADDRESSES);
  Factors *ofRests = onCard<Factors>(1);
  Pusher<Law> pusher;
  Law *exact = onCard<Law>(1);
  Round *round = onCard<Round>(1);
  Copies *copies = nullptr;

  Bench(int diagonal, int bundles, bool blind) : diagonal(diagonal), bundles(bundles) {
    if (blind) copies = Copies::within(onCard<Copies>(2));
    CUDA(cudaDeviceGetAttribute(&c.sms, cudaDevAttrMultiProcessorCount, 0));
    states = onCard<Bin>(cells()), gaps = onCard<u16>(cells()), rests = onCard<u16>(2 * cells()), tiles = onCard<u32>(bundles), fill();
  }
  void fill() {
    each(bundles, [=, tiles = tiles] __device__(i64 i) { tiles[i] = i * BUNDLE / 16; });
    each(256, [=, coins = coins, undo = undo, curve = curve] __device__(i64 i) {
      curve[i] = noise(8, i) % 4096;
      if (i < 64) coins[i] = element(9, i);
      if (i < 168) undo[i] = element(10, i);
    });
  }
  i64 cells() const { return i64(bundles) * BUNDLE; }
  int middle() const { return (diagonal + bundles) / 2; }
  Law lawOf(int law) const { return {law, {0, i64(diagonal) * BUNDLE, i64(middle()) * BUNDLE}}; }

  void label(int law, int m) {
    c.upload(exact, std::vector{lawOf(law)});
    each(cells(), [=, of = lawOf(law), edge = i64(diagonal) * BUNDLE, gaps = gaps, rests = rests + m % 2 * cells()] __device__(i64 i) {
      const int part = i >= edge;
      const Labels x = of(part, i / BUNDLE * BUNDLE + cellAt(i % BUNDLE) - of.first[part], m);
      gaps[i] = min(u32(x.gap), LONG), rests[i] = law == 10 && noise(m, i) % 700 == 0 ? LONG : x.rest;
    });
  }
  void push(int law, int m, bool second) {
    Round r{{}, diagonal, bundles, m, TABLES, coins + 4 * m, undo, curve, ofRests, states, ofGaps, h, copies, fault + 1, saltOf(c, 2 * m + second), 0, fault};
    const int ends[] = {0, diagonal, middle(), bundles, bundles};
    for (int p = 0; p < 4; p++) {
      auto at = [&](const u16 *ring, int slot) { return (const u64 *)(ring + slot * cells() + i64(ends[p]) * BUNDLE); };
      r.parts[p] = {tiles + ends[p], at(gaps, 0), at(rests, m % 2), at(rests, std::max(m - 1, 0) % 2), ends[p], ends[p + 1], p ? 0 : PITCH, 0};
    }
    pusher.run(c, second, copies, r, round, exact);
  }

  bool check(int law) {
    Bin *plain = onCard<Bin>(cells());
    each(cells(), [=, states = states] __device__(i64 i) { states[i] = plain[i] = element(20, i); });
    std::vector<Bin> left(2 * TABLES.gaps + 1);
    int wrong = 0;
    for (int round = 0; round < 6; round++) {
      const int m = round / 2, second = round % 2;
      if (!second) label(law, m);
      push(law, m, second);
      each(cells(), [=, tables = TABLES, of = lawOf(law), edge = i64(diagonal) * BUNDLE, h = h, z = coins + 4 * m, undo = undo, curve = curve] __device__(i64 i) {
        const bool masked = i < edge && i % PITCH > m;
        const Labels x = of(i >= edge, i - of.first[i >= edge], m);
        const int gap = masked ? x.gap - MASKED + tables.offset : x.gap, rest = x.rest - tables.shift;
        addAtomically(h + (second ? rest : gap + masked * tables.gaps), plain[i]);
        if (second) plain[i] *= power(z[2], rest + 1) * power(z[0], x.rest / 128);
        else plain[i] *= power(z[0], gap + (1 << 18)) * (masked ? z[1] : gap < tables.live ? power(undo[gap / 256], curve[gap % 256]) : Bin{1});
      });
      CUDA(cudaMemcpy(left.data(), h, 16 * (second ? TABLES.rests : 2 * TABLES.gaps), cudaMemcpyDeviceToHost));
      CUDA(cudaMemcpy(&left.back(), fault, 4, cudaMemcpyDeviceToHost));
      for (int i = 0; i < (second ? TABLES.rests : 2 * TABLES.gaps); i++)
        if (left[i] != Bin{0} && wrong++ < 3) printf("%s: round %d, entry %d\n", LAWS[law], round, i);
    }
    CUDA(cudaFree(plain));
    return !wrong && left.back() == Bin{0};
  }

  void time(int law, int rows) {
    cudaEvent_t events[3];
    for (cudaEvent_t &e : events) CUDA(cudaEventCreate(&e));
    label(law, 0), label(law, 1);
    each(cells(), [=, states = states] __device__(i64 i) { states[i] = element(20, i); });
    float all[2] = {}, ms;
    for (int m = 1; m <= rows; m++) {
      CUDA(cudaEventRecord(events[0])), push(law, 1, false), CUDA(cudaEventRecord(events[1])), push(law, 1, true), CUDA(cudaEventRecord(events[2]));
      CUDA(cudaEventSynchronize(events[2]));
      for (int i = 0; i < 2 && m > rows / 2; i++) CUDA(cudaEventElapsedTime(&ms, events[i], events[i + 1])), all[i] += ms;
    }
    const double unit = 1e9 / cells() / (rows - rows / 2);
    printf("%s %.2f + %.2f = %.2f ps\n", LAWS[law], all[0] * unit, all[1] * unit, (all[0] + all[1]) * unit);
  }
};

int main(int argc, char **argv) {
  bool right = true;
  for (bool blind : {false, true}) {
    Bench small(38, 300, blind);
    for (int law : {0, 2, 3, 8, 10, 11}) right &= small.check(law);
    right &= Bench(0, 5, blind).check(10) & Bench(2, 2, blind).check(9);
  }
  if (right && argc > 1) {
    const bool blind = argv[1] == std::string("blind");
    Bench large(150000, 3000000, blind);
    for (int law : {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11}) large.time(law, law < 2 ? 100 : law < 9 || blind ? 30 : 4);
  }
  CUDA(cudaDeviceSynchronize());
  puts(right ? "right" : "WRONG");
  return !right;
}
