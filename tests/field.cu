// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Holds field.h, on the host and on the card, against doubling and adding, on numbers made of awkward words.
#include <cstdio>
#include <random>

#include "../prover/field.h"

constexpr int N = 1 << 18, TERMS = 5;
constexpr u128 P = -(u128)WRAP;

struct Case {
  Fe a[TERMS], b[TERMS], results[4];

  HD void compute() {
    Acc dot;
    for (int i = 0; i < TERMS; i++) dot.add(a[i], b[i]);
    results[0] = a[0] + b[0], results[1] = a[0] - b[0], results[2] = mulAdd(a[0] * b[0], a[1], b[1]), results[3] = dot.value();
  }
};

u128 plus(u128 a, u128 b) { return a >= P - b ? a - (P - b) : a + b; }
u128 times(u128 a, u128 b) { return b ? plus(b & 1 ? a : 0, times(plus(a, a), b >> 1)) : 0; }

bool right(const Case &c) {
  u128 a = wide(c.a[0]), b = wide(c.b[0]), dot = 0;
  for (int i = 0; i < TERMS; i++) dot = plus(dot, times(wide(c.a[i]), wide(c.b[i])));
  return wide(c.results[0]) == plus(a, b) && wide(c.results[1]) == plus(a, (P - b) % P) &&
         wide(c.results[2]) == plus(times(times(a, b), wide(c.a[1])), wide(c.b[1])) && wide(c.results[3]) == dot;
}

__global__ void computeAll(Case *cases) { cases[blockIdx.x * blockDim.x + threadIdx.x].compute(); }

int main() {
  std::mt19937 random;
  auto number = [&] {
    const u32 words[] = {0, 0, 1, 8, 9, ~0u, ~0u, ~0u, ~1u, ~8u, ~9u, 1u << 31, ~0u / 9, (u32)random(), (u32)random(), (u32)random()};
    u128 x = 0;
    for (int i = 0; i < 4; i++) x = x << 32 | words[random() % 16];
    return narrow(x % P);
  };
  Case *cases;
  if (cudaMallocHost(&cases, N * sizeof(Case))) return 1;
  int onHost = 0, onCard = 0;
  for (int i = 0; i < N; i++) {
    Case c{};
    for (int t = 0; t < TERMS; t++) c.a[t] = number(), c.b[t] = number();
    cases[i] = c, c.compute(), onHost += !right(c);
  }
  computeAll<<<N / 128, 128>>>(cases);
  if (cudaDeviceSynchronize()) return 1;
  for (int i = 0; i < N; i++) onCard += !right(cases[i]);
  printf("wrong: %d on the host, %d on the card\n", onHost, onCard);
  return onHost || onCard;
}
