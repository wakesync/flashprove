// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Reads lines BITS STATE NONCE, and prints for how many of them a smaller nonce passes (MACHINE.md section 1).
#include <cstdio>

#include "../../cpu/hash.h"

int main() {
  int bits;
  char state[65];
  u64 nonce, late = 0;
  while (scanf("%d %64s %lu", &bits, state, &nonce) == 3) {
    string tried(41, WORK);
    for (int i = 0; i < 32; i++) sscanf(state + 2 * i, "%2hhx", &tried[i]);
    u64 found = 0;
#pragma omp parallel for firstprivate(tried) reduction(+ : found) if (nonce > 2000)
    for (u64 v = 0; v <= nonce; v++) {
      u64 first;
      memcpy(&tried[32], &v, 8);
      blake2b(tried).copy((char*)&first, 8);
      found += !(first & ((1ull << bits) - 1));
    }
    late += found != 1;
  }
  printf("%lu\n", late);
}
