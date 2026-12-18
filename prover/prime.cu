// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions prime and divide (spec/MACHINE.md, section 14).
#define MOD_Q
#include "rounds.h"

thread_local constinit Prime modq::primeOnHost = Prime::of(STAND_IN);

namespace {

constexpr int CANDIDATES = 16384, BASES = 208, MOST_DIGITS = 160;
constexpr u128 LEAST = (u128(1) << 125) + 1, FALLBACK = LEAST + 26;

std::vector<const void *> &symbols() {
  static std::vector<const void *> all;
  return all;
}

struct Powers {
  Fe *p;
  Powers() { CUDA(cudaMalloc(&p, 2 * Prime::REACH * sizeof(Fe))); }
};

// Candidate i, or 0 if it fails the strong test on one of the bases from, from + step, ... below end.
Fe test(Stream strings, int i, int from, int step, int end) {
  strings.first += (BASES + 1) * i;
  const Digest x = strings.string(0);
  const u64 top = ((x.w[1] >> 57) + 2 * (x.w[2] % 7) + 4 * (x.w[3] % 7)) % 7;
  const u128 q = LEAST + 2 * wide({x.w[0], top << 57 | x.w[1] % (1ull << 57)}), even = (q - 1) & (1 - q);
  const Prime own = Prime::of(q), less = Prime::of(q - 1);
  bool passed = q != LEAST;
  for (int b = from; b < end && passed; b += step) {
    const Digest base = strings.string(1 + b);
    primeOnHost = less;
    Fe y = reduce(wide({base.w[0], base.w[1]}), wide({base.w[2], base.w[3]}));
    primeOnHost = own, y = power(y + Fe{1}, q / even);
    passed = y == Fe{1};
    for (u128 e = 1; e < even; e *= 2, y *= y) passed |= y == -Fe{1};
  }
  return narrow(passed ? q : 0);
}

// The cards' threads share out the candidates for the first base, and then the other bases.
u128 search(Card &c, Stream strings) {
  for (int i = 0; i < CANDIDATES;)
    for (Fe q : gatherOnHost(c, {test(strings, i + c.id, 0, 1, 1)})) {
      if (q != Fe{} && gatherOnHost(c, {test(strings, i, 1 + c.id, c.cards, BASES)}) == std::vector(c.cards, q)) return wide(q);
      i++;
    }
  return FALLBACK;
}

__global__ void powersOfTwo(Fe *out, Fe *kept) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x, e = i - Prime::REACH;
  out[i] = kept[i] = power(e < 0 ? narrow(fieldSize() / 2 + 1) : Fe{2}, abs(e));
  if (i == 0) out[2 * Prime::REACH] = prime().q;
}

// A block takes one number. Its first thread carries and divides.
__global__ void divideKernel(Fe *out, Fe *rests, const Fe *in, const Fe *divisor, int n, i64 width) {
  constexpr int SPARE = 17;
  __shared__ i128 digits[MOST_DIGITS + SPARE];
  for (int j = threadIdx.x; j < n + SPARE; j += blockDim.x) {
    const u128 x = j < n ? wide(in[(i64)blockIdx.x * n + j]) : 0, p = -(u128)WRAP;
    digits[j] = x > p / 2 ? x - p : x;
  }
  __syncthreads();
  if (threadIdx.x == 0) {
    i128 carry = 0;
    for (int j = 0; j < n + SPARE; j++) {
      const i128 x = digits[j];
      carry += x & 255, digits[j] = carry & 255, carry = (carry >> 8) + (x >> 8);
    }
    i128 by = wide(*divisor), rest = carry & (by - 1);
    for (int j = n + SPARE; j--;) {
      u32 bits = digits[j];
#pragma unroll
      for (int b = 0; b < 8; b++) {
        const i128 twice = 2 * rest | (bits >> 7 & 1), less = twice - by;
        rest = less < 0 ? twice : less, bits = 2 * bits + (less >= 0);
      }
      digits[j] = bits;
    }
    rests[blockIdx.x] = narrow(rest);
  }
  __syncthreads();
  for (int b = threadIdx.x; b < width; b += blockDim.x) out[blockIdx.x * width + b] = Fe{u32(digits[b / 8]) >> b % 8 & 1};
}

}  // namespace

bool modq::registerPrime(const void *symbol) { return symbols().push_back(symbol), true; }
u128 drawnPrime() { return fieldSize(); }

INSTRUCTION(prime) {
  REQUIRE(c.buffer(j["out"]).n == 2 * Prime::REACH + 1);
  return [&c, out = c.at<Fe>(j["out"]), kept = c.state<Powers>().p, first = j["first"].num()] {
    if (!c.mayWait) c.barrier();  // Cards that share a GPU share its constants too.
    primeOnHost = Prime::of(search(c, c.coins(first)), kept + Prime::REACH);
    for (const void *symbol : symbols()) CUDA(cudaMemcpyToSymbolAsync(symbol, &primeOnHost, sizeof(Prime), 0, cudaMemcpyHostToDevice, c.stream));
    powersOfTwo<<<Prime::REACH / 64, 128, 0, c.stream>>>(out, kept);
    if (!c.mayWait) c.barrier();
  };
}

INSTRUCTION(divide) {
  const i64 count = j["count"].num(), n = j["n"].num(), width = j["width"].num();
  REQUIRE(n <= MOST_DIGITS && width <= 8 * n);
  return [=, &c, out = c.at<Fe>(j["out"]), rest = c.at<Fe>(j["rest"]), in = c.at<Fe>(j["in"]), by = c.at<Fe>(j["by"])] {
    if (count) divideKernel<<<count, 128, 0, c.stream>>>(out, rest, in, by, n, width);
  };
}
