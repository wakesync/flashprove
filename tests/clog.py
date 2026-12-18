# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Turns a COPY of this tree into a test build that shakes out races: python3 tests/clog.py COPY, then make there.

With CLOG=n, a warp clogs its load-store unit behind one barrier in n. Proofs must keep their bytes (tests/clog.sh).

"""

import sys
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

HEADER = r"""#pragma once
#include <cuda_runtime.h>
#include <vector>
struct Clog { unsigned *junk; unsigned often; };
constexpr size_t JUNK_BYTES = 4ul << 27;
std::vector<cudaError_t (*)(Clog)> &clogSetters();
#ifdef __CUDACC__
#include <cuda_pipeline.h>
static __constant__ Clog clogWith;
static cudaError_t setClog(Clog s) { return cudaMemcpyToSymbol(clogWith, &s, sizeof s); }
static bool clogKnown = clogSetters().emplace_back(setClog);
static __device__ __forceinline__ void clog() {
  unsigned x;
  asm volatile("mov.u32 %0, %%clock;" : "=r"(x));
  if ((x *= 2654435761u) >= clogWith.often) return;
  x += threadIdx.x * 0x9e3779b9u;
#pragma unroll 1
  for (int i = 0; i < 32; i++) {
    x = x * 1664525u + 1013904223u;
    asm volatile("red.global.add.u32 [%0], 1;" ::"l"(clogWith.junk + (x >> 5)));
  }
}
static __device__ __forceinline__ void cloggedThreads() { __syncthreads(), clog(); }
static __device__ __forceinline__ void cloggedWarp(unsigned mask = ~0u) { __syncwarp(mask), clog(), __syncwarp(mask); }
static __device__ __forceinline__ void cloggedCommit() { __pipeline_commit(), clog(); }
#define __syncthreads cloggedThreads
#define __syncwarp cloggedWarp
#define __pipeline_commit cloggedCommit
#endif
"""
START = """  if (const char *n = getenv("CLOG"); n && atoi(n) > 0) {
    Clog s{nullptr, ~0u / atoi(n)};
    CUDA(cudaMalloc(&s.junk, JUNK_BYTES));
    CUDA(cudaMemset(s.junk, 0, JUNK_BYTES));
    for (auto set : clogSetters()) CUDA(set(s));
  }
"""
SETTERS = '#include "clog.h"\nstd::vector<cudaError_t (*)(Clog)> &clogSetters() { static std::vector<cudaError_t (*)(Clog)> all; return all; }\n'
OFF = "\n#undef __syncthreads\n#undef __syncwarp\nnamespace {\n"  # In rings only the warps that fill are clogged.


def change(name, old, new):
    text = (copy / name).read_text()
    assert text.count(old) == 1, (name, old)
    (copy / name).write_text(text.replace(old, new))


if (copy := Path(sys.argv[1]).resolve()) == Path(__file__).resolve().parent.parent:
    sys.exit(__doc__)
with open(copy / "prover/clog.h", "x") as file:  # Only a fresh copy of the tree has the folder and lacks the file.
    file.write(HEADER)
change("Makefile", "-lineinfo", "-include prover/clog.h")
change("prover/main.cpp", "static void drive(int id) try {", SETTERS + "static void drive(int id) try {")
change("prover/main.cpp", "  int least, greatest;\n", START + "  int least, greatest;\n")
change("prover/sums.cu", "\nnamespace {\n", OFF)
change("prover/lanes.cu", "\nnamespace {\n", OFF)
change("prover/sums.cu", "ptx::mbarrier_arrive(ring.full + stage);", "ptx::mbarrier_arrive(ring.full + stage), clog();")
change("prover/lanes.cu", "    signal(FULL);", "    signal(FULL), clog(), __syncwarp();")
change("functions/ints/contract.cuh", "NamedBarrier::sync(256, 0);", "NamedBarrier::sync(256, 0), __syncwarp();")
