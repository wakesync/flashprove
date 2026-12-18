// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A CUDA runtime that only counts memory, for fit.py and tests/long/memory.py. The functions that aren't here become "nothing".
#include <sys/mman.h>
#include <unistd.h>

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>

#include <cuda_runtime.h>

bool pinsAreReal = false;
static thread_local int device;
static thread_local std::map<void *, size_t> sizes;
static std::atomic<size_t> onCard[8], pinned;

static void *reserve(size_t n) {
  void *p = mmap(nullptr, n + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) fputs("The host gives no address space for the cards' stand-ins. Lift ulimit -d and -v, or allow overcommit.\n", stderr), _exit(1);
  return p;
}

[[gnu::destructor]] static void report() {
  printf("%.2f GB on the first card, without the driver's own; %.2f GB pinned on the host\n", onCard[0] / 1e9, pinned / 1e9);
}

extern "C" {
int nothing() { return 0; }
int madvise(void *, size_t, int) noexcept { return 0; }
int cublasLtMatmulAlgoGetHeuristic(void *, void *, void *, void *, void *, void *, void *, int count, void *results, int *found) {
  return memset(results, 0, 96 * count), *found = 1, 0;
}

cudaError_t cudaSetDevice(int number) { return device = number, cudaSuccess; }
cudaError_t cudaGetDevice(int *number) { return *number = device, cudaSuccess; }
cudaError_t cudaGetDeviceCount(int *n) { return *n = 8, cudaSuccess; }
cudaError_t cudaDeviceGetAttribute(int *x, cudaDeviceAttr what, int) { return *x = what == cudaDevAttrMultiProcessorCount ? 132 : 227 << 10, cudaSuccess; }
static thread_local const void *justSet;
cudaError_t cudaFuncSetAttribute(const void *kernel, cudaFuncAttribute, int) { return justSet = kernel, cudaSuccess; }
cudaError_t cudaFuncGetAttributes(cudaFuncAttributes *a, const void *kernel) {
  return *a = {.numRegs = kernel == justSet ? 128 : 168, .ptxVersion = 90}, cudaSuccess;  // as sums.cu and lanes.cu want
}
cudaError_t cudaOccupancyMaxActiveBlocksPerMultiprocessorWithFlags(int *n, const void *, int, size_t, unsigned) { return *n = 2, cudaSuccess; }
cudaError_t cudaOccupancyMaxActiveClusters(int *n, const void *, const cudaLaunchConfig_t *how) { return *n = 132 / (how->gridDim.x * how->gridDim.y), cudaSuccess; }
int describe(void *map) { return memset(map, 1, 128), 0; }
int cuTensorMapEncodeTiled(void *map) { return describe(map); }
cudaError_t cudaGetDriverEntryPointByVersion(const char *name, void **f, unsigned, unsigned long long, cudaDriverEntryPointQueryResult *result) {
  return *f = strstr(name, "TensorMap") ? (void *)describe : (void *)nothing, *result = cudaDriverEntryPointSuccess, cudaSuccess;
}

cudaError_t cudaMalloc(void **p, size_t n) { return onCard[device] += sizes[*p = reserve(n)] = n, cudaSuccess; }
cudaError_t cudaMallocManaged(void **p, size_t n, unsigned) { return *p = reserve(n), cudaSuccess; }
cudaError_t cudaFree(void *p) { return onCard[device] -= sizes[p], cudaSuccess; }
cudaError_t cudaMemGetInfo(size_t *left, size_t *all) { return *all = getenv("CARD_BYTES") ? atof(getenv("CARD_BYTES")) : 84e9, *left = *all - std::min<size_t>(*all, onCard[device]), cudaSuccess; }
cudaError_t cudaHostRegister(void *, size_t n, unsigned) { return pinned += n, cudaSuccess; }
cudaError_t cudaHostGetDevicePointer(void **seen, void *p, unsigned) { return *seen = p, cudaSuccess; }
cudaError_t cudaHostAlloc(void **p, size_t n, unsigned) { return cudaHostRegister(*p = reserve(n), n, 0); }
cudaError_t cudaMallocHost(void **p, size_t n) { return cudaHostAlloc(p, n, 0); }
}
