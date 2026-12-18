// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// With --sleeps a card's memory is given back between batches. It returns at the same address, which the loaded steps hold.
#include "arena.h"

#include <cuda.h>
#include <unistd.h>

#include "machine.h"

static void check(CUresult result) {
  if (const char *name; result) cuGetErrorName(result, &name), fail("the driver answers %s", name);
}

void Mapped::map(const std::set<int> &readers) {
  std::vector<CUmemAccessDesc> access;
  for (int device : readers) access.push_back({{CU_MEM_LOCATION_TYPE_DEVICE, device}, CU_MEM_ACCESS_FLAGS_PROT_READWRITE});
  if (!address) check(cuMemAddressReserve(&address, bytes + beyond, 0, 0, 0));
  check(cuMemMap(address, bytes, 0, handle, 0));
  check(cuMemSetAccess(address, bytes, access.data(), access.size()));
}

char *Mapped::take(int device, size_t least, const std::set<int> &readers) {
  const CUmemAllocationProp kind{CU_MEM_ALLOCATION_TYPE_PINNED, CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR, {CU_MEM_LOCATION_TYPE_DEVICE, device}};
  size_t grain;
  check(cuMemGetAllocationGranularity(&grain, &kind, CU_MEM_ALLOC_GRANULARITY_RECOMMENDED));
  check(cuMemCreate(&handle, bytes = roundUp(least, grain), &kind, 0));
  return map(readers), (char *)address;
}

char *Mapped::adopt(int device, size_t all, int file) {
  check(cuMemImportFromShareableHandle(&handle, (void *)(long)file, CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR));
  close(file), bytes = all;
  return map({device}), (char *)address;
}

int Mapped::share() const {
  int file;
  check(cuMemExportToShareableHandle(&file, handle, CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR, 0));
  return file;
}

void Mapped::release() { check(cuMemUnmap(address, bytes)), check(cuMemRelease(handle)); }
