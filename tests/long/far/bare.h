// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Just enough of a machine for the calls of functions/far/rounds.cu.
#pragma once
#include <chrono>
#include <cmath>
#include <cstdarg>
#include <cstdio>
#include <utility>

#include "../../../third_party/splitmix64/mix.h"
#include "chain/g127.h"
#include "chain/units.h"

template <class T> T *onCard(size_t n) {
  T *p;
  return CUDA(cudaMalloc(&p, n * sizeof(T) + !n)), p;
}
std::map<std::string, Buffer> buffers;
std::map<std::string, std::string> given;
Json settings;

void fail(const char *format, ...) {
  va_list rest;
  va_start(rest, format), vprintf(format, rest), puts("");
  cudaDeviceSynchronize();
  exit(1);
}
Prepare &instruction(const std::string &name) {
  static std::map<std::string, Prepare> all;
  return all[name];
}
bool registerInstruction(const std::string &name, Prepare prepare, Domain) { return instruction(name) = prepare; }
const Json &Card::config() const { return settings; }
bool Card::toy() const { return false; }
void Card::barrier() {}
std::string Card::option(const std::string &name, const std::string &missing) const { return given.count(name) ? given[name] : missing; }
const Buffer &Card::buffer(const Json &name) const { return buffers[name.str()]; }
View Card::view(const Json &name) const { return {.p = (void *)buffer(name).offset}; }
// A store grows by one array at a time. Each gets memory of its own, so that a sanitizer sees its ends.
void *Card::hostRoom(size_t bytes) const {
  void *p;
  CUDA(cudaMallocHost(&p, bytes));
  return p;
}
void *Card::hold(const Json &name, size_t bytes) {
  size_t before = std::exchange(buffers[name.str()].bytes, bytes);
  return onCard<u8>(bytes - before) - before;
}
void *Card::scratchBytes(size_t bytes) { return onCard<u8>(bytes); }
const void *Card::constantBytes(const void *data, size_t bytes) {
  void *p = onCard<u8>(bytes);
  return CUDA(cudaMemcpy(p, data, bytes, cudaMemcpyHostToDevice)), p;
}
const u8 *Card::fetch(const void *from, size_t bytes, bool) {
  static u8 room[4096];
  return CUDA(cudaMemcpy(room, from, bytes, cudaMemcpyDeviceToHost)), room;
}

template <class T> T *declare(const std::string &name, i64 n) { return buffers[name].n = n, (T *)(buffers[name].offset = (size_t)onCard<T>(n)); }
Json parse(const char *format, auto... values) {
  char *text;
  REQUIRE(asprintf(&text, format, values...) > 0);
  return Json::parse(text);
}
template <class F> __global__ void eachKernel(i64 n, F f) {
  if (i64 i = blockIdx.x * 256ll + threadIdx.x; i < n) f(i);
}
template <class F> void each(i64 n, F f) { eachKernel<<<ceilDiv(n, 256), 256>>>(n, f), CUDA(cudaGetLastError()); }

HD u64 noise(u64 seed, u64 i) { return mix(seed << 40 ^ i); }
HD Bin element(int seed, i64 i) { return {noise(seed, 2 * i), noise(seed, 2 * i + 1) >> 1}; }
inline Marks *marks = new Marks{};
inline u32 markFor(const std::string &) { return 1; }
