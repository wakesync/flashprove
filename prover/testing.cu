// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// For comparing provers (cpu/TRACE.md): traces, dumps, replayed calls and noise.
#include <cstring>
#include <fstream>

#include "../third_party/splitmix64/mix.h"
#include "files.h"
#include "runtime.h"

namespace {

__global__ void noiseKernel(u8 *out, Buffer::Kind kind, i64 n, int digits, bool bf16, u64 seed, u64 range, u64 bound, bool positive) {
  i64 i = blockIdx.x * (i64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  u64 x = mix(seed + i);
  if (kind == Buffer::Field) {
    ((Fe *)out)[i] = reduceShort(wide({mix(seed + 2 * i), mix(seed + 2 * i + 1)}), 0);
  } else if (kind == Buffer::G127) {
    ((Fe *)out)[i] = {mix(seed + 2 * i), mix(seed + 2 * i + 1) << 1 >> 1};
  } else if (bf16) {
    ((u16 *)out)[i] = range > 256 ? (x & 0x8000) | (x >> 16) % 0x7f80 : (x & 0x83ff) | 0x3c00;
  } else if (kind == Buffer::Int) {
    i64 value = (x & (range - 1)) - range / 2 * !positive;
    for (int d = 0; d < digits; d++, value = (value + 128) >> 8) out[d * n + i] = value;
  } else if (kind == Buffer::Raw) {
    out[i] = x;
  } else {
    ((u32 *)out)[i] = kind == Buffer::List ? x % bound : x;
  }
}

__global__ void checksumKernel(unsigned long long *out, const u32 *words, size_t bytes) {
  u64 sum = 0;
  for (size_t i = blockIdx.x * blockDim.x + threadIdx.x; 4 * i < bytes; i += gridDim.x * blockDim.x) {
    u32 mask = 4 * i + 4 <= bytes ? ~0u : (1u << bytes % 4 * 8) - 1;
    sum += (words[i] & mask) * (mix(i) | 1);
  }
  atomicAdd(out, sum);
}

// Line by line, so that a run that fails leaves its trace.
FILE *traceFile() {
  static FILE *file = [] {
    FILE *f = fopen(mine(options[given("trace") ? "trace" : "last-sums"]).c_str(), "w");
    REQUIRE(f);
    setlinebuf(f);
    return f;
  }();
  return file;
}

void trace(Card &c, int number, const std::string &op, const Buffer &b) {
  auto *sum = &((Control *)c.arenas[c.id])->checksum;
  CUDA(cudaMemsetAsync(sum, 0, 8, c.stream));
  checksumKernel<<<std::min<i64>(b.bytes / 16384 + 1, 1024), 256, 0, c.stream>>>(sum, (u32 *)(c.arenas[c.id] + offsetOf(&b)), b.bytes);
  const u64 *sums = (const u64 *)c.fetch(sum, 8, true);
  if (c.id) return;
  // Cards that disagree on a shared buffer all show, so the line won't match.
  bool all = b.each || std::count(sums, sums + c.cards, sums[0]) < c.cards;
  fprintf(traceFile(), "%d %s %s", number, op.c_str(), b.name.c_str());
  for (int k = 0; k < (all ? c.cards : 1); k++) fprintf(traceFile(), " %016lx", sums[k]);
  fputc('\n', traceFile());
}

void dump(Card &c, const Buffer &b) {
  std::string bytes(b.bytes, 0), name = b.name;
  std::ranges::replace(name, '/', '_');
  CUDA(cudaMemcpyAsync(bytes.data(), c.arenas[c.id] + offsetOf(&b), b.bytes, cudaMemcpyDeviceToHost, c.stream));
  CUDA(cudaStreamSynchronize(c.stream));
  for (int k = 0; k < (b.each ? c.cards : 1); k++) {
    if (k == c.id) std::ofstream(mine(c.path("proof") + "." + c.option("dump") + "." + name), k ? std::ios::app : std::ios::out) << bytes;
    c.hostBarrier();
  }
}

}  // namespace

Step traced(Card &c, Line &line, Step step) {
  return [&c, &line, step] {
    int fill = 0;
#ifdef LONG
    if (given("soil")) fill = 165;
#endif
    for (Block *b : line.uses)
      if (b->first == line.scratch.first && !b->fixed && b->upload == Block::Now) CUDA(cudaMemsetAsync(c.arenas[c.id] + b->offset, fill, b->bytes, c.stream));
    CUDA(cudaStreamSynchronize(c.stream));
    Digest before = c.transcript.s;
    if (step) step();
    CUDA(cudaStreamSynchronize(c.stream));
    for (Block *b : line.writes) {
      if (b->kind > Buffer::Raw || line.op == "call fetch" || line.op == "call unpark") continue;
      if (given("trace") && b->kind != Buffer::Raw && !b->units) trace(c, line.number, line.json["op"].str(), *b);
      if (c.option("dump") == std::to_string(line.number) || c.option("dump") == "last") dump(c, *b);
    }
    if (c.id || !given("trace") || !memcmp(&before, &c.transcript.s, sizeof before)) return;
    fprintf(traceFile(), "%d %s = ", line.number, line.json["op"].str().c_str());
    for (int i = 0; i < 32; i++) fprintf(traceFile(), "%02x", ((u8 *)&c.transcript.s)[i]);
    fputc('\n', traceFile());
  };
}

void traceAll(Card &c) {
  for (const Block &b : program.buffers)
    if (b.writers && b.kind < Buffer::Raw) trace(c, 0, "last", b);
}

Step replayed(Card &c, Line &line) {
  return [&c, &line] {
    for (const Json &role : line.json["writes"]) {
      if (!line.json["bufs"].has(role.text)) continue;
      const Buffer &b = c.buffer(line.json["bufs"][role.text]);
#ifdef LONG
      if (given("mend") && (b.kind == Buffer::Raw || b.units)) continue;
#endif
      std::string bytes(b.bytes, 0), path = options["replay"] + "/" + std::to_string(line.number) + "." + role.str();
#ifdef LONG
      if (given("mend") && !std::ifstream(path)) continue;
#endif
      if (!std::ifstream(path).seekg(b.each * c.id * b.bytes).read(bytes.data(), b.bytes)) fail("can't read %s", path.c_str());
      CUDA(cudaMemcpyAsync(c.arenas[c.id] + offsetOf(&b), bytes.data(), b.bytes, cudaMemcpyHostToDevice, c.stream));
    }
  };
}

CALL(noise) {
  View out = c.view(j["bufs"]["out"]);
  const Json &args = j["args"];
  u64 seed = mix(8 * args["seed"].num() + out.b->each * c.id), range = 1ull << args["width"].num(), bound = args["bound"].num(1);
  i64 n = out.b->kind == Buffer::Bits ? out.b->bytes / 4 : out.b->n;
  REQUIRE(!args.has("unit") || out.b->units);
  return [=, &c, &args] { noiseKernel<<<n / 256 + 1, 256, 0, c.stream>>>((u8 *)out.p, out.b->kind, n, out.b->digits, bool(out.b->bf16), seed, range, bound, args.has("unit")); };
}
