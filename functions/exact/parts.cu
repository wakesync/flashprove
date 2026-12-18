// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Residues modulo the tick's prime, written out.
#define MOD_Q
#include "forms.h"
#include "parts.cuh"

namespace exact {

Part::Which Part::named(std::string_view name) {
  static const std::string_view names[] = {"psi",  "distance", "D",    "B",    "B1",       "B2",    "E",       "E1",     "E2",
                                           "edge", "line",     "size", "rate", "mantissa", "value", "highest", "masked", "sum", IF_HYBRID("", "F2")};
  const auto found = std::ranges::find(names, name);
  REQUIRE(found != std::end(names));
  return Which(found - names);
}

static Part partFrom(Card &c, const Json &args, const Json &bufs) {
  return {Part::named(args["part"].text), {c, bufs, "", args["site"].text}};
}

std::optional<Part> Part::of(Card &c, const View &v) {
  if (!v.form || !v.form->has("site") || MORE != c.hybrid()) return {};
  return partFrom(c, *v.form, *v.form);
}

static __global__ void partKernel(Part part, Fe *out) {
  const i64 i = (i64)blockIdx.x * blockDim.x + threadIdx.x;
  if (i < part.codes.n) out[i] = residueOf(part, i);
}

static Step partInto(Card &c, const Part &part, Fe *out, i64 n) {
  REQUIRE(n == part.codes.n);
  return [=, &c] { partKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(part, out); };
}

CALL(exact_part) {
  const Json &bufs = j["bufs"];
  return bufs.has("out") ? partInto(c, partFrom(c, j["args"], bufs), c.at<Fe>(bufs["out"]), c.buffer(bufs["out"]).n) : Step();
}

#ifdef WRITE_OUT
WRITE_OUT(part) {
  const auto part = Part::of(c, v);
  if (!part) return {};
  Fe *room = c.scratch<Fe>(v.b->n);
  v.p = room + v.o + v.c * c.id, v.form = nullptr;
  return partInto(c, *part, room, v.b->n);
}
#endif

#ifdef HYBRID
IS_LEVEL(part) {
  const auto part = Part::of(c, v);
  return part && !part->codes.live && c.config().has("hollow");
}

static __global__ void numbersKernel(const std::pair<Part, Fe *> *all) { *all[blockIdx.x].second = residueOf(all[blockIdx.x].first, 0); }

WRITE_NUMBERS(part) {
  std::vector<std::pair<Part, Fe *>> parts;
  for (auto &[view, out] : all) parts.emplace_back(*Part::of(c, view), (Fe *)out);
  return [&c, n = parts.size(), parts = c.constant(parts)] { numbersKernel<<<n, 1, 0, c.stream>>>(parts); };
}
#endif

static __global__ void rowWordsKernel(const u32 *table, int stride, int count, Fe *out, i64 n) {
  const i64 i = (i64)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n) return;
  Fe x(0);
#pragma unroll 8
  for (int j = count - 1; j >= 0; j--) x = reduceShort(wide(x) << 32 | table[i * stride + j], x.hi >> 32);
  out[i] = x;
}

CALL(exact_words) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const i64 stride = args["words"].num(), first = args["first"].num(), count = args["count"].num(), n = c.buffer(bufs["out"]).n;
  REQUIRE(first + count <= stride && n * stride <= c.buffer(bufs["table"]).n);
  const u32 *table = c.at<u32>(bufs["table"]) + first;
  Fe *out = c.at<Fe>(bufs["out"]);
  return [=, &c] { rowWordsKernel<<<ceilDiv(n, 128), 128, 0, c.stream>>>(table, stride, count, out, n); };
}

}  // namespace exact
