// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The codes at a copy's places, and its second entries.
#include "quick.cuh"

namespace exact {
namespace {

template <int L> __device__ __noinline__ Code<L> boxedSecond(Heap::Box box, Site site, Heap heap, u32 entry) {
  const int count = box.size();
  Long phi;
  phi.addWords(count, [&](int j) { return j + 1 < count ? box[count - 1 - j] : box[0] & PHI; }, 10 - 32 * count);
  return encodeLong<L>(site, heap, entry, phi, false);
}

template <int L> __global__ void __launch_bounds__(128) drawCodesKernel(Codes<L> in, const u32 *places, u32 run, Codes<L> out, Codes<L> second) {
  const i64 to = (blockIdx.x * 128ll + threadIdx.x) * 4;
  if (to >= out.n) return;
  const i64 from = in.source(places[(u32)to / run] * run + (u32)to % run);
  if (!out.words) *(u32 *)(out.keys + to) = *(u32 *)(in.keys + from), *(u64 *)(out.cells + to) = *(u64 *)(in.cells + from);
  if (!out.words) return;
  Code<L> code[4], fraction[4];
  in.read(from, code);
  UNROLL for (int v = 0; v < 4; v++) {
    Number<L> phi = {code[v].x, 10 - 32 * L};
    phi.m.w[L - 1] &= PHI, fraction[v] = second.template encode<FRACTION>(to + v, phi);
    int D = (i32)code[v].top() >> 22;
    if (code[v].boxed()) {
      const Heap::Box box = in.box(from + v, code[v].top()), copy = out.box(to + v, code[v].x.w[L - 1] = out.heap.take(to + v, box.size()));
      for (int j = 0; j <= box.size() / 4; j++) copy.unit(j) = box.unit(j);
      if (second.words) fraction[v] = boxedSecond<L>(box, second.site, second.heap, to + v);
      D = (i32)box[0] >> 22;
    }
    fraction[v].cell.key = D < 0 ? __popc((D >> 5) + 17) - 1 : __popc(max((D >> 5) - 1, 0));  // It carries the planes "short".
  }
  out.put(to, code);
  if (second.words) second.put(to, fraction);
}

__global__ void __launch_bounds__(128) drawBareKernel(Codes<2> in, const u32 *places, u32 run, Codes<3> out) {
  const u32 to = blockIdx.x * 128 + threadIdx.x;
  if (to >= out.n) return;
  const u32 from = in.source(places[to / run] * run + to % run);
  const Code<2> code = {{{in.words[from], in.top(from)}}, in.level(from)};
  if (!code.boxed()) return out.put(to, out.encode<SIGN>(to, in.distance(code) * numberOf<1>(in.factor(from), 0)));
  Long sum;
  AnyCodes(in).addDistance(sum, from, in.factor(from), 0), out.put(to, out.encode<SIGN>(to, sum));
}

}  // namespace

CALL(exact_draw) {
  const Json &bufs = j["bufs"];
  const std::string site = j["args"]["site"].str();
  const AnyCodes in(c, bufs, "in_", site), out(c, bufs, "", in.span ? "sums" : site);
  const AnyCodes second = bufs.has("second_distances") ? AnyCodes(c, bufs, "second_", site + "/second") : AnyCodes();
  const u32 run = j["args"]["run"].num(), *places = c.at<u32>(bufs["places"]);
  REQUIRE(run % 4 == 0 && out.n == run * c.buffer(bufs["places"]).n && (in.words || !out.words) && (in.keys || !out.keys));
  const Step survey = in.span ? in.survey(c, bufs["in_distances"].str()) : Step();
  if (in.span) return [=, &c] { survey(), out.clear(c), drawBareKernel<<<ceilDiv(out.n, 128), 128, 0, c.stream>>>(Codes<2>(in), places, run, Codes<3>(out)); };
  return withWords(in.site, [&]<int L> {
    return [=, &c] {
      out.clear(c), second.clear(c);
      drawCodesKernel<<<ceilDiv(out.n, 512), 128, 0, c.stream>>>(Codes<L>(in), places, run, Codes<L>(out), Codes<L>(second));
    };
  });
}

}  // namespace exact
