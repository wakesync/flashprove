// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Folds a table's forms over its chunks and slots, from the codes.
#define MOD_Q
#include "factors.cuh"

namespace exact {
namespace {

// D, from the top word alone.
struct Whole : Factor<WORDS, 10, 1, true> {
  static bool is(const Part &p) { return p.which == Part::D; }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{(e.words[0].at[i] >> 22) ^ 512}}; }
};

struct FoldJob {
  Part part;
  int factor;
  const Fe *weights, *aids;
  Fe *out;
  u32 own;  // as in Shape
};

// The slots are those of all J2 places. Those past the first "own" are padding, and repeat the last of these.
struct Shape {
  u32 J1, A, slots, own;

  HD u32 count() const { return J1 * own; }
  HD u32 slot(u32 i, u32 stride) const { return i / own * stride + i % own; }
};

constexpr int WARPS = 8, AHEAD = 4, MOST_TERMS = 1280, MOST_AIDS = 1024;

struct Terms {
  Fe weights[MOST_TERMS], aids[MOST_AIDS];
  u32 runs[MOST_TERMS];
};

// Adds the next terms. A warp has one a at a time. Its four quarters take turns among the slots, and a thread has four lanes.
template <class F> DEVICE void foldQuickly(const FoldJob &job, Shape s, u32 first, u32 end, u32 done, Terms &terms) {
  static_assert(F::AIDS <= MOST_AIDS);
  const u32 lane = threadIdx.x % 32, count = roundUp(min(s.count() - done, MOST_TERMS), 4 * AHEAD);
  for (int i = threadIdx.x; i < F::AIDS; i += 32 * WARPS) terms.aids[i] = job.aids[i];
  for (u32 i = done + threadIdx.x; i < done + count; i += 32 * WARPS) {
    Fe weight(0);
    for (int k = i >= s.count() ? 0 : (i + 1) % s.own ? 1 : 1 + s.slots - s.own; k--;) weight += job.weights[s.slot(i, s.slots) + k];
    terms.weights[i - done] = weight, terms.runs[i - done] = 8 * s.slot(min(i, s.count() - 1), s.A * s.slots);
  }
  __syncthreads();
  Fe raise(0);
  for (u32 i = lane; i < count; i += 32) raise += terms.weights[i];
  raise = F::RAISED ? warpSum(raise) * Fe(1ull << (F::BITS - 1)) : Fe(0);

  AnyCodes codes = job.part.codes;
  codes.words += (codes.site.words - 1) * codes.n;
  for (; first < end; first += WARPS) {
    const u32 a = min(first + threadIdx.x / 32, end - 1), start = 8 * a * s.slots + lane % 8;
    Products<F::M, F::BITS <= 16> sum[4];
#pragma unroll 1
    for (u32 term = lane / 8; term < count; term += 4 * AHEAD) {
      Entries<4, 1> entries[AHEAD];
      UNROLL for (int k = 0; k < AHEAD; k++) entries[k].aids = terms.aids, entries[k].read(codes, F::READS, start + terms.runs[term + 4 * k]);
      UNROLL for (int k = 0; k < AHEAD; k++) {
        auto &e = entries[k];
        if (const u32 boxed = boxedAmong<F, 4>(e, 0)) {
          UNROLL for (int i = 0; i < 4; i++) {
            if (boxed >> i & 1) e.words[0].at[i] = job.part.codes.box(4ll * (start + terms.runs[term + 4 * k]) + i, e.words[0].at[i])[0];
          }
        }
        UNROLL for (int i = 0; i < 4; i++) sum[i].add(residueAt(terms.weights + term + 4 * k), F::mantissa(e, i));
      }
    }
    const Fe total = reduced(sumByLane<8>({sum[0].whole(), sum[1].whole(), sum[2].whole(), sum[3].whole()})) - raise;
    if (Fe &out = job.out[32 * a + lane % 8 * 4 + lane / 8]; first + threadIdx.x / 32 < end) out = done ? out + total : total;
  }
  __syncthreads();
}

DEVICE void foldSlowly(const FoldJob &job, Shape s, u32 first, u32 end) {
  for (u32 to = 32 * first + threadIdx.x; to < 32 * end; to += 32 * WARPS) {
    Fe sum(0);
    for (u32 i = 0; i < s.J1 * s.slots; i++)
      sum = mulAdd(job.weights[i], residueOf(job.part, 32ll * ((i / s.slots * s.A + to / 32) * s.slots + i % s.slots) + to % 32), sum);
    job.out[to] = sum;
  }
}

// Neighbouring blocks fold different forms of the same entries, which then come from the cache.
template <class... F> __global__ void __launch_bounds__(32 * WARPS, 3) formsKernel(const FoldJob *__restrict__ jobs, Shape s, u32 ofBlock) {
  __shared__ Terms terms;
  const FoldJob &job = jobs[blockIdx.x];
  const u32 first = blockIdx.y * ofBlock, end = min(first + ofBlock, s.A);
  s.own = job.own;
  if (job.factor == sizeof...(F)) return foldSlowly(job, s, first, end);
  for (u32 done = 0; done < s.count(); done += MOST_TERMS) {
    int factor = 0;
    (void)((job.factor == factor++ && (foldQuickly<F>(job, s, first, end, done, terms), true)) || ...);
  }
}

template <class... F> Step prepareForms(Card &c, const Json &args, const Json &bufs) {
  Shape s{u32(args["J1"].num()), u32(args["A"].num()), u32(args["J2"].num() * args["slots"].num())};
  const bool quick = c.option("plain-rounds", "0") == "0";
  std::vector<FoldJob> jobs;
  for (const Json &buffer : bufs) {
    if (!buffer.key.ends_with("_fold")) continue;
    const std::string role(buffer.key.substr(0, buffer.key.size() - 5));
    const AnyCodes codes(c, bufs, role.substr(0, 1), args["sites"][size_t(role[0] - '0')].text);
    REQUIRE(codes.n == 32ll * s.J1 * s.A * s.slots && codes.n < 1ll << 34);
    FoldJob job{{Part::named(role.substr(1)), codes}, 0, c.at<Fe>(bufs[role + "_weights"]), nullptr, c.at<Fe>(buffer)};
    (void)((quick && F::is(job.part) ? (job.aids = aidsOf<F>(c), true) : (job.factor++, false)) || ...);
    if (codes.row != 32 * s.slots) codes.readsAllPadding(c);
    job.own = codes.row == 32 * s.slots ? std::min(codes.live / 32 + 1, s.slots) : s.slots, jobs.push_back(job);
  }
  const u32 ofBlock = roundUp(ceilDiv(s.A * jobs.size(), 18 * c.sms), WARPS);
  return [=, &c, all = c.constant(jobs), blocks = dim3(jobs.size(), ceilDiv(s.A, ofBlock))] { formsKernel<F...><<<blocks, 32 * WARPS, 0, c.stream>>>(all, s, ofBlock); };
}

template <Kind KIND> using Line = OfCell<Part::LINE, KIND, 16, false>;
template <Part::Which WHICH> using Flag = OfCell<WHICH, EXP, 1, false, KEYS>;

}  // namespace

CALL(exact_fold) {
  return prepareForms<Whole, StoreEdge, Size<STORE>, Line<EXP>, Size<EXP>, Flag<Part::HIGHEST>, Flag<Part::MASKED>, GateEdge, GateLine,
#ifdef HYBRID
                      SquareEdge, Root<Part::SIZE>, LowKey<SQUARE>::AsWord, LowSquare::AsWord,
                      OfCell<Part::LINE, WHOLE, 16, true>, OfCell<Part::SIZE, WHOLE, 15, true>, OfCell<Part::HIGHEST, WHOLE, 1, false, KEYS>,
#endif
                      Line<FRACTION>>(c, j["args"], j["bufs"]);
}

}  // namespace exact
