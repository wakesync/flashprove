// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls of a safeguard (spec/ENDS.md section 6).
#include "requests.h"

namespace {

constexpr int STATES = 64;

// A warp takes one place.
__global__ void numbersKernel(u32 *planes, const Fe *values, int R) {
  u128 value = wide(values[blockIdx.x * 32ll + threadIdx.x]);
  for (int row = 0; row < R; row++, value /= 2) planes[(i64)blockIdx.x * R + row] = __ballot_sync(~0u, value & 1);
}

__global__ void questionKernel(u32 *tokens, const u32 *steps, const Fe *question) {
  const int row = blockIdx.x * 32 + threadIdx.x;
  tokens[row] += question[steps[row]].lo;
}

// A thread takes one run of one pattern through a slot. Bit 0 of a row's flags says that it is judged, and bit 1 + i that run i begins.
#ifdef LONG
__global__ void patternsKernel(u32 *states, const u32 *flags, const u8 *steps, const u32 *parents, int rows, const u8 *starts) {
#else
__global__ void patternsKernel(u32 *states, const u32 *flags, const u8 *steps, const u32 *parents, int rows) {
#endif
  auto stored = [&](u32 row) -> u32 & { return states[((row / 32 * blockDim.y + threadIdx.y) * blockDim.x + threadIdx.x) * 32 + row % 32]; };
  auto step = [&](i64 row, u32 state) { return steps[(row * blockDim.x + threadIdx.x) * STATES + state] % STATES; };
#ifdef LONG
  for (u32 first = blockIdx.x * rows, row = first, state = starts ? starts[blockIdx.x * blockDim.x + threadIdx.x] : 0; row < first + rows; row++) {
#else
  for (u32 first = blockIdx.x * rows, row = first, state = 0; row < first + rows; row++) {
#endif
    if (flags[row] & 2 << threadIdx.y) {
      state = 0;
    } else if (parents && row % 32 == 0) {
      const u32 before = first + 32 * parents[row / 32] + 31;
      state = step(before, stored(before));
    }
    state = step(row, stored(row) = state);
  }
}

#ifdef LONG
// Where requests take several slots, all cards learn where each state leads in each slot, and so where their own runs start.
__global__ void leadsKernel(Peers<u8> leads, int cards, const i64 *chunks, const u32 *flags, const u8 *steps, int rows) {
  u32 state = threadIdx.y;
  for (i64 row = blockIdx.x * rows; row < (blockIdx.x + 1) * rows; row++) state = steps[(row * blockDim.x + threadIdx.x) * STATES + (flags[row] & 2 ? 0 : state)] % STATES;
  for (int k = 0; k < cards; k++) leads.p[k][(chunks[blockIdx.x] * blockDim.x + threadIdx.x) * STATES + threadIdx.y] = state;
}

__global__ void startsKernel(u8 *starts, const u8 *leads, const i64 *chunks, int parts) {
  u32 state = 0;
  for (i64 chunk = chunks[blockIdx.x] / parts * parts; chunk < chunks[blockIdx.x]; chunk++) state = leads[(chunk * blockDim.x + threadIdx.x) * STATES + state];
  starts[blockIdx.x * blockDim.x + threadIdx.x] = state;
}

#endif
// The row of a span at which a question ends, or else its last. A span has at most one.
__global__ void closingKernel(u32 *rows, const u32 *steps, u32 step) {
  const u32 found = __ballot_sync(~0u, steps[blockIdx.x * 32 + threadIdx.x] == step);
  rows[blockIdx.x] = blockIdx.x * 32 + __ffs(found | 1u << 31) - 1;
}

// A warp takes one row. The answer is the first largest rounded logit, in the order of "ranked" (safeguard.py). Without it the all-clear word wins a tie.
template <class T>
__global__ void answerKernel(u32 *next, const T *logits, const u32 *rows, const u32 *steps, i64 lines, int used, u32 step, int clear, int cut, int ranked) {
  logits += blockIdx.x * lines;
  auto rank = [&](int v) { return ranked ? v % ranked * lines + v : v == clear ? -1 : v; };
  T best = logits[clear] >> cut;
  int word = clear;
  auto offer = [&](T other, int its) {
    if (other > best || other == best && rank(its) < rank(word)) best = other, word = its;
  };
#pragma unroll 8
  for (int v = threadIdx.x; v < used; v += 32) offer(logits[v] >> cut, v);
  for (int s = 16; s; s /= 2) {
    const T other = __shfl_xor_sync(~0u, best, s);
    offer(other, __shfl_xor_sync(~0u, word, s));
  }
  if (steps[rows[blockIdx.x]] == step) next[rows[blockIdx.x]] = word;
}

template <class T> Step prepareAnswer(Card &c, const Json &args, const Json &bufs) {
  u32 *next = c.at<u32>(bufs["next"]), *rows = c.at<u32>(bufs["rows"]), *steps = c.at<u32>(bufs["steps"]);
  const i64 count = args["rows"].num(), lines = c.buffer(bufs["logits"]).n / sizeof(T) / count;
  const int used = args["used"].num(), step = args["step"].num(), clear = args["clear"].num(), cut = args["unit"].num() - SCORE_UNIT;
  const T *logits = c.at<T>(bufs["logits"]);
  REQUIRE(clear < used);
  return [=, &c, ranked = args["ranked"].num(0)] { answerKernel<<<count, 32, 0, c.stream>>>(next, logits, rows, steps, lines, used, step, clear, cut, ranked); };
}

}  // namespace

CALL(ends_numbers) {
  const View table = c.view(j["bufs"]["table"]), values = c.view(j["bufs"]["values"]);
  const i64 places = values.b->n / 32;
  return [=, &c] { numbersKernel<<<places, 32, 0, c.stream>>>((u32 *)table.p, (Fe *)values.p, table.b->n / places); };
}

CALL(ends_question) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const i64 rows = args["rows"].num(), n = c.buffer(bufs["steps"]).n, length = c.buffer(bufs["question"]).n - 2;
  u32 *tokens = c.at<u32>(bufs["tokens"]), *out = c.at<u32>(bufs["steps"]);
  const Fe *question = c.at<Fe>(bufs["question"]);
  return [=, &c, &args] {
    const Fe *words = (const Fe *)c.fetch(question, (length + 2) * sizeof(Fe), false);
    for (int i = 0; i < length + 2; i++) REQUIRE(wide(words[i]) < (u128)args["vocabulary"].num());
    std::vector<u32> steps(n);
    for (i64 slot = 0; slot < n / rows; slot++) {
      const std::vector<Span> spans = spansOf(c, c.id, slot, args["spans"].num(1), rows);
      for (i64 row = 0; row < rows; row++) {
        const auto [r, first] = spans[row / 32];
        if (!r) continue;
        const i64 last = 32 * first + r->tokens.size() - 1;
#ifdef LONG
        const Json &config = c.config();
        const bool spread = config["spread"].flag();
        if (spread || config.has("chunks")) {
          if (config["layout"].flag() ? r->extra < length : std::ssize(r->tokens) + length > (spread ? c.cards * rows : config["length"].num())) fail("a request has no room for the question");
        } else
#endif
        if (last + length >= rows || spans[(last + length) / 32].request != r) fail("a request has no room for the question");
        steps[slot * rows + row] = std::clamp<i64>(row - last, 0, length + 1);
      }
    }
    c.upload(out, steps);
    questionKernel<<<n / 32, 32, 0, c.stream>>>(tokens, out, question);
  };
}

CALL(ends_patterns) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const i64 rows = args["rows"].num(), n = c.buffer(bufs["flags"]).n, runs = 1 + bufs.has("parent");
  const size_t question = args["question"].num();  // If it is given, the flags from bit 3 on point to a mark (model.py).
  const dim3 block(c.buffer(bufs["states"]).n / n / runs, runs);
  const u32 *parents = bufs.has("parent") ? c.at<u32>(bufs["parent"]) : nullptr;
#ifdef LONG
  const bool spread = c.config()["spread"].flag();
  const i64 parts = spread ? c.cards : c.config().has("chunks") ? c.config()["length"].num() / rows : 0;
  std::vector<i64> numbers = c.config()["chunks"].nums();
  for (i64 i = 0; spread && i < c.cards * n / rows; i++) numbers.push_back(i % (n / rows) * c.cards + i / (n / rows));
  u8 *leads = parts ? c.scratch<u8>(c.cards * n / rows * block.x * STATES) : nullptr, *starts = parts ? c.scratch<u8>(n / rows * block.x) : nullptr;
  const i64 *chunks = parts ? c.constant(numbers) + c.id * n / rows : nullptr;
  const Peers<u8> all = c.peers(leads);
#endif
  return [=, &c, &args, states = c.at<u32>(bufs["states"]), out = c.at<u32>(bufs["flags"]), steps = c.at<u8>(bufs["steps"])] {
    std::vector<u32> flags;
    for (i64 slot = 0; slot < n / rows; slot++) {
      const std::vector<Span> spans = spansOf(c, c.id, slot, args["spans"].num(1), rows);
      for (i64 row = 0; row < rows; row++) {
        const auto [r, first] = spans[row / 32];
        const size_t t = row - 32 * first;
        flags.push_back((r && r->prompt <= t + 1 && t + 2 <= r->tokens.size()) + 2 * (r && t == r->prompt) + 6 * (t == 0));
        if (question) flags.back() += 8 * (r && r->piece() && t + 1 == r->tokens.size() + question ? 0 : flags.back() % 2 ? 1 : 63);
      }
    }
    c.upload(out, flags);
#ifdef LONG
    if (parts) {
      c.barrier();
      leadsKernel<<<n / rows, dim3(block.x, STATES), 0, c.stream>>>(all, c.cards, chunks, out, steps, rows);
      c.barrier();
      startsKernel<<<n / rows, block.x, 0, c.stream>>>(starts, leads, chunks, parts);
    }
    patternsKernel<<<n / rows, block, 0, c.stream>>>(states, out, steps, parents, rows, starts);
#else
    patternsKernel<<<n / rows, block, 0, c.stream>>>(states, out, steps, parents, rows);
#endif
  };
}

CALL(ends_closing) {
  const View rows = c.view(j["bufs"]["rows"]);
  return [=, &c, steps = c.at<u32>(j["bufs"]["steps"]), step = j["args"]["step"].num()] {
    closingKernel<<<rows.b->n, 32, 0, c.stream>>>((u32 *)rows.p, steps, step);
  };
}

CALL(ends_answer) {
  REQUIRE(j["args"]["width"].num() <= 32);
  return prepareAnswer<int>(c, j["args"], j["bufs"]);
}
