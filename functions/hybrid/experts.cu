// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The products of a layer with several experts a token. A token has a row for each pick, and tokens go in a few rounds.
#include "../exact/linear.cuh"

namespace exact {

// An exported name keeps the process number out of this file's names, so that all builds get the same kernels.
void experts() {}

namespace {

// a += b, at the larger exponent. False if that drops a bit. Both need a spare bit at the top.
DEVICE bool tryAdd(Number<4> &a, const Number<4> &b) {
  Words<4> coarse = a.m, fine = b.m;
  if (a.e < b.e) coarse = b.m, fine = a.m;
  const int by = min(abs(a.e - b.e), 127);
  a = {coarse + (fine >> by), max(a.e, b.e)};
  return fine.lowest() >= by;
}

// A running total keeps the top 122 bits. Each term is under 2^BITS.
template <int BITS, int N> DEVICE u32 addFour(Number<4> (&totals)[4], const Number<N> (&terms)[4]) {
  u32 lost = 0;
  UNROLL for (int v = 0; v < 4; v++) lost |= !tryAdd(totals[v], {terms[v].m.template resized<4>() << (121 - BITS), terms[v].e - (121 - BITS)}) << v;
  return lost;
}

DEVICE u32 addSquares(Number<4> (&totals)[4], const Sums<SQUARED> &in, u32 row, int j, Number<1> factor) {
  Number<3> sums[4];
  Number<4> terms[4];
  const u32 rare = in.load(row, j, sums);
  UNROLL for (int v = 0; v < 4; v++) terms[v] = scaled(sums[v].resized<4>(), factor);
  return rare | addFour<103>(totals, terms);
}

// Entries and rows count from a round's first.
template <Kind KIND, int L> struct InRounds {
  Target<KIND, L> to;
  u32 first;

  void clear(Card &c) const {
    if (!first) to.codes.clear(c);
  }
  DEVICE void pad(u32 i, bool all) const { to.pad(first + i, all); }
};

struct Squared : InRounds<SQUARE, 2> {
  Sums<PLAIN> in;
  u32 picks, live;
  const bool *padsAll;

  // A live pick's row is whole.
  DEVICE void pad(u32 i, bool all) const { to.pad(first + i, all || i / in.w.outputs % picks < live); }
  DEVICE u32 four(int row, int j, u32 i) const {
    if (row % picks >= live) return pad(i, *padsAll), 0;
    Number<2> sums[4];
    u32 rare = in.load(row, j, sums);
    to.put(first + i, rare, [&](int v) { return Number<3>{nudged(sums[v].m.resized<3>(), 28), sums[v].e - 28}; });
    return rare;
  }

  __device__ __noinline__ void one(int row, int j, u32 i, u32) const {
    Long sum;
    in.addWhole(sum, row, j), to.put(first + i, sum);
  }
};

struct Gathered : InRounds<STORE, 3> {
  Sums<SQUARED> in;
  u32 picks, live;
  const u32 *shares;

  DEVICE Number<1> share(u32 row) const { return fromBf16(__ldg(shares + row)); }

  DEVICE u32 four(int token, int j, u32 i) const {
    Number<4> totals[4];
    UNROLL for (auto &total : totals) total = numberOf<4>(0, -2000);
    u32 rare = 0;
#pragma unroll 1
    for (u32 row = token * picks, end = row + live; row < end; row++) in.prefetch(min(row + 2, end - 1), j), rare |= addSquares(totals, in, row, j, share(row));
    to.put(first + i, rare, [&](int v) { return totals[v]; });
    return rare;
  }

  __device__ __noinline__ void one(int token, int j, u32 i, u32) const {
    Long sum;
    for (u32 row = token * picks; row < token * picks + live; row++) in.addWhole(sum, row, j, share(row));
    to.put(first + i, sum);
  }
};

template <int L> struct Update : InRounds<STORE, L> {
  const u16 *stream;
  Sums<PLAIN> in[3];
  int count;
  Sums<SQUARED> squares;
  const u16 *lift;
  const Scaled *normed;  // by group, each with a factor for every token
  int groups, live;

  DEVICE Number<1> lifted() const { return fromBf16(lift ? __ldg(lift) : 0); }

  DEVICE u32 four(int row, int j, u32 i) const {
    const u64 old = __ldg((const u64 *)(stream + i));
    Number<4> totals[4];
    Number<3> sums[4];
    Number<2> terms[4];
    UNROLL for (int v = 0; v < 4; v++) {
      const Number<1> x = fromBf16(old >> 16 * v);
      totals[v] = {{{0, 0, 0, x.m.w[0] << 17}}, x.e - 113};
    }
    u32 rare = addSquares(totals, squares, row, j, lifted());
#pragma unroll 1
    for (int p = 0; p < count; p++) rare |= in[p].load(row, j, terms), rare |= addFour<63>(totals, terms);
#pragma unroll 1
    for (int g = 0; g < live; g++) {
      normed[min(g + 1, live - 1)].sums.prefetch(row, j);
      rare |= normed[g].sums.load(row, j, sums);
      UNROLL for (auto &sum : sums) sum = scaled(sum, normed[g].factor(row * groups));
      rare |= addFour<93>(totals, sums);
    }
    this->to.put(this->first + i, rare, [&](int v) { return totals[v]; });
    return rare;
  }

  __device__ __noinline__ void one(int row, int j, u32 i, u32) const {
    Long sum(fromBf16(stream[i]));
    for (int p = 0; p < count; p++) in[p].addWhole(sum, row, j);
    for (int g = 0; g < live; g++) normed[g].sums.addWhole(sum, row, j, normed[g].factor(row * groups));
    squares.addWhole(sum, row, j, lifted()), this->to.put(this->first + i, sum);
  }
};

template <> constexpr int BLOCKS<Gathered> = 4;
template <int L> constexpr int BLOCKS<Update<L>> = 4;

// The tokens of a round, if each takes so much memory and so many coded rows.
int roundOf(const Card &c, int tokens, i64 bytes, i64 rows = 0) {
  const i64 most = c.toy() && tokens < 1024 ? 1 << 16 : i64(1e9 * std::stod(c.option("round", "4.2")));
  while (tokens % 8 == 0 && (tokens * bytes > most || tokens * rows > MOST_CODED)) tokens /= 2;
  return tokens;
}

// The sizes of a call that goes through the picks.
struct Picks {
  Card &c;
  const Json &b;
  const AnyCodes neurons;
  const int picks = c.config()["chosen"].num(), tokens = c.buffer(b["choice"]).n / picks, each = neurons.n / tokens / picks;
  const int live = neurons.row == u32(picks * each) ? ceilDiv(neurons.live, each) : picks;

  // job(sums, first token) codes a round's sums, in so many rows a token.
  template <int MODULI> Step through(const char *role, int inputs, int outputs, const u16 *x, const u8 *keys, int rows, auto job) const {
    Matrix experts(c, b[role], inputs, outputs, true);
    experts.lone = false;
    const Weights w(c, {experts});
    const int some = roundOf(c, tokens, picks * (outputs * BYTES<MODULI> + 2 * inputs), rows);
    std::vector<Step> steps;
    for (i64 first = 0; first < tokens && !w.n; first += some) steps.push_back(coding(c, some * rows, w.parts[0], job(Sums<MODULI>{.w = w.parts[0]}, first)));
    if (!w.n) return inTurn(steps);
    Product<MODULI> product(c, some * picks, inputs, outputs, true);
    product.routeBy(b["choice"], experts.experts * c.cards, picks, live, !keys);
    for (i64 first = 0; first < tokens; first += some) {
      const i64 at = first * inputs * (keys ? picks : 1), row = first * picks;
      steps.push_back([=] { product.route(w, x + at, (const u16 *)(keys + at), row); });
      steps.push_back(coding(c, some * rows, w.parts[0], job(product.sums(w, 0, x + at, (const u16 *)(keys + at), row), first)));
    }
    steps.push_back([&c = c] { c.barrier(); });
    return inTurn(steps);
  }
};

}  // namespace

CALL(experts_shared) {
  Normed n{c, j["bufs"]};
  n.product.emplace(c, n.tokens, n.width, std::max(c.buffer(n.b["shared_up"]).n, c.buffer(n.b["latent_in"]).n) / n.width);
  const Scaled shared = n.times({"shared_up"}, false, "shared_gain")[0];
  n.code(shared, Projection<SQUARE, 3>{shared, {c, n.b, "shared_", "shared"}});
  const Scaled latent = n.times({"latent_in"}, false, "latent_gain")[0];
  n.code(latent, Projection<STORE, 2>{latent, {c, n.b, "latent_", "latent"}});
  return inTurn(n.steps);
}

CALL(experts_picked) {
  const Json &b = j["bufs"];
  const Picks p{c, b, {c, b, "", "picked"}};
  bool *padsAll = c.scratch<bool>(1);
  const Step rounds = p.through<PLAIN>("picked_up", c.buffer(b["in"]).n / p.tokens, p.each, c.at<u16>(b["in"]), nullptr, p.picks, [&](auto sums, u32 first) {
    return Squared{{{c, b, "", "picked"}, first * p.picks * p.each}, sums, u32(p.picks), u32(p.live), padsAll};
  });
  return [=, &c] { CUDA(cudaMemsetAsync(padsAll, AnyCodes::padsAll(c), 1, c.stream)), rounds(); };
}

CALL(experts_gather) {
  const Json &b = j["bufs"];
  const Picks p{c, b, {c, b, "in_", "picked"}};
  const int outputs = c.buffer(b["out"]).n / p.tokens;
  return p.through<SQUARED>("picked_down", p.each, outputs, p.neurons.cells, p.neurons.keys, 1, [&](auto sums, u32 first) {
    return Gathered{{{c, b, "", "gathered"}, first * outputs}, sums, u32(p.picks), u32(p.live), c.at<u32>(b["share"]) + first * p.picks};
  });
}

// The stream plus all products that the call names. Those of absent weights take no memory.
CALL(hybrid_add) {
  const Json &b = j["bufs"];
  const std::string site = j["args"]["site"].str();
  const int width = c.config()["width"].num(), tokens = c.buffer(b["stream"]).n / width;
  const AnyCodes codes(c, b, "", site);
  REQUIRE(codes.n == (i64)tokens * width);
  Matrix row(nullptr, 0, width);
  row.n = codes.row == u32(width) ? codes.live : width;
  auto matrix = [&](const std::string &part, i64 entries) { return Matrix(c, b[part + "weights"], entries / tokens, width, part == "routed_"); };
  const int groups = b.has("scan_in") ? c.buffer(b["scan_factor"]).n / tokens : 0, some = roundOf(c, tokens, groups * width * BYTES<NORMED>);
  REQUIRE(!groups || !b.has("choice"));

  return withWords(codes.site, [&]<int L> {
    using Job = Update<std::clamp(L, 2, 3)>;
    std::vector<Job> jobs;
    std::vector<std::vector<Step>> rounds(tokens / some);
    for (u32 first = 0; first < codes.n; first += some * width) jobs.push_back({{{c, b, "", site}, first}, c.at<u16>(b["stream"]) + first});
    // A row of "gain" has so many entries.
    auto multiply = [&]<int MODULI>(const Matrix &a, int inputs, const u16 *x, const u16 *gain, int gains, auto take) {
      const Weights w(c, {a});
      if (!w.n) return;
      Product<MODULI> product(c, some, inputs, width);
      if (a.experts) product.routeBy(b["choice"]), rounds[0].push_back([=] { product.route(w, x, gain); });
      else rounds[0].push_back([=] { product.prepare(w); });
      for (size_t r = 0; r < rounds.size(); r++, x += some * a.inputs, gain += some * gains) {
        if (!a.experts) rounds[r].push_back([=] { product.multiply(w, x, gain, some); });
        take(jobs[r], product.sums(w, 0, x, gain));
      }
    };
    for (const Json &name : j["args"]["parts"]) {
      if (const std::string part = name.str(); part == "shared_") {
        const AnyCodes in(c, b, part, "shared");
        multiply.template operator()<SQUARED>(matrix(part, in.n), in.n / tokens, in.cells, (const u16 *)in.keys, in.n / tokens / 2, [&](Job &job, auto sums) { job.squares = sums, job.lift = c.at<u16>(b["shared_lift"]); });
      } else if (const Matrix a = matrix(part, c.buffer(b[part + "in"]).n); part != "scan_") {
        REQUIRE(jobs[0].count < 3);
        multiply.template operator()<PLAIN>(a, a.inputs, c.at<u16>(b[part + "in"]), nullptr, 0, [](Job &job, auto sums) { job.in[job.count++] = sums; });
      } else {
        std::vector<std::vector<Scaled>> all(jobs.size());
        for (int g = 0, each = a.inputs / groups; g < groups; g++) {
          Matrix own = a;
          own.p += g * each, own.k = std::clamp(a.k - g * each, 0, each);
          multiply.template operator()<NORMED>(own, each, c.at<u16>(b["scan_in"]) + g * each, c.at<u16>(b["scan_gain"]) + g * each, 0, [&](Job &job, auto sums) {
            all[&job - &jobs[0]].push_back({sums, c.at<u32>(b["scan_factor"]) + job.first / width * groups + g});
          });
        }
        for (Job &job : jobs) job.groups = groups, job.live = all[0].size(), job.normed = job.live ? c.constant(all[&job - &jobs[0]]) : nullptr;
      }
    }
    std::vector<Step> steps;
    for (size_t r = 0; r < rounds.size(); r++) steps.push_back(inTurn(rounds[r])), steps.push_back(coding(c, some, row, jobs[r]));
    if (b.has("choice")) steps.push_back([&c] { c.barrier(); });
    return inTurn(steps);
  });
}

}  // namespace exact
