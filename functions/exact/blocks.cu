// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Each block's sum of phi (1 - phi), and the first seven rounds of its sum-check.
//
// A block has one weight, so four rounds follow from integers that need no coins. For a *group* of 16 neighbours, a
// *point* takes along each of the four variables the first half, the second, or both. A block's *grid* has for each of the
// 81 points the sum, over its groups, of the square of the sum of phi there. Boxed entries count as 0 in it.
#define MOD_Q
#include "factors.cuh"
#include "product.h"

namespace exact {
namespace {

constexpr int POINTS = 81, NUMBERS = POINTS + 17;

template <int L> struct alignas(16) Grid {
  Words<2 * L> numbers[NUMBERS];  // then the sum of phi at each of a group's entries, and the count of groups
  u32 boxedRows[8];               // for each column of groups
};

struct Blocks {
  AnyCodes codes;
  u32 row, count;

  Blocks() = default;
  Blocks(const AnyCodes &codes, u32 row) : codes(codes), row(row), count(ceilDiv(codes.n, 32ll * row) * (row / 128)) { REQUIRE(row % codes.row == 0); }
  DEVICE u32 first(u32 block) const { return block / (row / 128) * 32 * row + block % (row / 128) * 128; }
};

// ---- Before the coins

// A sum of squares of numbers whose top words add up to less than 2^32.
template <int L> struct Squares {
  u64 apart[L][L] = {};  // products of words i and i + d

  DEVICE void add(const Words<L> &x) {
    UNROLL for (int d = 0; d < L; d++) {
#define MULTIPLY_ADD(carry, i) \
  asm volatile("{.reg .u32 l, h; mov.b64 {l, h}, %0; mad" carry ".lo.cc.u32 l, %1, %2, l; madc.hi.cc.u32 h, %1, %2, h; mov.b64 %0, {l, h};}" \
               : "+l"(apart[d][i]) : "r"(x.w[i]), "r"(x.w[i + d]))
      MULTIPLY_ADD("", 0);
      UNROLL for (int i = 1; i + d < L; i++) MULTIPLY_ADD("c", i);
    }
  }

  DEVICE Words<2 * L> value() const {
    Words<2 * L> total;
    UNROLL for (int d = L - 1; d >= 0; d--) {
      Words<2 * L> x = wordsOf<2 * L>(0);
      UNROLL for (int i = 0; i + d < L; i++) x.w[2 * i + d] = apart[d][i], x.w[2 * i + d + 1] = apart[d][i] >> 32;
      total = d == L - 1 ? x : (total << !d) + x;
    }
    return total;
  }
};

// The sum of phi (1 - phi) over boxed entries, without carries. Column t counts 2^(-32 t).
struct Columns {
  int used = 0;
  i64 column[2 * Heap::MOST + 1];

  DEVICE void add(Heap::Box box) {
    const int count = box.size();
    auto phi = [&](int i) { return shiftedUp(i + 1 < count ? box[i + 1] : 0, box[i], 10); };
    while (used <= 2 * count) column[used++] = 0;
    for (int i = 0; i < count; i++) {
      u64 word = phi(i), carry = 0;
#pragma unroll 1
      for (int j = count - 1; j >= 0; j--, carry >>= 32) column[i + j + 2] -= u32(carry += word * phi(j));
      column[i + 1] += word - carry;
    }
  }
};

// The points of two variables.
template <int L> DEVICE void forPoints(const Words<L> (&x)[4], auto use) {
  UNROLL for (int y = 0; y < 3; y++) {
    const Words<L> a = y < 2 ? x[2 * y % 4] : x[0] + x[2], b = y < 2 ? x[2 * y % 4 + 1] : x[1] + x[3];
    use(3 * y, a), use(3 * y + 1, b), use(3 * y + 2, a + b);
  }
}

template <int L> DEVICE void readFour(Words<L> (&x)[4], auto word) {
  UNROLL for (int l = 0; l < L; l++) {
    const uint4 four = *(const uint4 *)word(l);
    x[0].w[l] = four.x, x[1].w[l] = four.y, x[2].w[l] = four.z, x[3].w[l] = four.w;
  }
}

// Over the lanes that differ in the bits from FIRST to LAST.
template <int FIRST, int LAST, int N> DEVICE Words<N> overLanes(Words<N> x) {
  UNROLL for (int bit = FIRST; bit <= LAST; bit++) {
    Words<N> other;
    UNROLL for (int l = 0; l < N; l++) other.w[l] = __shfl_xor_sync(~0u, x.w[l], 1 << bit);
    x = x + other;
  }
  return x;
}

struct Squaring {
  Blocks blocks;
  u32 *table;
  void *grids;
};

// A warp has a block. Each thread reads four entries of a row and stages their nine points. Then four threads take
// each of the first eight through the next two variables, and all share the ninth.
template <int L> DEVICE void square(const Squaring &job, u32 block, int words, uint4 *room) {
  constexpr int AHEAD = 2;  // rows
  const auto staged = (u32(*)[9][L][32])room;
  const Blocks &blocks = job.blocks;
  const AnyCodes &codes = blocks.codes;
  const u32 lane = threadIdx.x, point = lane / 4, start = blocks.first(block), first = start + 4 * lane, n = codes.n;
  Grid<L> &grid = ((Grid<L> *)job.grids)[block];
  Squares<L> own[9], ofNinth, middle;
  Words<L> ahead[AHEAD][4], sums[4] = {};
  u32 boxedRows = 0;
  auto at = [&](u32 r) { return [&, r](int l) { return codes.words + l * codes.n + min(first + min(r, 31) * blocks.row, n - 4); }; };
  auto stage = [&](u32 r, int turn) {
    auto &next = ahead[turn % AHEAD];
    const u32 limit = first + r * blocks.row < n ? BOXED : 0;
    if (__any_sync(~0u, max(max(next[0].w[L - 1], next[1].w[L - 1]), max(next[2].w[L - 1], next[3].w[L - 1])) >= limit)) {
      UNROLL for (Words<L> &x : next) {
        if (x.w[L - 1] >= limit) x = wordsOf<L>(0), boxedRows |= limit >> 31 << r;
      }
    }
    UNROLL for (int v = 0; v < 4; v++) next[v].w[L - 1] &= PHI, sums[v] = sums[v] + next[v];
    forPoints(next, [&](int p, const Words<L> &x) {
      UNROLL for (int l = 0; l < L; l++) staged[turn][p][l][lane] = x.w[l];
    });
    readFour(next, at(r + AHEAD));
    UNROLL for (int l = 0; l < L * (AHEAD < 4); l++) asm volatile("prefetch.global.L2 [%0];" ::"l"(at(r + AHEAD + 2)(l)));
  };
  cudaTriggerProgrammaticLaunchCompletion();
  UNROLL for (int r = 0; r < AHEAD; r++) readFour(ahead[r], at(r));
#pragma unroll 1
  for (u32 r = start % codes.row < codes.live ? 0 : 32; r < 32; __syncwarp()) {
    UNROLL for (int turn = 0; turn < 4; turn++, r++) {
      if (turn % AHEAD == 0) {
        UNROLL for (int k = 0; k < AHEAD; k++) stage(r + k, turn + k);
        __syncwarp();
      }
      UNROLL for (int half = 0; half < 2; half++) {
        const u32 group = 4 * (lane % 8 ^ 4 * half);
        Words<L> x[4];
        readFour(x, [&](int l) { return &staged[turn][point][l][group]; });
        forPoints(x, [&](int p, const Words<L> &y) { own[p].add(y); });
        UNROLL for (int l = 0; l < 2 * L; l++) x[l / L].w[l % L] = staged[turn][8][l % L][group + ((l / L ? 0x32332110 : 0x10232010) >> 4 * point & 3)];
        ofNinth.add(x[0] + x[1]);  // a corner is taken twice
      }
    }
    Words<L> x[4];
    readFour(x, [&](int l) { return &staged[lane / 8][8][l][lane % 8 * 4]; });
    middle.add(x[0] + x[1] + x[2] + x[3]);
  }

  constexpr u32 CORNERS = 0x1b;
  Words<2 * L> squares = wordsOf<2 * L>(0);
  UNROLL for (int p = 0; p < 9; p++) {
    const Words<2 * L> x = own[p].value();
    if (CORNERS >> p & CORNERS >> point & 1) squares = squares + x;
    grid.numbers[point + 9 * p] = overLanes<0, 1>(x);
  }
  grid.numbers[8 + 9 * point] = overLanes<0, 1>(ofNinth.value()) >> 2 * (CORNERS >> point & 1);
  grid.numbers[POINTS - 1] = overLanes<0, 4>(middle.value());
  UNROLL for (int v = 0; v < 4; v++) grid.numbers[POINTS + lane % 4 * 4 + v] = overLanes<2, 4>(sums[v]).template resized<2 * L>();
  grid.numbers[NUMBERS - 1] = wordsOf<2 * L>(min(n - start, 4096) / 16);
  const u32 ofTwo = boxedRows | __shfl_xor_sync(~0u, boxedRows, 1);
  grid.boxedRows[lane / 4] = ofTwo | __shfl_xor_sync(~0u, ofTwo, 2);

  Columns slow;
  for (; boxedRows; boxedRows &= boxedRows - 1) {
#pragma unroll 1
    for (u32 i = first + (__ffs(boxedRows) - 1) * blocks.row, end = i + 4; i < end; i++)
      if (codes.top(i) >= BOXED) slow.add(codes.box(i, codes.top(i)));
  }
  constexpr int N = 2 * L + 1;
  Words<N> quick = ((sums[0] + sums[1] + sums[2] + sums[3]).template resized<N>() << (32 * L + 10)) - (squares.template resized<N>() << 20);
  u32 mine[3] = {0, 0, 0};
  i64 carry = 0;
#pragma unroll 1
  for (int t = max(__reduce_max_sync(~0u, slow.used), N) - 1; t >= 0; t--, carry >>= 32) {
    i64 x = 0;
    if (t < N) x = quick.w[0], quick = quick >> 32;
    if (t < slow.used) x += slow.column[t];
    carry += __reduce_add_sync(~0u, int(x & 0xffffff)) + (i64)__reduce_add_sync(~0u, int(x >> 24)) * (1 << 24);
    UNROLL for (int k = 0; k < 3; k++) mine[k] = t == lane + 32 * k ? carry : mine[k];
  }
  UNROLL for (int k = 0; k < 3; k++) {
    if (lane + 32 * k < words) job.table[(block + 1ll) * words - 1 - lane - 32 * k] = mine[k];
  }
}

template <int L> __global__ void __launch_bounds__(32, L < 3 ? 16 : 8) squaresKernel(const Squaring job, int words) {
  __shared__ uint4 room[9 * L * 32];
  square<L>(job, blockIdx.x, words, room);
  if (blockIdx.x == gridDim.x - 1) cudaGridDependencySynchronize();
}

// ---- The rounds

// A product of field operands, by entry.
struct BlockWeight {
  static constexpr int MOST = 16;
  struct Dim {
    u32 below, n;
    i64 stride;
    const Fe *operand;  // at its last dim
  } dims[MOST];
  int count;

  DEVICE Fe operator[](u32 i) const {
    Fe x(1);
    for (i64 d = 0, entry = 0; d < count; d++) {
      entry += i / dims[d].below % dims[d].n * dims[d].stride;
      if (dims[d].operand) x *= dims[d].operand[entry], entry = 0;
    }
    return x;
  }
};

// The grids under their weights, in true units and with a quarter of the count.
// Then what boxed entries add to the products of a group's entries i and j, and to its sums.
struct Weighed {
  Fe numbers[NUMBERS], boxed[17][16];
};

// One summand. A launch has them all, and gives a block of threads WEIGHED or FOLDED of one's blocks.
struct Square {
  Blocks blocks;
  const void *grids;
  BlockWeight weight;
  Fe *weights, *folds, *out;  // by block; by block, row and group; in the entries' order
};
constexpr u32 WEIGHED = 64, FOLDED = 16;

struct Launch {
  const Square *squares;
  const uint2 *shares;  // a square and its first block
  int count;

  DEVICE const Square &square() const { return squares[shares[blockIdx.x].x]; }
  DEVICE u32 first() const { return shares[blockIdx.x].y; }
};

template <int L> DEVICE void weighGrids(const Square &s, u32 first, Fe *weights, const Totals &totals) {
  const Blocks blocks = s.blocks;
  const Grid<L> *grids = global((const Grid<L> *)s.grids);
  const u32 t = threadIdx.x, count = min(WEIGHED, blocks.count - first), own = first + min(t, count - 1);
  if (t < count) weights[t] = twoTo(20 - 64 * L) * (s.weights[own] = s.weight[blocks.first(own)]);
  __syncthreads();

  Products<2 * L> sum;
#pragma unroll 16
  for (u32 b = 0; b < count; b++) sum.add(residue(weights[b]), Words<2 * L>(grids[first + b].numbers[min(t, NUMBERS - 1)]));
  const auto whole = sum.whole();
  Fe total(0);
  UNROLL for (int l = 2 * L + 4; l >= 0; l--) total = reduceShort(wide(total) << 32 | whole.w[l], total.hi >> 32);
  if (t < NUMBERS) totals.add(t, total * twoTo(t < POINTS ? 0 : t < NUMBERS - 1 ? 32 * L - 10 : 64 * L - 22));
}

// A block of threads looks through a quarter of a share.
__global__ void __launch_bounds__(128) weighBoxesKernel(Launch launch, Totals totals) {
  __shared__ Fe boxed[17][128];
  __shared__ u32 masks[WEIGHED / 4][8];
  const Square &s = launch.square();
  const u32 t = threadIdx.x, first = launch.first() + WEIGHED / 4 * blockIdx.y, L = s.blocks.codes.site.words;
  const u32 *end = global((const u32 *)s.grids) + (first + t / 8 + 1ll) * (2 * L * NUMBERS + 8);
  if (!__syncthreads_or(masks[t / 8][t % 8] = first + t / 8 < s.blocks.count ? (end - 8)[t % 8] : 0)) return;
  const Blocks blocks = s.blocks;
  for (auto &line : boxed) line[t] = Fe(0);
  auto from = [](Fe x, int lane) { return Fe(__shfl_sync(~0u, x.lo, lane, 16), __shfl_sync(~0u, x.hi, lane, 16)); };
  const Fe weights = s.weight[blocks.first(min(first + t % 16, blocks.count - 1))];
  for (u32 b = 0; b < WEIGHED / 4; b++)
    for (u32 rows = __reduce_or_sync(~0u, masks[b][t / 16]); rows; rows &= rows - 1) {
      const u32 i = blocks.first(first + b) + (__ffs(rows) - 1) * blocks.row + t, lanes = __ballot_sync(~0u, blocks.codes.top(i) >= BOXED);
      const Fe phi = phiOf(blocks.codes, i);
      Fe x = phi * from(weights, b);
      if (lanes >> t % 32 & 1) boxed[16][t] += x;
      else x += x;
      for (u32 others = u16(lanes >> (t & 16)); __any_sync(~0u, others); others &= others - 1) {
        const Fe other = from(phi, __ffs(others) - 1);
        if (others) boxed[__ffs(others) - 1][t] += x * other;
      }
    }
  __syncthreads();
  for (u32 i = t; i < 17 * 16; i += 128) {
    Fe x(0);
    for (u32 j = i % 16; j < 128; j += 16) x += boxed[i / 16][j];
    if (x.lo | x.hi) totals.add(NUMBERS + i, x);
  }
}

__global__ void __launch_bounds__(128) weighGridsKernel(Launch launch, Totals totals, Mail mail) {
  __shared__ Fe weights[WEIGHED];
  if (launch.square().blocks.codes.site.words == 2) weighGrids<2>(launch.square(), launch.first(), weights, totals);
  else if (launch.square().blocks.codes.site.words == 1) weighGrids<1>(launch.square(), launch.first(), weights, totals);
#ifdef FOUR_WORDS
  else if (launch.square().blocks.codes.site.words == 4) weighGrids<4>(launch.square(), launch.first(), weights, totals);
#endif
  else weighGrids<3>(launch.square(), launch.first(), weights, totals);
  totals.leave(mail);
}

using Sixteen = Run<Fe, 16>;

// Eight threads fold a block's groups. Total 8 d + i is of the products of a row's folds i and (i + d) mod 8.
template <int L> DEVICE void foldGroups(const Square &s, u32 block, const Sixteen &coins, Fe (&totals)[5][128]) {
  const AnyCodes codes = s.blocks.codes;
  const u32 lane = threadIdx.x % 8, groups = codes.n / 16, step = s.blocks.row / 16;
  u32 group = s.blocks.first(block) / 16 + lane;
  const bool live = 16 * group % codes.row < codes.live;
  const u32 rows = __any_sync(~0u, live) ? 32 : 1, end = live * min(group + 32 * step, groups);
  Fe table[17], *to = global(s.folds) + 256ll * block + lane;
  UNROLL for (int i = 0; i < 16; i++) table[i] = coins.at[i];
#ifdef FOUR_WORDS
  table[16] = L < 4 ? narrow(fieldSize() - (u128(1) << (32 * L - 1))) : -twoTo(32 * L - 1);
#else
  table[16] = narrow(fieldSize() - (u128(1) << (32 * L - 1)));
#endif
  Products<4> sums[5];
  Entries<16, L> e;
  e.read(codes, WORDS, group < end ? group : 0);
#pragma unroll 1
  for (u32 r = 0; r < rows; r++) {
    if (group + step < end) e.prefetch(codes, WORDS, group + step);
    auto phis = e;
    Residue x = fold<Psi<L>, 16>(phis, 0, table), y;
    if (group < end) {
      for (u32 boxed = boxedAmong<Psi<L>, 16>(e, 0); boxed; boxed &= boxed - 1)
        x = residue(element(x) + missing(codes, 16 * group + __ffs(boxed) - 1, true) * coins.at[__ffs(boxed) - 1] * twoTo(-32 * L));
      to[8 * r] = joined(x.w);
    } else {
      x = residue(live ? Fe(0) : narrow(fieldSize() / 2));
    }
    group += step, e.read(codes, WORDS, group < end ? group : 0);
    UNROLL for (int d = 0; d < 5; d++) {
      UNROLL for (int l = 0; l < 4; l++) y.w[l] = d ? __shfl_sync(~0u, x.w[l], lane + d, 8) : x.w[l];
      sums[d].add(x, y);
    }
  }
  const Fe weight = block < s.blocks.count ? s.weights[block] * Fe(32 / rows) : Fe(0);
  UNROLL for (int d = 0; d < 5; d++) totals[d][threadIdx.x] = reduced(sums[d].whole()) * weight;
}

#ifdef FOUR_WORDS
__device__ __noinline__ void foldFour(const Square &s, u32 block, const Sixteen &coins, Fe (&totals)[5][128]) { foldGroups<4>(s, block, coins, totals); }

#endif
__global__ void __launch_bounds__(128, 3) foldGroupsKernel(Launch launch, Sixteen coins, Totals totals, Mail mail) {
  __shared__ Fe sums[5][128];
  const u32 t = threadIdx.x;
  if (launch.square().blocks.codes.site.words == 2) foldGroups<2>(launch.square(), launch.first() + t / 8, coins, sums);
  else if (launch.square().blocks.codes.site.words == 1) foldGroups<1>(launch.square(), launch.first() + t / 8, coins, sums);
#ifdef FOUR_WORDS
  else if (launch.square().blocks.codes.site.words == 4) foldFour(launch.square(), launch.first() + t / 8, coins, sums);
#endif
  else foldGroups<3>(launch.square(), launch.first() + t / 8, coins, sums);
  __syncthreads();
  if (Fe x(0); t < 40) {
    for (u32 j = t % 8; j < 128; j += 8) x += sums[t / 8][j];
    totals.add(t, x);
  }
  totals.leave(mail);
}

// A thread has a row of a block, and folds every n of its groups.
__global__ void __launch_bounds__(32 * FOLDED) foldRowsKernel(Launch launch, Sixteen coins, u32 n) {
  const Square &s = launch.square();
  const u32 block = launch.first() + threadIdx.x % FOLDED, r = threadIdx.x / FOLDED, first = s.blocks.first(block) + r * s.blocks.row;
  if (first >= s.blocks.codes.n) return;
  const bool live = first % s.blocks.codes.row < s.blocks.codes.live;
  const Run<Fe, 8> x = ((const Run<Fe, 8> *)global(s.folds))[live * (32 * block + r)];
  Acc sum;
  UNROLL for (u32 i = 0; i < 8; i++) {
    sum.add(x.at[i], coins.at[i & (n - 1)]);
    if ((i + 1) & (n - 1) || first + 16 * i >= s.blocks.codes.n) continue;
    s.out[(first / 16 + i) / n] = live ? sum.value() : narrow(fieldSize() / 2), sum = {};
  }
}

// Of a sum-check's squares that have the same rounds, one speaks for all.
class BlockRounds : public IntegerRounds {
  Card &c;
  std::vector<Square> &waiting;  // while the sum-check is loaded
  const size_t number;
  Launch weighing{}, folding{};
  Totals totals;
  std::vector<Fe> grid;  // the coefficients of (1 - X)^2, X^2 and X (1 - X)
  Sixteen coins;
  int bound = 0;

  static int corner(int i) { return (i & 1) + 3 * (i >> 1 & 1) + 9 * (i >> 2 & 1) + 27 * (i >> 3); }
  Fe &ofProduct(int i, int j) { return grid[corner(i & j) + 2 * corner(i ^ j)]; }

  template <class Result> Result ask(auto kernel, const Launch &launch, auto... more) {
    const Mail mail = c.mail();
    totals.out = mail.data, totals.n = sizeof(Result) / sizeof(Fe), totals.blocks = launch.count;
    kernel<<<launch.count, 128, 0, c.stream>>>(launch, more..., totals, mail);
    return *(const Result *)c.await(mail, c.id);
  }

  void firstGrid() {
    weighBoxesKernel<<<dim3(weighing.count, 4), 128, 0, c.stream>>>(weighing, {totals.limbs, nullptr, nullptr, sizeof(Weighed) / sizeof(Fe)});
    const Weighed got = ask<Weighed>(weighGridsKernel, weighing);
    grid.assign(got.numbers, got.numbers + POINTS);
    for (int step : {1, 3, 9, 27})
      for (int p = 0; p < POINTS; p += (p + 1) % step ? 1 : 2 * step + 1) grid[p + 2 * step] -= grid[p] + grid[p + step];
    for (int i = 0; i < 16; i++) {
      const Fe less = got.numbers[POINTS + i] + got.boxed[16][i] - got.numbers[NUMBERS - 1];  // psi^2 = phi^2 - (phi - 1/4)
      for (int j = 0; j < 16; j++) ofProduct(i, j) += got.boxed[i][j] - less;
    }
    coins.at[0] = Fe(1024);  // A fold divides by 2^(32 L).
  }

  void secondGrid() {
    const auto got = ask<Run<Fe, 40>>(foldGroupsKernel, folding, coins);
    grid.assign(27, Fe(0)), coins.at[0] = Fe(1);
    for (int t = 0; t < 40; t++) ofProduct(t % 8, (t + t / 8) % 8) += t / 8 % 4 ? got.at[t] + got.at[t] : got.at[t];
  }

 public:
  BlockRounds(Card &c, const Square &square, const std::vector<int> &at)
      : c(c), waiting(c.state<std::map<std::vector<int>, std::vector<Square>>>()[at]), number(waiting.size()) {
    waiting.push_back(square), rounds = at.size();
  }
  void willFold(int, Fe *out) override { waiting[number].out = out; }

  void ready() override {
    if (waiting.empty()) return;
    std::ranges::stable_sort(waiting, {}, [](const Square &s) { return -s.blocks.codes.site.words; });
    auto launch = [&, squares = c.constant(waiting)](u32 each) {
      std::vector<uint2> shares;
      for (u32 i = 0; i < waiting.size(); i++)
        for (u32 first = 0; first < waiting[i].blocks.count; first += each) shares.push_back({i, first});
      return Launch{squares, c.constant(shares), (int)shares.size()};
    };
    weighing = launch(WEIGHED), folding = launch(FOLDED), totals = totalsFor(c, sizeof(Weighed) / sizeof(Fe)), waiting.clear();
  }

  std::vector<Fe> message() override {
    if (!weighing.count) return {Fe(0)};
    if (bound % 4 == 0) bound ? secondGrid() : firstGrid();
    Fe g[3] = {};
    for (int i = 0; i < 24 && 3 * corner(i / 3) < grid.size(); i++) g[i % 3] += grid[3 * corner(i / 3) + i % 3];
    return {g[0], g[2] - g[0] - g[0], g[0] + g[1] - g[2]};
  }

  void bind(Fe r) override {
    if (!weighing.count) return;
    for (size_t i = 0; i < grid.size(); i += 3) grid[i / 3] = mulAdd(mulAdd(grid[i] + grid[i + 1] - grid[i + 2], r, grid[i + 2] - grid[i] - grid[i]), r, grid[i]);
    grid.resize(grid.size() / 3);
    for (int i = 0, n = 1 << bound++ % 4; i < n; i++) coins.at[i] -= coins.at[n + i] = coins.at[i] * r;
    if (!(bound %= rounds)) foldRowsKernel<<<folding.count, 32 * FOLDED, 0, c.stream>>>(folding, coins, 1 << (rounds - 4));
  }

  void fold(int, Fe *) override {}
};

}  // namespace

CALL(exact_squares) {
  const Json &bufs = j["bufs"];
  const int words = j["args"]["words"].num();
  u32 *table = c.at<u32>(bufs["table"]), *end = table + c.buffer(bufs["table"]).n;
  std::vector<Step> steps;
  const Json &sites = j["args"]["sites"];
  for (size_t number = 0; number < sites.size(); number++) {
    const std::string role = std::to_string(number);
    Squaring job{{{c, bufs, role, sites[number]["site"].text}, u32(sites[number]["row"].num())}, table};
    const i64 bytes = job.blocks.count * (sizeof(Grid<1>) + (job.blocks.codes.site.words - 1) * sizeof Grid<1>::numbers);
    REQUIRE(!bufs.has(role + "grids") || c.buffer(bufs[role + "grids"]).n == bytes);
    job.grids = bufs.has(role + "grids") ? c.at<char>(bufs[role + "grids"]) : c.scratch<char>(bytes);
    table += (i64)job.blocks.count * words;
    steps.push_back(job.blocks.codes.survey(c, bufs[role + "distances"].str()));
    steps.push_back(withWords(job.blocks.codes.site, [&]<int L> {
      return [=, &c] {  // Each may start beside the one before it.
        if (number) c.launchEarly(squaresKernel<L>, job.blocks.count, 32, 0, job, words);
        else squaresKernel<L><<<job.blocks.count, 32, 0, c.stream>>>(job, words);
      };
    }));
  }
  REQUIRE(words <= 96 && table <= end);
  return [=, &c] {
    for (const Step &step : steps) step();
    if (table < end) CUDA(cudaMemsetAsync(table, 0, 4 * (end - table), c.stream));
  };
}

// A part that names its grids is squared only under its blocks' weights.
FIRST_ROUNDS(blocks) {
  const auto psi = std::ranges::find_if(summand.operands, [](auto &x) { return x.pow == 2 && x.view.form && x.view.form->has("grids"); });
  if (psi == summand.operands.end() || MORE != c.hybrid() || c.option("plain-rounds", "0") != "0" || c.option("balance", "0") != "0") return nullptr;
  const Json &form = *psi->view.form;
  const Blocks blocks(Part::of(c, psi->view)->codes, form["row"].num());
  BlockWeight weight{};
  for (auto &x : summand.operands) {
    std::vector<BlockWeight::Dim> dims;
    u32 below = 1;
    for (int d = summand.dims.size(); d--; below *= summand.dims[d].n) {
      REQUIRE(&x == &*psi ? x.view.stride(d) == below : below >= 16 || !x.view.stride(d));
      if (x.view.stride(d)) dims.push_back({below, (u32)summand.dims[d].n, x.view.stride(d), nullptr});
    }
    if (&x == &*psi) continue;
    if (dims.empty()) dims.push_back({1, 1, 0, nullptr});
    REQUIRE(x.pow == 1 && x.view.b->kind == Buffer::Field && below == blocks.codes.n && weight.count + dims.size() <= weight.MOST);
    dims.back().operand = (const Fe *)x.view.p;
    for (auto &dim : dims) weight.dims[weight.count++] = dim;
  }
  std::vector<int> rounds;
  for (int d = summand.dims.size(), left = 1; d-- && left == 1;)
    for (int at = (left = summand.dims[d].n, summand.dims[d].at); left % 2 == 0 && rounds.size() < 7 && 2 << rounds.size() < blocks.codes.n; left /= 2) rounds.push_back(at++);
  if (rounds.size() < 5) return nullptr;
  Fe *folds = (Fe *)c.scratchApart(256 * sizeof(Fe) * blocks.count);
  return std::make_unique<BlockRounds>(c, Square{blocks, c.at<u8>(form["grids"]), weight, c.scratch<Fe>(blocks.count), folds, nullptr}, rounds);
}

}  // namespace exact
