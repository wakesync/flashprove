// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Sum-check rounds on  sum of  weight[run] * columnWeight[column] * a[row, column] * b[row, column],
// where a and b are integers and a run is a row or an equal part of one.
//
// In each variable a b is quadratic, so three numbers describe it: its values at 0 and at 1, and a middle one,
// which is either the product of the differences or the sum of the cross terms.
// A *grid* holds these 3^k numbers for the next k variables, summed over the rows under their weights, for every
// group of 2^k columns. It answers k rounds without another look at a and b.
//
// The first pass makes a grid of three variables from exact integers. The second folds each *slot* of 32 entries
// into four field elements and makes a grid of two more variables, and so on, each pass on a quarter as many elements.
// These two passes leave out the slots that repeat others (padding.h).
#include "product.h"

#include <array>
#include <bit>
#include <ranges>
#include <utility>

#include "forms.h"
#include "padding.h"

namespace {

#define DEVICE __device__ __forceinline__
#define UNROLL _Pragma("unroll")

constexpr int MAX_DIMS = 9, MAX_FACTORS = 8, THREADS = 128;
constexpr int SMALL = 1 << 19;  // So few entries are left to the general rounds, except in toy programs.

// For operands of a <= b digits, where a = 0 stands for the square of b.
constexpr bool hasKernels(int a, int b) { return a ? a <= b && b <= 6 && a + b <= 10 : b <= 7; }

struct Digits {
  const int4 *p;    // one digit of a *block* of 16 entries, or one element, at a time
  i64 next, pitch;  // to the next digit, and to the next row
};

struct Operands {
  Digits of[2];
  Pair pair;    // if it has a table, this holds both
  Coded coded;  // or this, if it has codes
  u32 zero;     // known only at run time
  u32 *afresh;  // if not null, whether kept grids don't serve
  const Fe *third, *crossing;  // A cross may ride on a pair: its second operand, once folded, and its rows' weights.

  DEVICE i64 block(int u, int row, int column) const { return row * of[u].pitch + column; }
  DEVICE const int4 *at(int u, int row, int column) const { return of[u].p + block(u, row, column); }
};

struct Shape {
  int rows, columns, runs;  // blocks or elements, and runs, in a row
  int slices;               // a thread takes one row in so many
  Distinct groups;
};

// The two variables' bits, read in base 3.
HD constexpr int ternary(int bits) { return bits % 2 + bits / 2 * 3; }
HD constexpr int powerOfThree(int n) { return (n & 1 ? 3 : 1) * (n & 2 ? 9 : 1); }

DEVICE void toCache(const void *p) { asm volatile("prefetch.global.L2 [%0];" ::"l"(p)); }

// ---- A block of both operands, as it comes from memory. quad() gives the digits of four entries, a word for each.

template <int A_, int B_, int BITS_ = 8 * (A_ + B_)> struct Widths {
  static constexpr int A = A_, B = B_;
  enum { BITS = BITS_ };  // of the product of the operands' ranges
};

template <int A, int B, int RANGES = 8 * (A + B)> struct Block : Widths<A, B, RANGES> {
  int4 digit[A + B] = {};

  DEVICE void load(const Operands &in, int row, int column) {
    UNROLL for (int d = 0; d < A; d++) digit[d] = __ldg(in.at(0, row, column) + d * in.of[0].next);
    UNROLL for (int d = 0; d < B; d++) digit[A + d] = __ldg(in.at(1, row, column) + d * in.of[1].next);
  }
  DEVICE static void prefetch(const Operands &in, int row, int column) {
    UNROLL for (int d = 0; d < A + B; d++) toCache(in.at(d >= A, row, column) + (d < A ? d : d - A) * in.of[d >= A].next);
  }
  DEVICE void quad(const Operands &, int q, u32 *word) const {
    UNROLL for (int d = 0; d < A + B; d++) word[d] = ((const u32 *)&digit[d])[q];
  }
};

template <bool EXTRA> struct PairBlock : Widths<2, 2, EXTRA ? 24 : 22> {
  PairSlot slot;
  bool upper = false;

  DEVICE void load(const Operands &in, int row, int column) { slot.load(in.pair, in.block(0, row, column & ~1) / 2), upper = column & 1; }
  [[maybe_unused]] DEVICE static void prefetch(const Operands &, int, int) {}
  DEVICE void quad(const Operands &in, int q, u32 *word) const {
    u32 u[8], d[8], y[2];
    slot.unpack(in.pair, u, d, upper);
    const PairQuad<EXTRA> x(in.pair, bytesOf(u + q % 2 * 4, q / 2), bytesOf(d + q % 2 * 4, q / 2));
    UNROLL for (int i = 0, two = 0x6240; i < 2; i++, two += 0x1111)
      y[i] = (__byte_perm(x.low, x.high, two) << in.pair.shift) + __byte_perm(x.fine, 0, two) + (128 + in.pair.constant) * 0x10001;
    word[0] = x.low, word[1] = x.high + (x.low >> 7 & 0x01010101);
    word[2] = __byte_perm(y[0], y[1], 0x6240) ^ 0x80808080, word[3] = __byte_perm(y[0], y[1], 0x7351);
  }
};

struct CrossBlock : Widths<2, 2, 18> {
  PairSlot slot;
  bool upper = false;

  DEVICE void load(const Operands &in, int row, int column) { slot.loadByte(in.pair, in.block(0, row, column & ~1) / 2), upper = column & 1; }
  DEVICE void quad(const Operands &, int q, u32 *word) const {
    u32 u[8], d[8];
    slot.cross(u, d, upper);
    word[0] = bytesOf(u + q % 2 * 4, q / 2), word[2] = bytesOf(d + q % 2 * 4, q / 2);
    word[1] = word[0] >> 7 & 0x01010101, word[3] = word[2] >> 7 & 0x01010101;
  }
};

template <bool MANY> struct CodedBlock : Widths<2, 2, 25> {
  int4 bytes{}, nibbles{};

  DEVICE void load(const Operands &in, int row, int column) {
    const int4 *from = (const int4 *)in.coded.p + 2 * in.block(0, row, column & ~1) + (column & 1);
    bytes = __ldg(from), nibbles = __ldg(from + 2);
  }
  DEVICE static void prefetch(const Operands &in, int row, int column) { toCache(in.coded.p + 32 * in.block(0, row, column)); }
  DEVICE void quad(const Operands &in, int q, u32 *word) const {
    const u32 all = ((const u32 *)&nibbles)[q];
    word[0] = in.coded.ofSteps<MANY>(0, all), word[1] = in.coded.ofSteps<MANY>(1, all);
    word[2] = ((const u32 *)&bytes)[q], word[3] = Coded::pick((u32)Coded::second, Coded::second >> 32, Coded::others<MANY>(all));
  }
};

// ---- The first grid

// An element as N limbs. Each is an integer of up to about 80 bits, known roughly as a double and exactly modulo 2^32.
// That fixes it as long as the double errs by less than 2^31, and fewer limbs do than of 32 bits.
template <int N> struct Limbs {
  static constexpr int STEP = ceilDiv(128, N), BITS = std::max(STEP - 1, 128 - STEP * (N - 1));  // the size of a fresh limb
  double rough[N] = {};  // over 2^174
  u32 low[N] = {};

  // How many terms with a factor under 2^bits fresh limbs can take, if all roundings go one way.
  static constexpr int room(int bits) {
    for (i64 n = 0, error = 0;; n++) {
      int top = bits + BITS + ceilLog2(n + 2);
      i64 rounding = 1ll << std::max(0, top - 54);
      error += rounding;
      if (error + 2 * rounding >= 1ll << 31 || top > 82 || n == 2048) return n;
    }
  }

  DEVICE static Limbs of(Fe x, double unit = 0x1p-174) {
    Limbs fresh;
    UNROLL for (int l = 0, borrow = 0; l < N; l++) {
      i64 limb = wide(x) >> STEP * l;
      if (l + 1 < N) limb = limb << (64 - STEP) >> (64 - STEP);
      fresh.rough[l] = (limb + borrow) * unit, fresh.low[l] = limb + borrow, borrow = limb < 0;
    }
    return fresh;
  }

  template <class Integer> DEVICE void add(Integer factor, const Limbs &fresh) {
    UNROLL for (int l = 0; l < N; l++) rough[l] = fma((double)factor, fresh.rough[l], rough[l]), low[l] += (u32)factor * fresh.low[l];
  }

  // A positive factor needs no conversion, since its bits are a double over 2^1074.
  DEVICE static Limbs forBits(Fe x) { return of(x, 0x1p900); }
  DEVICE void addBits(u64 factor, const Limbs &fresh) {
    UNROLL for (int l = 0; l < N; l++) rough[l] = fma(__longlong_as_double(factor), fresh.rough[l], rough[l]), low[l] += (u32)factor * fresh.low[l];
  }

  static constexpr double ROUND = 0x1.8p52;  // added to a number under 2^51, it leaves the nearest integer in the low bits

  // As good as of(value()). Each limb carries into the next, and is then small enough to be set right.
  DEVICE void refresh() requires(N == 3) {
    UNROLL for (int i = 0; i <= N; i++) {
      const int l = i % N, next = (l + 1) % N;
      const u64 factor = next ? 1 : WRAP;
      const double unit = 0x1p-174 * (1ull << min(STEP, 128 - STEP * l)), carry = fma(rough[l], 1 / unit, ROUND);
      rough[next] = fma(carry - ROUND, 0x1p-174 * factor, rough[next]), low[next] += __double2loint(carry) * (u32)factor;
      rough[l] = fma(carry - ROUND, -unit, rough[l]);
      if (i) rough[l] = fma((double)i32(low[l] - __double2loint(fma(rough[l], 0x1p174, ROUND))), 0x1p-174, rough[l]);
    }
  }

  DEVICE Fe value() const {
    constexpr i64 LIFT = 1ll << 59;     // so many times p make the sum positive
    i128 carry = -(i128)LIFT * WRAP;
    u128 body = 0;
    UNROLL for (int l = 0; l < N; l++) {
      const int bits = min(STEP, 128 - STEP * l);
      carry += (i128)(__double_as_longlong(fma(rough[l] * 0x1p174 - low[l], 0x1p-32, ROUND)) - __double_as_longlong(ROUND)) << 32 | low[l];
      body |= (u128)((u64)carry % (1ull << bits)) << STEP * l, carry >>= bits;
    }
    return reduceShort(body, (i64)carry + LIFT);
  }
};

// A thread has one point of the first variable, and sums all nine points of the other two. Operands come in *parts* of
// three digits. This fills in a part's nine values from the corners.
// It may take a hidden zero.
DEVICE void differences(i32 *x, i32 zero = 0) {
  auto middle = [&](int k, int step) {
    asm("{.reg .s32 t; sub.s32 t, %1, %2; add.s32 %0, t, %3;}" : "=r"(x[k]) : "r"(x[k + step]), "r"(x[k - step]), "r"(zero));
  };
  middle(1, 1), middle(7, 1), middle(3, 3), middle(4, 3), middle(5, 3);
}

// A thread's sums. A product meets its weight in one or more pieces.
template <class Block> struct PointSums {
  static constexpr int X = ceilDiv(Block::A, 3), Y = ceilDiv(Block::B, 3), PARTS = X + Y;
  static constexpr int BITS = Block::BITS + 4;  // the size of the largest product
  static constexpr int PIECES = BITS <= 44 && PARTS == 2 ? 1 : ceilDiv(BITS, 31);
  static constexpr int PIECE = BITS - 24 * (PIECES - 1) < 32 ? 24 : BITS / PIECES, TOP = BITS - PIECE * (PIECES - 1);  // their sizes
  static constexpr bool NARROW = BITS < 32;  // then the third variable has cross terms
  using Sum = Limbs<TOP < 32 ? 3 : 4>;
  static constexpr int PERIOD = Sum::room(PIECES > 1 ? std::max(PIECE, TOP) : TOP) / PIECES;  // in steps, between refreshes
  Sum sum[9];

  struct alignas(16) Weight {
    Sum of[PIECES];

    DEVICE static Weight from(Fe x) {
      Weight weight;
      UNROLL for (int p = 0; p < PIECES; p++) weight.of[p] = Sum::of(x), x = reduceShort(wide(x) << PIECE, x.hi >> (64 - PIECE));
      return weight;
    }
  };

  DEVICE void add(const int4 *corners, const Weight weight) {
    i32 x[PARTS][9];
    UNROLL for (int p = 0; p < PARTS; p++) {
      UNROLL for (int i = 0; i < 4; i++) x[p][2 * ternary(i)] = ((const i32 *)&corners[p])[i];
      differences(x[p]);
    }
    UNROLL for (int k = 0; k < 9; k++) {
      i64 column = 0;  // of 24 bits of the product, with the carry
      u32 piece[PIECES] = {};
      UNROLL for (int n = 0; n < PARTS - 1; n++) {
        column >>= 24;
        UNROLL for (int i = max(n + 1 - Y, 0); i < min(n + 1, X); i++) addProduct(column, x[i][k], x[X + n - i][k]);
        const i64 own = n < PARTS - 2 ? column & 0xffffff : column;
        UNROLL for (int p = 0, up = 24 * n; p < PIECES; p++, up -= PIECE) piece[p] |= up < 0 ? own >> min(-up, 63) : own << min(up, 32);
      }
      if (NARROW) piece[0] = k / 3 == 1 ? x[0][k % 3] * x[1][k % 3 + 6] + x[0][k % 3 + 6] * x[1][k % 3] : x[0][k] * x[1][k];
      UNROLL for (int p = 0; p + 1 < PIECES; p++) sum[k].add(piece[p] & u32((1ull << PIECE) - 1), weight.of[p]);
      if (TOP < 32) sum[k].add((i32)piece[PIECES - 1], weight.of[PIECES - 1]);
      else sum[k].add(column, weight.of[0]);
    }
  }
};

// Four entries of up to three digits, as two pairs: the first of each, the difference and the second.
DEVICE void extendPairs(i32 (&x)[3][4], int at, const u32 *word, int digits) {
  auto digit = [&](int d) { return d < digits ? word[d] ^ (d + 1 < digits ? 0x80808080 : 0) : 0; };
  auto entry = [&](int i) -> i32 {
    if (digits < 3) return Coded::pick(digit(0), digit(1), (digits == 1 ? 0x8880 : 0xcc40) + 0x1111 * i);
    return Coded::pick(__byte_perm(digit(0), digit(1), i < 2 ? 0x5140 : 0x7362), digit(2), 0xc410 + 0x1100 * i + i % 2 * 0x22);
  };
  const i32 bias = 0x8080 >> (24 - 8 * digits);
  UNROLL for (int i = 0; i < 2; i++)
    x[0][at + i] = entry(2 * i) - bias, x[1][at + i] = entry(2 * i + 1) - entry(2 * i), x[2][at + i] = entry(2 * i + 1) - bias;
}

// A team of six threads walks down a column of blocks. Ahead of every six steps, each thread unpacks one step of some
// team, so that neighbours read neighbouring blocks. Rows past the end weigh 0.
constexpr int TEAM = 6, TEAMS = THREADS / TEAM;
template <class Block> __global__ __launch_bounds__(THREADS, 2) void firstGrid(Fe *out, Operands in, const Fe *weight, Shape s, int) {
  using Sums = PointSums<Block>;
  constexpr int A = Block::A, B = Block::B, BUSY = TEAM * TEAMS;
  extern __shared__ int4 memory[];
  auto staged = (int4(*)[BUSY * TEAM])memory;
  auto weights = (typename Sums::Weight *)staged[Sums::PARTS];
  auto place = [](int i, int team) { return i ^ team / 4 % 2; };  // spreads a team's points over the banks
  if (in.afresh && !*in.afresh) return;

  const int me = min(threadIdx.x, BUSY - 1), groups = 2 * s.groups.among(s.columns / 2), forTeam = blockIdx.x * TEAMS + me % TEAMS;
  const int column = 2 * s.groups[forTeam % groups / 2] + forTeam % 2;
  weight += column / (s.columns / s.runs);
  Block next;
  Fe nextWeight;
  auto fetch = [&, row = forTeam / groups + me / TEAMS * s.slices]() mutable {
    nextWeight = {};
    if (row < s.rows) next.load(in, row, column), nextWeight = weight[(i64)row * s.runs];
    row += TEAM * s.slices;
  };

  Sums sums;
  fetch();
  for (int stages = ceilDiv(s.rows, TEAM * s.slices);;) {
    static_assert(Sums::PERIOD >= TEAM);
    for (int left = Sums::PERIOD / TEAM; left && stages; left--, stages--) {
      __syncthreads();
      UNROLL for (int half = 0; half < 2; half++) {
        u32 word[2][A + B];
        next.quad(in, 2 * half, word[0]), next.quad(in, 2 * half + 1, word[1]);
        UNROLL for (int p = 0; p < Sums::PARTS; p++) {
          const int from = p < Sums::X ? 3 * p : A + 3 * (p - Sums::X), to = p < Sums::X ? A : A + B;
          i32 x[3][4];
          UNROLL for (int q = 0; q < 2; q++) extendPairs(x, 2 * q, word[q] + from, min(to - from, 3));
          UNROLL for (int t = 0; t < 3; t++) staged[p][TEAM * me + place(3 * half + t, me % TEAMS)] = {x[t][0], x[t][1], x[t][2], x[t][3]};
        }
      }
      weights[me] = Sums::Weight::from(nextWeight);
      fetch();
      __syncthreads();
#pragma unroll(B <= 3 ? TEAM : 1)
      for (int step = 0; step < TEAM; step++) {
        int4 corners[Sums::PARTS];
        UNROLL for (int p = 0; p < Sums::PARTS; p++) corners[p] = staged[p][BUSY * step + place(me, me / TEAM)];
        sums.add(corners, weights[TEAMS * step + me / TEAM]);
      }
    }
    const i64 half = (blockIdx.x * BUSY + me) / 3;
    UNROLL for (int k = 0; k < 9; k++) {
      const Fe total = sums.sum[k].value();
      if (!stages && half < 2 * groups * s.slices) out[27 * half + 3 * k + me % 3] = total;
      sums.sum[k] = Sums::Sum::of(total);
    }
    if (!stages) return;
  }
}

// The same for a segment of a pair's rows. A team of twelve threads has a slot. The middle numbers are cross terms, until the end.
__global__ __launch_bounds__(256, 1) void keepGrids(KeptGrids kept, Pair pair) {
  using Sum = Limbs<3>;
  constexpr int STEPS = 12, ABREAST = KeptGrids::ABREAST, BUSY = STEPS * ABREAST, PERIOD = Sum::room(24) / STEPS;
  struct alignas(16) Stage {
    uint4 y[4][BUSY + 6], x[2][BUSY];
    struct alignas(16) Weight : Sum {} weight[BUSY];
  };
  extern __shared__ int4 memory[];
  static_assert(2 * sizeof(Stage) <= 72 << 10);

  const int me = min(threadIdx.x, BUSY - 1), team = me / STEPS, eight = me % STEPS / 3, first = blockIdx.x * ABREAST;
  const u32 forSlot = min(first + me % ABREAST, kept.slots - 1), order = me % 3 == 0 ? 0x4240 : me % 3 == 1 ? 0x2301 : 0x3414;
  const uint2 range = kept.ranges()[blockIdx.y];
  if (!range.y) return;

  PairSlot next;
  Fe nextWeight;
  u32 last = range.x + range.y - 1, row = range.x + me / ABREAST;
  i64 place = kept.place()[min(row, last)];
  auto fetch = [&] {
    next.load(pair, (place >> 5) + forSlot), nextWeight = row <= last ? kept.weight[row] : Fe{};
    place = kept.place()[min(row += STEPS, last)];
  };
  auto unpack = [&](Stage &to) {
    u32 u[8], d[8];
    next.unpack<true>(pair, u, d), to.weight[me] = {Sum::of(nextWeight)};
    fetch();
    UNROLL for (int b = 0; b < 4; b++) {
      auto y = [&](int k) {
        return __vadd2(__byte_perm(bytesOf(u + k / 2 * 4, b), 0, k % 2 ? 0x4342 : 0x4140) << pair.shift, Coded::pick(d[2 * k], d[2 * k + 1], 0xc480 + 0x1111 * b));
      };
      to.y[b][me] = {y(0), y(1), y(2), y(3)};
      if (b % 2) to.x[b / 2][me] = {bytesOf(u, b - 1), bytesOf(u + 4, b - 1), bytesOf(u, b), bytesOf(u + 4, b)};
    }
  };

  Sum sum[9];
  Fe value[9];
  int stages = ceilDiv(range.y, STEPS);
  fetch(), unpack(((Stage *)memory)[stages % 2]);
  do {
#pragma unroll 1
    for (const int until = max(stages - PERIOD, 0); stages > until; stages--) {
      __syncthreads();
      const Stage &now = ((Stage *)memory)[stages & 1];
      UNROLL for (int at = 0; at < BUSY; at += ABREAST) {
        const uint4 y = now.y[eight][at + team];
        const uint2 x = ((const uint2 *)&now.x[eight / 2][at + team])[eight % 2];
        const Stage::Weight weight = now.weight[at];
        UNROLL for (int k = 0; k < 9; k++) {
          i32 point = 0;
          UNROLL for (int i = 0; i < 4; i++)
            UNROLL for (int j = 0; j < 4; j++) {
              if (ternary(i) + ternary(j) != k) continue;
              const u32 bytes = Coded::pick(i < 2 ? x.x : x.y, 0, order);
              if (i % 2) asm("dp2a.hi.s32.u32 %0, %1, %2, %0;" : "+r"(point) : "r"((&y.x)[j]), "r"(bytes));
              else asm("dp2a.lo.s32.u32 %0, %1, %2, %0;" : "+r"(point) : "r"((&y.x)[j]), "r"(bytes));
            }
          sum[k].add(point, weight);
        }
      }
      unpack(((Stage *)memory)[~stages & 1]);
    }
    UNROLL for (int k = 0; k < 9; k++) sum[k] = Sum::of(value[k] = sum[k].value());
  } while (stages);

  // The product of differences is the ends less the cross terms.
  auto values = (Fe(*)[BUSY])memory;
  __syncthreads();
  UNROLL for (int k = 0; k < 9; k++) values[k][me] = k % 3 == 1 ? value[k - 1] + value[k + 1] - value[k] : value[k];
  __syncthreads();
  for (int i = threadIdx.x; i < min(ABREAST, kept.slots - first) * KeptGrids::CELLS; i += 256) {
    const Fe *x = &values[i / 3 % 9][i / 27 * 3];
    kept.cells(blockIdx.y)[first * KeptGrids::CELLS + i] = i % 3 == 1 ? x[0] + x[2] - x[1] : x[i % 3];
  }
}

// A warp finds the factor that takes a segment's weights to the sum-check's, and tells if there is none.
__global__ void segmentFactors(Fe *factors, KeptGrids kept, const Fe *weight, u32 *afresh) {
  const uint2 range = kept.ranges()[blockIdx.x];
  auto later = [&](u32 i) { return weight[u32(kept.place()[i] >> 5) / kept.slots]; };
  Fe old{}, now{};
#pragma unroll 4
  for (u32 i = range.x + threadIdx.x; i < range.x + range.y; i += 32) old += kept.weight[i], now += later(i);
  for (int across = 16; across; across /= 2) old += shuffleXor(old, across), now += shuffleXor(now, across);
  const Fe factor = factors[blockIdx.x] = now * inverse(old);
  bool differs = false;
#pragma unroll 4
  for (u32 i = range.x + threadIdx.x; i < range.x + range.y; i += 32) differs |= factor * kept.weight[i] != later(i);
  if (differs) *afresh = 1;
}

__global__ void joinKeptGrids(Fe *out, KeptGrids kept, const Fe *factors) {
  const int cell = blockIdx.x * THREADS + threadIdx.x, cells = kept.slots * kept.inSlot();
  if (cell >= cells) return;
  Acc sum;
  for (int s = blockIdx.y; s < kept.segments; s += gridDim.y)
    if (kept.ranges()[s].y) sum.add(kept.cells(s)[cell], factors[s]);
  out[blockIdx.y * cells + cell] = sum.value();
}

#include "slopes.cuh"

// A thread's nine points of a square, summed over up to MOST groups of eight entries.
constexpr int REPEAT = 256;
template <int D> struct Squares {
  static constexpr int PART = D == 7 ? 28 : 24, PARTS = ceilDiv(8 * D, PART), MOST = D == 7 ? 8 : REPEAT;
  i64 square[9][PARTS][PARTS] = {};  // part i times part j <= i

  DEVICE void add(const uint2 (&digit)[D], int point, i32 zero) {
    const u32 signs = point == 0 ? 1 : point == 1 ? 0x1ffff : 0x10000, signsTimes256 = signs << 8 & 0xff00ff00;
    i32 x[3][9] = {};
    UNROLL for (int i = 0; i < 4; i++) {
      const int k = 2 * ternary(i);
      UNROLL for (int d = D - 1; d >= 0; d--) {
        const int place = D != 7 || d < 3 ? d : d == 3 ? 6 : d - 1;
        const i32 bytes = i < 2 ? digit[d].x : digit[d].y, factors = place % 3 ? signsTimes256 : signs;
        i32 &to = x[place / 3][k];
        if (place % 3 == 1) to = __byte_perm(to, 0, 0x2104);  // 256 times
        to = i % 2 ? __dp2a_hi(factors, bytes, to) : __dp2a_lo(factors, bytes, to);
      }
      if (D == 7) x[0][k] += (x[2][k] & 15) << 24, x[1][k] = 16 * x[1][k] + (x[2][k] >> 4);
    }
    UNROLL for (int i = 0; i < PARTS; i++) {
      differences(x[i], zero);
      UNROLL for (int j = 0; j <= i; j++)
        UNROLL for (int k = 0; k < 9; k++) addProduct(square[k][i][j], x[i][k], x[j][k]);
    }
  }

  DEVICE u128 value(int k) const {
    u128 total = 0;
    UNROLL for (int i = 0; i < PARTS; i++)
      UNROLL for (int j = 0; j <= i; j++) total += (j < i ? (u128)square[k][i][j] << 1 : (u64)square[k][i][j]) << PART * (i + j);
    return total;
  }
};

// A thread sums its eight entries in "repeat" neighbouring slots before it takes their common weight.
template <int D> __global__ __launch_bounds__(THREADS, D < 7 ? 4 : 10 - D) void squareGrid(Fe *out, Operands in, const Fe *weight, Shape s, int repeat) {
  const int id = blockIdx.x * THREADS + threadIdx.x, groups = s.groups.among(s.columns / 2 / repeat), column = 2 * s.groups[id / 12 % groups] * repeat;
  if (id / 12 >= groups * s.slices) return;
  weight += column / (s.columns / s.runs);

  Fe sum[9] = {};
  for (int row = id / 12 / groups; row < s.rows; row += s.slices) {
    const uint2 *from[D];
    UNROLL for (int d = 0; d < D; d++) from[d] = (const uint2 *)(in.at(1, row, column) + d * in.of[1].next) + id / 3 % 4;
    u128 value[9] = {};
    for (int left = repeat; left > 0; left = D == 7 ? left - Squares<D>::MOST : 0) {
      Squares<D> squares;
      u32 zero = in.zero;
      UNROLL for (int d = 0; D == 7 && d < D; d++) zero &= __ldg(&from[d][4 * min(id % 12 % 8, left - 1)].x);  // A team fetches eight slots at once.
#pragma unroll 2
      for (int slot = 0; slot < min(left, +Squares<D>::MOST); slot++) {
        uint2 digit[D];
        UNROLL for (int d = 0; d < D; d++)
          asm("ld.global.nc.L2::256B.v2.u32 {%0, %1}, [%2]; add.u64 %2, %2, 32;" : "=r"(digit[d].x), "=r"(digit[d].y), "+l"(from[d]));
        squares.add(digit, id % 3, zero);
      }
      UNROLL for (int k = 0; k < 9; k++) value[k] += squares.value(k);
    }
    UNROLL for (int k = 0; k < 9; k++) sum[k] = mulAdd(narrow(value[k]), weight[(i64)row * s.runs], sum[k]);
  }
  UNROLL for (int k = 0; k < 9; k++) out[id / 3 * 27ll + 3 * k + id % 3] = sum[k];
}

// If few slots share a weight, a thread sums a whole *stretch* of 64 entries, and gives it all to the first eight.
// Then the second grid has to sum its own corners.
template <int D> __global__ __launch_bounds__(THREADS, D < 4 ? 4 : 3) void stretchGrid(Fe *out, Operands in, const Fe *weight, Shape s, int) {
  const int id = blockIdx.x * THREADS + threadIdx.x, stretches = s.columns / 4, column = id / 3 % stretches * 4;
  if (id / 3 >= stretches * s.slices) return;
  weight += column / (s.columns / s.runs);

  Fe sum[9] = {};
  Block<0, D> next;
  next.load(in, id / 3 / stretches, column + id % 3 * 2 % 4);  // Between them the threads fetch both sectors.
  for (int row = id / 3 / stretches; row < s.rows; row += s.slices) {
    const int later = row + s.slices < s.rows ? row + s.slices : row;
    const Fe w = weight[(i64)row * s.runs];
    Squares<D> squares;
#pragma unroll 1
    for (int block = 1; block <= 4; block++) {
      uint2 digit[2][D];
      UNROLL for (int i = 0; i < 2 * D; i++) digit[i % 2][i / 2] = ((const uint2 *)next.digit)[i];
      squares.add(digit[0], id % 3, in.zero);
      next.load(in, block < 4 ? row : later, column + (block + id % 3 * 2) % 4);
      squares.add(digit[1], id % 3, in.zero);
    }
    UNROLL for (int k = 0; k < 9; k++) sum[k] = mulAdd(narrow(squares.value(k)), w, sum[k]);
  }
  UNROLL for (int k = 0; k < 72; k++) out[id / 3 * 216ll + 3 * k + id % 3] = k < 9 ? sum[k % 9] : Fe{};
}

// ---- Later grids

// A row's items come in lines of the given length, and each line in groups. Its last group may be short.
struct Groups {
  int length = 1, variables = 0;

  HD int size() const { return 1 << variables; }
  HD int inLine() const { return (length + size() - 1) >> variables; }
  HD int among(int items) const { return items / length * inLine(); }
  HD int first(int group) const { return group / inLine() * length + group % inLine() * size(); }
  HD int count(int group) const { return std::min(size(), length - group % inLine() * size()); }
};

// Four coefficients, byte by byte.
struct alignas(16) Quad {
  u32 word[16];

  HD static Quad of(const Fe *x) {
    Quad all{};
    UNROLL for (int k = 0; k < 64; k++) all.word[k / 4] |= u32(u8(wide(x[k % 4]) >> k / 4 * 8)) << k % 4 * 8;
    return all;
  }
};

// How a slot, or a group of up to four elements, becomes one element.
struct Fold {
  Groups groups;
  Distinct written;
  Quad ofEntries[8];
  Fe ofElements[4];
};

// The sum of coefficients times entries of D digits: up to 32 of them, or past seven digits up to 8.
template <int D> struct ByteSums {
  static constexpr int PAIRS = D / 2 + 8;
  u32 part[2 * PAIRS] = {};  // part[k] counts 256^k

  // Two parts make a pair. These start at a multiple of p that keeps them positive.
  DEVICE static u32 start(int m) { return (65536u - (m > 0) + (m == PAIRS - 8) - 9 * (m == PAIRS - 6)) << 15; }
  DEVICE u32 pair(int m) const { return m >= 0 && m < PAIRS ? part[2 * m] + (part[2 * m + 1] << 8) : 0; }
  DEVICE ByteSums() {
    UNROLL for (int m = 0; m < PAIRS; m++) part[2 * m] = start(m);
  }
  DEVICE void negate() {
    UNROLL for (int m = 0; m < PAIRS; m++) part[2 * m] = 2 * start(m) - pair(m), part[2 * m + 1] = 0;
  }
  DEVICE void add(const u32 *digit, const Quad &coefficient) {
    UNROLL for (int d = 0; d < D; d++)
      UNROLL for (int k = 0; k < 16; k++) asm("dp4a.s32.u32 %0, %1, %2, %0;" : "+r"(part[d + k]) : "r"(digit[d]), "r"(coefficient.word[k]));
  }
  DEVICE void addUnsigned(u32 bytes, const Quad &coefficient) {
    UNROLL for (int k = 0; k < 16; k++) part[k] = __dp4a(bytes, coefficient.word[k], part[k]);
  }
  DEVICE Fe value() const {
    auto odd = [&](int m) { return __funnelshift_l(pair(m - 1), pair(m + 1), 16); };
    u64 x[3], y[3];
    UNROLL for (int i = 0; i < 3; i++) x[i] = pair(4 * i) | (u64)pair(4 * i + 2) << 32, y[i] = odd(4 * i) | (u64)odd(4 * i + 2) << 32;
    u32 top = odd(12);
    asm("add.cc.u64 %0, %0, %4; addc.cc.u64 %1, %1, %5; addc.cc.u64 %2, %2, %6; addc.u32 %3, %3, 0;"
        : "+l"(x[0]), "+l"(x[1]), "+l"(x[2]), "+r"(top) : "l"(y[0]), "l"(y[1]), "l"(y[2]));
    return D < 6 ? reduceShort(wide({x[0], x[1]}), x[2]) : reduce(wide({x[0], x[1]}), wide({x[2], top}));
  }
};

// Both operands' entries in a slot.
template <class Block> struct Slot {
  static constexpr bool SQUARE = !Block::A;
  static constexpr bool SAVED = Block::B >= (SQUARE ? 5 : 8);  // by the second pass, else it is read again
  static constexpr int QUADS = requires(Block b) { b.slot; } ? 8 : 4;  // A pair's first half has the whole slot.
  Block half[8 / QUADS];

  // "first" counts the second pass's elements.
  DEVICE void load(const Operands &in, int row, int first, int = 4) {
    UNROLL for (int i = 0; i < 8 / QUADS; i++) half[i].load(in, row, first >> 2 << 1 | i);
  }
  DEVICE static void prefetch(const Operands &in, int row, int first) { Block::prefetch(in, row, first / 2); }

  struct Sums {
    ByteSums<Block::A> a;
    ByteSums<Block::B> b;

    DEVICE void values(Fe &x, Fe &y) const { y = b.value(), x = SQUARE ? y : a.value(); }
  };
  // Adds so many quads from the first on. It seems to need the two earlier results,
  // which change nothing.
  DEVICE Sums add(Sums sums, const Operands &in, int first, int quads, const Quad *forA, const Quad *forB, u32 afterA = 0, u32 afterB = 0) const {
    UNROLL for (int q = 0; q < quads; q++) {
      u32 word[Block::A + Block::B];
      half[(first + q) / QUADS].quad(in, (first + q) % QUADS, word);
      UNROLL for (int d = 0; q == 0 && d < Block::A + Block::B; d++) word[d] |= (d < Block::A ? afterA : afterB) & in.zero;
      sums.a.add(word, forA[q]), sums.b.add(word + Block::A, forB[q]);
    }
    return sums;
  }
  DEVICE void fold(const Operands &in, const Fold &by, Fe &x, Fe &y) const { add({}, in, 0, 8, by.ofEntries, by.ofEntries).values(x, y); }
};

template <> struct Slot<PairBlock<false>> {
  static constexpr bool SQUARE = false, SAVED = false;
  using Sums = Slot<Block<1, 1>>::Sums;
  PairSlot planes;

  DEVICE static u32 number(const Operands &in, int row, int first) { return row * u32(in.of[0].pitch >> 1) + (first >> 2); }
  DEVICE void load(const Operands &in, int row, int first, int = 4) { planes.load(in.pair, number(in, row, first)); }
  DEVICE static void prefetch(const Operands &in, int row, int first) {
    const u32 *at = (const u32 *)in.pair.table + in.pair.first + (u64)number(in, row, first) * (u32)in.pair.width;
    toCache(at + 1), toCache(at + 13);
  }
  DEVICE Sums add(Sums sums, const Operands &in, int first, int, const Quad *forA, const Quad *forB, u32 afterA = 0, u32 afterB = 0) const {
    u32 u[8], d[8];
    planes.unpack<true>(in.pair, u, d);
    UNROLL for (int q = 0; q < 2; q++) {
      const u32 x = bytesOf(u + 4 * q, first / 2) | (q ? 0 : afterA & in.zero), fine = bytesOf(d + 4 * q, first / 2) | (q ? 0 : afterB & in.zero);
      sums.a.addUnsigned(x, forA[q]), sums.b.add(&fine, forB[q]), sums.b.addUnsigned(x, forB[q + 2]);
    }
    return sums;
  }
  // Here a quad's entries lie eight apart.
  DEVICE void fold(const Operands &in, const Fold &by, Fe &x, Fe &y) const {
    u32 u[8], d[8];
    planes.unpack<true>(in.pair, u, d);
    Sums sums;
    UNROLL for (int q = 0; q < 8; q++) sums.a.addUnsigned(u[q], by.ofEntries[q]), sums.b.add(d + q, by.ofEntries[q]);
    sums.values(x, y);
    y += reduceShort(wide(x) << (in.pair.shift & 7), u32(x.hi >> 32) >> (32 - in.pair.shift));
  }
};

template <> struct Slot<CrossBlock> : Slot<PairBlock<false>> {
  DEVICE void load(const Operands &in, int row, int first, int = 4) { planes.loadByte(in.pair, number(in, row, first)); }
  DEVICE static void prefetch(const Operands &in, int row, int first) {
    toCache((const u32 *)in.pair.table + in.pair.first + Pair::FINE + (u64)number(in, row, first) * (u32)in.pair.width);
  }
  DEVICE Sums add(Sums sums, const Operands &, int first, int, const Quad *forA, const Quad *forB, u32 = 0, u32 = 0) const {
    u32 u[8], d[8];
    planes.cross(u, d);
    UNROLL for (int q = 0; q < 2; q++) sums.a.addUnsigned(bytesOf(u + 4 * q, first / 2), forA[q]), sums.b.addUnsigned(bytesOf(d + 4 * q, first / 2), forB[q]);
    return sums;
  }
  DEVICE void fold(const Operands &, const Fold &by, Fe &x, Fe &y) const {
    u32 u[8], d[8];
    planes.cross(u, d);
    Sums sums;
    UNROLL for (int q = 0; q < 8; q++) sums.a.addUnsigned(u[q], by.ofEntries[q]), sums.b.addUnsigned(d[q], by.ofEntries[q]);
    sums.values(x, y);
  }
};

// A pair with the cross that shares its first operand.
struct Crossed : Slot<PairBlock<false>> {
  Fe third;

  DEVICE void fold(const Operands &in, const Fold &by, Fe &x, Fe &y) {
    u32 u[8], d[8];
    const u32 shut = planes.shut;
    planes.shut = 0, planes.unpack<true>(in.pair, u, d);
    Sums sums;
    ByteSums<1> other;
    UNROLL for (int q = 0; q < 8; q++) {
      const u32 under = u[q] & Coded::pick(shut << (7 - q), 0, 0xba98);
      sums.a.addUnsigned(u[q] ^ under, by.ofEntries[q]), sums.b.add(d + q, by.ofEntries[q]), other.addUnsigned(under, by.ofEntries[q]);
    }
    sums.values(x, y), third = other.value();
    y += reduceShort(wide(x) << (in.pair.shift & 7), u32(x.hi >> 32) >> (32 - in.pair.shift));
  }
};

template <bool SQUARE_> struct Elements {
  static constexpr bool SQUARE = SQUARE_;
  Fe of[2][4] = {};

  DEVICE void load(const Operands &in, int row, int first, int count) {
    UNROLL for (int u = SQUARE; u < 2; u++)
      UNROLL for (int j = 0; j < 4; j++)
        if (j < count) of[u][j] = *(const Fe *)in.at(u, row, first + j);
  }
  DEVICE static void prefetch(const Operands &, int, int) {}
  DEVICE void fold(const Operands &, const Fold &by, Fe &x, Fe &y) const {
    auto folded = [&](const Fe *element) {
      Acc sum;
      UNROLL for (int j = 0; j < 4; j++) sum.add(element[j], by.ofElements[j]);
      return sum.value();
    };
    y = folded(of[1]), x = SQUARE ? y : folded(of[0]);
  }
};

struct CrossedElements : Elements<false> {
  Fe more[4] = {}, third;

  DEVICE void load(const Operands &in, int row, int first, int count) {
    Elements::load(in, row, first, count);
    UNROLL for (int j = 0; j < 4; j++)
      if (j < count) more[j] = in.third[in.block(0, row, first + j)];
  }
  DEVICE void fold(const Operands &in, const Fold &by, Fe &x, Fe &y) {
    Acc sum;
    UNROLL for (int j = 0; j < 4; j++) sum.add(more[j], by.ofElements[j]);
    third = sum.value(), Elements::fold(in, by, x, y);
  }
};

// Where the folded operands go, if anywhere.
struct Saved {
  Fe *of[2], *third, *again;  // The last gets the first operand too.

  DEVICE void put(i64 i, Fe x, Fe y) const {
    if (of[0]) of[0][i] = x;
    if (of[1]) of[1][i] = y;
  }
};

// What the first three coins make of the first pass.
struct FirstFold {
  Quad plain[4];         // the last two are for a pair, and times 2^shift
  const Quad *weighted;  // the same times each run's weight; without a step, only once and without
  int step;
  const Fe *grids;  // the first pass's, for so many slots
  int slots;
  Fe ofCells[27];
};

struct Eight {
  Fe x[8];
};

__global__ void weighCoefficients(Quad *out, const Fe *weight, i64 quads, Eight coefficient) {
  const i64 id = blockIdx.x * (i64)blockDim.x + threadIdx.x;
  if (id >= quads) return;
  Fe x[4];
  UNROLL for (int i = 0; i < 4; i++) x[i] = (id % 2 ? coefficient.x[4 + i] : coefficient.x[i]) * (weight ? weight[id / 2] : Fe{1});
  out[id] = Quad::of(x);
}

// A thread walks down a column of slots. Its grid's corners needn't be summed, since they follow from the first grid.
template <class Slot, bool CORNERS = false>
__global__ __launch_bounds__(THREADS, 2) void secondGrid(Fe *out, Operands in, const Fe *weight, Shape s, FirstFold by, Saved saved) {
  constexpr bool ALL = Slot::SAVED || CORNERS;  // four elements are needed, not just their differences
  const int id = blockIdx.x * THREADS + threadIdx.x, worked = s.groups.among(s.columns / 4), column = 4 * s.groups[id % worked];
  if (id >= worked * s.slices) return;
  const int run = column / (s.columns / s.runs);
  const bool apart = Slot::SQUARE || !by.step;  // the weights aren't in the coefficients
  Slot slot;
  Quad weighted[2];
  Fe nextWeight;
  auto fetch = [&](int row) {
    const i64 at = (i64)row * s.runs + run;
    slot.load(in, row, column);
    if (!Slot::SQUARE) weighted[0] = by.weighted[at * by.step], weighted[1] = by.weighted[at * by.step + 1];
    if (apart) nextWeight = weight[at];
    if (row + s.slices < s.rows) Slot::prefetch(in, row + s.slices, column), toCache(by.weighted + (at + (i64)s.slices * s.runs) * by.step);
  };

  Acc cell[5], corner[4];
  fetch(id / worked);
  for (int row = id / worked; row < s.rows; row += s.slices) {
    Fe x[4] = {}, y[4] = {};  // the first element, and the others less that
    const Fe w = nextWeight;
    typename Slot::Sums start;
    if (!ALL) start = slot.add({}, in, 0, 2, weighted, by.plain), start.a.negate(), start.b.negate();
    UNROLL for (int q = !ALL; q < 4; q++) {
      const int before = ALL ? q : q - 1;
      slot.add(start, in, 2 * q, 2, weighted, by.plain, x[before].lo, y[before].lo).values(x[q], y[q]);
    }
    if (row + s.slices < s.rows) fetch(row + s.slices);
    UNROLL for (int q = 0; Slot::SAVED && q < 4; q++) saved.put((i64)row * s.columns + column + q, x[q], y[q]);
    UNROLL for (int q = 0; CORNERS && q < 4; q++) corner[q].add(x[q] *= w, y[q]);
    UNROLL for (int q = 1; ALL && q < 4; q++) x[q] -= x[0], y[q] -= y[0];
    if (apart && !CORNERS) x[1] *= w, x[2] *= w, x[3] *= w;
    cell[0].add(x[1], y[1]), cell[1].add(x[2], y[2]), cell[4].add(x[3] - x[2], y[3] - y[2]);
    cell[3].add(x[3] -= x[1], y[3] -= y[1]), cell[2].add(x[3] - x[2], y[3] - y[2]);
  }

  out += 9ll * id;
  UNROLL for (int k = 0; k < 5; k++) out[k + 1 + (k > 0) + (k > 3)] = cell[k].value();
  for (int i = id; !CORNERS && i < by.slots; i += worked * s.slices)
#pragma unroll 9
    for (int k = 0; k < 27; k++)
      UNROLL for (int q = 0; q < 4; q++) corner[q].add(by.grids[(4ll * i + q) * 27 + k], by.ofCells[k]);
  UNROLL for (int q = 0; q < 4; q++) out[2 * ternary(q)] = corner[q].value();
}

// A thread walks down a column, and folds and saves a and b there. The four threads of a group each sum one corner and
// one edge of its grid, and take turns at the centre.
template <class Source>
__global__ __launch_bounds__(THREADS, sizeof(Source) > 160 ? 2 : 3) void laterGrid(
    Fe *out, Operands in, const Fe *weight, Shape s, Fold fold, Groups groups, Saved saved) {
  int id = (blockIdx.x * THREADS + threadIdx.x) >> groups.variables, q = threadIdx.x % groups.size();
  int slice = id / groups.among(s.columns), group = id % groups.among(s.columns), column = groups.first(group) + q;
  int rows = slice < s.slices && q < groups.count(group) ? s.rows : 0;
  int first = fold.groups.first(fold.written.source(column)), count = fold.groups.count(column);
  weight += column / (s.columns / s.runs);

  constexpr bool CROSSED = requires(Source x) { x.third; };
  Source next;
  Fe nextWeight, nextCrossing{};
  auto fetch = [&](int row) {
    nextWeight = {};
    if (row < rows) next.load(in, row, first, count), nextWeight = weight[(i64)row * s.runs];
    if (CROSSED && row < rows) nextCrossing = in.crossing[row];
    if (row + s.slices < rows) Source::prefetch(in, row + s.slices, first);
  };
  Acc corner, edge, centre;
  Fe centreX{}, centreY{};
  int along = groups.size() == 4 && q % 3 ? 2 : 1;
  fetch(slice);
  for (int top = 0, turn = 0; top < s.rows; top += s.slices, turn = (turn + 1) % 4) {
    int row = top + slice;
    Fe w = nextWeight, x, y;
    next.fold(in, fold, x, y);
    if constexpr (CROSSED) {
      Acc both;
      both.add(y, w), both.add(next.third, nextCrossing);
      if (row < rows) saved.put((i64)row * s.columns + column, x, y), saved.third[(i64)row * s.columns + column] = next.third;
      fetch(row + s.slices);
      x = row < rows ? x : Fe{}, y = row < rows ? both.value() : Fe{};
    } else {
      fetch(row + s.slices);
      if (row < rows) saved.put((i64)row * s.columns + column, x, y);
      else y = {};  // An empty slot would give a pair's constant.
      x *= w;
    }
    corner.add(x, y);
    x -= shuffleXor(x, along), y -= shuffleXor(y, along);
    edge.add(x, y);
    x += shuffleXor(x, 3), y += shuffleXor(y, 3);
    if (turn == q) centreX = x, centreY = y;
    if (turn == 3 || top + s.slices >= s.rows) centre.add(centreX, centreY), centreX = {};
  }

  Fe middle = centre.value();
  middle += shuffleXor(middle, 1), middle += shuffleXor(middle, 2);
  if (slice >= s.slices) return;
  out += (i64)id * powerOfThree(groups.variables);
  out[2 * ternary(q)] = corner.value();
  if (groups.size() == 4 || q == 0) out[ternary(q) + ternary(q ^ along)] = edge.value();
  if (q == 3) out[4] = middle;
}

template <class Source> __global__ void lastFold(Saved saved, Operands in, u32 n, u32 columns, Fold fold) {
  u32 id = blockIdx.x * blockDim.x + threadIdx.x;
  if (id >= n) return;
  Source group;
  Fe x, y;
  group.load(in, id / columns, fold.groups.first(fold.written.source(id % columns)), fold.groups.count(id % columns));
  group.fold(in, fold, x, y), saved.put(id, x, y);
  if constexpr (requires { group.third; }) {
    saved.third[id] = group.third, saved.again[id] = x;
  }
}

// ---- Weights, and a grid's way to the host

// The stride of the dims from..to taken as one, or 0 if they don't lie evenly.
i64 mergedStride(const Summand &s, const View &view, int from, int to) {
  i64 stride = 0, size = 1;
  for (int d = to - 1; d >= from; size *= s.dims[d--].n) {
    if (size == 1) stride = view.stride(d);
    if (s.dims[d].n > 1 && view.stride(d) != stride * size) return 0;
  }
  return size > 1 ? stride : 0;
}

i64 sizeOf(const Summand &s, int from, int to) { return from < to ? s.dims[from].n * sizeOf(s, from + 1, to) : 1; }

// A product of field views over some of the summand's dims.
struct Factors {
  int dims = 0, count = 0;
  u32 n[MAX_DIMS];
  const Fe *p[MAX_FACTORS];
  i64 stride[MAX_FACTORS][MAX_DIMS], size = 1;
  bool ready;  // it is one view, without gaps

  Factors(const Summand &s, const std::vector<const View *> &views, int from, int to) : dims(to - from) {
    for (int d = from; d < to; d++) size *= n[d - from] = s.dims[d].n;
    for (auto *view : views) {
      for (int d = from; d < to; d++) stride[count][d - from] = view->stride(d);
      p[count++] = (const Fe *)view->p;
    }
    ready = count == 1 && mergedStride(s, *views[0], from, to) == 1;
  }

  DEVICE Fe at(u32 index) const {
    Fe product{1};
    for (int k = 0; k < count; k++) {
      const Fe *entry = p[k];
      u32 rest = index;
      for (int d = dims - 1; d >= 0; rest /= n[d--]) entry += rest % n[d] * stride[k][d];
      product = k ? product * *entry : *entry;
    }
    return product;
  }
};

__global__ void multiplyOut(Fe *out, Factors f) {
  u32 id = blockIdx.x * blockDim.x + threadIdx.x;
  if (id < f.size) out[id] = f.at(id);
}

// The columns' weights. They vary along some of a group's variables, and only there does padding make them 0.
struct ColumnWeights {
  Fe *p;  // null if all are 1
  Groups groups;
  int varies;

  DEVICE int column(int group, int i) const { return (i & varies) < groups.count(group) ? groups.first(group) + (i & varies) : -1; }
};

// A pass's weights come from those of the pass before.
struct FoldedWeights {
  ColumnWeights before;
  Eight coefficient;

  DEVICE Fe at(int group) const {
    Acc sum;
    UNROLL for (int i = 0; i < 8; i++) sum.add(before.column(group, i) < 0 ? Fe{} : before.p[before.column(group, i)], coefficient.x[i]);
    return sum.value();
  }
};

HD int pointsOf(Groups g) { return g.variables ? powerOfThree(g.variables) : SLOPE_CELLS; }

// What a pass leaves: a grid for each slice and group.
struct Grids {
  const Fe *cells;
  int slices, groups, inSlot;
  Distinct worked;  // slots
  int few;          // The slices are first added up to so many,
  Fe *summed;       // which go here if it isn't null.
};

// Total [i][cell] is the sum over slices and groups of that cell under the weight of the group's column i.
constexpr int WEIGHERS = 256;
template <class From> __global__ void weighGrids(Grids g, ColumnWeights weight, From from, Totals totals, Mail mail) {
  __shared__ Fe cells[WEIGHERS], weights[WEIGHERS];
  const int me = threadIdx.x, size = weight.groups.size(), points = pointsOf(weight.groups), abreast = WEIGHERS / points;
  const i64 inSlice = g.worked.among(g.groups / g.inSlot) * g.inSlot * points;
  Acc sum;
  for (int first = blockIdx.x * abreast; first < g.few * g.groups; first += gridDim.x * abreast) {
    const int count = min(abreast, g.few * g.groups - first), column = weight.column((first + me / size) % g.groups, me % size);
    weights[me] = Fe{!weight.p};
    if (me / size < count && weight.p && column >= 0) weight.p[column] = weights[me] = from.at(column);
    cudaGridDependencySynchronize();
    if (const int item = first + me / points, group = item % g.groups; me / points < count) {
      const i64 start = item / g.groups * inSlice + (g.worked.rank(group / g.inSlot) * g.inSlot + group % g.inSlot) * points + me % points;
      Fe total{};
#pragma unroll 8
      for (i64 i = start; i < g.slices * inSlice; i += g.few * inSlice) total += g.cells[i];
      cells[me] = total;
      if (g.summed) g.summed[start] = total;
    }
    __syncthreads();
    for (int j = 0; me < size * points && j < count; j++) sum.add(cells[j * points + me % points], weights[j * size + me / points]);
    __syncthreads();
  }
  if (me < size * points) totals.add(me, sum.value());
  totals.leave(mail);
}

// ---- The host's side

// The weighed grid: for each column of a group, the cells.
struct Grid {
  std::vector<Fe> cell;
  int variables = 0;
  int differences = 0;  // in so many of the next variables the middle number is the product of the differences

  std::array<Fe, 3> quadratic(int column, int triple) const {
    const Fe *x = &cell[column * powerOfThree(variables) + 3 * triple];
    Fe top = differences > 0 ? x[1] : x[0] + x[2] - x[1];
    return {x[0], x[2] - x[0] - top, top};
  }

  std::vector<Fe> message() const {
    std::vector<Fe> h(4);
    for (int pair = 0; pair < 1 << (variables - 1); pair++) {
      int triple = 2 * ternary(pair);
      auto even = quadratic(2 * pair, triple), odd = quadratic(2 * pair + 1, triple);
      for (int e = 0; e < 3; e++) h[e] += even[e], h[e + 1] += odd[e] - even[e];
    }
    return h;
  }

  // The weights of a variable's three numbers in the value at r.
  static std::array<Fe, 3> along(Fe r, bool differences) {
    const Fe s = Fe{1} - r;
    return differences ? std::array{s, -(r * s), r} : std::array{s * s, r * s, r * r};
  }

  void bind(Fe r) {
    std::array<Fe, 3> weight[2] = {along(r, differences > 0)};
    for (int e = 0; e < 3; e++) weight[0][e] -= weight[1][e] = r * weight[0][e];
    int triples = powerOfThree(--variables);
    for (int pair = 0; pair < 1 << variables; pair++)
      for (int triple = 0; triple < triples; triple++) {
        Acc sum;
        for (int i = 0; i < 6; i++) sum.add(weight[i / 3][i % 3], cell[3 * ((2 * pair + i / 3) * triples + triple) + i % 3]);
        cell[pair * triples + triple] = sum.value();
      }
    differences--;
  }
};

struct Kernels {
  struct First {
    void (*grid)(Fe *, Operands, const Fe *, Shape, int);
    int shared, differences, busy;  // threads of a block
  } first;
  void (*second)(Fe *, Operands, const Fe *, Shape, FirstFold, Saved);
  struct Later {
    decltype(&laterGrid<Elements<true>>) grid;
    decltype(&lastFold<Elements<true>>) fold;
  } third, later;
  bool saves;
  void (*slopes)(Fe *, Operands, const Fe *, Shape);

  template <class Block> static decltype(slopes) slopesOf() {
    if constexpr (std::is_same_v<Block, CrossBlock>) { return crossSlopes; }
    else if constexpr (Block::A && Block::B <= 3) { return slopeGrid<Block>; }
    else { return nullptr; }
  }

  template <class Block> static First firstOf() {
    if constexpr (Block::A) {
      using Sums = PointSums<Block>;
      constexpr int SHARED = TEAM * TEAMS * (Sums::PARTS * TEAM * sizeof(int4) + sizeof(typename Sums::Weight));
      CUDA(cudaFuncSetAttribute(firstGrid<Block>, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED));
      return {firstGrid<Block>, SHARED, 3 - Sums::NARROW, TEAM * TEAMS};
    } else {
      return {squareGrid<Block::B>, 0, 3, THREADS};
    }
  }

  template <class Block> static Kernels of() {
    using Folded = Elements<!Block::A>;
    using Third = std::conditional_t<Slot<Block>::SAVED, Folded, Slot<Block>>;
    return {firstOf<Block>(), secondGrid<Slot<Block>>, {laterGrid<Third>, lastFold<Third>}, {laterGrid<Folded>, lastFold<Folded>}, Slot<Block>::SAVED, slopesOf<Block>()};
  }

  template <int D = 3> void takeStretches(int digits) {
    if (digits == D) first = {stretchGrid<D>, 0, 3, 8 * THREADS}, second = secondGrid<Slot<Block<0, D>>, true>;
    if constexpr (D < 7) {
      takeStretches<D + 1>(digits);
    }
  }

  template <int A = 0, int B = 1> static Kernels ofDigits(int a, int b) {
    constexpr bool WIDEST = !hasKernels(A + 1, B);
    if constexpr (!WIDEST || hasKernels(0, B + 1))
      if (a != A || b != B) return ofDigits<(WIDEST ? 0 : A + 1), B + WIDEST>(a, b);
    return of<Block<A, B>>();
  }
};

// The weights with which the last n coins fold 2^n entries.
std::vector<Fe> foldWeights(const std::vector<Fe> &coins, int n) {
  std::vector<Fe> w(1 << n, Fe{1});
  for (int a = 0; a < n; a++)
    for (int i = 0; i < 1 << a; i++) w[i + (1 << a)] = w[i] * coins.end()[a - n], w[i] -= w[i + (1 << a)];
  return w;
}

struct Integers {
  int operand, digits;
  Digits at;
  EntryRange range;
};

int blocksAtOnce(auto kernel, int shared = 0) {
  int blocks;
  CUDA(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&blocks, kernel, THREADS, shared));
  return blocks;
}

// The number of slices that takes least time, if the card holds so many workers at once and each needs so many rows' time to start.
int slicesFor(i64 rows, i64 workersInSlice, i64 atOnce, double start) {
  auto inWaves = [&](int waves) { return ceilDiv(rows, ceilDiv(rows, std::max<i64>(waves * atOnce / workersInSlice, 1))); };
  auto time = [&](i64 slices) { return (ceilDiv(slices * workersInSlice, atOnce) + 0.12) * (ceilDiv(rows, slices) + start); };
  return std::ranges::min(std::views::iota(1, 17) | std::views::transform(inWaves), {}, time);
}

class Product : public IntegerRounds {
  struct Pass {
    Shape shape;
    ColumnWeights weight;
    Grids grids;
    int blocks;
    Saved saved;
  };
  Card &c;
  std::vector<Integers> operands;
  Operands in;
  Factors rowFactors, columnFactors;
  std::vector<int> degrees;
  std::optional<Factors> lanes;  // With slopes these stand apart. Pass 1 then has slots as its items, and there is no pass 0.
  Kernels kernels;
  std::vector<Pass> passes;
  int repeat = 1;
  bool square, inCoefficients;  // whether the second pass has its weights there
  Fe *weight, *partial;
  Quad *coefficients;
  Totals totals;
  Step fromKept, riding;

  std::vector<Fe> coins;
  size_t started = 0;
  Mail mail;
  Grid grid;
  SlopeRounds slopes;
  Saved folded{};

  // Where the operands lie after the passes so far, and how the coins since then fold them.
  Operands source() const {
    const Pass &last = passes[started - 1];
    auto elements = [&](int u) { return Digits{(const int4 *)last.saved.of[u], 0, last.shape.columns}; };
    return last.saved.of[1] ? Operands{.of = {elements(0), elements(1)}, .third = last.saved.third, .crossing = in.crossing} : in;
  }
  const Kernels::Later &nextKernels() const { return started == 2 ? kernels.third : kernels.later; }
  Fold nextFold() const {
    Fold fold{started == 2 ? Groups{4, 2} : passes[started - 1].weight.groups, passes[started - 1].shape.groups};
    std::ranges::copy(foldWeights(coins, fold.groups.variables), fold.ofElements);
    auto w = lanes && started == 2 ? slopes.weights() : foldWeights(coins, started == 2 ? 5 : 0), straight = w;
    for (size_t i = 0; (in.pair.plain() || in.pair.cross) && i < w.size(); i++) w[i] = straight[i % 4 * 8 + i / 4];
    for (size_t q = 0; q < w.size() / 4; q++) fold.ofEntries[q] = Quad::of(&w[4 * q]);
    return fold;
  }

  void startSecondPass(const Pass &pass, const Eight &plain) {
    const Grids &before = passes[0].grids;
    FirstFold fold{{Quad::of(plain.x), Quad::of(plain.x + 4)}, coefficients, 2 * inCoefficients, before.summed, int(before.few * before.worked.among(before.groups / 4)), {1}};
    for (int v = 0, n = 1; v < 3; v++, n *= 3) {
      const auto along = Grid::along(coins[v], v < kernels.first.differences);
      for (int k = 3 * n; k--;) fold.ofCells[k] = fold.ofCells[k % n] * along[k / n];
    }
    Eight shifted = plain;
    for (Fe &x : shifted.x) x *= Fe{1u << in.pair.shift};
    fold.plain[2] = Quad::of(shifted.x), fold.plain[3] = Quad::of(shifted.x + 4);
    const i64 quads = 2 * (inCoefficients ? rowFactors.size : 1);
    if (!square) weighCoefficients<<<ceilDiv(quads, THREADS), THREADS, 0, c.stream>>>(coefficients, inCoefficients ? weight : nullptr, quads, plain);
    kernels.second<<<pass.blocks, THREADS, 0, c.stream>>>(partial, in, weight, pass.shape, fold, pass.saved);
  }

  void startPass() {
    const Pass &pass = passes[started];
    mail = c.mail();
    auto weigh = [&](auto from) {
      const int points = pointsOf(pass.weight.groups), abreast = WEIGHERS / points;
      totals.out = mail.data, totals.n = points * pass.weight.groups.size();
      totals.blocks = std::min<int>(ceilDiv(pass.grids.few * pass.grids.groups, abreast), 2 * c.sms);
      c.launchEarly(weighGrids<decltype(from)>, totals.blocks, WEIGHERS, 0, pass.grids, pass.weight, from, totals, mail);
    };
    if (coins.empty()) {
      if (!rowFactors.ready) multiplyOut<<<ceilDiv(rowFactors.size, 256), 256, 0, c.stream>>>(weight, rowFactors);
      if (fromKept) fromKept();
      if (lanes) multiplyOut<<<1, 32, 0, c.stream>>>(mail.data + SLOPE_CELLS, *lanes);
      if (lanes) kernels.slopes<<<pass.blocks, THREADS, 0, c.stream>>>(partial, in, weight, pass.shape);
      else kernels.first.grid<<<pass.blocks, THREADS, kernels.first.shared, c.stream>>>(partial, in, weight, pass.shape, repeat);
      if (riding) riding();
      weigh(columnFactors);
    } else {
      FoldedWeights from{passes[started - 1].weight};
      std::ranges::copy(foldWeights(coins, from.before.groups.variables), from.coefficient.x);
      if (started == 1) startSecondPass(pass, from.coefficient);
      else nextKernels().grid<<<pass.blocks, THREADS, 0, c.stream>>>(partial, source(), weight, pass.shape, nextFold(), pass.weight.groups, pass.saved);
      weigh(from);
    }
    started++;
  }

 public:
  Product(Card &c, std::vector<Integers> operands, Operands where, int rows, Factors onRows, Factors onColumns, std::vector<int> degrees, Sources sources,
          std::optional<Factors> lanes, bool stretches)
      : c(c), operands(operands), in(where), rowFactors(onRows), columnFactors(onColumns), degrees(degrees), lanes(lanes), passes(lanes.has_value()) {
    rounds = degrees.size(), square = operands[0].operand == operands[1].operand;
    kernels = in.pair.cross ? Kernels::of<CrossBlock>() : in.pair.table ? (in.pair.plain() ? Kernels::of<PairBlock<false>>() : Kernels::of<PairBlock<true>>())
              : in.coded.p  ? in.coded.many ? Kernels::of<CodedBlock<true>>() : Kernels::of<CodedBlock<false>>() : Kernels::ofDigits(square ? 0 : operands[0].digits, operands[1].digits);
    REQUIRE(kernels.slopes || !lanes);
    int items = onColumns.size, runs = onRows.size / rows;
    for (int u = 0; u < 2; u++) in.of[u] = operands[u].at;
    for (int n = 2; square && !onColumns.count && sources.empty() && n <= REPEAT; n++)
      if (items / runs % (32 * n) == 0 && (c.toy() || (i64)rows * items / 16 / n >= 2 * TEAMS * c.sms)) repeat = n;
    if (int digits = operands[0].digits; square && repeat < 3 && digits < 5) kernels.first = Kernels::ofDigits(digits, digits).first, repeat = 1;
    auto bits = [&](int u, int digits) { return operands[u].digits == digits ? std::min(8 * digits, operands[u].range.bits) : 128; };
    if (bits(0, 3) + bits(1, 5) <= 58) kernels.first = Kernels::firstOf<Block<3, 5, 58>>();
    if (stretches) kernels.takeStretches(operands[0].digits), repeat = 1;
    inCoefficients = !square && !lanes && !kernels.saves && items / runs >= 512;

    Sources slots;
    for (u32 i = 0; i < 2 * sources.size(); i++) slots.push_back(2 * sources[i / 2] + i % 2);

    i64 partials = 0;
    for (int bound = 0, length = 1, d = onColumns.dims; bound < rounds;) {
      while (d > 0 && std::has_single_bit((u32)length)) length *= onColumns.n[--d];
      const int number = passes.size(), inSlot = number ? 1 : 4;
      const bool onNodes = lanes && number == 1;
      const Groups groups{length, onNodes ? 0 : number ? std::min(2, rounds - bound) : 3};
      const Distinct distinct = number < 2 ? Distinct(c, slots) : Distinct();
      const int count = groups.among(items) / (number ? 1 : repeat), worked = distinct.among(count / inSlot) * inSlot, points = pointsOf(groups);
      const i64 workers = onNodes ? 32 * runs * ceilDiv(worked / runs, 4) : worked * (number == 0 ? 3 : number == 1 ? 1 : groups.size());
      const i64 inBlock = number ? THREADS : kernels.first.busy;
      const int atOnce = number == 0 ? blocksAtOnce(kernels.first.grid, kernels.first.shared)
                         : onNodes   ? blocksAtOnce(kernels.slopes)
                         : number == 1 ? blocksAtOnce(kernels.second) : blocksAtOnce((number == 2 ? kernels.third : kernels.later).grid);
      const int slices = slicesFor(rows, workers, atOnce * inBlock * c.sms, (number && !onNodes) || stretches ? 4 : 20. / repeat);
      const int few = std::clamp(2 * c.sms * (WEIGHERS / points) / count, 1, (slices + 3) / 4);

      Pass pass{{rows, number ? items : items / 16, runs, slices, distinct}, {onColumns.count ? c.scratch<Fe>(items) : nullptr, groups},
                {nullptr, slices, count, inSlot, distinct, few, number ? nullptr : c.scratch<Fe>(few * worked * points)}, int(ceilDiv(workers * slices, inBlock))};
      for (int v = 0; v < groups.variables; v++) pass.weight.varies |= (degrees[bound + v] == 3) << v;
      for (int u = square; u < 2 && number + kernels.saves >= 2; u++)
        pass.saved.of[u] = number > 2 && passes[number - 2].saved.of[u] ? passes[number - 2].saved.of[u] : c.scratch<Fe>((i64)rows * items);
      partials = std::max(partials, (i64)slices * worked * points);
      passes.push_back(pass), stops.push_back(bound);
      bound += onNodes ? 5 : groups.variables, items = groups.among(items), length = groups.inLine();
    }
    weight = onRows.ready ? (Fe *)onRows.p[0] : c.scratch<Fe>(onRows.size);
    coefficients = c.scratch<Quad>(2 * (inCoefficients ? onRows.size : 1));
    partial = c.scratch<Fe>(partials), totals = totalsFor(c, 8 * 27);
    for (Pass &pass : passes) pass.grids.cells = partial;

    const Buffer *host = in.pair.cross ? nullptr : in.pair.table ? in.pair.u : in.coded.codes;
    KeptGrids kept = host ? std::exchange(c.attached<KeptGrids>(*host), {}) : KeptGrids{};
    if (kept.rows != rows || (lanes ? 1 : 32) * kept.slots != onColumns.size || 2 * kept.slots != in.of[0].pitch || runs > 1 || kept.slopes != bool(lanes)) return;
    kept.weight = in.pair.table ? in.pair.room : in.coded.room, in.afresh = c.scratch<u32>(1);
    fromKept = [=, this, &c, factors = c.scratch<Fe>(kept.segments)] {
      CUDA(cudaMemsetAsync(in.afresh, 0, sizeof(u32), c.stream));
      segmentFactors<<<kept.segments, 32, 0, c.stream>>>(factors, kept, weight, in.afresh);
      joinKeptGrids<<<dim3(ceilDiv(kept.slots * kept.inSlot(), THREADS), passes[kept.slopes].shape.slices), THREADS, 0, c.stream>>>(partial, kept, factors);
    };
  }

  // Takes on the rounds of a cross with other weights on the rows only.
  bool carry(const Operands &cross, const Factors &onRows, const Factors &onColumns, const Factors &onLanes, size_t itsRounds) {
    auto same = [](const Factors &a, const Factors &b) { return a.count == b.count && a.size == b.size && std::is_permutation(a.p, a.p + a.count, b.p); };
    if (!lanes || !in.pair.plain() || cross.pair.gate != in.pair.gate || cross.pair.table != in.pair.table || itsRounds != degrees.size()) return false;
    if (!same(onColumns, columnFactors) || !same(onLanes, *lanes) || onRows.size != passes[1].shape.rows || passes[1].shape.runs > 1) return false;
    Fe *crossing = c.scratch<Fe>(onRows.size);
    in.crossing = crossing, kernels.third = {laterGrid<Crossed>, lastFold<Crossed>}, kernels.later = {laterGrid<CrossedElements>, lastFold<CrossedElements>};
    for (size_t i = 2; i < passes.size(); i++) passes[i].saved.third = i > 3 ? passes[i - 2].saved.third : c.scratch<Fe>((i64)passes[i].shape.rows * passes[i].shape.columns);
    riding = [=, this] {
      multiplyOut<<<ceilDiv(onRows.size, 256), 256, 0, c.stream>>>(crossing, onRows);
      crossSlopes<<<passes[1].blocks, THREADS, 0, c.stream>>>(partial, in, crossing, passes[1].shape);
    };
    return true;
  }
  void foldCross(bool second, Fe *out) { (second ? folded.third : folded.again) = out, fold(-1, nullptr); }

  void start() override { coins.clear(), started = lanes.has_value(), startPass(); }

  std::vector<Fe> message() override {
    if (lanes && coins.empty()) slopes.start(c.await(mail, c.id));
    if (lanes && coins.size() < 5) return slopes.message();
    if (grid.variables == 0) {
      grid.variables = passes[started - 1].weight.groups.variables, grid.differences = started == 1 ? kernels.first.differences : 2;
      const Fe *arrived = c.await(mail, c.id);
      grid.cell.assign(arrived, arrived + (powerOfThree(grid.variables) << grid.variables));
    }
    auto h = grid.message();
    h.resize(degrees[coins.size()] + 1);
    for (size_t e = 0; lanes && e < h.size(); e++) h[e] *= slopes.lanes[0];
    return h;
  }

  void bind(Fe r) override {
    coins.push_back(r);
    lanes && coins.size() <= 5 ? slopes.bind(r) : grid.bind(r);
    if (grid.variables == 0 && (!lanes || coins.size() >= 5) && started < passes.size()) startPass();
  }

  // One kernel folds both, once it knows where to.
  void fold(int operand, Fe *out) override {
    if (out) folded.of[operand == operands[1].operand] = out;
    if (!folded.of[square] || !folded.of[1] || (riding && !(folded.third && folded.again))) return;
    const Fold fold = nextFold();
    const u32 columns = passes.back().weight.groups.among(passes.back().shape.columns), n = passes.back().shape.rows * columns;
    nextKernels().fold<<<ceilDiv(n, THREADS), THREADS, 0, c.stream>>>(std::exchange(folded, {}), source(), n, columns, fold);
  }
};

// Its messages are part of another's.
struct Rider : IntegerRounds {
  Product &host;
  int second;

  Rider(Product &host, int second) : host(host), second(second) { rounds = host.rounds, stops = host.stops; }
  std::vector<Fe> message() override { return std::vector<Fe>(2); }
  void bind(Fe) override {}
  void fold(int operand, Fe *out) override { host.foldCross(operand == second, out); }
};

struct Host {
  Product *product;
  std::vector<int> vacant;  // the degrees of the vacant rounds that follow its own
};

// The product with the dims from "split" on as its columns, if the operands allow that.
std::unique_ptr<IntegerRounds> splitAt(Card &c, const Summand &s, int split) {
  int dims = s.dims.size(), runFrom = split, plainFrom = split;  // no row's weight, and no weight at all, has these dims
  std::vector<Integers> integers;
  std::vector<const View *> onRows, onColumns;
  Buffers whole;
  auto has = [&](const View *view, int d) { return s.dims[d].n > 1 && view->stride(d); };
  for (int u = 0; u < (int)s.operands.size(); u++)
    for (int copy = 0; copy < s.operands[u].pow; copy++) {
      const View &view = s.operands[u].view;
      if (view.b->kind == Buffer::Int) {
        i64 pitch = mergedStride(s, view, 0, split), next = view.b->digits > 1 ? view.b->n : 0;
        if (view.b->bf16) return nullptr;
        if (!pitch || mergedStride(s, view, split, dims) != 1 || (view.o | view.c | pitch | next) % 16) return nullptr;
        if (view.b->n == sizeOf(s, 0, dims)) whole.push_back(view.b);
        integers.push_back({u, view.b->digits, {(const int4 *)view.p, next / 16, pitch / 16}, c.attached<EntryRange>(*view.b)});
        continue;
      }
      int from = dims, to = 0;
      for (int d = 0; d < dims; d++)
        if (has(&view, d)) from = std::min(from, d), to = d + 1;
      (from < split ? onRows : onColumns).push_back(&view);
      plainFrom = std::max(plainFrom, to);
      if (from < split) runFrom = std::max(runFrom, to);
    }
  if (integers.size() != 2 || onRows.size() + onColumns.size() > MAX_FACTORS) return nullptr;
  if (integers[0].digits > integers[1].digits) std::swap(integers[0], integers[1]);
  bool square = integers[0].operand == integers[1].operand;
  if (!hasKernels(square ? 0 : integers[0].digits, integers[1].digits)) return nullptr;
  auto view = [&](int u) -> const View & { return s.operands[integers[u].operand].view; };
  bool lazy = view(0).form || view(1).form;
  Operands in{};
  if (lazy) {
    if (!Pair::of(c, view(0), view(1)) && !Coded::of(c, view(0), view(1))) std::swap(integers[0], integers[1]);
    in.pair = Pair::of(c, view(0), view(1)).value_or(Pair{}), in.coded = Coded::of(c, view(0), view(1)).value_or(Coded{});
    if (!(in.pair.table || in.coded.p) || view(0).o || view(0).c || integers[0].at.pitch % 2) return nullptr;
  }

  auto isNumber = [&](auto *view) { return std::ranges::none_of(std::views::iota(0, dims), [&](int d) { return has(view, d); }); };
  if (in.pair.gate) std::erase_if(onColumns, [&](auto *view) { return isNumber(view) && onRows.emplace_back(view); });

  // Where many neighbours share all their weights, they can be summed first.
  const i64 plain = sizeOf(s, plainFrom, dims);
  const bool stretches = square && !s.slopes && integers[0].digits >= 3 && integers[0].digits <= 7 && plain % 64 == 0 && plain < 256;
  if (plain >= 64 && !stretches) {
    onRows.insert(onRows.end(), onColumns.begin(), onColumns.end());
    onColumns.clear(), runFrom = plainFrom;
  }

  // Variables are taken while at most one factor has each, no factor more than six, and much is left.
  size_t most = 5;
  while (most < 11 && (c.toy() || sizeOf(s, 0, dims) >> most > SMALL)) most += 2;
  std::vector<int> degrees, taken(onColumns.size());
  auto take = [&](int d) {
    int degree = 2;
    for (size_t k = 0; k < onColumns.size(); k++) degree += has(onColumns[k], d), taken[k] += has(onColumns[k], d);
    if (degree > 3 || std::ranges::count(taken, 7) || degrees.size() == most) return false;
    return degrees.push_back(degree), true;
  };
  i64 line = 1;  // the entries up to the first padding
  for (int d = dims - 1, going = true; d >= runFrom; d--) {
    if (std::has_single_bit((u64)line)) line *= s.dims[d].n;
    for (int bit = 0; going && bit < ceilLog2(s.dims[d].n); bit++) going = take(d);
  }
  if (degrees.size() < 5 || line % 32) return nullptr;
  bool skips = whole.size() == 2 && !lazy && !stretches && runFrom == split && line % 64 == 0;
  if (skips && square) skips = std::ranges::count(nonzeroWindows(c, *whole[0]), 0, &Windows::value_type::first);  // else it takes long runs
  std::vector<const View *> onLanes;
  if (s.slopes) std::erase_if(onColumns, [&](auto *view) { return has(view, dims - 1) && onLanes.emplace_back(view); });
  std::vector<int> vacant;
  for (int d = dims, live = 0; d-- && (live += ceilLog2(s.dims[d].n)) <= std::ssize(degrees);)
    for (int b = ceilLog2(s.dims[d].n); b < s.dims[d].bits; b++)
      for (int &degree = vacant.emplace_back(); auto &x : s.operands) degree += x.view.stride(d) ? x.pow : 0;
  if (Product *host = in.pair.cross && s.slopes ? std::exchange(c.attached<Host>(*in.pair.u).product, nullptr) : nullptr)
    if (vacant == c.attached<Host>(*in.pair.u).vacant && host->carry(in, Factors(s, onRows, 0, runFrom), Factors(s, onColumns, split, dims - 1), Factors(s, onLanes, dims - 1, dims), degrees.size()))
      return std::make_unique<Rider>(*host, integers[1].operand);
  auto made = std::make_unique<Product>(c, integers, in, sizeOf(s, 0, split), Factors(s, onRows, 0, runFrom), Factors(s, onColumns, split, dims - s.slopes), degrees,
                                   skips && rowsOf(c, *whole[0]) % sizeOf(s, 0, split) == 0 ? sourcesOf(c, whole[0]->n / 64, whole) : Sources(),
                                   s.slopes ? std::optional(Factors(s, onLanes, dims - 1, dims)) : std::nullopt, stretches);
  if (in.pair.gate && !in.pair.cross) c.attached<Host>(*in.pair.u) = {made.get(), vacant};
  return made;
}

}  // namespace

Step KeptGrids::prepare(Card &c, const Pair &pair) const {
  if (auto kernel = pair.shift == 3 ? keepSlopes<3> : pair.shift == 4 ? keepSlopes<4> : keepSlopes<5>; slopes)
    return [*this, pair, kernel, &c] { kernel<<<ceilDiv(32 * segments * ceilDiv(slots, 4), THREADS), THREADS, 0, c.stream>>>(*this, pair, 0); };
  CUDA(cudaFuncSetAttribute(keepGrids, cudaFuncAttributeMaxDynamicSharedMemorySize, 72 << 10));
  return [*this, pair, &c] { keepGrids<<<dim3(ceilDiv(slots, ABREAST), segments), 256, 72 << 10, c.stream>>>(*this, pair); };
}

Step KeptGrids::prepare(Card &c, const Coded &coded) const {
  Operands in{.coded = coded};
  in.of[0].pitch = 1;
  return [*this, in, kernel = coded.many ? keepSlopesOf<CodedBlock<true>> : keepSlopesOf<CodedBlock<false>>, &c] {
    kernel<<<ceilDiv(32 * segments * ceilDiv(slots, 4), THREADS), THREADS, 0, c.stream>>>(*this, in);
  };
}

// Long rows need fewer weights, and short ones a smaller grid.
std::unique_ptr<IntegerRounds> integerRounds(Card &c, const Summand &s) {
  if (auto own = Offers<std::unique_ptr<IntegerRounds>, const Summand &>::first(c, s)) return own;
  if (std::ranges::any_of(s.operands, [](auto &x) { return x.view.form && x.view.form->has("side"); })) return nullptr;
  int dims = s.dims.size();
  if (dims > MAX_DIMS || sizeOf(s, 0, dims) > 1ll << 34 || (sizeOf(s, 0, dims) <= SMALL && !c.toy() && !s.slopes)) return nullptr;
  for (int longest : {5 << 12, 1 << 18})
    for (int split = 1; split < dims; split++)
      if (sizeOf(s, split, dims) <= longest)
        if (auto product = splitAt(c, s, split)) return product;
  return nullptr;
}
