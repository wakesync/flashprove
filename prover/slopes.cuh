// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Part of product.cu: the first five rounds of a summand with "slopes" (spec/MACHINE.md, section 6), in one pass.
//
// Along the eight nodes, or the four, an operand is a polynomial in one unknown. So a product follows from its *values*
// a_i b_i at the nodes, and its *slopes* a_i b'_i + a'_i b_i at all but the last. Here a'_i is the sum of a_j s_j / d(i, j),
// scaled to small whole coefficients. With l the last node,
//     (sum of a_i B_i) (sum of b_i B_i) = sum of value_i B_i^2 + sum of slope_i B_i B_l / (a_l's coefficient in a'_i).
#pragma once

HD constexpr int slopeCoefficient(int nodes, int i, int j) {
  constexpr int OF_FOUR[3][4] = {{0, 1, 1, -2}, {1, 0, 1, 2}, {1, -1, 0, 1}};
  constexpr int OF_EIGHT[7][8] = {{0, 12, 2, 3, 4, 4, -24, -3},    {-15, 0, 3, 5, 5, 10, -20, -3},   {-5, -6, 0, -15, 10, -5, -15, -3},
                                  {-6, -8, 12, 0, 8, -8, -16, -3}, {-3, -3, -3, -3, 0, -2, -12, -3}, {-6, -12, 3, 6, 4, 0, -12, -2},
                                  {12, 8, 3, 4, 8, 4, 0, -12}};
  return i + 1 == nodes ? 0 : nodes == 4 ? OF_FOUR[i][j] : OF_EIGHT[i][j];
}

DEVICE int2 slopeBytes(int node) {
  u64 bytes = 0;
  UNROLL for (int j = 0; j < 8; j++) bytes |= u64(u8(slopeCoefficient(8, node, j))) << 8 * j;
  return {i32(bytes), i32(bytes >> 32)};
}

// Each of the eight nodes has 14 numbers: its value's four values and three slopes, then its slope's.
constexpr int ON_NODE = 14, SLOPE_CELLS = 8 * ON_NODE;
HD constexpr int growth(int number) { return number / 7 * 7 + number % 7 / 4 * 3; }  // in bits

// A sum of three. A hidden zero may be one of them.
DEVICE i32 ofThree(i32 a, i32 b, i32 c) {
  asm("{.reg .s32 t; add.s32 t, %0, %1; add.s32 %0, t, %2;}" : "+r"(a) : "r"(b), "r"(c));
  return a;
}

// The rows of OF_FOUR.
DEVICE void alongFour(i32 (&x)[2][7], i32 zero) {
  UNROLL for (i32 *v : x) {
    v[4] = ofThree(ofThree(v[1], v[2], -v[3]), zero, -v[3]), v[5] = ofThree(ofThree(v[0], v[2], v[3]), zero, v[3]);
    v[6] = ofThree(v[0], v[3], -v[1]);
  }
}

// A warp's 32 blocks of one operand. Single bytes lie as they are, and others as their values and slopes by node.
template <int D> struct StagedNodes {
  int4 blocks[32][D == 1 ? 1 : 9];

  template <int N> DEVICE void put(int block, const u32 (&word)[4][N], int from) {
    if constexpr (D == 1) {
      *blocks[block] = make_int4(word[0][from], word[1][from], word[2][from], word[3][from]);
    } else {
      i32 x[2][3][4];
      UNROLL for (int q = 0; q < 4; q++) extendPairs(x[q / 2], q % 2 * 2, word[q] + from, D);
      UNROLL for (int i = 0; i < 8; i++) {
        i32 slope[2] = {};
        UNROLL for (int h = 0; h < 2 && i < 7; h++) {
          UNROLL for (int d = from + 1; D == 2 && d >= from; d--)
            slope[h] = __dp4a((i32)word[2 * h][d], slopeBytes(i).x, __dp4a((i32)word[2 * h + 1][d], slopeBytes(i).y, 256 * slope[h]));
          UNROLL for (int j = 0; D == 3 && j < 8; j++) slope[h] += slopeCoefficient(8, i, j) * x[h][j % 2 * 2][j / 2];
        }
        blocks[block][i] = {x[0][i % 2 * 2][i / 2], x[1][i % 2 * 2][i / 2], slope[0], slope[1]};
      }
    }
  }

  DEVICE void get(i32 (&x)[2][7], int slot, int node, int2 bytes, i32 zero) const {
    UNROLL for (int q = 0; q < 4; q++) {
      const int4 four = blocks[2 * slot + q / 2][D == 1 ? 0 : node];
      const i32 *own = &four.x + q % 2 * (D == 1 ? 2 : 1);
      x[0][q] = D == 1 ? Coded::pick(own[0], own[1], 0x8880 + 0x1111 * node) : own[0];
      x[1][q] = D == 1 ? __dp4a(own[0], bytes.x, __dp4a(own[1], bytes.y, 0)) : own[2];
    }
    alongFour(x, zero);
  }
};

// A thread's sums. A bias makes each number positive; the last node has no slope, and so shows what that adds.
template <class Block> struct NodeSums {
  static constexpr int BITS = Block::BITS - 2 * (Block::BITS == 8 * (Block::A + Block::B));  // of a value: digits are signed
  static constexpr int PIECES = BITS > 25 ? 2 : 1, PIECE = (BITS + 11) / 2;
  using Sum = Limbs<3>;
  static constexpr int room(int k) { return PIECES > 1 ? Sum::room(std::max(PIECE, BITS + growth(k) + 1 - PIECE)) / 2 : Sum::room(BITS + growth(k) + 1); }
  Sum sum[ON_NODE];

  struct alignas(16) Weight {
    Sum of[PIECES];

    DEVICE void set(Fe x) {
      UNROLL for (int p = 0; p < PIECES; p++) of[p] = Sum::forBits(x), x = reduceShort(wide(x) << PIECE, x.hi >> (64 - PIECE));
    }
  };

  // With APART, a or b is 0 in each entry, and the last of the four values stands for all.
  template <bool APART = false> DEVICE void add(const i32 (&a)[2][7], const i32 (&b)[2][7], const Weight weight, i64 bias) {
    UNROLL for (int k = 3 * APART; k < ON_NODE; k++) {
      const int first = k / 7, second = k % 7 / 4, q = k % 7 % 4;
      i64 x = bias << growth(k);
      UNROLL for (int i = APART && k < 4; i <= first; i++)
        UNROLL for (int j = 0; j <= second; j++) {
          const i32 u = a[i][q + 4 * j], v = b[first - i][q + 4 * (second - j)];
          if (BITS + growth(k) < 31) x = u32(x) + u * v;
          else addProduct(x, u, v);
        }
      if (PIECES == 1) sum[k].addBits(x, weight.of[0]);
      else sum[k].addBits(u32(x) % (1u << PIECE), weight.of[0]), sum[k].addBits(u32(x >> PIECE), weight.of[PIECES - 1]);
    }
  }

  // After so many stages of four steps. The RARE ones are due only at multiples of eight.
  template <bool RARE, int K = 0> DEVICE void refresh(u32 stages) {
    constexpr int PERIOD = room(K) < 32 ? room(K) / 4 : room(K) / 32 * 8, END = K + (K % 7 ? 3 : 4);
    static_assert(PERIOD > 0);
    if (RARE == (PERIOD >= 8) && stages % PERIOD == 0) {
      UNROLL for (int k = K; k < END; k++) sum[k].refresh();
    }
    if constexpr (END < ON_NODE) { refresh<RARE, END>(stages); }
  }
};

// A warp walks down four slots, with a thread for each node. It unpacks four rows at a time, and readies the weights of
// 32. Rows past the end weigh 0.
template <class Block> __global__ __launch_bounds__(THREADS, 2) void slopeGrid(Fe *out, Operands in, const Fe *weight, Shape s) {
  using Sums = NodeSums<Block>;
  struct Staged {
    StagedNodes<Block::A> a;
    StagedNodes<Block::B> b;
    typename Sums::Weight weights[32];
  };
  __shared__ int4 memory[THREADS / 32][sizeof(Staged) / 16];
  Staged &staged = *(Staged *)memory[threadIdx.x / 32];

  const int me = threadIdx.x % 32, warp = (blockIdx.x * THREADS + threadIdx.x) / 32, inRun = s.groups.among(s.columns) / s.runs;
  const int across = (inRun + 3) / 4, first = warp % across * 4, run = warp / across % s.runs, slice = warp / across / s.runs;
  if (slice >= s.slices || (in.afresh && !*in.afresh)) return;
  const int column = 2 * s.groups[run * inRun + min(first + me % 8 / 2, inRun - 1)] + me % 2;
  const int to = first + me / 8 < inRun ? 8 * (warp / across * inRun + first) + me : -1;
  int2 bytes{};
  UNROLL for (int i = 0; i < 7; i++)
    if (me % 8 == i) bytes = slopeBytes(i);

  Block next{};
  Fe nextWeight;
  auto fetch = [&, row = slice + me / 8 * s.slices]() mutable {
    if (row < s.rows) next.load(in, row, column);
    row += 4 * s.slices;
  };
  auto fetchWeight = [&, row = slice + me * s.slices]() mutable { nextWeight = row < s.rows ? weight[(i64)row * s.runs + run] : Fe{}, row += 32 * s.slices; };

  Sums sums;
  const i64 bias = (65ll << (Sums::BITS - 6)) + (in.zero & me);  // kept in a variable
  fetch(), fetchWeight();
#pragma unroll 1
  for (u32 stage = 0; 4 * stage * s.slices < s.rows; sums.template refresh<false>(++stage)) {
    __syncwarp();
    if (stage % 8 == 0) staged.weights[me].set(nextWeight), fetchWeight(), sums.template refresh<true>(stage);
    u32 word[4][Block::A + Block::B];
    UNROLL for (int q = 0; q < 4; q++) next.quad(in, q, word[q]);
    staged.a.put(me, word, 0), staged.b.put(me, word, Block::A), fetch();
    __syncwarp();
#pragma unroll(Sums::PIECES > 1 ? 1 : 4)
    for (int step = 0; step < 4; step++) {
      i32 a[2][7], b[2][7];
      staged.a.get(a, 4 * step + me / 8, me % 8, bytes, in.zero), staged.b.get(b, 4 * step + me / 8, me % 8, bytes, in.zero);
      sums.add(a, b, staged.weights[stage % 8 * 4 + step], bias);
    }
  }
  UNROLL for (int k = 0; k < ON_NODE && to >= 0; k++) out[(i64)ON_NODE * to + k] = sums.sum[k].value();
}

// The same for a segment of a fold's rows, which begin at blocks of their own.
template <class Block> __global__ __launch_bounds__(THREADS, 2) void keepSlopesOf(KeptGrids kept, Operands in) {
  using Sums = NodeSums<Block>;
  struct Staged {
    StagedNodes<Block::A> a;
    StagedNodes<Block::B> b;
    typename Sums::Weight weights[32];
  };
  __shared__ int4 memory[THREADS / 32][sizeof(Staged) / 16];
  Staged &staged = *(Staged *)memory[threadIdx.x / 32];

  const int me = threadIdx.x % 32, warp = (blockIdx.x * THREADS + threadIdx.x) / 32;
  const int across = (kept.slots + 3) / 4, first = warp % across * 4, segment = warp / across;
  const uint2 range = segment < kept.segments ? kept.ranges()[segment] : uint2{};
  if (!range.y) return;
  const int column = 2 * min(first + me % 8 / 2, kept.slots - 1) + me % 2;
  int2 bytes{};
  UNROLL for (int i = 0; i < 7; i++)
    if (me % 8 == i) bytes = slopeBytes(i);

  auto placeOf = [&](u32 row) { return int(kept.place()[range.x + min(row, range.y - 1)] >> 4); };
  Block next{};
  Fe nextWeight;
  auto fetch = [&, row = me / 8u + 4, block = placeOf(me / 8)]() mutable { next.load(in, block, column), block = placeOf(row), row += 4; };
  auto fetchWeight = [&, row = (u32)me]() mutable { nextWeight = row < range.y ? kept.weight[range.x + row] : Fe{}, row += 32; };

  Sums sums;
  const i64 bias = (65ll << (Sums::BITS - 6)) + (in.zero & me);
  fetch(), fetchWeight();
#pragma unroll 1
  for (u32 stage = 0; 4 * stage < range.y; sums.template refresh<false>(++stage)) {
    __syncwarp();
    if (stage % 8 == 0) staged.weights[me].set(nextWeight), fetchWeight(), sums.template refresh<true>(stage);
    u32 word[4][Block::A + Block::B];
    UNROLL for (int q = 0; q < 4; q++) next.quad(in, q, word[q]);
    staged.a.put(me, word, 0), staged.b.put(me, word, Block::A), fetch();
    __syncwarp();
#pragma unroll(Sums::PIECES > 1 ? 1 : 4)
    for (int step = 0; step < 4; step++) {
      i32 a[2][7], b[2][7];
      staged.a.get(a, 4 * step + me / 8, me % 8, bytes, in.zero), staged.b.get(b, 4 * step + me / 8, me % 8, bytes, in.zero);
      sums.add(a, b, staged.weights[stage % 8 * 4 + step], bias);
    }
  }
  UNROLL for (int k = 0; k < ON_NODE && first + me / 8 < kept.slots; k++) kept.cells(segment)[ON_NODE * (8 * first + me) + k] = sums.sum[k].value();
}

// The same for a segment of a plain pair's rows, eight at a time.
template <int SHIFT> __global__ __launch_bounds__(THREADS, 2) void keepSlopes(KeptGrids kept, Pair pair, i32 zero) {
  using Sums = NodeSums<Widths<2, 2, 16 + SHIFT>>;
  struct Staged {
    uint4 eights[4][32];  // of u, then of d
    typename Sums::Weight weights[32];
  };
  __shared__ int4 memory[THREADS / 32][sizeof(Staged) / 16];
  Staged &staged = *(Staged *)memory[threadIdx.x / 32];

  const int me = threadIdx.x % 32, node = me % 8, warp = (blockIdx.x * THREADS + threadIdx.x) / 32;
  const int across = (kept.slots + 3) / 4, first = warp % across * 4, segment = warp / across;
  const uint2 range = segment < kept.segments ? kept.ranges()[segment] : uint2{};
  if (!range.y) return;
  int2 bytes{};
  UNROLL for (int i = 0; i < 7; i++)
    if (node == i) bytes = slopeBytes(i);

  auto placeOf = [&](u32 rows) { return kept.place()[range.x + min(rows + me / 4, range.y - 1)]; };
  auto weightOf = [&](u32 rows) { return rows + me < range.y ? kept.weight[range.x + rows + me] : Fe{}; };
  const u32 forSlot = min(first + me % 4, kept.slots - 1);
  PairSlot next;
  next.load(pair, (placeOf(0) >> 5) + forSlot);
  i64 place = placeOf(8);
  Fe nextWeight = weightOf(0);

  Sums sums;
  const i64 bias = (65ll << (Sums::BITS - 6)) + (zero & me);
#pragma unroll 1
  for (u32 done = 0; done < range.y; done += 8) {
    static_assert(Sums::room(ON_NODE - 1) >= 32);
    __syncwarp();
    if (done % 32 == 0) staged.weights[me].set(nextWeight), nextWeight = weightOf(done + 32), sums.template refresh<true>(done / 4);
    u32 u[8], d[8];
    next.unpack<true>({.shift = SHIFT}, u, d);
    UNROLL for (int q = 0; q < 4; q++) staged.eights[q][me] = {bytesOf(u, q), bytesOf(u + 4, q), bytesOf(d, q), bytesOf(d + 4, q)};
    next.load(pair, (place >> 5) + forSlot), place = placeOf(done + 16);
    __syncwarp();
    UNROLL for (int step = 0; step < 8; step++) {
      i32 a[2][7], b[2][7];
      UNROLL for (int q = 0; q < 4; q++) {
        const uint4 x = staged.eights[q][4 * step + me / 8];
        asm("{.reg .s32 t; dp4a.u32.s32 t, %1, %2, 0; dp4a.u32.s32 %0, %3, %4, t;}" : "=r"(a[1][q]) : "r"(x.x), "r"(bytes.x), "r"(x.y), "r"(bytes.y));
        b[1][q] = __funnelshift_l(zero, a[1][q], SHIFT) + __dp4a((i32)x.z, bytes.x, __dp4a((i32)x.w, bytes.y, 0));
        a[0][q] = ((const u8 *)&staged.eights[q][4 * step + me / 8])[node];
        b[0][q] = __funnelshift_l(zero, a[0][q], SHIFT) + Coded::pick(x.z, x.w, 0x8880 + 0x1111 * node);
      }
      alongFour(a, zero), alongFour(b, zero);
      sums.add(a, b, staged.weights[done % 32 + step], bias);
    }
  }
  UNROLL for (int k = 0; k < ON_NODE && first + me / 8 < kept.slots; k++) kept.cells(segment)[ON_NODE * (8 * first + me) + k] = sums.sum[k].value();
}

// As slopeGrid, for a cross. It unpacks eight rows at a time.
__global__ __launch_bounds__(THREADS, 2) void crossSlopes(Fe *out, Operands in, const Fe *weight, Shape s) {
  using Sums = NodeSums<Widths<2, 2, 16>>;
  struct Staged {
    uint4 eights[4][32];
    Sums::Weight weights[32];
  };
  __shared__ int4 memory[THREADS / 32][sizeof(Staged) / 16];
  Staged &staged = *(Staged *)memory[threadIdx.x / 32];

  const int me = threadIdx.x % 32, node = me % 8, warp = (blockIdx.x * THREADS + threadIdx.x) / 32, inRun = s.columns / s.runs;
  const int across = (inRun + 3) / 4, first = warp % across * 4, run = warp / across % s.runs, slice = warp / across / s.runs;
  if (slice >= s.slices) return;
  int2 bytes{};
  UNROLL for (int i = 0; i < 7; i++)
    if (node == i) bytes = slopeBytes(i);

  PairSlot next;
  Fe nextWeight;
  auto fetch = [&, row = slice + me / 4 * s.slices, slot = run * inRun + min(first + me % 4, inRun - 1)]() mutable {
    next.loadByte(in.pair, min(row, s.rows - 1) * u32(in.of[0].pitch >> 1) + slot), row += 8 * s.slices;
  };
  auto fetchWeight = [&, row = slice + me * s.slices]() mutable { nextWeight = row < s.rows ? weight[(i64)row * s.runs + run] : Fe{}, row += 32 * s.slices; };
  auto slope = [&](u32 low, u32 high) {
    i32 x;
    asm("{.reg .s32 t; dp4a.u32.s32 t, %1, %2, 0; dp4a.u32.s32 %0, %3, %4, t;}" : "=r"(x) : "r"(low), "r"(bytes.x), "r"(high), "r"(bytes.y));
    return x;
  };

  Sums sums;
  const i64 bias = (65ll << (Sums::BITS - 6)) + (in.zero & me);
  fetch(), fetchWeight();
#pragma unroll 1
  for (u32 done = 0; done * s.slices < s.rows; done += 8) {
    static_assert(Sums::room(ON_NODE - 1) >= 32);
    __syncwarp();
    if (done % 32 == 0) staged.weights[me].set(nextWeight), fetchWeight(), sums.refresh<true>(done / 4);
    u32 u[8], d[8];
    next.cross(u, d);
    UNROLL for (int q = 0; q < 4; q++) staged.eights[q][me] = {bytesOf(u, q), bytesOf(u + 4, q), bytesOf(d, q), bytesOf(d + 4, q)};
    fetch();
    __syncwarp();
    UNROLL for (int step = 0; step < 8; step++) {
      i32 a[2][7], b[2][7];
      UNROLL for (int q = 0; q < 4; q++) {
        const uint4 x = staged.eights[q][4 * step + me / 8];
        const u8 *own = (const u8 *)&staged.eights[q][4 * step + me / 8] + node;
        a[0][q] = own[0], b[0][q] = own[8], a[1][q] = slope(x.x, x.y), b[1][q] = slope(x.z, x.w);
      }
      alongFour(a, in.zero), alongFour(b, in.zero);
      sums.add<true>(a, b, staged.weights[done % 32 + step], bias);
    }
  }
  UNROLL for (int k = 0; k < ON_NODE && first + me / 8 < inRun; k++) {
    Fe &cell = out[(i64)ON_NODE * (8 * (warp / across * inRun + first) + me) + k];
    cell = sums.sum[max(k, 3)].value() + (in.crossing ? cell : Fe{});
  }
}

// The host's rounds along N nodes. All that a row holds is multilinear: the N + 1 factors of the weights B, and then the
// product's values and slopes under the lanes' weight.
template <int N> struct NodeRounds {
  static constexpr int NUMBERS = 2 * N - 1, POINTS = 2 * N + 2;
  using Row = std::array<Fe, N + 1 + NUMBERS>;

  struct Constants {
    std::vector<Row> rows{N};
    Fe ofSlope[N - 1], through[POINTS][POINTS] = {};  // the polynomials that are 1 at one of 0, 1, ..., and 0 at the others

    Constants() {
      constexpr int ALL[12][3] = {{1, 1, 3}, {3, 2, 6}, {4, 1, 3}, {3, 1, 3}, {1, 0, 2}, {2, 1, 2}, {0, 1, 12}, {-1, 1, 3}, {0, 1, 1}, {1, 0, 1}, {1, 1, 1}, {-1, 1, 2}};
      const auto *node = ALL + (N == 8 ? 0 : 8);
      for (int i = 0; i < N; i++) {
        for (int l = 0; l < N; l++) rows[i][l] = fromSigned(node[i][0] * node[l][1] - node[l][0] * node[i][1]) * inverse(Fe(node[l][2]));
        rows[i][N] = {1}, rows[i][N] = inverse(weights(rows[i])[i]);
        if (i + 1 < N) ofSlope[i] = inverse(fromSigned(slopeCoefficient(N, i, N - 1)));
      }
      for (int x = 0; x < POINTS; x++) {
        Fe *f = through[x];
        f[0] = {1};
        for (int root = 0; root < POINTS; root++) {
          if (root == x) continue;
          const Fe scale = inverse(fromSigned(x - root));
          for (int e = POINTS; e--;) f[e] = scale * ((e ? f[e - 1] : Fe{}) - f[e] * Fe(root));
        }
      }
    }
  };
  static inline const Constants known;
  std::vector<Row> rows = known.rows;

  static std::array<Fe, N> weights(const Row &row) {
    std::array<Fe, N> B{row[N]};
    for (int j = 1; j < N; j++) B[j] = B[j - 1] * row[j - 1];
    Fe later = row[N - 1];
    for (int j = N - 1; j--; later *= row[j]) B[j] *= later;
    return B;
  }

  static Fe product(const Row &row, auto number) {
    const auto B = weights(row);
    Acc sum, slopes;
    for (int i = 0; i < N; i++) sum.add(number(i), B[i] * B[i]);
    for (int i = 0; i + 1 < N; i++) slopes.add(number(N + i), B[i] * known.ofSlope[i]);
    return sum.add(slopes.value(), B[N - 1]), sum.value();
  }

  void start(auto number) {
    rows = known.rows;
    for (int i = 0; i < N; i++)
      for (int k = 0; k < NUMBERS; k++) rows[i][N + 1 + k] = number(i, k);
  }

  std::vector<Fe> message() const {
    std::vector<Fe> values(POINTS), h(POINTS);
    for (size_t i = 0; i < rows.size(); i += 2) {
      Row row = rows[i], step;
      std::ranges::transform(rows[i + 1], row, step.begin(), [](Fe x, Fe y) { return x - y; });
      for (Fe &value : values) {
        value += product(row, [&](int k) { return row[N + 1 + k]; });
        for (size_t k = 0; k < row.size(); k++) row[k] += step[k];
      }
    }
    for (int e = 0; e < POINTS; e++) {
      Acc sum;
      for (int x = 0; x < POINTS; x++) sum.add(values[x], known.through[x][e]);
      h[e] = sum.value();
    }
    return h;
  }

  void bind(Fe r) {
    for (size_t i = 0; i < rows.size(); i += 2)
      for (size_t k = 0; k < rows[i].size(); k++) rows[i / 2][k] = mulAdd(r, rows[i + 1][k] - rows[i][k], rows[i][k]);
    rows.resize(rows.size() / 2);
  }
};

struct SlopeRounds {
  Fe cells[16][7], lanes[32];
  NodeRounds<8> eight;
  NodeRounds<4> four;

  // Takes the pass's totals, and then the lanes' weights.
  void start(const Fe *arrived) {
    static const Fe UNIT = inverse(Fe{1u << growth(7)});
    for (int k = 0; k < ON_NODE; k++) {
      const Fe ofBias = arrived[7 * ON_NODE + 7] * UNIT * Fe{1u << growth(k)};
      for (int i = 0; i < 8; i++) cells[k / 7 * 8 + i][k % 7] = arrived[ON_NODE * i + k] - ofBias;
    }
    std::copy_n(arrived + SLOPE_CELLS, 32, lanes);
    eight.start([&](int i, int k) {
      Acc sum;
      for (int q = 0; q < 4; q++) sum.add(lanes[i + 8 * q], cells[k][q]);
      return sum.value();
    });
  }

  std::vector<Fe> message() const { return eight.rows.size() > 1 ? eight.message() : four.message(); }

  void bind(Fe r) {
    for (int i = 0; i < 16; i++) lanes[i] = mulAdd(r, lanes[2 * i + 1] - lanes[2 * i], lanes[2 * i]);
    if (eight.rows.size() == 1) return four.bind(r);
    eight.bind(r);
    if (eight.rows.size() > 1) return;
    Fe left[7];
    for (int k = 0; k < 7; k++) left[k] = eight.product(eight.rows[0], [&](int i) { return cells[i][k]; });
    four.start([&](int q, int k) { return lanes[q] * left[k]; });
  }

  std::vector<Fe> weights() const {
    std::vector<Fe> all;
    for (Fe y : four.weights(four.rows[0]))
      for (Fe x : eight.weights(eight.rows[0])) all.push_back(x * y);
    return all;
  }
};
