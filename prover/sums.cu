// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The check sums of a tick's tables (spec/MATRIX.md), and their Gram matrices.
//
// One kernel gathers the places of each cube and counts the bits in its halves, 32 lanes at a time by bitwise adders.
// It leaves the counts as bytes, in the order in which a second kernel mixes them.
//
// The first kernel can leave some multiprocessors to the Gram matrices. It takes the places of dealing 0 when those
// do, so that one read from memory serves both, and works on another dealing in between.
//
//
#include <cuda/ptx>

#include "grams.h"
#include "matrix.h"

namespace {

namespace ptx = cuda::ptx;

#define UNROLL _Pragma("unroll")

constexpr int GROUP = 32;             // slots that are added in one go
constexpr int SLAB = 32;              // the rows of one warp
constexpr int SLAB_WORDS = SLAB * 8;  // one first sum for a slab: a byte for each row and lane
constexpr int FEW_SLABS = 8, MAX_SLABS = 12;
template <int SLABS> constexpr int STAGES = 56 / SLABS;  // groups in shared memory
constexpr int WARPS = 16;
constexpr int REGISTERS = 128;        // a thread's at the start; those that fetch then give some up
constexpr u32 COPY_IS_LATE = 0x701;

// The list of tables ends with one that has no rows.
struct Table {
  const u32 *planes;
  u32 firstPlace;
  int rows;
  Numbering numbering;
  Distinct places;
  u32 zero = 1;  // the chunk that is the same for all tokens

  // Such places are read from the first few tokens, which then stay in the cache.
  __device__ __forceinline__ size_t source(u32 place) const {
    if (!places.items) return place;
    const u32 token = place / places.all, chunk = __ldg(places.sources + place % places.all);
    return (chunk == zero ? token % 64 : token) * places.all + chunk;
  }
};

// What lies in a slot. The flip is all ones or 0.
struct Place {
  const u32 *words;
  int rows;
  u32 flip;
};

struct Tables {
  const Table *list;
  int n;

  __device__ __forceinline__ Place find(u32 entry) const {
    const Table *table = list;
    for (int left = n; left > 1; left -= left / 2) table += __ldg(&table[left / 2].firstPlace) <= (entry & ~FLIP) ? left / 2 : 0;
    const u32 place = table->numbering.place((entry & ~FLIP) - table->firstPlace), i = place == ABSENT ? 0 : place;
    return {table->planes + table->source(i) * table->rows, place == ABSENT ? 0 : table->rows, -(entry / FLIP)};
  }
};

// A signed number in each lane, as planes. The ninth only shows whether it fits a byte.
constexpr int PLANES = 9;
using Counter = u32[PLANES];

template <int TRUTH> __device__ __forceinline__ u32 logic(u32 a, u32 b, u32 c) {
  u32 r;
  asm("lop3.b32 %0, %1, %2, %3, %4;" : "=r"(r) : "r"(a), "r"(b), "r"(c), "n"(TRUTH));
  return r;
}

// Adds a and b to sum in every lane, and returns the carries.
__device__ __forceinline__ u32 fullAdd(u32 &sum, u32 a, u32 b) {
  u32 carry = logic<0xe8>(sum, a, b);
  sum = logic<0x96>(sum, a, b);
  return carry;
}

// Adds one word at a plane.
template <int PLANE> __device__ __forceinline__ void ripple(Counter &x, u32 a) {
  UNROLL for (int p = PLANE; p < PLANES; p++) x[p] ^= a, a &= ~x[p];
}

// x = total - x.
__device__ __forceinline__ void reflect(auto x, const Counter &total) {
  u32 borrow = 0;
  UNROLL for (int p = 0; p < PLANES; p++) {
    const u32 was = x(p);
    x(p) = logic<0x96>(total[p], was, borrow), borrow = logic<0x8e>(total[p], was, borrow);
  }
}

// A number with two words of weight 1, and then one for each higher weight.
template <int N> struct Loose {
  u32 w[N];

  __device__ __forceinline__ Loose<N + 1> operator+(const Loose &y) const {
    Loose<N + 1> sum{w[0], y.w[1]};
    u32 carry = fullAdd(sum.w[0], w[1], y.w[0]);
    UNROLL for (int p = 2; p < N; p++) carry = fullAdd(sum.w[p] = w[p], y.w[p], carry);
    sum.w[N] = carry;
    return sum;
  }

  // Returns the carry of weight 2^(N-1).
  __device__ __forceinline__ u32 addTo(Counter &x) const {
    u32 carry = w[0];
    UNROLL for (int p = 1; p < N; p++) carry = fullAdd(x[p - 1], w[p], carry);
    return carry;
  }
};

__device__ __forceinline__ Loose<4> sumOfEight(const u32 (&x)[8]) {
  u32 a = x[1], b = x[4], twos = fullAdd(a, x[2], x[3]);
  const u32 more = fullAdd(b, x[5], x[6]), last = fullAdd(a, b, x[7]), fours = fullAdd(twos, more, last);
  return {a, x[0], twos, fours};
}

// Transposes each square of N by N bits in N words.
template <int N> __device__ __forceinline__ void transposeBits(u32 *x) {
#pragma unroll
  for (int level = 0; level < 5; level++) {
    const u32 step = 1 << level, low = ~0u / ((1u << step) + 1);
#pragma unroll
    for (int i = 0; i < N; i++) {
      if (!(i & step)) continue;
      u32 a = x[i ^ step], b = x[i];
      x[i ^ step] = logic<0xca>(low, a, b << step);
      x[i] = logic<0xca>(low, a >> step, b);
    }
  }
}

// Waits until a barrier has opened for the given turn, or gives up after about 17 seconds.
__device__ __forceinline__ bool await(u64 *barrier, u32 turn, volatile u32 *fault) {
  if (ptx::mbarrier_try_wait_parity(barrier, turn & 1)) return true;
  for (i64 start = clock64(); !ptx::mbarrier_try_wait_parity(barrier, turn & 1);) {
    __nanosleep(200);
    const i64 waited = clock64() - start;
    if (waited >> 35) *fault = COPY_IS_LATE;
    if (waited >> 20 && *fault) return false;
  }
  return true;
}

// Four words, or zeros.
__device__ __forceinline__ void copyFour(u32 *to, const u32 *from, bool absent, u64 policy) {
  asm volatile("{.reg .pred p; setp.ne.u32 p, %2, 0; cp.async.cg.shared.global.L2::cache_hint [%0], [%1], 16, p, %3;}"
               ::"r"((u32)__cvta_generic_to_shared(to)), "l"(from), "r"(u32(absent)), "l"(policy) : "memory");
}

// First sums that need a ninth bit are rare. They are listed, which is meant to keep them from showing in time.
struct Excess {
  static constexpr u32 ROOM = 64;
  u32 count;
  uint4 found[ROOM + 1];  // the input of the mix, the row, the lanes, and those of them that are negative
};

// The work of one launch: some spans of dealing 0 and all of another dealing, for some slabs.
// A *task* is the first slot of a span, plus 1 in that other dealing.
constexpr u32 NO_TASK = ~0u;
HD u32 spanOf(const Dealing &D) { return max(SPAN, 1 << D.k); }  // Dealing 0's cubes fit the Gram matrices' spans.
struct Pass {
  Dealing dealings[2];
  uint4 *Z[2];  // [slab][input of the mix][2][row][4] words; word 4 h + w of a row holds lane 4 h + w + 8 b in its byte b
  Tables tables;
  u32 firstSpan, endSpan;
  int firstRow, endRow, slabs;
  u32 *taken;  // the spans of each dealing so far, and then the Gram matrices' progress
  Excess *excess;  // of each dealing, if they are apart
  bool apart;
  volatile u32 *fault;
  const u8 *idle;  // the spans of dealing 0 that hold only zeros

  __device__ u32 nextTask() const {
    const bool behind = firstSpan + __ldcv(taken) + 2 < __ldcv(taken + 2);
    for (int other : {!behind, behind}) {
      const u32 size = spanOf(dealings[other]), end = other ? ceilDiv(dealings[1].slots, size) : endSpan;
      for (u32 span; (span = atomicAdd(taken + other, 1) + (other ? 0 : firstSpan)) < end;)
        if (dealings[other].dealt || !idle[span]) return span * size + other;
    }
    return NO_TASK;
  }
};

struct Ring {
  u64 full[STAGES<FEW_SLABS>], empty[STAGES<FEW_SLABS>];
  u32 flips[STAGES<FEW_SLABS>], tasks[STAGES<FEW_SLABS>];  // the latter with the group's own first slot
  u32 chosen[2];
};
extern __shared__ __align__(128) u32 staged[];

// A warp keeps one stage filled.
template <int SLABS> __device__ __forceinline__ void fetchGroups(const Pass &pass, Ring &ring, int stage) {
  const int lane = threadIdx.x % 32, rows = pass.slabs * SLAB;
  u32 *to = staged + stage * GROUP * SLABS * SLAB + 4 * lane;
  for (u32 number = 0, step = stage, turn = 0, task = 0; task != NO_TASK; number++) {
    if (threadIdx.x == 0) ring.chosen[number % 2] = pass.nextTask();
    __syncwarp();
    asm volatile("bar.sync 1, %0;" ::"n"(32 * STAGES<SLABS>) : "memory");
    task = ring.chosen[number % 2];
    const Dealing &D = pass.dealings[task % 2];
    const u32 start = task == NO_TASK ? D.slots - GROUP : task & ~1, steps = min(spanOf(D), D.slots - start) / GROUP;  // any group marks the end
    u64 policy;  // only dealing 0 has a second reader
    if (task % 2) asm("createpolicy.fractional.L2::evict_first.b64 %0;" : "=l"(policy));
    else asm("createpolicy.fractional.L2::evict_normal.b64 %0;" : "=l"(policy));

    for (; step < steps; step += STAGES<SLABS>, turn++) {
      const Place place = pass.tables.find(D.place(start + (step ^ step % (1 << (D.k - 5)) / 4 * 2) * GROUP + lane));
      const u64 source = u64(place.words + pass.firstRow) << 16 | min(max(place.rows - pass.firstRow, 0), rows);  // and its count of rows

      if (turn) await(ring.empty + stage, turn - 1, pass.fault);
      __syncwarp();
      ring.flips[stage] = __ballot_sync(~0u, place.flip), ring.tasks[stage] = task + step * GROUP;
#pragma unroll 8
      for (int i = 0; i < GROUP; i++) {
        const u64 other = __shfl_sync(~0u, source, i);
        const u32 *from = (const u32 *)(other >> 16) + 4 * lane;
        UNROLL for (int r = 0; r < SLABS * SLAB; r += 128) copyFour(to + i * SLABS * SLAB + r, from + r, r + 4 * lane >= u16(other), policy);
      }
      asm volatile("cp.async.mbarrier.arrive.shared.b64 [%0];" ::"r"((u32)__cvta_generic_to_shared(ring.full + stage)) : "memory");
      ptx::mbarrier_arrive(ring.full + stage);
    }
    step -= steps;
  }
}

// A thread adds up one row of one cube after another. A word is added twice: to its run of eight addresses, which serves
// the halves from the fourth on, and to its *class* (the address mod 8), which serves the first three.
//
// Pairs of groups come in the order of a Gray code, so each step enters or leaves just one of the halves above the sixth.
// Such a half's count is the alternating sum of the running total at those steps.
template <int SLABS, int LAST> __device__ __forceinline__ void addGroups(const Pass &pass, Ring &ring, int slab) {
  constexpr int HELD = SLABS > FEW_SLABS ? 8 : LAST;  // LAST stands for half k; those from HELD on wait in shared memory
  const int lane = threadIdx.x % 32, rows = SLABS * SLAB;
  u32 *parked = staged + STAGES<SLABS> * GROUP * rows + slab * SLAB + lane;
  for (u32 stage = 0, turn = 0; __all_sync(~0u, await(ring.full + stage, turn, pass.fault)) && ring.tasks[stage] != NO_TASK;) {
    const u32 task = ring.tasks[stage];
    const Dealing &D = pass.dealings[task % 2];
    const int k = D.k, groups = (1 << k) / GROUP;
    const u32 position = D.position[D.firstSum(task) + min(lane, k)];
    Counter halves[LAST + 1], &total = halves[LAST];
    auto half = [&](int q) { return [&, q](int p) -> u32 & { return q < HELD ? halves[q][p] : parked[((q - HELD) * PLANES + p) * rows]; }; };
    UNROLL for (int p = 0; p < PLANES; p++) {
      total[p] = p >= k - 1 ? ~0u : 0;
      UNROLL for (int q = 0; q < LAST; q++) half(q)(p) = p >= k - 2 ? ~0u : 0;
    }
    u32 classes[3][8] = {};  // by plane

    struct Carries {
      u32 classes[8], third, fourth;
      Loose<6> all;
    };
    auto addGroup = [&](Carries &out) {
      await(ring.full + stage, turn, pass.fault);
      const u32 *from = staged + stage * GROUP * rows + slab * SLAB + lane, flips = ring.flips[stage], ones = -k >> 31;
      u32 twos[2][8];
      Loose<4> runs[4];
      UNROLL for (int odd = 1; odd >= 0; odd--) {
        u32 x[2][8];
        UNROLL for (int i = 0; i < 16; i++) {
          const int s = i % 8 + 8 * odd + 16 * (i < 8);
          u32 &word = x[i / 8][i % 8] = from[s * rows];  // A multiplication takes the complement.
          asm("{.reg .pred p; setp.ne.u32 p, %1, 0; @p mad.lo.u32 %0, %0, %2, %2;}" : "+r"(word) : "r"(flips & 1 << s), "r"(ones));
        }
        runs[2 + odd] = sumOfEight(x[0]), runs[odd] = sumOfEight(x[1]);
        UNROLL for (int c = 1; c < 8; c++) twos[odd][c] = fullAdd(classes[0][c], x[0][c], x[1][c]);
      }
      __syncwarp();
      if (lane == 0) ptx::mbarrier_arrive(ring.empty + stage);
      if (++stage == STAGES<SLABS>) stage = 0, turn++;
      UNROLL for (int c = 1; c < 8; c++) out.classes[c] = fullAdd(classes[1][c], twos[0][c], twos[1][c]);
      out.third = (runs[1] + runs[3]).addTo(halves[3]), out.fourth = (runs[2] + runs[3]).addTo(halves[4]);
      out.all = (runs[0] + runs[2]) + (runs[1] + runs[3]);
    };
    auto addClasses = [&]<int PLANE>(const u32(&x)[8]) {
      UNROLL for (int q = 0; q < 3; q++) {
        const int own = 1 << q, low = q ? 1 : 2, high = 7 - own - low;
        const u32 a = fullAdd(halves[q][PLANE], x[own], x[own + low]), b = fullAdd(halves[q][PLANE], x[own + high], x[7]);
        ripple<PLANE + 2>(halves[q], fullAdd(halves[q][PLANE + 1], a, b));
      }
    };

    for (int g = 0; g < groups; g += 2) {
      Carries even, odd = {};
      addGroup(even);
      const u32 waiting = even.all.addTo(total);
      if (k > 5) addGroup(odd);
      UNROLL for (int c = 1; c < 8; c++) odd.classes[c] = fullAdd(classes[2][c], even.classes[c], odd.classes[c]);
      addClasses.template operator()<3>(odd.classes);
      ripple<5>(halves[3], fullAdd(halves[3][4], even.third, odd.third));
      ripple<5>(halves[4], fullAdd(halves[4][4], even.fourth, odd.fourth));
      ripple<5>(halves[5], odd.all.addTo(halves[5]));
      ripple<6>(total, fullAdd(total[5], waiting, odd.all.addTo(total)));
      const int crossed = min(5 + __ffs(g / 2 + 1), k - 1);
      UNROLL for (int q = 6; q < LAST; q++)
        if (q == crossed) reflect(half(q), total);
    }

    addClasses.template operator()<2>(classes[2]), addClasses.template operator()<1>(classes[1]), addClasses.template operator()<0>(classes[0]);
    u32 borrow = 0;
    UNROLL for (int p = 0; p < PLANES; p++) {
      const u32 was = total[p];
      total[p] = logic<0x96>(was, halves[0][p], borrow), borrow = logic<0x8e>(was, halves[0][p], borrow);
    }
    uint4 *Z = pass.Z[task % 2] + (size_t)slab * D.inputs() * (SLAB_WORDS / 4) + lane;
    const bool live = pass.firstRow + slab * SLAB + lane < pass.endRow;  // the mix drops the other rows
    Excess *excess = pass.excess + task % 2 * pass.apart;
    u32 tooLarge = 0;
    if constexpr (SLABS == FEW_SLABS) {
      UNROLL for (int q = 0; q <= LAST; q++) tooLarge |= q < k || q == LAST ? halves[q][8] ^ halves[q][7] : 0;
      if (__any_sync(~0u, tooLarge))
        UNROLL for (int q = 0; q <= LAST; q++) {
          const u32 input = __shfl_sync(~0u, position, q), lanes = halves[q][8] ^ halves[q][7];
          if ((q < k || q == LAST) && live && lanes) __stcs(excess->found + min(atomicInc(&excess->count, ~0u), Excess::ROOM), {input, u32(slab * SLAB + lane), lanes, halves[q][8]});
        }
    }
    UNROLL for (int q = 0; q <= LAST; q++) {
      Counter &bytes = halves[q];
      UNROLL for (int p = 0; p < PLANES && q >= HELD && q < LAST; p++) bytes[p] = half(q)(p);
      uint4 *to = Z + (size_t)__shfl_sync(~0u, position, q) * (SLAB_WORDS / 4);
      const bool exists = q < k || q == LAST;
      if (exists) tooLarge |= bytes[8] ^ bytes[7];
      transposeBits<8>(bytes);
      if (exists && live) __stcs(to, {bytes[0], bytes[1], bytes[2], bytes[3]}), __stcs(to + SLAB, {bytes[4], bytes[5], bytes[6], bytes[7]});
    }
    if (SLABS > FEW_SLABS && tooLarge) excess->count = ~0u;  // no registers are left for the list
  }
}

template <int SLABS, int LAST> __global__ void __launch_bounds__(32 * WARPS, 1) firstSums(Pass pass) {
  __shared__ Ring ring;
  const int warp = __shfl_sync(~0u, threadIdx.x / 32, 0), slab = warp - (WARPS - SLABS);
  cudaTriggerProgrammaticLaunchCompletion();
  if (threadIdx.x < STAGES<SLABS>) ptx::mbarrier_init(ring.full + threadIdx.x, GROUP), ptx::mbarrier_init(ring.empty + threadIdx.x, +pass.slabs);
  __syncthreads();
  if (slab < 0) {
    asm volatile("setmaxnreg.dec.sync.aligned.u32 %0;" ::"n"(REGISTERS - 72));
    if (warp < STAGES<SLABS>) fetchGroups<SLABS>(pass, ring, warp);
  } else {
    asm volatile("setmaxnreg.inc.sync.aligned.u32 %0;" ::"n"(REGISTERS + (SLABS > FEW_SLABS ? 24 : 72)));
    if (slab < pass.slabs) addGroups<SLABS, LAST>(pass, ring, slab);
  }
}

// The first sums of idle spans are the same in all rows.
__global__ void __launch_bounds__(SLAB_WORDS / 4) fillIdle(Dealing D, uint4 *Z, const u32 *spans, u32 *unsure) {
  for (u32 first = spans[blockIdx.x] * SPAN; first < min((spans[blockIdx.x] + 1) * SPAN, D.slots); first += 1 << D.k) {
    u32 flips = 0;
    for (int g = 0; g < 1 << (D.k - 5); g++) flips |= D.place(first + 32 * g + threadIdx.x % 32) / FLIP << g;
    for (int q = 0; q <= D.k; q++) {
      const int sum = D.sumOfFlips(flips, q);
      const u32 bytes = u8(sum) * 0x01010101u;
      if (sum != i8(sum)) *unsure = 1;
      Z[((size_t)blockIdx.y * D.inputs() + D.position[D.firstSum(first) + q]) * (SLAB_WORDS / 4) + threadIdx.x] = {bytes, bytes, bytes, bytes};
    }
  }
}

// Where a dealing's check sums from first to end go. With "add" they join those that the other side has put there.
struct Output {
  u32 *planes;
  u32 first, end;
  bool add;
  u32 *held;  // takes a block's sums from number "hashed" on
  u32 hashed;
  size_t words;
  const i32 *more = nullptr;  // the same for all rows

  HD u32 *of(u32 sum) const {
    const u32 block = (sum - first) / BLOCK_SUMS, l = (sum - first) % BLOCK_SUMS;
    return l < hashed ? planes + (block * hashed + l) * words : held + (block * (BLOCK_SUMS - hashed) + l - hashed) * words;
  }
};

struct Places {
  u32 *Y, *held, hashed;
};

HD Output shareOf(int side, int sides, Places to, size_t words, const Dealing &D, bool add) {
  const u32 before = D.before / sides * to.hashed / BLOCK_SUMS;
  return {to.Y + before * words, side * D.sums() / sides, (side + 1) * D.sums() / sides, add, to.held + (D.before / sides - before) * words, to.hashed, words};
}

// Word l gets byte l of the four words.
__device__ __forceinline__ void transposeBytes(u32 (&to)[4], const u32 *x) {
  UNROLL for (int l = 0; l < 4; l++) {
    const u32 pick = l < 2 ? 0x5140 : 0x7362;
    to[l] = __byte_perm(__byte_perm(x[0], x[1], pick), __byte_perm(x[2], x[3], pick), l % 2 ? 0x7632 : 0x5410);
  }
}

// A block of threads takes one block of the mix for one slab, a thread four lanes of a row.
__global__ void __launch_bounds__(SLAB_WORDS, 2) mixSums(Output out, int rows, int firstRow, int W, Dealing D, const u32 *Z, const Excess *excess, u32 *unsure) {
  constexpr int WARPS = SLAB_WORDS / 32, RUN = 32, BATCH = 2048;
  __shared__ union {
    int4 coefficients[BATCH];     // of BATCH inputs
    u32 values[WARPS][SLAB][36];  // 32 lanes, padded against bank conflicts
  } shared;
  const u32 block = out.first / BLOCK_SUMS + blockIdx.x, first = block * D.block;
  const int slabRow = firstRow + blockIdx.y * SLAB, liveRows = min(SLAB, rows - slabRow);
  const u32 *in = Z + ((size_t)blockIdx.y * D.inputs() + first) * SLAB_WORDS + threadIdx.x;

  int sums[BLOCK_SUMS][4];
  UNROLL for (int i = 0; i < 4 * BLOCK_SUMS; i++) sums[i / 4][i % 4] = (1 << (W - 1)) + (out.more ? out.more[block * BLOCK_SUMS + i / 4] : 0);
  u32 x[RUN];
  UNROLL for (int i = 0; i < RUN; i++) x[i] = i / 4 * 4 < D.block ? __ldcs(in + i * SLAB_WORDS) : 0;
  for (u32 done = 0; done < D.block; done += RUN) {
    in += RUN * SLAB_WORDS;
    if (done + 2 * RUN + threadIdx.x / 8 < D.block)  // a thread asks for 128 bytes of a later run
      asm volatile("prefetch.global.L2 [%0];" ::"l"(in + RUN * SLAB_WORDS + 31 * threadIdx.x));
    if (done % BATCH == 0) {
      __syncthreads();
      for (u32 i = threadIdx.x; i < min(BATCH, D.block - done); i += SLAB_WORDS)
        shared.coefficients[i] = ((const int4 *)D.coefficient)[first + done + i];
      __syncthreads();
    }
    UNROLL for (int i = 0; i < RUN; i += 4) {
      if (done + i >= D.block) break;
      const int *coefficients = (const int *)(shared.coefficients + done % BATCH + i);
      u32 bytes[4];
      transposeBytes(bytes, x + i);
      if (done + RUN + i < D.block)
        UNROLL for (int e = i; e < i + 4; e++) x[e] = __ldcs(in + e * SLAB_WORDS);
      UNROLL for (int o = 0; o < 4 * BLOCK_SUMS; o++) sums[o / 4][o % 4] = __dp4a((int)bytes[o % 4], coefficients[o / 4], sums[o / 4][o % 4]);
    }
  }
  if (excess->count > Excess::ROOM) *unsure = 1;
  for (u32 i = 0; i < min(excess->count, Excess::ROOM); i++) {
    const uint4 x = excess->found[i];
    if (x.x / D.block != block || x.y != blockIdx.y * SLAB + threadIdx.x / 4 % SLAB) continue;
    UNROLL for (int l = 0; l < 4; l++) {
      const int lane = 8 * l + threadIdx.x / (4 * SLAB) * 4 + threadIdx.x % 4, more = x.z >> lane & 1 ? 256 - (x.w >> lane & 1) * 512 : 0;
      UNROLL for (int o = 0; o < BLOCK_SUMS; o++) sums[o][l] += more * D.coefficientAt(x.x, o);
    }
  }
  __syncthreads();

  // To make planes, a warp takes one check sum and a thread all lanes of a row.
  const int warp = threadIdx.x / 32, row = threadIdx.x % 32;
#pragma unroll
  for (int base = 0; base < BLOCK_SUMS; base += WARPS) {
    UNROLL for (int o = 0; o < WARPS; o++) {
      u32 bytes[4];
      transposeBytes(bytes, (const u32 *)sums[base + o]);
      UNROLL for (int l = 0; l < 4; l++) shared.values[o][threadIdx.x / 4 % SLAB][8 * l + threadIdx.x / (4 * SLAB) * 4 + threadIdx.x % 4] = bytes[l];
    }
    __syncthreads();
    const u32 sum = block * BLOCK_SUMS + base + warp;
    const int kept = sum >= out.first && sum < out.end ? liveRows : 0;
    u32 y[32], any = 0, *planes = shared.values[warp][0], *to = out.of(sum) + slabRow * W;
    UNROLL for (int l = 0; l < 32; l++) y[l] = shared.values[warp][row][l];
    UNROLL for (int l = 0; l < 32; l += 8)
      if (l < W) transposeBits<8>(y + l);
    UNROLL for (int b = 0; b < 32; b++) any |= b < W ? 0 : y[b];
    if (any && row < kept) *unsure = 1;
    if (out.add && row < kept) {
      u32 other[31], carry = 0;
#pragma unroll
      for (int b = 0; b < 31; b++) other[b] = b < W ? to[row * W + b] : 0;
#pragma unroll
      for (int b = 0; b < 31; b++) {
        carry = fullAdd(y[b], other[b], carry);
        if (b != W - 1) continue;
        if (y[b] != ~carry) *unsure = 1;  // taking off 2^(W-1) must leave W bits
        y[b] = carry;
      }
    }
    __syncwarp();
#pragma unroll
    for (int b = 0; b < 31; b++)
      if (b < W) planes[row * W + b] = y[b];
    __syncwarp();
    for (int i = row - (size_t)to / 4 % 32; i < kept * W; i += 32)  // in whole lines, for the link between cards
      if (i >= 0) to[i] = planes[i];
    __syncthreads();
  }
}

// One card's matrix and tables.
struct Side {
  CheckMatrix K;
  Tables tables;
  bool empty;
};

// This card's side comes first, also with its flag for exactSums.
struct Sides {
  const Side *side;
  int n, shelves;
  const u32 *unsure[2];
};

// The definition as it stands, for the case that a first sum left its byte or a check sum seems not to fit.
// It takes seconds for a large tick. A warp takes one block of the mix for one row.
__global__ void exactSums(Places Y, bool upper, int rows, Sides sides, volatile u32 *fault) {
  if (!*sides.unsure[0] && !*sides.unsure[1]) return;
  const Dealing &sizes = sides.side[0].K.dealings[blockIdx.y];
  const int lane = threadIdx.x % 32, W = sides.side[0].K.width;
  const Output out = shareOf(upper, sides.n, Y, rows * W, sizes, false);
  for (i64 task = (blockIdx.x * blockDim.x + threadIdx.x) / 32; task < (i64)sizes.blocks * rows; task += gridDim.x * blockDim.x / 32) {
    const int block = task / rows, row = task % rows;
    const u32 firstSum = block * BLOCK_SUMS;
    if (firstSum + BLOCK_SUMS <= out.first || firstSum >= out.end) continue;
    i64 sums[BLOCK_SUMS] = {};
    for (int s = 0; s < sides.n * sides.shelves; s++) {
      const Dealing D = sides.side[s].K.dealings[blockIdx.y];
      const Tables tables = sides.side[s].tables;
      const bool empty = sides.side[s].empty;
      for (int o = 0; o < BLOCK_SUMS && empty; o++) sums[o] += sides.side[s].K.offsets[D.before + firstSum + o];
      for (u32 i = block * D.block; i < (block + 1) * D.block && !empty; i++) {
        const u32 f = D.order[i], first = f / (D.k + 1) << D.k;
        if (f >= D.firstSums()) continue;
        int z = -(1 << (D.k - 2));
        for (u32 slot = first + lane; slot < first + (1 << D.k); slot += 32) {
          const Place place = tables.find(D.place(slot));
          const u32 word = D.inHalf(slot, f % (D.k + 1)) ? (row < place.rows ? place.words[row] : 0) ^ place.flip : 0;
          for (int other = 0; other < 32; other++) z += __shfl_sync(~0u, word, other) >> lane & 1;
        }
        for (int o = 0; o < BLOCK_SUMS; o++) sums[o] += D.coefficientAt(i, o) * z;
      }
    }
    for (int o = 0; o < BLOCK_SUMS; o++) {
      if (firstSum + o < out.first || firstSum + o >= out.end) continue;
      const i64 y = sums[o] + (1 << (W - 1));
      if (y >> W) *fault = SUM_DOES_NOT_FIT;
      u32 *to = out.of(firstSum + o) + row * W;
      for (int b = 0; b < W; b++) to[b] = __ballot_sync(~0u, y >> b & 1);
    }
  }
}

u32 *onCard(const Card &c, const Json &spot, int card) { return c.peer(c.at<u32>(spot), card) + (card - c.id) * spot["c"].num(); }

Side prepareSide(Card &c, const Json &j, int card, Grams *grams = nullptr, std::vector<u8> *idle = nullptr) {
  CheckMatrix K = c.attached<CheckMatrix>(j[j.has("upper") && card >= c.cards / 2 ? "upper" : "matrix"]);
  std::vector<Table> list;
  i64 places = 0;
  if (idle) idle->assign(ceilDiv(K.slots, SPAN), 1);
  for (const Json &table : j["tables"]) {
    const u32 *planes = onCard(c, table["planes"], card);
    const Numbering numbering(j, table);
    const i64 first = table["first"].num();
    REQUIRE(first + numbering.count <= K.slots);
    for (i64 at = first; idle && at < first + numbering.count; at += numbering.pitch.n)
      std::fill(idle->begin() + at / SPAN, idle->begin() + ceilDiv(at + numbering.A, SPAN), 0);
    const Buffer &b = c.buffer(table["planes"]);
    const Sources sources = sourcesOf(c, table["places"].num(), {&b});
    list.push_back({planes, (u32)first, (int)table["R"].num(), numbering, {c, sources}, zeroItem(c, b, sources)});
    if (grams && table.has("G")) grams->add(c, table, first, numbering, sources);
    places = std::max(places, first + numbering.count);
    REQUIRE((size_t)planes % 16 == 0 && list.back().rows % 4 == 0);
  }
  std::ranges::stable_sort(list, {}, &Table::firstPlace);
  list.push_back({nullptr, (u32)places, 0});
  return {K, {c.constant(list), (int)list.size()}, false};
}

}  // namespace

INSTRUCTION(sums) {
  const bool paired = j.has("upper"), upper = paired && c.id >= c.cards / 2;
  const int rows = j["rows"].num(), partner = paired ? c.id ^ c.cards / 2 : c.id;
  const u32 hashed = j["hashed"].num(BLOCK_SUMS);
  const Json &held = j[j.has("held") ? "held" : "out"];
  const Places out{c.at<u32>(j["out"]), c.at<u32>(held), hashed}, partnersOut{onCard(c, j["out"], partner), onCard(c, held, partner), hashed};
  u32 *unsure = c.scratch<u32>(1);
  Grams grams;
  std::vector<u8> idle;
  std::vector<Side> list{prepareSide(c, j, c.id, &grams, &idle)};
  if (paired) list.push_back(prepareSide(c, j, partner));
  const Sides sides{c.constant(list), 1 + paired, 1, {unsure, c.peer(unsure, partner)}};
  const CheckMatrix K = list[0].K;
  REQUIRE(rows > 0 && (!paired || c.cards > 1) && std::ranges::all_of(list, [&](auto &x) { return x.K.sums == K.sums && x.K.slots == K.slots; }));
  for (const Dealing &D : K.dealings) REQUIRE(hashed == BLOCK_SUMS || (j.has("held") && hashed < BLOCK_SUMS && D.blocks % sides.n == 0));
  bool mayWrap = std::ranges::any_of(K.dealings, [](const Dealing &D) { return D.block >> 17; });  // mixSums has 32 bits

  const bool large = std::ranges::any_of(K.dealings, [](const Dealing &D) { return D.k > 10; });
  const int slabs = ceilDiv(rows, SLAB), slices = ceilDiv(slabs, large ? FEW_SLABS : MAX_SLABS), spans = ceilDiv(K.slots, SPAN);
  const int inSlice = large ? std::min(slabs, FEW_SLABS) : ceilDiv(slabs, slices);
  auto room = [&](u32 inputs) {
    const auto bytes = 4ll * SLAB_WORDS * inSlice * inputs;
    REQUIRE(bytes == 4. * SLAB_WORDS * inSlice * inputs);
    return (uint4 *)c.scratchApart(bytes);
  };
  const bool lean = j["lean"].flag();  // Dealing 0 then has a third launch to itself.
  const int launches = 2 + lean;
  uint4 *other = room(std::max({K.dealings[!lean].inputs(), K.dealings[1].inputs(), K.dealings[2].inputs()}));
  uint4 *Z[2] = {lean ? other : room(K.dealings[0].inputs()), other};
  u32 *taken = c.scratch<u32>(3);
  Excess *excess = c.scratch<Excess>(2);
  const bool few = inSlice <= FEW_SLABS;
  // The price is for a slot and slab, if all multiprocessors add.
  const u32 slabTime = few ? 20 : 24;
  const int shared = 4 * SLAB * (few ? FEW_SLABS * STAGES<FEW_SLABS> * GROUP : MAX_SLABS * (STAGES<MAX_SLABS> * GROUP + 2 * PLANES));

  std::vector<Step> steps{grams.clear(c)};
  std::vector<u32> idleSpans;
  for (u32 span = 0; span < idle.size(); span++)
    if (idle[span]) idleSpans.push_back(span);
  auto cut = [&](int launch) {  // The launches share the busy spans.
    u32 span = 0;
    for (i64 left = (spans - idleSpans.size()) * launch / launches; left; span++) left -= !idle[span];
    return launch == launches ? spans : span;
  };
  for (int turn = 0; turn < slices * launches; turn++) {
    const int slice = turn / launches, launch = turn % launches;
    const int first = slice * inSlice, n = std::min(inSlice, slabs - first);
    const bool last = launch + 1 == launches;
    Pass pass{{K.dealings[0], K.dealings[(1 + launch) % 3]}, {Z[0], Z[1]}, list[0].tables, cut(launch),
              cut(launch + 1), first * SLAB, rows, n, taken, excess, !lean, c.fault, c.constant(idle)};
    const i64 busy = std::count(idle.begin() + (lean ? 0 : pass.firstSpan), idle.begin() + pass.endSpan, 0);
    const Grams::Work beside = grams.count(c, pass.firstSpan, slice ? 0 : last ? INT32_MAX : pass.endSpan, taken + 2);
    if (lean && last) pass.dealings[1].slots = pass.firstSpan * SPAN;
    else if (lean) pass.endSpan = 0;
    REQUIRE(pass.dealings[1].slots);
    const auto adders = pass.dealings[1].k > 10 ? firstSums<FEW_SLABS, 11> : few ? firstSums<FEW_SLABS, 10> : firstSums<MAX_SLABS, 10>;
    CUDA(cudaFuncSetAttribute(adders, cudaFuncAttributeMaxDynamicSharedMemorySize, shared));
    cudaFuncAttributes kernel;
    CUDA(cudaFuncGetAttributes(&kernel, adders));
    REQUIRE(kernel.numRegs == REGISTERS);
    const double ownTime = 1. * slabTime * n * ((lean && last ? 0 : K.slots) + (lean && !last ? 0 : busy * SPAN) + 1);
    const int blocks = std::ceil(c.sms * (ownTime / (ownTime + beside.picoseconds)));

    steps.push_back([=, &c, W = K.width, fills = last * idleSpans.size(), idleSpans = c.constant(idleSpans)] {
      auto mix = [&](int side, Places Y, bool add) {
        for (int d = launch < 2; d >= !last; d--) {
          const Dealing &D = pass.dealings[d];
          const Output to = shareOf(side, sides.n, Y, rows * W, D, add);
          mixSums<<<dim3(ceilDiv(D.blocks, sides.n), n), SLAB_WORDS, 0, c.stream>>>(to, rows, first * SLAB, W, D, (u32 *)pass.Z[d], excess + d * !lean, unsure);
        }
      };
      CUDA(cudaMemsetAsync(taken, 0, 12, c.stream));
      const bool goesOn = launch && !lean;  // dealing 0
      CUDA(cudaMemsetAsync(excess + goesOn, 0, (2 - goesOn) * sizeof(Excess), c.stream));
      if (fills) fillIdle<<<dim3(fills, n), SLAB_WORDS / 4, 0, c.stream>>>(pass.dealings[0], pass.Z[0], idleSpans, unsure);
      beside.prepare();
      adders<<<blocks, 32 * WARPS, shared, c.stream>>>(pass);
      beside.launch();
      if (paired) {  // The half that the partner keeps goes straight to its place there.
        if (slice + launch == 0) c.barrier();
        mix(!upper, partnersOut, false);
        c.barrier();
      }
      mix(upper, out, paired);
    });
  }
  steps.push_back(grams.finish(c));

  return [=, &c] {
    CUDA(cudaMemsetAsync(unsure, mayWrap, 4, c.stream));
    for (const Step &step : steps) step();
    if (paired) c.barrier();
    exactSums<<<dim3(2 * c.sms, DEALINGS), 256, 0, c.stream>>>(out, upper, rows, sides, c.fault);
    if (paired) c.barrier();
  };
}
