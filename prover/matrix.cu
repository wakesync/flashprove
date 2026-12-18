// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions matrix and transpose: drawing the check matrix, and its transpose (spec/MATRIX.md).
#include <mutex>
#include <cub/block/block_scan.cuh>
#include <cub/device/device_scan.cuh>
#include <utility>

#include "matrix.h"
#include "runtime.h"

namespace {

constexpr int THREADS = 256;

__device__ u32 threadNumber() { return blockIdx.x * THREADS + threadIdx.x; }

// The cards take the blocks of a launch in turn.
struct Turns {
  u32 card, cards;
  __device__ u32 block() const { return blockIdx.x * cards + card; }
  __device__ u32 thread() const { return block() * THREADS + threadIdx.x; }
  u32 blocksFor(i64 threads) const { return ceilDiv(threads, THREADS * cards); }
};

__global__ void drawSigns(Secrets secrets, u64 *signs, u32 n) {
  if (512 * threadNumber() >= n) return;
  for (int i = 0; u64 word : secrets.block(threadNumber()).h) signs[8 * threadNumber() + i++] = word;
}

__global__ void drawFlips(Turns turns, Stream stream, const Peers<u32> flips, const u32 *signs, u32 n) {
  if (4 * turns.thread() >= n) return;
  u32 four = 0;
  for (const Digest keys = stream.string(turns.thread()); u64 key : keys.w) four = four >> 8 | key % 2 << 24;
  four ^= (signs[turns.thread() / 8] >> turns.thread() % 8 * 4 & 15) * 0x204081 & 0x01010101;
  for (u32 k = 0; k < turns.cards; k++) flips.p[k ^ turns.card][turns.thread()] = four;
}

// The keys are uniform, so they are sorted by bins. Each card draws a share of the keys, and then sorts a share of the
// bins for all. A bin, or a card's part of it, overflows with chance under 2^-200.
constexpr u32 USUAL_BIN = 6 * THREADS, LARGEST_BIN = 9 * THREADS, FINE_BINS = 8 * THREADS;

struct alignas(16) Keyed {
  u64 key;
  u32 number, arrival;
};

struct Bins {
  u32 count, room;  // for one card's part of a bin
  Peers<Keyed> parts;
  Peers<u32> starts;  // at first the parts' sizes
};

__global__ void drawKeys(Turns turns, Stream stream, const Bins bins, u32 n) {
  u32 number = 4 * turns.thread();
  if (number >= n) return;
  for (const Digest keys = stream.string(number / 4); u64 key : keys.w) {
    const u32 bin = __umul64hi(key, bins.count), i = atomicAdd(bins.starts.p[turns.card] + bin, 1);
    bins.parts.p[turns.card][bin * bins.room + min(i, bins.room - 1)] = {key, number++};
  }
}

// An entry is compared only with those of its fine bin.
__global__ void __launch_bounds__(THREADS) sortBins(Turns turns, const Bins bins, const Peers<u32> out, const u32 *signs) {
  using Scan = cub::BlockScan<u32, THREADS>;
  __shared__ Scan::TempStorage scanning;
  __shared__ u64 keys[LARGEST_BIN];
  __shared__ u32 numbers[LARGEST_BIN], sorted[LARGEST_BIN], starts[FINE_BINS + 1], ends[MAX_CARDS][2];
  const u32 t = threadIdx.x, bin = turns.block();
  if (t < 2 * turns.cards) ends[t / 2][t % 2] = bins.starts.p[t / 2][bin + t % 2];
  for (u32 i = t; i < FINE_BINS; i += THREADS) starts[i] = 0;
  __syncthreads();
  u32 first = 0, size = 0;
  for (u32 k = 0; k < turns.cards; k++) first += ends[k][0], size = min(size + ends[k][1] - ends[k][0], LARGEST_BIN);

  Keyed own[LARGEST_BIN / THREADS];
  auto each = [&](auto visit) {
#pragma unroll
    for (u32 i = 0; i < LARGEST_BIN / THREADS; i++)
      if (i * THREADS + t < size) visit(own[i]);
    __syncthreads();
  };
  auto startOf = [&](Keyed x) { return starts + __umul64hi(x.key, bins.count * FINE_BINS) % FINE_BINS; };
  u32 card = 0, next = t;
  each([&](Keyed &x) {
    for (; card + 1 < turns.cards && next >= ends[card][1] - ends[card][0]; card++) next -= ends[card][1] - ends[card][0];
    x = bins.parts.p[card][bin * bins.room + min(next, bins.room - 1)], next += THREADS;
  });
  each([&](Keyed &x) { x.arrival = atomicAdd(startOf(x), 1); });
  auto &counts = ((u32(*)[FINE_BINS / THREADS])starts)[t];
  Scan(scanning).ExclusiveSum(counts, counts);
  if (t == 0) starts[FINE_BINS] = size;
  __syncthreads();
  each([&](Keyed x) { keys[*startOf(x) + x.arrival] = x.key, numbers[*startOf(x) + x.arrival] = x.number; });
  each([&](Keyed x) {
    u32 rank = *startOf(x);
    for (u32 i = rank, end = startOf(x)[1]; i < end; i++) rank += keys[i] < x.key || (keys[i] == x.key && numbers[i] < x.number);
    sorted[rank] = x.number | ((u32)x.key ^ (signs ? signs[x.number / 32] >> x.number % 32 : 0)) * FLIP;
  });
  for (int i = t - first % 32; i < (int)size; i += THREADS)
    for (u32 k = 0; k < turns.cards && i >= 0; k++) out.p[k ^ turns.card][first + i] = sorted[i];
}

__global__ void findSlots(CheckMatrix K, u32 firstPlace) {
  const u32 slot = threadNumber();
  if (slot >= K.slots) return;
  const u32 place = K.dealings[1 + blockIdx.y].dealt[slot];
  if (u32 i = (place & ~FLIP) - firstPlace; i < K.share) (&K.slotsOf[i].x)[blockIdx.y] = slot | (place & FLIP);
}

// Looks for four places that share all their cubes. A block takes a cube of dealing 0, and rules most places out by buckets.
__global__ void __launch_bounds__(1024) findFour(u32 *found, CheckMatrix K) {
  constexpr int BUCKETS = 8191;
  __shared__ u32 buckets[BUCKETS];
  for (int b = threadIdx.x; b < BUCKETS; b += blockDim.x) buckets[b] = 0;
  __syncthreads();
  auto cubesOf = [&](u32 i) {
    const uint2 slots = K.slotsOf[blockIdx.x * blockDim.x + i];
    return (u64)((slots.y & ~FLIP) >> K.dealings[2].k) << 32 | (slots.x & ~FLIP) >> K.dealings[1].k;
  };
  const u64 own = cubesOf(threadIdx.x);
  atomicAdd(buckets + own % BUCKETS, 1);
  __syncthreads();
  if (buckets[own % BUCKETS] < 4) return;
  int same = 0;
  for (int i = 0; i < blockDim.x; i++) same += cubesOf(i) == own;
  if (same >= 4) *found = 1;
}

// The inputs that only fill the blocks up get coefficients of 0, so their values never matter.
__global__ void layMix(Dealing D, Stream stream, int range) {
  u32 i = threadNumber();
  if (i >= D.inputs()) return;
  u32 f = D.order[i] &= ~FLIP;
  D.position[f] = i;
  const Digest draws = stream.string(i);
  for (int l = 0; l < BLOCK_SUMS; l++) D.coefficientAt(i, l) = f < D.firstSums() ? u16(draws.w[l / 4] >> l % 4 * 16) % range - range / 2 : 0;
}

// Mixes the first sums of a row of zeros. A warp takes a cube.
__global__ void addOffsets(Turns turns, i32 *offsets, Dealing D) {
  u32 first = turns.thread() / 32 << D.k, lane = threadIdx.x % 32;
  if (first >= D.slots) return;
  u64 flips = 0;
  for (int g = 0; g < 1 << (D.k - 5); g++) flips |= u64(D.place(first + 32 * g + lane) / FLIP) << g;
  for (int q = 0; q <= D.k; q++) {
    int sum = D.sumOfFlips(flips, q);
    u32 i = D.position[D.firstSum(first) + q];
    if (lane < BLOCK_SUMS) atomicAdd(offsets + i / D.block * BLOCK_SUMS + lane, D.coefficientAt(i, lane) * sum);
  }
}

__global__ void totalOffsets(CheckMatrix K, const Peers<i32> parts, int cards) {
  if (threadNumber() >= K.sums) return;
  i32 total = 0;
  for (int k = 0; k < cards; k++) total += parts.p[k][threadNumber()];
  K.offsets[threadNumber()] = total;
}

// t, the weight that zeta gives each first sum.
__global__ void weighFirstSums(Fe *t, u32 stride, CheckMatrix K, const Fe *zeta) {
  const Dealing D = K.dealings[blockIdx.y];
  u32 i = threadNumber();
  if (i >= D.inputs()) return;
  i128 low = 0, high = 0;
#pragma unroll
  for (int l = 0; l < BLOCK_SUMS; l++) {
    Fe z = zeta[D.before + i / D.block * BLOCK_SUMS + l];
    i128 a = D.coefficientAt(i, l);
    low += a * z.lo, high += a * z.hi;
  }
  t[blockIdx.y * stride + D.order[i]] = mulAdd(fromSigned(high), Fe{0, 1}, fromSigned(low));
}

__global__ void __launch_bounds__(1024) weighOffsets(Fe *constant, CheckMatrix K, const Fe *zeta) {
  Acc sum;
#pragma unroll 4
  for (u32 o = threadIdx.x; o < K.sums; o += blockDim.x) sum.add(fromSigned(K.offsets[o] + (1 << (K.width - 1))), zeta[o]);
  Fe total = blockSum(sum.value());
  if (threadIdx.x == 0) *constant = total;
}

__global__ void weighPlaces(Fe *out, u32 shard, CheckMatrix K, u32 first, u32 run, u32 block, uint2 *const *shares, const Fe *t, u32 stride) {
  u32 i = threadNumber();
  if (i >= shard) return;
  const u32 place = first + i / run * block + i % run;
  const uint2 dealt = shares[place / K.share][place % K.share];
  const u32 slots[DEALINGS] = {K.dealings[0].place(place), dealt.x, dealt.y};
  Fe total{};
#pragma unroll
  for (int d = 0; d < DEALINGS; d++) {
    const Fe *halves = t + d * stride + K.dealings[d].firstSum(slots[d] & ~FLIP);
    Fe low = halves[slots[d] & 1 ? 0 : K.dealings[d].k];
    u64 top = 0;
#pragma unroll
    for (u32 q = 1, corner = slots[d] % (1 << K.dealings[d].k); q < 11; q++) {
      const Fe x = corner >> q & 1 ? halves[q] : Fe{};
      asm("add.cc.u64 %0, %0, %3; addc.cc.u64 %1, %1, %4; addc.u64 %2, %2, 0;" : "+l"(low.lo), "+l"(low.hi), "+l"(top) : "l"(x.lo), "l"(x.hi));
    }
    const Fe sum = reduceShort(wide(low), top);
    total += slots[d] & FLIP ? -sum : sum;
  }
  out[i] = total;
}

struct Kept {
  u8 *pieces[MAX_CARDS];
  bool drawn[MAX_CARDS];
};

Kept &keptAs(Card &c, const Octets &name, size_t bytes) {
  static std::map<Octets, Kept> all;
  static std::mutex turn;
  std::lock_guard lock(turn);
  Kept &kept = all[name];
  if (!kept.pieces[c.id] && !c.id) matrixBytes += roundUp(bytes, 2 << 20);
  if (!kept.pieces[c.id]) CUDA(cudaMalloc(&kept.pieces[c.id], bytes));
  return kept;
}

}  // namespace

INSTRUCTION(matrix) {
  CheckMatrix K{};
  size_t slots = j["slots"].num(), inputs = 0, mostInputs = 0;
  K.slots = slots, K.width = j["width"].num();
  int range = j["range"].num();
  const u64 tries = 8;
  REQUIRE(slots > 0 && slots <= 1 << 26 && range >= 2 && range <= 256 && K.width >= 1 && K.width <= 31);
  for (size_t d = 0; d < DEALINGS; d++) {
    Dealing &D = K.dealings[d] = {K.slots, (u32)j["dealings"][d]["k"].num(), (u32)j["dealings"][d]["block"].num()};
    REQUIRE(D.k >= 5 && D.k <= 10 + !!d && slots % (1 << D.k) == 0 && D.block > 0 && D.block % 4 == 0);
    D.blocks = ceilDiv(D.firstSums(), D.block), D.before = K.sums;
    K.sums += D.sums(), inputs += D.inputs(), mostInputs = std::max<size_t>(mostInputs, D.inputs());
  }

  const u32 cube = 1 << K.dealings[0].k;
  const size_t signBytes = 64 * ceilDiv(slots, 512);
  K.share = roundUp(ceilDiv(slots, c.cards), cube);
  K.slotsOf = (uint2 *)c.hold(j["out"], 8 * K.share + (BLOCK_SUMS + 8) * inputs + 4 * K.sums + 9 * slots + signBytes);
  K.signs = (u32 *)(K.slotsOf + K.share);
  i8 *coefficients = (i8 *)K.signs + signBytes;
  u32 *words = (u32 *)(coefficients + BLOCK_SUMS * inputs);
  for (Dealing &D : K.dealings) {
    D.coefficient = coefficients, coefficients += BLOCK_SUMS * D.inputs();
    D.order = words, words += D.inputs();
    D.position = words, words += D.inputs();
    if (!D.before) D.flips = (u8 *)words, words += slots / 4;
  }
  K.offsets = (i32 *)words, words += K.sums;
  for (int d = 1; d < DEALINGS; d++) K.dealings[d].dealt = words + (d - 1) * slots;
  c.attached<CheckMatrix>(j["out"]) = K;

  const Turns turns{(u32)c.id, (u32)c.cards};
  auto binsFor = [=](i64 n) { return (u32)roundUp(ceilDiv(n, USUAL_BIN), turns.cards); };
  const u32 mostBins = binsFor(std::max(slots, mostInputs)), room = LARGEST_BIN / c.cards + 192;
  u32 *sizes = c.scratch<u32>(mostBins + 1), *found = c.scratch<u32>(1);
  Keyed *parts = c.scratch<Keyed>(mostBins * room);
  i32 *offsets = c.scratch<i32>(K.sums);
  size_t scanBytes = 0;
  CUDA(cub::DeviceScan::ExclusiveSum(nullptr, scanBytes, sizes, sizes, mostBins + 1));
  char *scanSpace = c.scratch<char>(scanBytes);

  Digest name{slots | (u64)range << 32};
  for (int d = 0; d < DEALINGS; d++) name.w[1 + d] = K.dealings[d].k | (u64)K.dealings[d].block << 32;
  auto make = [=, &c, side = j["fixed"].num()](u64 attempt) {
    CUDA(cudaMemsetAsync(offsets, 0, 4 * K.sums, c.stream));
    u64 next = (side * tries + attempt) * (DEALINGS * slots + 5 * inputs) / 4;
    auto draw = [&](u64 words) { return Stream{name, std::exchange(next, next + words / 4), TAG_MATRIX}; };
    auto sort = [&](u32 *out, u32 n, const u32 *signs) {
      const Bins bins{binsFor(n), room, c.peers(parts), c.peers(sizes)};
      size_t bytes = scanBytes;
      CUDA(cudaMemsetAsync(sizes, 0, 4 * (bins.count + 1), c.stream));
      drawKeys<<<turns.blocksFor(n / 4), THREADS, 0, c.stream>>>(turns, draw(n), bins, n);
      CUDA(cub::DeviceScan::ExclusiveSum(scanSpace, bytes, sizes, sizes, bins.count + 1, c.stream));
      c.barrier();
      sortBins<<<bins.count / c.cards, THREADS, 0, c.stream>>>(turns, bins, c.peers(out), signs);
      c.barrier();
    };
    c.barrier();
    for (const Dealing &D : K.dealings) {
      if (D.dealt) sort(D.dealt, slots, K.signs);
      else drawFlips<<<turns.blocksFor(slots / 4), THREADS, 0, c.stream>>>(turns, draw(slots), c.peers((u32 *)D.flips), K.signs, slots);
      sort(D.order, D.inputs(), nullptr);
      layMix<<<ceilDiv(D.inputs(), THREADS), THREADS, 0, c.stream>>>(D, draw(4 * D.inputs()), range);
      addOffsets<<<turns.blocksFor(32 * (slots >> D.k)), THREADS, 0, c.stream>>>(turns, offsets + D.before, D);
    }
    c.barrier();
    totalOffsets<<<ceilDiv(K.sums, THREADS), THREADS, 0, c.stream>>>(K, c.peers(offsets), c.cards);
    findSlots<<<dim3(ceilDiv(slots, THREADS), 2), THREADS, 0, c.stream>>>(K, c.id * K.share);
  };
  const u32 cubes = std::clamp<i64>((i64)slots - c.id * K.share, 0, K.share) / cube;
  auto refused = [=, &c] {
    CUDA(cudaMemsetAsync(found, 0, 4, c.stream));
    if (cubes) findFour<<<cubes, cube, 0, c.stream>>>(found, K);
    const u8 *all = c.fetch(found, 4, true);
    return std::count(all, all + 4 * c.cards, 1) > 0;
  };
  // A matrix is drawn once. Each card then keeps a piece of what all hold alike.
  const size_t alike = (u8 *)(words + 2 * slots) - (u8 *)K.signs, piece = ceilDiv(alike, c.cards);
  Kept *kept = &keptAs(c, octets(name) + octets(std::array{j["fixed"].num(), j["signs"].num()}), piece);
  auto move = [=, &c](int card, bool out) {
    u8 *held = (u8 *)K.signs + card * piece, *stored = kept->pieces[card];
    CUDA(cudaMemcpyAsync(out ? stored : held, out ? held : stored, std::min(piece, alike - card * piece), cudaMemcpyDefault, c.stream));
  };
  const size_t period = j["period"].num(slots);
  REQUIRE(period > 0 && period % 8 == 0 && slots % period == 0);
  return [=, &c, &j] {
    if (kept->drawn[c.id]) {
      for (int k = 0; k < c.cards; k++) move((c.id + k) % c.cards, false);
      findSlots<<<dim3(ceilDiv(slots, THREADS), 2), THREADS, 0, c.stream>>>(K, c.id * K.share);
      return c.barrier();
    }
    if (j.has("signs")) drawSigns<<<ceilDiv(period, 512 * THREADS), THREADS, 0, c.stream>>>(c.secrets(j["key"].text, j["signs"].num()), (u64 *)K.signs, period);
    else CUDA(cudaMemsetAsync(K.signs, 0, signBytes, c.stream));
    for (size_t done = period / 8; done < slots / 8; done *= 2)
      CUDA(cudaMemcpyAsync((u8 *)K.signs + done, K.signs, std::min(done, slots / 8 - done), cudaMemcpyDefault, c.stream));
    make(0);
    for (u64 attempt = 1; attempt < tries && refused(); attempt++) make(attempt);
    move(c.id, true), kept->drawn[c.id] = true;
    c.barrier();
  };
}

INSTRUCTION(transpose) {
  CheckMatrix K = c.attached<CheckMatrix>(j["matrix"]);
  Fe *zeta = c.at<Fe>(j["zeta"]), *out = c.at<Fe>(j["out"]), *constant = c.at<Fe>(j["constant"]);
  const u32 places = j["places"][0].num(), block = j["block"].num(), run = block / c.cards, shard = places / c.cards;
  REQUIRE(run > 0 && block % c.cards == 0 && places % block == 0 && places <= K.slots);
  u32 stride = 0;
  for (const Dealing &D : K.dealings) stride = std::max(stride, D.inputs());
  Fe *t = c.scratch<Fe>(DEALINGS * stride);
  std::vector<uint2 *> shares;
  for (int card = 0; card < c.cards; card++) shares.push_back(c.peer(K.slotsOf, card));

  return [=, &c, shares = c.constant(shares), last = program.names.at(j["matrix"].text)->lastUse == currentLine] {
    weighOffsets<<<1, 1024, 0, c.stream>>>(constant, K, zeta);
    if (shard == 0) return;
    weighFirstSums<<<dim3(ceilDiv(stride, THREADS), DEALINGS), THREADS, 0, c.stream>>>(t, stride, K, zeta);
    weighPlaces<<<ceilDiv(shard, THREADS), THREADS, 0, c.stream>>>(out, shard, K, c.id * run, run, block, shares, t, stride);
    if (last) c.barrier();  // the matrix may be freed next
  };
}
