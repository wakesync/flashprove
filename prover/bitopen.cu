// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// bitopen (spec/MACHINE.md, section 11).
//
// The code word is gone, so one read of the message makes the drawn positions' tiles again. The code is cut into at
// most 256 zones, and a coefficient's number reads (part, step, column), with a part as long as a zone and a step as a
// tile. Eight levels of the transform turn parts into zones. Each position then adds up its zone's steps, under X_step
// at its tile. One read serves two positions of every zone, so it is enough if a zone is two cells.
//
// The weights on the folded row are the transpose of the same.
#include <utility>

#include "binary.h"
#include "runtime.h"

namespace binary {
namespace {

constexpr int ZONES = 256, SLOTS = 2 * ZONES, LEVELS = 29;

struct Slot {
  u32 position = 0;
  int number = -1;  // of the draw
};

struct Job {
  Message message;
  Points points;
  u32 card, cards, zones, steps, columns, reads;  // columns: this card's of a step
  const Slot *slots;                              // on (read, slot)
  Pair *onStep;                                   // on (read, step, slot): the quotient of X_step x^128 by K's modulus
  u64 *onColumn;                                  // on (read, slot, column)
  u64 *tiles;                                     // on (draw, column, row)
  const Ext *etas;                                // on (read, slot)
  Ext *outside;                                   // the outside points' weights on parts, columns and steps
  u32 samples, pitch;
};

__global__ void __launch_bounds__(SLOTS) weighSlots(const Job job) {
  const u32 slot = blockIdx.y * SLOTS + threadIdx.x, position = job.slots[slot].position, i = blockIdx.x;
  const u64 upper = quotient(job.points.basis(i, position / TILE));
  if (i < job.steps) job.onStep[(blockIdx.y * job.steps + i) * SLOTS + threadIdx.x] = {upper, quotient(low(upper, X64))};
  if (i < job.columns) job.onColumn[slot * job.columns + i] = job.points.basis(i * job.cards + job.card, position);
}

struct Stage {
  Pair weights[SLOTS];
  u64 values[ZONES][16];
};

// A block takes one group of one column through some steps. With such a quotient as the factor a product takes two
// instructions, and gives the result's quotient.
__global__ void __launch_bounds__(256, 2) makeTiles(const Job job) {
  extern __shared__ Stage stages[];
  __shared__ Pair heap[ZONES];
  const u32 t = threadIdx.x, g = t / 16, r = t % 16, count = job.steps / gridDim.y, first = blockIdx.y * count;
  const u32 partBits = __ffs(job.steps * job.columns) - 1;
  auto columnAt = [&](u32 step) { return step * job.columns + blockIdx.x / GROUPS; };
  auto partsAt = [&](u32 step) { return (int(job.message.len - 1 - columnAt(step)) >> partBits) + 1; };
  auto fetch = [&](u32 step) {
    Stage &stage = stages[step % 2];
    const Pair *weights = job.onStep + (blockIdx.z * job.steps + step) * SLOTS + t;
    startCopy(stage.weights + t, weights), startCopy(stage.weights + t + 256, weights + 256);
    for (u32 part = t / 8, parts = partsAt(step); part < parts; part += 32) {
      const u32 column = (part << partBits) + columnAt(step);
      if (const u64 found = job.message.find(column / PAGE)) startCopy(&stage.values[part][t % 8 * 2], job.message.at(found, column % PAGE) + blockIdx.x % GROUPS * 8 + t % 8);
      else (Pair &)stage.values[part][t % 8 * 2] = {};
    }
  };
  fetch(first);
  heap[t] = job.points.heap(0, t);
  u64 sums[32] = {}, x[16];
#pragma unroll 1
  for (u32 step = first; step < first + count; step++) {
    Stage &stage = stages[step % 2];
    const int left = partsAt(step) - g;
    awaitCopies();
    if (step + 1 < first + count) fetch(step + 1);
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = 16 * i < left ? stage.values[16 * i + g][r] : 0;
    fourLevels<FROM_ZERO>(x, heap, 1);
#pragma unroll
    for (int i = 0; i < 16; i++) stage.values[16 * i + g][r] = x[i];
    __syncthreads();
    if (16 * g < job.zones) {
#pragma unroll
      for (int i = 0; i < 16; i++) x[i] = stage.values[16 * g + i][r];
      fourLevels(x, heap, 16 + g);
#pragma unroll
      for (int i = 0; i < 32; i++) {
        const Pair w = stage.weights[32 * g + i];
        sums[i] = low(x[i / 2], w.a, high(x[i / 2], w.b, sums[i]));
      }
    }
  }
#pragma unroll
  for (int i = 0; i < 32; i++)
    if (int q = __ldg(&job.slots[blockIdx.z * SLOTS + 32 * g + i].number); q >= 0) addAtomically(job.tiles[(q * gridDim.x + blockIdx.x) * 16 + r], quotient(sums[i]));
}

constexpr u32 FEW_PARTS = 48, FEW_ZONES = 128;

// The same for a code of low rate. A block takes half of a column, and each warp adds up the parts for its own 16 zones.
__global__ void __launch_bounds__(2 * FEW_ZONES, 2) makeFewTiles(const Job job) {
  __shared__ Pair heap[ZONES], onParts[FEW_ZONES / 16][4], weights[2][2 * FEW_ZONES], values[2][FEW_PARTS][16];
  const u32 t = threadIdx.x, g = t / 32, r = t % 32, count = job.steps / gridDim.y, first = blockIdx.y * count;
  const u32 partBits = __ffs(job.steps * job.columns) - 1, taken = __ballot_sync(~0u, job.slots[blockIdx.z * SLOTS + t].number >= 0);
  auto columnAt = [&](u32 step) { return step * job.columns + blockIdx.x / 2; };
  auto partsAt = [&](u32 step) { return (int(job.message.len - 1 - columnAt(step)) >> partBits) + 1; };
  auto fetch = [&](u32 step) {
    startCopy(weights[step % 2] + t, job.onStep + (blockIdx.z * job.steps + step) * SLOTS + t);
#pragma unroll 1
    for (u32 part = t / 16, parts = partsAt(step); part < parts; part += blockDim.x / 16) {
      const u32 column = (part << partBits) + columnAt(step);
      if (const u64 found = job.message.find(column / PAGE)) startCopy(values[step % 2][part] + t % 16, job.message.at(found, column % PAGE) + blockIdx.x % 2 * 16 + t % 16);
      else values[step % 2][part][t % 16] = {};
    }
  };
  fetch(first);
  for (u32 i = t; i < ZONES; i += blockDim.x) heap[i] = job.points.heap(0, i);
  if (r < 4) onParts[g][r] = factor(job.points.basis(r, g));
  u64 sums[32] = {}, x[16];
#pragma unroll 1
  for (u32 step = first; step < first + count; step++) {
    const u64 *own = (u64 *)values[step % 2] + r;
    const int parts = partsAt(step);
    awaitCopies();
    if (step + 1 < first + count) fetch(step + 1);
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = i < parts ? own[32 * i] : 0;
#pragma unroll
    for (int i = 16; i < FEW_PARTS; i++) {
      if (i % 2 == 0 && (i >= parts || !g)) break;
      x[i % 16] = timesPlus(i < parts ? own[32 * i] : 0, onParts[g][i / 16], x[i % 16]);
    }
    fourLevels(x, heap, 16 + g);
#pragma unroll
    for (int i = 0; i < 32; i++)
      if (const Pair w = weights[step % 2][32 * g + i]; taken >> i & 1) sums[i] = low(x[i / 2], w.a, high(x[i / 2], w.b, sums[i]));
  }
#pragma unroll
  for (int i = 0; i < 32; i++)
    if (int q = __ldg(&job.slots[blockIdx.z * SLOTS + 32 * g + i].number); q >= 0) addAtomically(job.tiles[(q * gridDim.x + blockIdx.x) * 32 + r], quotient(sums[i]));
}

__global__ void weighOutside(const Job job, u32 point, const Basis basis, Ext eta) {
  const u32 i = threadIdx.x, kind = blockIdx.x;
  job.outside[point * job.pitch + 256 * kind + i] = (kind ? Ext{1} : eta) * basis[kind == 0 ? i * job.steps * TILE : kind == 1 ? i * job.cards + job.card : (256 * (kind - 2) + i) * TILE];
}

// A block adds one of the two words of 16 columns' weights, at one step of all parts.
template <int MOST> __global__ void __launch_bounds__(256, MOST > 5 ? 2 : 3) addWeights(const Job job, u64 *weights) {
  __shared__ Stage stage;
  __shared__ Pair heap[ZONES];
  const u32 t = threadIdx.x, g = t / 16, r = t % 16, column = 16 * blockIdx.x + r, step = blockIdx.y, word = blockIdx.z;
  heap[t] = job.points.heap(0, t);
  u64 x[16] = {};
  for (u32 read = 0; read < job.reads; read++) {
    __syncthreads();
    for (u32 i = t; i < SLOTS; i += 256)
      stage.weights[i] = factor(times(job.etas[read * SLOTS + i].w[word], quotient(job.onStep[(read * job.steps + step) * SLOTS + i].a)));
    __syncthreads();
#pragma unroll
    for (int i = 0; i < 32; i++) x[i / 2] = timesPlus(job.onColumn[(read * SLOTS + 32 * g + i) * job.columns + column], stage.weights[32 * g + i], x[i / 2]);
  }
  fourLevels<TRANSPOSED>(x, heap, 16 + g);
#pragma unroll
  for (int i = 0; i < 16; i++) stage.values[16 * g + i][r] = x[i];
  __syncthreads();
#pragma unroll
  for (int i = 0; i < 16; i++) x[i] = stage.values[16 * i + g][r];
  fourLevels<TRANSPOSED>(x, heap, 1);

  u64 w[MOST][WORDS] = {};
#pragma unroll
  for (int s = 0; s < MOST; s++)
    if (s < job.samples) {
      const Ext z = job.outside[s * job.pitch + 256 + column] * job.outside[s * job.pitch + 512 + step], y = timesY(z);
      w[s][0] = word ? z.w[1] : z.w[0], w[s][1] = word ? y.w[1] : y.w[0];
    }
#pragma unroll
  for (int i = 0; i < 16; i++)
    if (u32 part = 16 * i + g, at = (part * job.steps + step) * job.columns + column; at < job.message.len) {
      Sum sum{x[i]};
#pragma unroll
      for (int s = 0; s < MOST; s++)
        if (s < job.samples) {
          const u64 *onPart = job.outside[s * job.pitch + part].w;
          sum.add(__ldg(onPart), w[s][0]).add(__ldg(onPart + 1), w[s][1]);
        }
      addAtomically(weights[word * job.message.len + at], sum.value());
    }
}

struct Draw {
  u32 position;
  int siblings[LEVELS];  // where each goes in the proof, or -1
  Ext eta;
};

using Column = u64[ROWS];

struct Writing {
  Peers<u64> tiles, phi;
  i64 phiStride;  // 0 without --check
  const Draw *draws;
  Column *shown;
  u64 (*siblings)[4];  // The proof is only aligned to words.
  Ext ofAnswers;
  std::array<Ext, ROWS> mix;
};

// A block finishes one position's tile and writes its bytes.
__global__ void __launch_bounds__(TILE) writeOpening(const Job job, const Nodes nodes, const Writing to) {
  __shared__ Tile tile;
  __shared__ u64 column[ROWS];
  const u32 t = threadIdx.x, q = blockIdx.x * job.cards + job.card;
  const Draw &draw = to.draws[blockIdx.x];
  const u32 position = draw.position, own = position % TILE;
  tile.heap[t] = job.points.heap(position / TILE, t);
  Blake hash;
#pragma unroll 1
  for (int group = 0; group < GROUPS; group++) {
    const u64 *from = to.tiles.p[t / 16 % job.cards] + (q * job.columns + t / 16 / job.cards) * ROWS + 16 * group + t % 16;
    u64 x[16];
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = from[job.columns / 16 * ROWS * i];
    tile.transform(x);
    if (t / 16 == own / 16) column[16 * group + t % 16] = tile.values[own][t % 16];
    hash = absorbed(tile.values[t], hash, group, group == GROUPS - 1);
  }

  Digest *heap = (Digest *)tile.values;
  __syncthreads();
  heap[TILE + t] = hash.digest();
  __syncthreads();
#pragma unroll 1
  for (u32 width = TILE / 4; width; width /= 2) {
    if (u32 i = width + t; t < width) heap[i] = width == TILE / 4 ? absorbed(heap + 4 * i).digest() : hashNode(heap[2 * i], heap[2 * i + 1]);
    __syncthreads();
  }
  if (t < ROWS) to.shown[q][t] = column[t];
  if (t < 12) to.siblings[3 * q + t / 4][t % 4] = heap[TILE + own - own % 4 + t / 4 + (t / 4 >= own % 4)].w[t % 4];
  if (u32 l = t / 4; l < LEVELS && draw.siblings[l] >= 0)
    to.siblings[draw.siblings[l]][t % 4] = l < 8 ? heap[TILE + own >> l ^ 1].w[t % 4] : nodes.at(l, position >> l ^ 1).w[t % 4];

  const Ext part = draw.eta * (to.mix[t % 32] * Ext{column[t % 32]} + to.mix[t % 32 + 32] * Ext{column[t % 32 + 32]}) + (q || t ? Ext{} : to.ofAnswers);
  for (int h = 0; h < WORDS; h++) {
    const u64 total = warpTotal(part.w[h]);
    if (to.phiStride && t < job.cards) atomicXor_system((unsigned long long *)to.phi.p[t] + h * to.phiStride, total);
  }
}

std::vector<Draw> drawPositions(Stream strings, u32 t, u32 n, u32 cell) {
  std::vector<Draw> draws(t);
  std::map<u32, u32> swapped;
  auto entry = [&](u32 i) -> u32 & { return swapped.try_emplace(i, i).first->second; };
  for (u32 q = 0; q < t; q++) {
    const u32 v = strings.below(q, n - q * cell);
    draws[q].position = cell * std::exchange(entry(q + v / cell), entry(q)) + v % cell;
  }
  return draws;
}

// A node's sibling is written by the first draw below the node, after all draws' three other leaves. Returns the number of digests.
int placeSiblings(std::vector<Draw> &draws, u32 n) {
  int count = 3 * draws.size();
  std::vector<Draw *> listed;  // those first draws, by position
  for (Draw &draw : draws) listed.push_back(&draw), std::ranges::fill(draw.siblings, -1);
  std::ranges::sort(listed, {}, &Draw::position);
  for (int level = 2; level < LEVELS; level++) {
    size_t parents = 0;
    for (size_t i = 0; i < listed.size(); i++) {
      Draw *first = listed[i];
      const u32 sibling = first->position >> level ^ 1;
      if (i + 1 < listed.size() && listed[i + 1]->position >> level == sibling) first = std::min(first, listed[++i]);
      else if (sibling << level < n) first->siblings[level] = 0;
      listed[parents++] = first;
    }
    listed.resize(parents);
    for (Draw &draw : draws)
      if (!draw.siblings[level]) draw.siblings[level] = count++;
  }
  return count;
}

u32 zoneOf(u32 n, u32 cell) { return std::max<u32>(TILE, 1 << ceilLog2(ceilDiv(n, n / cell <= ZONES ? ZONES / 2 : ZONES))); }

std::vector<Slot> dealSlots(const std::vector<Draw> &draws, u32 zone) {
  std::vector<Slot> slots;
  for (int q = 0, filled[ZONES] = {}; q < draws.size(); q++) {
    const u32 in = draws[q].position / zone, k = filled[in]++;
    slots.resize(std::max<size_t>(slots.size(), (k / 2 + 1) * SLOTS));
    slots[k / 2 * SLOTS + 2 * in + k % 2] = {draws[q].position, q};
  }
  return slots;
}

}  // namespace

INSTRUCTION(bitopen) {
  const auto [message, lay] = prepareMessage(c, j);
  const Root &root = c.attached<Root>(j["tree"]);
  const u32 n = root.nodes.n, t = j["t"].num(), cell = j["cell"].num(), cards = c.cards;
  const Exts weights = extsAt(c, j["weights"]), phi = phiOf(c, j);
  REQUIRE(n == j["n"].num() && cell >= 4 && !(cell & cell - 1) && n % cell == 0 && t > 0 && t <= n / cell && t < 1 << 15);
  REQUIRE(cards * j["tails"].num() >= t + 4 && weights.n == message.len);
  const u32 zone = zoneOf(n, cell), steps = zone / TILE, columns = TILE / cards;
  const i64 mostSlots = ceilDiv(std::clamp(zone / cell, 1u, t), 2) * SLOTS;
  Slot *slotList = c.scratch<Slot>(mostSlots);
  Ext *etaList = c.scratch<Ext>(mostSlots);
  Draw *drawList = c.scratch<Draw>(ceilDiv(t, cards));
  Job job{message, pointsOf(c), (u32)c.id, cards, (u32)ceilDiv(n, zone), steps, columns, 0, slotList, c.scratch<Pair>(mostSlots * steps),
          c.scratch<u64>(mostSlots * columns), c.scratch<u64>(t * columns * ROWS), etaList, c.scratch<Ext>(MOST_POINTS * (512 + roundUp(steps, 256))), 0, u32(512 + roundUp(steps, 256))};
  CUDA(cudaFuncSetAttribute(makeTiles, cudaFuncAttributeMaxDynamicSharedMemorySize, 2 * sizeof(Stage)));

  return [=, &c, &root, lay = lay, first = j["first"].num(), work = j["work"].num()]() mutable {
    lay();
    CUDA(cudaMemsetAsync(job.tiles, 0, sizeof(u64) * t * columns * ROWS, c.stream));
    std::vector<Draw> draws = drawPositions(c.coins(first), t, n, cell), own;
    const std::vector<Slot> slots = dealSlots(draws, zone);
    job.reads = slots.size() / SLOTS;
    c.upload(slotList, slots);
    weighSlots<<<dim3(std::max(steps, columns), job.reads), SLOTS, 0, c.stream>>>(job);
    if (job.zones <= FEW_ZONES && job.message.len <= FEW_PARTS * steps * columns)
      makeFewTiles<<<dim3(2 * columns, std::min(steps, 8 * cards), job.reads), 2 * roundUp(job.zones, 16), 0, c.stream>>>(job);
    else
      makeTiles<<<dim3(columns * GROUPS, std::min(steps, cards), job.reads), 256, 2 * sizeof(Stage), c.stream>>>(job);

    Column *shown = (Column *)c.reserve(t * sizeof(Column) + placeSiblings(draws, n) * sizeof(Digest));
    c.work(work);
    const Stream strings = c.coins();
    std::vector<Ext> etas;
    for (Slot slot : slots) etas.push_back(slot.number < 0 ? Ext{} : draws[slot.number].eta = coinOf(strings.string(slot.number)));
    job.samples = root.z.size();
    REQUIRE((size_t)shown % 8 == 0);
    Writing writing{c.peers(job.tiles), c.peers(phi.p), phi.n, drawList, shown, (u64(*)[4])(shown + t), {}, root.mix};
    for (u32 i = 0; i < job.samples * ROWS; i++) writing.ofAnswers += coinOf(strings.string(t + i / ROWS)) * root.mix[i % ROWS] * root.answers[i];
    for (u32 q = c.id; q < t; q += cards) own.push_back(draws[q]);

    c.upload(etaList, etas), c.upload(drawList, own);
    for (u32 s = 0; s < job.samples; s++) weighOutside<<<2 + ceilDiv(steps, 256), 256, 0, c.stream>>>(job, s, Basis(root.z[s]), coinOf(strings.string(t + s)));
    (job.samples > 5 ? addWeights<MOST_POINTS> : addWeights<5>)<<<dim3(columns / 16, steps, WORDS), 256, 0, c.stream>>>(job, weights.p);
    c.barrier();
    if (own.size()) writeOpening<<<own.size(), TILE, 0, c.stream>>>(job, root.nodes, writing);
    c.barrier();
  };
}

}  // namespace binary
