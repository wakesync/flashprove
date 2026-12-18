// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions commit and open (spec/MACHINE.md, section 5). commit encodes rows, hashes the columns and sends root and answers.
// open sends the drawn columns and their paths.
#include "care.h"
#include "commit.h"

#include <cuda_pipeline.h>

#include <bit>
#include <filesystem>
#include <unordered_map>

#include "ntt.h"

namespace {

// ---- The tree

using Half = ulonglong2;

struct Salts {
  Secrets stream;
  u64 tree;  // its number, or 0 if there are no salts
};

// In a step.
Salts saltsOf(const Card &c, const Json &j) {
  if (!j.has("salt")) return {};
  if (!j.has("stack")) return {c.secrets("proof", j["salt"].num()), 3};
  const bool master = j["stack"].text.starts_with("master/"), copy = !master && std::filesystem::exists(folderOf(c, j["stack"].str()) + "master");
  return {c.secrets((master ? "master" : "weights") + std::string(j["stack"].text.ends_with("safeguard"), '2'), j["salt"].num()), 1u + copy};
}

// What the hash reads after a leaf's values.
template <bool SALTED> struct Ending {
  static constexpr u32 BYTES = SALTED ? 39 : 0;
  Digest salt{};
  u64 rest = 0;

  __device__ Ending(const Salts &salts, u64 position) {
    if constexpr (SALTED) {
      salt = salts.stream.block(position).digest(), rest = (u32)position | salts.tree << 32 | (u64)TAG_LEAF << 48;
    }
  }
  // Adds it to a block that has so many of the values, which may be none or fewer.
  __device__ void addTo(u64 *m, int values) const {
#pragma unroll
    for (int k = 0; k < 8 && SALTED; k++) {
      if (k == values) m[2 * k] = salt.w[0], m[2 * k + 1] = salt.w[1];
      if (k == values + 1) m[2 * k] = salt.w[2], m[2 * k + 1] = salt.w[3];
      if (k == values + 2) m[2 * k] = rest;
    }
  }
};

// A card hashes a run of leaves, and reads their values from all cards.
struct Leaves {
  const Fe *const *runs;  // by card, with "stride" entries from one row to the next
  i64 stride, first, count;
  int cardBits;
  u32 begin, end;  // the values of a leaf that this launch takes
  Half *state;     // between launches, [k][leaf]: the chaining value and then the values of an unfinished block
  Digest *out;     // only in the last launch
  Salts salts;
};

constexpr int stateHalves(int cards) { return cards == 8 ? 4 : 11; }

template <bool SALTED> __global__ void __launch_bounds__(128) leafKernel(const Leaves w) {
  const i64 i = blockIdx.x * 128l + threadIdx.x;
  if (i >= w.count) return;
  const Ending<SALTED> ending(w.salts, w.first + i);
  const u32 bytes = 16 * w.end + ending.BYTES;
  auto state = [&](int k) -> Half & { return w.state[k * w.count + i]; };
  Blake hash;
  if (w.begin)
    for (int k = 0; k < 4; k++) hash.h[2 * k] = state(k).x, hash.h[2 * k + 1] = state(k).y;
#pragma unroll 1
  for (u32 at = w.begin / 8 * 8; 16 * at < bytes; at += 8) {
    u64 m[16];
#pragma unroll
    for (u32 k = 0, e = at; k < 8; k++, e++) {
      Half x = {0, 0};
      if (e < w.begin) x = state(4 + k);
      else if (e < w.end) x = __ldcg((const Half *)w.runs[k & ((1 << w.cardBits) - 1)] + ((e - w.begin) >> w.cardBits) * w.stride + i);
      m[2 * k] = x.x, m[2 * k + 1] = x.y;
    }
    ending.addTo(m, int(w.end - at));
    if (w.out || at + 8 <= w.end) {
      hash.block(m, min(16 * at + 128, bytes), w.out && 16 * at + 128 >= bytes);
    } else {
#pragma unroll
      for (int k = 0; k < 7; k++)
        if (at + k < w.end) state(4 + k) = {m[2 * k], m[2 * k + 1]};
    }
  }
  if (w.out) {
    w.out[i] = hash.digest();
  } else {
    for (int k = 0; k < 4; k++) state(k) = {hash.h[2 * k], hash.h[2 * k + 1]};
  }
}

// A woven row's values at the C points over one of the cards' points are a transform of the C cards' values there.
// A launch hashes one block of each leaf, which holds eight rows.
struct Weave {
  Peers<const Fe> code;  // each card's values of the first of these rows, with "stride" entries to the next
  const Fe *powers;      // [k][i][c] = 2^128 x^c, for the x of position i 2^(11 k)
  i64 stride;
  u32 first, count, run;  // This card's points come in runs, of a power of two, with the other cards' between them.
  int row, rows;
  Half *state;   // the chaining values between launches, on (k, leaf)
  Digest *tops;  // the node over each point's leaves
  // An opening gives positions in place of "first". It also wants the values there, on (row, position), and the
  // nodes below the tops, which then begin at this node of a heap.
  const u32 *pos;
  Fe *values;
  i64 firstTop;
  Salts salts;
};

constexpr int WEAVERS = 256;  // threads of a block, each with one leaf at a time

struct WeaveRoom {
  Fe values[8][WEAVERS], powers[WEAVERS], upper[WEAVERS];  // on (card or leaf, point)
  Half nodes[2][2 * WEAVERS];                              // digests' halves, on (node of a heap, point)
};

// With so few registers, a block leaves room on its multiprocessor for two blocks of the transform.
template <int C, bool SALTED> __global__ void __maxnreg__(96) weaveKernel(const Weave w) {
  using namespace ntt;
  constexpr u32 POINTS = WEAVERS / C;
  extern __shared__ WeaveRoom rooms[];
  WeaveRoom &room = rooms[0];
  const u32 me = threadIdx.x, point = me % POINTS, part = me / POINTS, steps = ceilDiv(w.count, POINTS);
  const u32 start = (u64)steps * blockIdx.x / gridDim.x * POINTS, end = min(u32(steps * (blockIdx.x + 1ul) / gridDim.x * POINTS), w.count);
  const int rows = w.rows - w.row, bytes = 16 * w.rows + Ending<SALTED>::BYTES;
  const bool last = 16 * w.row + 128 >= bytes;

  auto offset = [&](u32 i) { return i + (i & -w.run) * (C - 1); };
  auto fetch = [&](u32 first) {
    for (int k = 0; k < min(rows, 8) && first + point < end; k++) __pipeline_memcpy_async(&room.values[k][me], w.code.p[part] + k * w.stride + offset(first) + point, 16);
    __pipeline_commit();
  };
  auto times = [](Fe a, Fe b) {
    Long x = montgomery(a, b);
    return narrow(wide(x.low) - (WRAP & x.top));
  };
  auto put = [&](u32 node, u32 i, const Digest &d) {
    room.nodes[0][node * POINTS + point] = {d.w[0], d.w[1]}, room.nodes[1][node * POINTS + point] = {d.w[2], d.w[3]};
    if (i < end && (w.pos || node == 1)) w.tops[((w.firstTop + i - 1) << (31 - __clz(node))) + node] = d;
  };
  auto get = [&](u32 node) {
    const Half a = room.nodes[0][node * POINTS + point], b = room.nodes[1][node * POINTS + point];
    return Digest{a.x, a.y, b.x, b.y};
  };
  // All levels over the leaves move on at once, each a step behind the one below.
  auto climb = [&](u32 first) {
    __syncthreads();
    const Digest left = get(2 * part), right = get(2 * part + 1);
    __syncthreads();
    first -= (__clz(part) - __clz(C) - 1) * POINTS;
    if (part && first - start < end - start) put(part, first + point, hashNode(left, right));
  };

  fetch(start);
#pragma unroll 1
  for (u32 first = start; first < end + (last ? C / 4 * POINTS : 0); first += POINTS) {
    if (first < end) {
      const u32 i = min(first + point, end - 1), position = w.pos ? w.pos[i] / C * C : (w.first + offset(i)) * C;
      auto factor = [&](int k) { return w.powers[8 * (2048 * k + (position >> 11 * k & 2047)) + part]; };
      auto state = [&](int k) -> Half & { return w.state[4l * C * first + k * WEAVERS + me]; };
      if (w.row && me < WEAVERS / 2) asm volatile("prefetch.global.L2 [%0];" ::"l"(&state(0) + 7 * me));
      if (first == start || w.pos || first * C % 2048 == 0) room.upper[me] = times(factor(1), factor(2));
      if (part) room.powers[me] = times(factor(0), room.upper[me]);
      __pipeline_wait_prior(0);
      __syncthreads();
#pragma unroll 1
      for (int k = part; k < 8; k += C) {
        auto value = [&](int c) -> Fe & { return room.values[k][c * POINTS + point]; };
        Long x[C] = {};
        if (k < rows) {
#pragma unroll
          for (int c = 0; c < C; c++) x[c] = c ? montgomery(value(c), room.powers[c * POINTS + point]) : Long{value(0), 0};
          if constexpr (C > 1) {
            shortTransform<C>(x);
          }
        }
        shorten<C>(x, value);
      }
      Blake hash;
      if (w.row)
        for (int k = 0; k < 4; k++) hash.h[2 * k] = state(k).x, hash.h[2 * k + 1] = state(k).y;
      __syncthreads();
      u32 highest = 0;
#pragma unroll
      for (int k = 0; k < 8; k++) highest = max(highest, u32(room.values[k][me].hi >> 32));
      if (highest == ~0u || w.pos) [[unlikely]] {
#pragma unroll 1
        for (int k = 0; k < 8; k++) {
          const Fe x = room.values[k][me] = canonical(room.values[k][me]);
          if (w.pos && w.pos[i] == position + part && k < rows && first + point < end) w.values[(w.row + k) * w.count + i] = x;
        }
      }
      u64 m[16];
#pragma unroll
      for (int k = 0; k < 8; k++) m[2 * k] = room.values[k][me].lo, m[2 * k + 1] = room.values[k][me].hi;
      __syncthreads();
      fetch(first + POINTS);
      Ending<SALTED>(w.salts, position + part).addTo(m, rows);
      hash.block(m, min(16 * w.row + 128, bytes), last);
      if (last) {
        put(C + part, first + point, hash.digest());
      } else {
        for (int k = 0; k < 4; k++) state(k) = {hash.h[2 * k], hash.h[2 * k + 1]};
      }
    }
    if (last && C > 1) climb(first);
  }
}

__global__ void weavePowersKernel(Fe *powers, Fe root) {
  u32 i = blockIdx.x * blockDim.x + threadIdx.x;
  powers[i] = Fe{WRAP} * power(root, (u64)__brev(i / 8 % 2048 << 11 * (i / 8 / 2048)) * (i % 8));
}

template <bool SALTED> auto weaveKernelFor(int cards) {
  return std::array{weaveKernel<1, SALTED>, weaveKernel<2, SALTED>, weaveKernel<4, SALTED>, weaveKernel<8, SALTED>}[ceilLog2(cards)];
}

struct Loom {
  Fe *powers = nullptr;
  cudaStream_t beside;  // for the transform, with a lower priority than the hash
  cudaEvent_t event;

  void follow(cudaStream_t stream, cudaStream_t leader) const { CUDA(cudaEventRecord(event, leader)), CUDA(cudaStreamWaitEvent(stream, event)); }
};

// Called while loading.
Weave prepareWeave(Card &c, const Json &j, int rows, i64 stride, u32 count) {
  Loom &loom = c.state<Loom>();
  if (!loom.powers) {
    CUDA(cudaMalloc(&loom.powers, 3 * 2048 * 8 * sizeof(Fe)));
    weavePowersKernel<<<3 * 2048 * 8 / 256, 256, 0, c.stream>>>(loom.powers, rootOfUnity(1ul << 32));
    CUDA(cudaStreamCreateWithFlags(&loom.beside, cudaStreamNonBlocking));
    CUDA(cudaEventCreateWithFlags(&loom.event, cudaEventDisableTiming));
    for (auto kernel : {weaveKernelFor<false>(c.cards), weaveKernelFor<true>(c.cards)}) {
      CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(WeaveRoom)));
      CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributePreferredSharedMemoryCarveout, cudaSharedmemCarveoutMaxShared));
    }
  }
  Half *state = c.scratch<Half>(rows > 8 || j.has("salt") ? 4 * roundUp((i64)count * c.cards, WEAVERS) : 0);
  return {.powers = loom.powers, .stride = stride, .count = count, .rows = rows, .state = state};
}

// Hashes the rows from this one on, which lie in "code" on every card: eight of them, or the last with their salt.
void weave(Card &c, Weave w, int row, const Fe *code, int blocks) {
  const int end = row + 8 < w.rows ? row + 8 : w.rows + ceilDiv(w.salts.tree ? Ending<true>::BYTES : 0, 16);
  auto kernel = w.salts.tree && end > w.rows ? weaveKernelFor<true>(c.cards) : weaveKernelFor<false>(c.cards);
  blocks = std::min<i64>(blocks, ceilDiv((i64)w.count * c.cards, WEAVERS)), w.code = c.peers(code);
  for (w.row = row; w.row < end; w.row += 8) kernel<<<blocks, WEAVERS, sizeof(WeaveRoom), c.stream>>>(w);
}

__global__ void __launch_bounds__(128) levelKernel(Digest *parents, const Digest *children) {
  i64 i = blockIdx.x * 128l + threadIdx.x;
  parents[i] = hashNode(children[2 * i], children[2 * i + 1]);
}

#include "../third_party/blake2/lanes.cuh"

constexpr int CROWN_LEVELS = 7, CROWN_WIDTH = 1 << 14;

// From a level of "width" nodes, each block climbs CROWN_LEVELS levels or up to the root, which it mails.
__global__ void __launch_bounds__(2 << CROWN_LEVELS) crownKernel(Digest *nodes, int width, Mail mail) {
  __shared__ u64 messages[1 << CROWN_LEVELS][17];  // the block's subtree as a heap; one word more for the banks' sake
  int lane = threadIdx.x % 4, i = threadIdx.x / 4, count = width / gridDim.x;
  for (int k = threadIdx.x; k < 16 << CROWN_LEVELS; k += blockDim.x) messages[k / 16][k % 16] = 0;
  __syncthreads();
  for (int k = i; k < count; k += blockDim.x / 4)
    messages[(count + k) / 2][(count + k) % 2 * 4 + lane] = nodes[width + blockIdx.x * count + k].w[lane];
  __syncthreads();
#pragma unroll 1
  for (width /= 2, count /= 2; count; width /= 2, count /= 2) {
    if (threadIdx.x / 32 * 8 < count) {
      u64 word = hashNodeInFourLanes(messages[count + (i & (count - 1))], lane);
      if (i < count) messages[(count + i) / 2][(count + i) % 2 * 4 + lane] = nodes[width + blockIdx.x * count + i].w[lane] = word;
    }
    __syncthreads();
  }
  if (gridDim.x == 1 && threadIdx.x == 0) {
    mail.data[0] = {messages[0][4], messages[0][5]}, mail.data[1] = {messages[0][6], messages[0][7]};
    mail.post();
  }
}

// ---- The rows' values at up to three points a launch

struct Squares {
  Fe of[3][32];  // z^1, z^2, z^4, ...
};

// A block takes 256 x depth coefficients of one row. Thread i sums the four from 4 i on, those from 4 i + 1024 on, ...
// with the same powers as all others, and multiplies by z^(4 i) at the end.
template <int P> __global__ void __launch_bounds__(256, P < 3 ? 3 : 2) evaluateKernel(const Row *rows, u32 chunks, int depth, Squares z, Fe *partial) {
  __shared__ Fe small[P][4][16], stride[P][256], start[P];  // small[point][k][i] = z^(4 i 16^k)
  Row row = rows[blockIdx.x / chunks];
  i64 first = blockIdx.x % chunks * 256l * depth;
  int i = threadIdx.x, lane = i % 32;
  if (first >= row.size()) {
    if (i < P) partial[P * blockIdx.x + i] = {};
    return;
  }
  if (i < 64 * P) {
    Fe x{1};
#pragma unroll 1
    for (int bit = 0; bit < 4; bit++) x *= i >> bit & 1 ? z.of[i / 64][i / 16 % 4 * 4 + bit + 2] : Fe{1};
    small[i / 64][i / 16 % 4][i % 16] = x;
  }
  if (i < 32 * P) {
    Fe x = first >> lane & 1 ? z.of[i / 32][lane] : Fe{1};
#pragma unroll 1
    for (int mask = 16; mask; mask /= 2) x *= shuffleXor(x, mask);
    if (lane == 0) start[i / 32] = x;
  }
  __syncthreads();
  if (i < depth)
    for (int p = 0; p < P; p++)
      stride[p][i] = small[p][2][i / 4 % 16] * small[p][3][i / 64] * ((i & 1 ? z.of[p][0] : Fe{1}) * (i & 2 ? z.of[p][1] : Fe{1}));
  __syncthreads();

  Acc sums[P];
  u32 size = row.size();
#pragma unroll 1
  for (u32 k = 0, at = first + 4 * i; k < depth && at < size; k += 4, at += 1024) {
    Fe x[4];
    row.quad(at, x);
#pragma unroll
    for (int u = 0; u < 4 * P; u++) sums[u % P].add(x[u / P], stride[u % P][k + u / P]);
  }
#pragma unroll
  for (int p = 0; p < P; p++) {
    Fe total = blockSum(sums[p].value() * (small[p][0][i % 16] * small[p][1][i / 16]));
    if (i == 0) partial[P * blockIdx.x + p] = total * start[p];
  }
}

// One block for each answer of this launch's points. A row has "all" answers.
__global__ void totalKernel(const Fe *partial, i64 chunks, Fe *answers, int points, int all) {
  Fe sum{};
  for (i64 k = threadIdx.x; k < chunks; k += blockDim.x) sum += partial[points * (blockIdx.x / points * chunks + k) + blockIdx.x % points];
  sum = blockSum(sum);
  if (threadIdx.x == 0) answers[blockIdx.x / points * all + blockIdx.x % points] = sum;
}

// ---- Opening

// Short lists go as a kernel's argument.
struct List {
  static constexpr int CAPACITY = 1000;
  u32 size = 0, at[CAPACITY];
};

// A block for each position. Without code it only sets pos.
__global__ void valuesKernel(List positions, const Fe *code, u32 rows, i64 n, int finer, i64 t, u32 *pos, Fe *out) {
  u32 q = blockIdx.x, position = positions.at[q];
  if (threadIdx.x == 0) pos[q] = position;
  for (u32 row = threadIdx.x; code && row < rows; row += blockDim.x) out[row * t + q] = code[row * n + (position >> finer)];
}

// The list has pairs of a node and its place in the proof, which is aligned only to words.
__global__ void siblingsKernel(List pairs, const Digest *nodes, u64 *proof) {
  u32 i = (blockIdx.x * blockDim.x + threadIdx.x) / 4 * 2, word = threadIdx.x % 4;
  if (i < pairs.size) proof[4 * pairs.at[i + 1] + word] = nodes[pairs.at[i]].w[word];
}

// A block for each position.
__global__ void moveKernel(List slots, u64 *proof, u32 leafWords, u32 sets, Fe *values, u32 rows, i64 rowStride, i64 pointStride, bool back) {
  for (u32 i = threadIdx.x; i < 2 * rows; i += blockDim.x) {
    u64 &there = proof[(u64)slots.at[blockIdx.x] * leafWords + i / 2 * 2 * sets + i % 2];
    u64 &here = ((u64 *)(values + i / 2 * rowStride + blockIdx.x * pointStride))[i % 2];
    back ? here = there : there = here;
  }
}

}  // namespace

std::vector<Row> parseRows(Card &c, const Json &j) {
  std::vector<Row> rows;
  i64 tails = j["tails"].num();
  const Fe *tail = tails ? c.at<Fe>(j["tail"]) : nullptr;
  auto holds = [&](const View &v, i64 first, i64 n) { return first += v.o + v.c * c.id, !n || v.b->units || (first >= 0 && first + n <= v.b->n); };
  for (const Json &part : j["parts"])
    for (i64 i = 0; i < part["rows"].num(); i++, tail += tails) {
      Row &row = rows.emplace_back(Row{tail, nullptr, tails, part["len"].num(), 0, 0});
      REQUIRE(row.size() <= j["n"].num() / (j["woven"].flag() ? c.cards : 1));
      View v = c.view(part);
      REQUIRE(v.b->kind == Buffer::Field || v.b->kind == Buffer::Int);
      REQUIRE(holds(v, i * part["stride"].num(), row.len));
      row.entries = (char *)v.p + i * part["stride"].num() * v.b->entryBytes();
      if (v.b->kind == Buffer::Int) row.digitStride = v.b->n, row.digits = v.b->digits, row.bf16 = v.b->bf16;
    }
  REQUIRE(!tails || holds(c.view(j["tail"]), 0, rows.size() * tails));
  return rows;
}

Tree::Tree(const Card &c, const Json &j) : woven(j["woven"].flag()), finer(woven ? ceilLog2(c.cards) : 0) {
  n = cosetSize(j) >> finer, owners = std::min<i64>(c.cards, n);
  REQUIRE(!(woven && j.has("keep")));
  bool drop = j["drop"].flag();
  i64 block = drop || j.has("keep") ? std::min(n, j["block"].num(drop ? 1 << 24 : 1 << 27)) : n;
  REQUIRE(n > 0 && (n & (n - 1)) == 0 && n <= 1l << 32 && (block == n || block >= 1 << 18) && block <= 1 << 30 && n % block == 0);
  blocks = n / block;
  if (j.has("keep")) dropped = blocks > 1 || n > 1 << 26 ? DROPPED_LEVELS : 0;
  top.resize(2 * MAX_CARDS * blocks);
}

// The step (together) encodes each block, a few rows at a time, and sets this card's share of the lowest level that is kept.
static Step prepareLeaves(Card &c, const Json &j, const std::vector<Row> &rows, const Tree &tree) {
  const i64 n = tree.n / tree.blocks, share = ceilDiv(n, c.cards), own = c.id * share % n, halves = stateHalves(c.cards) * share;
  const int count = rows.size(), few = tree.code ? count : std::min(count, 4), start = j["start"].num(), total = j["total"].num(count);
  Fe *code = tree.code ? tree.code : c.scratch<Fe>(few * n);
  Half *unfinished = (Half *)tree.unfinished, *state = unfinished || few == count ? unfinished : c.scratch<Half>(halves);
  Digest *lowest = tree.dropped ? c.scratch<Digest>(2 * share) : nullptr;
  const Leaves job{c.constant(c.peers<const Fe>(code + own).p, MAX_CARDS), n, j["coset"].num() * tree.n + own, share, ceilLog2(c.cards)};
  const bool twisted = j.has("cosets") || (j.has("keep") && rows[0].bf16.is);  // also for limbs
  const Encode encode = twisted ? prepareOnCoset(c, rows, n, tree.n, j["coset"].num(), code, few) : prepareEncode(c, rows, n, tree.n);

  return [=, &c, &j, &tree] {
    for (int block = 0; block < tree.blocks; block++) {
      auto level = [&](int k) { return k < tree.dropped ? lowest + (share >> k) : tree.nodes + (tree.blocks + block) * (share >> k); };
      Leaves w = job;
      w.first += block * n, w.salts = saltsOf(c, j), w.state = state + (unfinished ? block * halves : 0);
      w.salts.tree += 256 * (w.first >> 32);
      for (int first = 0, end; first < count; first = end) {
        encode(block, first, end = std::min(first + few, count), code, c.stream);
        w.begin = (start + first) * c.cards, w.end = (start + end) * c.cards, w.out = start + end == total ? level(0) : nullptr;
        c.barrier();
        (w.out && w.salts.tree ? leafKernel<true> : leafKernel<false>)<<<ceilDiv(share, 128), 128, 0, c.stream>>>(w);
        c.barrier();
      }
      if (start + count < total) continue;
      if (unfinished) CUDA(cudaMemcpyAsync((Digest *)unfinished + block * share, level(0), share * sizeof(Digest), cudaMemcpyDefault, c.stream));
      for (int k = 1; k <= tree.dropped; k++) levelKernel<<<(share >> k) / 128, 128, 0, c.stream>>>(level(k), level(k - 1));
    }
  };
}

// Woven rows go in turns of eight, and each turn crosses between the cards and is hashed while the next is encoded.
// A turn's n positions may hold several of the tree's blocks.
static Step prepareWovenLeaves(Card &c, const Json &j, const std::vector<Row> &rows, const Tree &tree) {
  REQUIRE(rows.size());
  Fe *kept = tree.code;
  const i64 n = kept ? tree.n : std::min(tree.n, j["block"].num(1 << 24)), share = tree.share() / tree.blocks, own = c.id % tree.owners * share;
  const int count = rows.size(), each = ceilDiv(count, 8), turns = each * (tree.n / n), few = std::min(count, 8);
  Fe *rooms = kept ? nullptr : c.scratch<Fe>(std::min(turns, 2) * few * n);
  const Weave job = prepareWeave(c, j, count, n, n / tree.owners);

  return [=, &c, &j, &tree, &loom = c.state<Loom>(), encode = prepareEncode(c, rows, n, tree.n)] {
    auto code = [&](int turn) { return kept ? kept + 8 * turn * n : rooms + turn % 2 * few * n; };
    auto fill = [&](int turn, cudaStream_t stream) { encode(turn / each, turn % each * 8, std::min(turn % each * 8 + 8, count), code(turn), stream); };
    Weave w = job;
    w.run = share, w.salts = saltsOf(c, j);
    fill(0, c.stream), c.barrier();
    for (int turn = 0; turn < turns; turn++) {
      const i64 first = turn / each * n;
      const bool more = turn + 1 < turns;
      w.first = first + own, w.count = n / tree.owners, w.tops = tree.nodes + (tree.n + first) / tree.owners;
      if (more) loom.follow(loom.beside, c.stream);
      weave(c, w, turn % each * 8, code(turn) + own, more ? c.sms : 2 * c.sms);
      if (more) fill(turn + 1, loom.beside), loom.follow(c.stream, loom.beside);
      c.barrier();
    }
  };
}

Step prepareTree(Card &c, const Json &j, const std::vector<Row> &rows, Tree &tree) {
  const Step makeLeaves = (tree.woven ? prepareWovenLeaves : prepareLeaves)(c, j, rows, tree);
  if (j["start"].num() + std::ssize(rows) < j["total"].num()) return makeLeaves;

  return [=, &c, &tree] {
    makeLeaves();
    i64 width = tree.share() >> tree.dropped;
    for (; width > CROWN_WIDTH; width /= 2) levelKernel<<<width / 256, 128, 0, c.stream>>>(tree.nodes + width / 2, tree.nodes + width);
    Mail mail = c.mail();
    do crownKernel<<<ceilDiv(width, 1 << CROWN_LEVELS), 2 << CROWN_LEVELS, 0, c.stream>>>(tree.nodes, width, mail);
    while ((width >>= CROWN_LEVELS) > 1);

    auto *roots = tree.blocks > 1 ? (const Digest *)c.fetch(tree.nodes + tree.blocks, tree.blocks * sizeof(Digest), true) : nullptr;
    for (u64 i = 0; i < tree.subtrees(); i++)
      tree.top[tree.subtrees() + i] = roots ? roots[i % tree.owners * tree.blocks + i / tree.owners] : *(const Digest *)c.await(mail, i);
    for (u64 i = tree.subtrees() - 1; i; i--) tree.top[i] = hashNode(tree.top[2 * i], tree.top[2 * i + 1]);
  };
}

Octets fetchAnswers(Card &c, const Fe *answers, i64 rows, int m) {
  const Fe *all = (const Fe *)c.fetch(answers, m * rows * sizeof(Fe), true);
  Octets ordered;
  for (i64 i = 0; i < m * rows; i++)
    for (int card = 0; card < c.cards; card++) ordered += octets(all[m * (card * rows + i % rows) + i / rows]);
  return ordered;
}

void putAnswers(Card &c, const View &out, const Octets &all, i64 start, i64 rows, int m) {
  const int sets = out.b->each ? c.cards : 1;
  std::vector<Fe> own(m * rows);
  for (i64 i = 0; i < m * rows; i++) all.copy((char *)&own[i], sizeof(Fe), i % m * (all.size() / m) + ((start + i / m) * sets + c.id % sets) * sizeof(Fe));
  c.upload((Fe *)out.p, own);
}

std::function<Octets(std::vector<Fe>)> prepareAnswers(Card &c, const std::vector<Row> &wholeRows, Fe *out, int m, bool woven, i64 skip) {
  // What the answers leave out is taken off again. It comes as further rows.
  std::vector<Row> hostRows = wholeRows;
  for (const Row &row : skip ? wholeRows : std::vector<Row>()) hostRows.push_back({row.tail, nullptr, skip, 0, 0, 0});
  const i64 whole = wholeRows.size();
  Fe *answers = skip ? c.scratch<Fe>(2 * m * whole) : out;
  i64 count = hostRows.size(), longest = 1, total = 0;
  for (const Row &row : hostRows) longest = std::max(longest, row.size()), total += row.size();
  int depth = std::clamp<i64>(total >> 20, 1, 64) * 4;
  i64 chunks = ceilDiv(longest, 256 * depth);
  const Row *rows = c.constant(hostRows);
  Fe *partial = c.scratch<Fe>(3 * count * chunks);

  return [=, &c](std::vector<Fe> points) {
    for (int first = 0, some; count && first < m; first += some) {
      some = m - first == 4 ? 2 : std::min(m - first, 3);
      Squares squares{};
      for (int p = 0; p < some; p++)
        for (int k = 0; k < 32; k++) squares.of[p][k] = k ? squares.of[p][k - 1] * squares.of[p][k - 1] : power(points[first + p], woven ? c.cards : 1);
      (some == 3 ? evaluateKernel<3> : some == 2 ? evaluateKernel<2> : evaluateKernel<1>)<<<count * chunks, 256, 0, c.stream>>>(rows, chunks, depth, squares, partial);
      totalKernel<<<some * count, 256, 0, c.stream>>>(partial, chunks, answers + first, some, m);
    }
    if (!woven && !skip) return fetchAnswers(c, answers, count, m);
    const Fe *all = (const Fe *)c.fetch(answers, m * count * sizeof(Fe), true);
    auto of = [=](int card, i64 i) { return all[m * count * card + i] - (skip ? all[m * (count * card + whole) + i] : Fe{}); };
    std::vector<Fe> totals(m * whole, Fe{});
    std::vector<Octets> ordered(m);
    for (i64 i = 0; i < m * whole; i++) {
      for (int card = c.cards; woven && card--;) totals[i] = mulAdd(totals[i], points[i % m], of(card, i));
      for (int card = 0; !woven && card < c.cards; card++) ordered[i % m] += octets(of(card, i));
      if (woven) ordered[i % m] += octets(totals[i]);
      else totals[i] = of(c.id, i);
    }
    c.upload(out, totals);
    Octets joined;
    for (const Octets &part : ordered) joined += part;
    return joined;
  };
}

std::vector<Fe> outsidePoints(Card &c, int m) {
  std::vector<Fe> z;
  for (int i = 0; i < m; i++) z.push_back(c.coins().outside(i));
  return z;
}

Opening::Opening(const Card &c, const Json &j) : rows(j["rows"].num()), sets(j["woven"].flag() ? 1 : c.cards), leaves(0), bytes(0) {
  const size_t t = j["t"].num(), salt = j.has("salt") * sizeof(Digest);
  offset = salt + j["start"].num() * sets * sizeof(Fe), leafBytes = salt + j["total"].num(rows) * sets * sizeof(Fe);
  u64 n = j["n"].num(), width = n;
  const Stream coins = c.coins(j["first"].num());
  std::map<u64, u32> slotOf;
  for (size_t q = 0; q < t; q++) slotOf[drawn.emplace_back(drawPosition(coins, q, width))] = q;
  for (size_t q = 0; q < t; q++)
    if (u32 &slot = slotOf[drawn[q]]; slot == q) slot = leaves++;
  for (u64 position : drawn) positions.push_back(position), slots.push_back(slotOf[position]);
  if (j["more"].flag()) return;

  // A level's nodes, ascending, each with the first slot below it. Their siblings go in the order of these slots.
  std::vector<std::pair<u64, u32>> known(slotOf.begin(), slotOf.end());
  for (; n > 1; n /= 2, width = (width + 1) / 2) {
    size_t parents = 0, done = missing.size();
    missing.resize(done + leaves);
    for (size_t i = 0; i < known.size(); i++) {
      auto [node, slot] = known[i];
      if (i + 1 < known.size() && known[i + 1].first == (node ^ 1)) slot = std::min(slot, known[++i].second);
      else if ((node ^ 1) < width) missing[done + slot] = n + (node ^ 1);
      known[parents++] = {node / 2, slot};
    }
    known.resize(parents);
  }
  std::erase(missing, 0);
  bytes = leaves * leafBytes + missing.size() * sizeof(Digest);
}

u8 *Opening::reserve(Card &c, const Json &j) const {
  u8 *place = c.reserve(bytes);
  REQUIRE((size_t)place % 8 == 0);
  if (c.id || !bytes || !j.has("salt")) return place;
  const Secrets salts = saltsOf(c, j).stream;
  for (size_t q = 0; q < slots.size(); q++) memcpy(place + slots[q] * leafBytes, salts.block(drawn[q]).h, sizeof(Digest));
  return place;
}

void Opening::move(Card &c, u8 *place, Fe *values, i64 rowStride, i64 pointStride, bool back) const {
  List list;
  for (size_t q = 0; q < slots.size(); q += List::CAPACITY) {
    const int count = std::min<size_t>(slots.size() - q, List::CAPACITY);
    std::copy_n(&slots[q], count, list.at);
    moveKernel<<<count, 64, 0, c.stream>>>(list, (u64 *)(place + offset) + 2 * (c.id % sets), leafBytes / 8, sets, values + q * pointStride, rows,
                                           rowStride, pointStride, back);
  }
}

// A tree with "away" waits for its opening in the host's memory.
struct Away {
  cudaStream_t stream;
  cudaEvent_t event;
  char *next = nullptr;
  size_t left = 0;

  Digest *room(const Card &c, size_t bytes) {
    if (bytes > left) next = (char *)c.hostRoom(left = std::max<size_t>(bytes, 1 << 28));
    left -= bytes = std::min<size_t>(roundUp(bytes, 4096), left);
    return (Digest *)std::exchange(next, next + bytes);
  }
  Away() { CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking)), CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming)); }
};

INSTRUCTION(commit) {
  if (j.has("keep")) return commitKept(c, j);
  const i64 least = !c.toy();  // of the code's randomness, and of the pad
  REQUIRE(least <= j["skip"].num() && j["skip"].num() + least <= j["tails"].num());
  std::vector<Row> rows = parseRows(c, j);
  Tree &tree = c.attached<Tree>(j["tree"]) = Tree(c, j);
  bool drop = j["drop"].flag();
  const size_t bytes = tree.nodeBytes() + (drop ? 0 : rows.size() * tree.n * sizeof(Fe));
  auto lieAt = [=, &tree](Digest *at) { tree.nodes = at, tree.code = drop ? nullptr : (Fe *)(at + 2 * tree.share()); };
  Digest *onCard = (Digest *)c.hold(j["tree"], bytes), *onHost = nullptr;
  lieAt(onCard);
  Step build = prepareTree(c, j, rows, tree);
  if (j["away"].flag() && !c.sizing) {
    onHost = tree.away = c.state<Away>().room(c, bytes);
    build = [=, &c, &away = c.state<Away>()] {
      CUDA(cudaStreamWaitEvent(c.stream, away.event));  // The last one has left.
      lieAt(onCard), build(), lieAt(onHost);
      CUDA(cudaEventRecord(away.event, c.stream)), CUDA(cudaStreamWaitEvent(away.stream, away.event));
      CUDA(cudaMemcpyAsync(onHost, onCard, bytes, cudaMemcpyDefault, away.stream)), CUDA(cudaEventRecord(away.event, away.stream));
    };
  }
  auto answer = prepareAnswers(c, rows, c.at<Fe>(j["answers"]), pointsOf(j), tree.woven, j["skip"].num(0));
  EmptyRows &empty = c.attached<EmptyRows>(j["tree"]) = {};
  for (size_t r = 0; r < rows.size(); r++)
    if (!rows[r].len && rows[r].tails) empty.rows.push_back(r);
  if (empty.rows.size()) {
    const View tail = c.view(j["tail"]);
    empty = {tail.b, tail.o, tail.c, rows[0].tails, tree.woven, empty.rows};
  }

  return [=, &c, &tree, &empty, z = c.at<Fe>(j["z"]), m = pointsOf(j), skip = j["skip"].num(0)] {
    build();
    c.write(&tree.top[1], sizeof(Digest)), c.transcript.root(octets(tree.top[1]));
    c.work(0);
    const std::vector<Fe> points = outsidePoints(c, m);
    c.upload(z, points);
    const Octets answers = answer(points);
    const u8 *sent = c.reserve(0);
    c.send(answers.data(), answers.size());
    const i64 sets = tree.woven ? 1 : c.cards;
    shownOfEmpty(c, empty, points, [=, each = answers.size() / m, own = c.id % sets](i64 point, i64 row) { return sent + point * each + (row * sets + own) * sizeof(Fe); }, skip);
  };
}

// It sets the list pos and writes its bytes without waiting for the card.
INSTRUCTION(open) {
  if (j.has("keep")) return openKept(c, j);
  const Tree &tree = c.attached<Tree>(j["tree"]);
  REQUIRE(tree.n << tree.finer == j["n"].num() && tree.woven == j["woven"].flag());
  const i64 rows = j["rows"].num(), t = j["t"].num();
  if (!t) return {};
  u32 *pos = c.at<u32>(j["pos"]);
  Fe *values = c.scratch<Fe>(rows * t);
  const Step evaluate = tree.code ? Step() : prepareColumnsByTransform(c, j, pos, values);
  // Card 0 weaves the cards' values, and holds the real leaves around each position in a tree of their own.
  Tree finest;
  Weave job{};
  if (tree.woven) {
    job = prepareWeave(c, j, rows, t, t), job.firstTop = 1l << ceilLog2(t);
    job.tops = finest.nodes = c.scratch<Digest>(2 * c.cards * job.firstTop), job.pos = pos, job.values = c.scratch<Fe>(rows * t);
  }

  Digest *nodes = tree.away ? tree.away : c.at<Digest>(j["tree"]);  // It may have rested.
  Fe *code = tree.code ? (Fe *)(nodes + 2 * tree.share()) : nullptr;

  return [=, &c, &j, &tree, &away = c.state<Away>(), &empty = c.attached<EmptyRows>(j["tree"])] {
    CUDA(cudaStreamWaitEvent(c.stream, away.event));
    Opening opening(c, j);
    const std::vector<u32> &positions = opening.positions;
    std::vector<u64> &missing = opening.missing;
    List list;
    for (i64 q = 0; q < t; q += List::CAPACITY) {
      int count = std::min<i64>(t - q, List::CAPACITY);
      std::copy_n(&positions[q], count, list.at);
      valuesKernel<<<count, 64, 0, c.stream>>>(list, code, rows, tree.n, tree.finer, t, pos + q, values + q);
    }
    if (evaluate) evaluate();
    if (Weave w = job; tree.woven) {
      w.salts = saltsOf(c, j);
      c.barrier();
      for (int row = 0; row < rows && c.id == 0; row += 8) weave(c, w, row, values + row * t, c.sms);
      c.barrier();
    }

    u8 *place = opening.reserve(c, j), *siblings = opening.siblings(place);
    if (!tree.woven || c.id == 0) opening.move(c, place, tree.woven ? job.values : values, t, 1);
    if (empty.tail) shownOfEmpty(c, empty, opening.points(j), [=, card = c.id](i64 point, i64 row) { return place + opening.valueAt(point, row, card); });

    // The nodes below the tree's "leaves" come first. They get their numbers in the finest tree.
    size_t fine = 0;
    std::unordered_map<u64, u64> topOf;
    for (i64 q = 0; q < t; q++) topOf[tree.n + (positions[q] >> tree.finer)] = job.firstTop + q;
    for (int below; fine < missing.size() && (below = __builtin_clzll(tree.n) - __builtin_clzll(missing[fine])) > 0; fine++)
      missing[fine] = topOf[missing[fine] >> below] << below | missing[fine] % (1 << below);
    for (size_t i = 0; i < missing.size(); i++) {
      const Tree &from = i < fine ? finest : tree;
      if (missing[i] < 2 * from.subtrees()) {
        if (c.id == 0) memcpy(siblings + i * sizeof(Digest), &from.top[missing[i]], sizeof(Digest));
      } else if (from.owner(missing[i]) == c.id) {
        list.at[list.size++] = from.local(missing[i]), list.at[list.size++] = i;
      }
      if (list.size == List::CAPACITY || (list.size && (i + 1 == missing.size() || i + 1 == fine))) {
        siblingsKernel<<<ceilDiv(2 * list.size, 128), 128, 0, c.stream>>>(list, i < fine ? finest.nodes : nodes, (u64 *)siblings);
        list.size = 0;
      }
    }
  };
}
