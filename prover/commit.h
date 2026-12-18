// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The pieces of commit and open (MACHINE.md section 5), which the weights' commitments share.
#pragma once
#include <array>

#include "opening.h"

// Byte e of each of four words.
__device__ __forceinline__ u32 byteOfEach(const u32 *w, int e) {
  u32 pick = e < 2 ? 0x5140 : 0x7362;
  return __byte_perm(__byte_perm(w[0], w[1], pick), __byte_perm(w[2], w[3], pick), e % 2 ? 0x7632 : 0x5410);
}

// One committed polynomial: its tail, then its entries.
struct Row {
  const Fe *tail;
  const void *entries;
  i64 tails, len;
  i64 digitStride;
  i64 digits;  // 0 for field entries
  Bf16 bf16;

  HD i64 size() const { return tails + len; }

  __device__ Fe coefficient(i64 i) const {
    if (i < tails) return tail[i];
    i -= tails;
    if (i >= len) return {};
    if (!digits) return ((const Fe *)entries)[i];
    if (bf16) return bf16.element(((const u16 *)entries)[i]);
    const i8 *bytes = (const i8 *)entries + i;
    Fe x = fromSigned(bytes[(digits - 1) * digitStride]);
#pragma unroll 1
    for (int d = digits - 2; d >= 0; d--) x = mulAdd(x, Fe{256}, fromSigned(bytes[d * digitStride]));
    return x;
  }

  // The four coefficients from i on, for a multiple i of 4.
  __device__ __forceinline__ void quad(u32 i, Fe *x) const {
    u32 entry = i - (u32)tails;
    bool inside = i >= (u32)tails && entry + 4 <= (u32)len;
    if (inside && !digits) {
#pragma unroll
      for (int e = 0; e < 4; e++) x[e] = ((const Fe *)entries + entry)[e];
    } else if (inside && bf16) {
#pragma unroll
      for (int e = 0; e < 4; e++) x[e] = bf16.element(((const u16 *)entries + entry)[e]);
    } else if (inside && digits < 8 && ((size_t)entries + entry | digitStride) % 4 == 0) {
      constexpr u64 HALF = 0x0080808080808080;
      u32 w[8] = {};
#pragma unroll
      for (int d = 0; d < 7; d++)
        if (d < digits) w[d] = *(const u32 *)((const i8 *)entries + entry + d * digitStride);
#pragma unroll
      for (int e = 0; e < 4; e++) x[e] = fromSigned(i64(((u64)byteOfEach(w + 4, e) << 32 ^ byteOfEach(w, e) ^ HALF) - HALF));
    } else {
      x[0] = x[1] = x[2] = x[3] = {};
#pragma unroll 1
      for (int e = 0; e < 4 && i < size(); e++) x[0] = x[1], x[1] = x[2], x[2] = x[3], x[3] = coefficient(i + e);
    }
  }
};

// This card's rows, from an instruction's parts, tail and tails.
std::vector<Row> parseRows(Card &c, const Json &j);

// A large kept tree lacks so many levels over its leaves. An opening makes again those that it needs.
constexpr int DROPPED_LEVELS = 6;

// Nodes are numbered as in a heap: the root is 1, node i has the children 2i and 2i + 1, and leaf i is n + i.
// The positions are encoded in blocks, and each block's leaves are dealt to the cards in equal runs. So card
// k < owners holds the subtrees under the nodes subtrees() + k, subtrees() + k + owners, ..., side by side.
struct Tree {
  i64 n = 0;
  int owners = 1, blocks = 1;  // owners = min(cards, n)
  bool woven = false;          // then n counts a card's points, and each "leaf" here has 2^finer real ones
  int finer = 0;
  int dropped = 0;             // levels
  Fe *code = nullptr;          // this card's code words, row after row; null if they aren't kept
  Digest *nodes = nullptr;     // this card's subtrees, as a heap of 2 * share() >> dropped entries
  Digest *away = nullptr;      // where these wait in the host's memory, if they do
  void *unfinished = nullptr;  // in a stack, this card's leaves' hashes so far; in the end the leaves
  std::vector<Digest> top;     // the nodes below 2 * subtrees(), on the host

  Tree() = default;
  Tree(const Card &c, const Json &j);

  i64 share() const { return n / owners; }
  size_t nodeBytes() const { return (2 * share() >> dropped) * sizeof(Digest); }
  u64 subtrees() const { return owners * blocks; }
  size_t topBytes() const { return top.size() * sizeof(Digest); }
  // For a node from 2 * subtrees() on: the card that holds it, and its number in that card's heap.
  int depth(u64 node) const { return __builtin_clzll(subtrees()) - __builtin_clzll(node); }
  int owner(u64 node) const { return node >> depth(node) & (owners - 1); }
  u64 local(u64 node) const { return (node >> depth(node)) / owners << depth(node) | (node & ((1ul << depth(node)) - 1)); }
};

// Called while loading, with code and nodes set. The step (together) fills the tree; top[1] is the root.
// Without code it encodes a few rows of a block at a time in scratch memory. A stack's tree follows its last rows.
Step prepareTree(Card &c, const Json &j, const std::vector<Row> &rows, Tree &tree);

// Called while loading. The step (together) sets z and answers on the card, and returns all answers in the order of the proof.
inline int pointsOf(const Json &j) { return j.has("points") ? j["points"].num() : 2; }
std::vector<Fe> outsidePoints(Card &c, int m);
std::function<Octets(std::vector<Fe>)> prepareAnswers(Card &c, const std::vector<Row> &rows, Fe *answers, int m, bool woven = false, i64 skip = 0);
// Together. From a buffer with so many rows a card to that order, and for some rows back.
Octets fetchAnswers(Card &c, const Fe *answers, i64 rows, int m);
void putAnswers(Card &c, const View &out, const Octets &all, i64 start, i64 rows, int m);

// Called while loading an open with parts. The step sets values[r * t + q] to row r's value at the q-th position
// that the coins draw. By a product of matrices (columns.cu).
std::function<void(Stream)> prepareColumns(Card &c, const Json &j, Fe *values);
// The same by the top of the transform (ntt.cu), for positions on the card.
Step prepareColumnsByTransform(Card &c, const Json &j, const u32 *pos, Fe *values);

// A kept code may lie on several cosets, each with a Tree of its own. The root has order 2^32.
inline i64 cosetSize(const Json &j) { return j["n"].num() / j["cosets"].num(1); }
HD u64 drawPosition(const Stream &coins, u64 i, u64 n) { return n & (n - 1) ? coins.below(i, n) : coins.string(i).w[0] & (n - 1); }
HD Fe pointAt(u64 position, u64 cosetSize, Fe root) {
  Fe x{1};
  for (int i = 0; i < 32; i++) x = position % cosetSize >> i & 1 ? x * x * root : x * x;
  return x * power(Fe{3}, position / cosetSize);
}

// commit and open with "keep" (kept.cu).
Step commitKept(Card &c, const Json &j) __attribute__((weak));
Step openKept(Card &c, const Json &j) __attribute__((weak));
