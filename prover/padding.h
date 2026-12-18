// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// With --padding skip the prover leaves out work on what fills a smaller model up to its frame (spec/MACHINE.md, section 7).
// The proof stays the same, but its time then follows the model's true sizes. It never follows a value.
#pragma once
#include "machine.h"

// The first "own" of every "room" indices, so many times.
struct Runs {
  u32 count, own, room;

  static Runs first(u32 own, u32 room) { return {1, own, room}; }
  bool operator==(const Runs &) const = default;
  HD u32 size() const { return count * own; }
  HD u32 operator[](u32 i) const { return count == 1 ? i : i / own * room + i % own; }
  HD int find(u32 index) const { return index / room < count && index % room < own ? int(index / room * own + index % room) : -1; }
};

// Where a card's buffer of weights, as a matrix of columns.room columns, may be other than 0. Whoever fills the buffer
// may say so while loading, in c.attached<Live>(buffer).
struct Live {
  bool known = false;
  Runs rows, columns;

  i64 end() const { return rows.count ? (i64)(rows[rows.size() - 1] + 1) * columns.room : 0; }  // all 0 from here on
};

// The config's entry for the file from which this buffer is made, or a null.
inline const Json &skippedPadding(const Card &c, const Json &buffer) {
  std::string name = buffer.str();
  return c.config()["padding"][c.option("padding") == "skip" ? name.substr(0, name.rfind('.')) : ""];
}

// The live part of a matrix from the files; if it has several shares or digits, of the fullest.
inline Live liveOf(const Card &c, const Json &buffer) {
  const Json &p = skippedPadding(c, buffer);
  const Buffer &b = c.buffer(buffer);
  if (!p.has("file") || b.kind != Buffer::Int) return {};
  auto own = p["own"].nums(), room = p["room"].nums(), blocks = p["blocks"].nums();
  u32 count = 0, shares = b.digits * (b.each ? c.cards : 1), bytes = b.entryBytes();
  if (blocks.size() % shares) shares = blocks.size(), own[0] = room[0] = b.n * bytes / room[1];  // a block spans several cards
  for (u32 i = 0; i < blocks.size(); i++)
    if (blocks[i] >= 0) count = std::max<u32>(count, i % (blocks.size() / shares) + 1);
  return {true, {count, (u32)own[0], (u32)room[0]}, Runs::first(own[1] / bytes, room[1] / bytes)};
}

// ---- Tables and stored tensors
//
// Padding makes some features of a token repeat others. An instruction that asks for a buffer's sources below promises
// to read no repeat, and needn't write any. It must ask as often as it names the buffer. Before all other
// instructions, the runtime fills in what is missing.

// For each item of a row, the first that always equals it. Empty if there is nothing to skip.
using Sources = std::vector<u32>;
using Buffers = std::vector<const Buffer *>;

// Those of the roles that a call has.
inline Buffers named(const Card &c, const Json &bufs, const std::vector<std::string> &roles) {
  Buffers all;
  for (auto &role : roles)
    if (bufs.has(role)) all.push_back(&c.buffer(bufs[role]));
  return all;
}

// The buffers, each cut into so many equal items, are worked together. "inputs" are read at the same items.
Sources sourcesOf(Card &c, i64 items, const Buffers &buffers, const Buffers &inputs = {});
// The same for one buffer, without the promise.
Sources alike(Card &c, i64 items, const Buffer &b);
// The source of the items that are the same in all rows, or one past the row.
u32 zeroItem(Card &c, const Buffer &b, const Sources &sources);
i64 rowsOf(Card &c, const Buffer &b);
// A form repeats where its table does.
void inheritRepeats(Card &c, const Json &form, const Json &table);

// While loading: whatever the text, the buffer begins with these runs, and the rest is as in other layers. A run repeats its first
// bytes, which its name fixes, or else the buffer's name without the layer. Such buffers share a little memory (hollow.cpp).
struct Same {
  i64 bytes, period;
  std::string name;
};
inline const char ZEROS[] = "byte 0";
void hollow(const Card &c, const Buffer &b, std::vector<Same> runs);

// The entries i with i % room < own, for all these (own, room).
using Windows = std::vector<std::pair<i64, i64>>;
Windows nonzeroWindows(Card &c, const Buffer &b);
void readsOnly(Card &c, const Buffer &b, const Windows &windows);

// The items that are their own sources, numbered through all rows.
struct Distinct {
  const u32 *items = nullptr, *ranks = nullptr, *sources = nullptr;
  u32 count = 1, all = 1;  // in a row

  Distinct() = default;
  Distinct(Card &c, const Sources &sources);

  HD i64 among(i64 n) const { return n / all * count; }
  HD u32 inRow(u32 number) const { return items ? items[number] : number; }
  HD u32 operator[](u32 number) const { return items ? number / count * all + items[number % count] : number; }
  HD u32 rank(u32 item) const { return items ? item / all * count + ranks[item % all] : item; }  // its source's number
  HD i64 source(i64 item) const { return items ? (u32)item / all * all + sources[(u32)item % all] : item; }
};
