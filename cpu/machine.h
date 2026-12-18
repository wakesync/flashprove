// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Buffers, views and the prover's state: MACHINE.md section 2. Every access is checked against its buffer's size.
#pragma once
#include <unistd.h>

#include <any>
#include <bit>
#include <cmath>
#include <map>

#include "../third_party/splitmix64/mix.h"
#include "hash.h"
#include "json.h"

inline int cards;
inline Json header, config;
inline i64 line_number;
inline Writer transcript;
inline std::map<string, string> options, secret_keys;

inline struct Prime {
  string name;
  u128 q;
  vector<F> powers;  // of two, from 2^-2048 on
} drawn_prime;

string second_key(const string& name);  // the path of the second stack's, if it has its own
// A plain file's bytes: n of them from a place on, or all.
string read_file(const string& path, i64 from = 0, i64 n = -1);
const string& mine(const string& path);  // A file to write is no link, has one name and is this account's.
// A name under which an open file is opened again, whatever takes its place in the folder.
struct Held : string {
  const int file;
  Held(const string& name, int file) : string(name), file(file) {}
  Held(const Held&) = delete;
  ~Held() { file < 0 || close(file); }
};
Held anew(const string& path);
void write_file(const string& path, const string& bytes);

// The one limb of a bfloat16 number that can differ from 0 (MACHINE.md, section 14).
struct Limb {
  int number;
  i128 value;

  explicit Limb(int word) {
    int shift = std::max(word >> 7 & 255, 1) - 1;
    number = shift / 64, value = (i128(word % 0x8000 - 128 * shift) << shift % 64) * (word >> 15 ? -1 : 1);
  }
};

template <class F>
constexpr auto kind_of = in_g<F> ? "g127" : "field";

struct Buffer {
  string name, kind;
  i64 n = 0;
  int digits = 0;  // 0 unless the kind is int
  bool each = false;
  vector<i64> bf16;
  vector<char> data;  // card after card
  std::any object;    // a tree, a matrix or a fold's rest

  bool exact() const { return bf16 == vector<i64>{133}; }
  int copies() const { return each ? cards : 1; }
  i64 size() const { return n * (kind == "field" || kind == "g127" || kind == "bits" ? 16 : kind == "ext" ? 16 : bf16.size() ? 2 : kind == "int" ? digits : kind == "raw" ? 1 : 4); }
  template <class T>
  T* on(int card) {
    return (T*)(data.data() + (each ? card * (data.size() >> log2_up(cards)) : 0));
  }
  void expect(const string& wanted) const {
    if (kind != wanted) fail(name + " is " + kind + ", not " + wanted);
  }
  void check(i64 from, i64 count) const {
    if (from < 0 || from + count > n)
      fail(name + " has " + to_string(n) + " entries; wanted " + to_string(count) + " from " + to_string(from));
  }
  int arrays() const { return bf16.size() ? 1 : std::max(1, digits); }
  F bf16_entry(int card, i64 i) {
    int bits = on<uint16_t>(card)[i], exponent = bits >> 7 & 255, size = bits % 128 + 128 * (exponent > 0);
    if (late()) return F(bits >> 15 ? -size : size) * drawn_prime.powers[2048 + std::max(exponent, 1) - 134];
    static const vector<F> powers = [] {  // from 2^-134 on
      vector<F> all = {inverse(power(2, 134))};
      while (all.size() < 389) all.push_back(all.back() * 2);
      return all;
    }();
    return F(bits >> 15 ? -size : size) * powers[std::max(exponent, 1) + bf16[0]];
  }
  i128 integer(int card, i64 i) {
    if (exact()) return (i128)(bf16_entry(card, i) + F(i128(1) << 126)).v - (i128(1) << 126);
    i128 x = 0;
    for (int d = digits; d--;) x = x * 256 + on<int8_t>(card)[d * n + i];
    return x;
  }
  // Returns whether x fits.
  bool set_integer(int card, i64 i, i128 x) {
    for (int d = 0; d < digits; d++, x = (x + 128) >> 8) on<int8_t>(card)[d * n + i] = x;
    return x == 0;
  }
  template <class T = F>
  T value(int card, i64 i) {
    if constexpr (in_g<T>) return on<T>(card)[i];
    else return number(card, i);
  }
  F number(int card, i64 i) {
    if (digits) return exact() ? bf16_entry(card, i) : F(integer(card, i));
    if (late() && on<F>(card)[i].v >= modulus) fail("entry " + to_string(i) + " of " + name + " is no residue");
    return on<F>(card)[i];
  }
};

// The buffer of this name, which comes to life here if this is its first use.
Buffer& buffer(const Json& name);

// The columns of a bits buffer from some column on.
struct Bits {
  const u32* words;
  i64 first;
  bool operator()(int k, i64 j) const { return words[(first + j) / 32 * 128 + k] >> (first + j) % 32 & 1; }
  u32 word(int k, i64 a) const { return words[(first / 32 + a) * 128 + k]; }
};

// first + the sum of s[d] i[d], at indices from..to-1 of dims.
vector<i64> strided(i64 first, vector<i64> s, const vector<i64>& dims, i64 from, i64 to);

struct View {
  Buffer* b;
  i64 o, c, ls;
  vector<i64> s;
  vector<View> list;  // none or one

  // A buffer's bare name stands for the spot at its start.
  View(const Json& j) : b(&buffer(j.items.empty() ? j : j["b"])), o(j.num("o", 0)), c(j.num("c", 0)), ls(j.num("ls", 0)), s(j.nums("s")) {
    if (j.find("l")) list.emplace_back(j["l"]).b->expect("list");
  }
  bool depends_on_card() const { return b->each || c || (list.size() && list[0].depends_on_card()); }
  i64 stride(int d) const { return d < s.size() ? s[d] : 0; }
  template <class F = F>
  void expect_numbers() const {
    b->expect(b->digits && !in_g<F> ? "int" : kind_of<F>);
  }

  // The entries named at indices from..to-1 of dims, the last dim running fastest.
  vector<i64> entries(int card, const vector<i64>& dims, i64 from, i64 to) const;

  // As a spot: a run of count entries.
  i64 start(int card, i64 count) const {
    b->check(o + c * card, count);
    return o + c * card;
  }
  template <class T>
  T* run(const string& kind, int card, i64 count) const {
    b->expect(kind);
    return b->on<T>(card) + start(card, count);
  }
  template <class F = F>
  F* field(int card, i64 count) const {
    return run<F>(kind_of<F>, card, count);
  }
  u32* planes(int card, i64 count) const { return run<u32>("planes", card, count); }
  template <class F = F>
  F* shared(i64 count) const {
    if (depends_on_card()) fail(b->name + " must not depend on the card");
    return field<F>(0, count);
  }
  Bits bits(int card, i64 count) const {
    b->expect("bits");
    if (start(card, count) % 32) fail("the offset into " + b->name + " is no multiple of 32");
    return {b->on<u32>(card), start(card, count)};
  }
  template <class F = F>
  void put(int card, const vector<F>& values) const {
    std::ranges::copy(values, field<F>(card, values.size()));
  }
  template <class F = F>
  void put(const vector<F>& values) const {
    std::ranges::copy(values, shared<F>(values.size()));
  }
};

// How many cards run an instruction that each card does for itself.
inline int cards_for(const View& out, const vector<View>& in) {
  if (out.depends_on_card()) return cards;
  for (auto& v : in)
    if (v.depends_on_card() && cards > 1) fail(v.b->name + " depends on the card, but " + out.b->name + " is shared");
  return 1;
}

// Calls f(from, to) on pieces of 0..n-1, on all cores.
void in_pieces(i64 n, i64 piece, auto f) {
#pragma omp parallel for schedule(dynamic) if (n > 4 * piece)
  for (i64 from = 0; from < n; from += piece) f(from, std::min(n, from + piece));
}

// Calls f(i) for i < n, on all cores. One call takes about "cost" multiplications.
void parallel(i64 n, i64 cost, auto f) {
  in_pieces(n, 1 + 30000 / (1 + cost), [&](i64 from, i64 to) {
    for (i64 i = from; i < to; i++) f(i);
  });
}

// How many sets of rows a commitment has: one for each card, unless they are interleaved.
inline int row_sets(const Json& op) { return op.flag("woven") ? 1 : cards; }

// A tree's digests, level by level from the leaves.
using Levels = vector<vector<string>>;
Levels levels_over(vector<string> leaves);

// The level and the number of each sibling that an opening of these leaves writes.
vector<std::pair<int, i64>> siblings(vector<i64> known, i64 width);

// "coins" on a buffer of kind ext.
void binary_coins(const View& out, u64 first);

// What a batch's first state takes from a stack of weights.
string statement_of(const string& stack);
string plan();

// The number of each place of a line's table.
vector<i64> numbers_of(const Json& op, const Json& table);
// Gives each card its run of every block.
void put_blocks(const View& out, const vector<F>& numbered, i64 block);
// Writes u from the values of a line's tables, side after side.
void put_places(const Json& op, const View& out, const vector<vector<F>>& tables);

// Sends a sum-check's message, with its work.
template <class F>
void take_turns(const Json& op, vector<F> message, int number = 0);

inline std::map<string, void (*)(const Json&)> instructions;
#define INSTRUCTION(name)                                     \
  static void op_##name(const Json&);                         \
  static auto listed_##name = instructions[#name] = op_##name; \
  static void op_##name(const Json& op)

// An instruction over either field. Within it, F is the field of the buffer under this key.
#ifdef CHAIN
#define FIELD_INSTRUCTION(name, key)                                             \
  template <class F>                                                             \
  static void name##_over(const Json&);                                          \
  static auto listed_##name = instructions[#name] = [](const Json& op) {         \
    View(op[key]).b->kind == "g127" ? name##_over<G>(op) : name##_over<F>(op); \
  };                                                                             \
  template <class F>                                                             \
  static void name##_over(const Json& op)
#else
#define FIELD_INSTRUCTION(name, key) INSTRUCTION(name)
#endif
