// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Just enough JSON for program files.
#pragma once
#include <string>
#include <string_view>
#include <vector>

#include "field.h"

// A missing key gives a null, which reads as 0, false, "" or an empty array.
struct Json {
  enum Type : u8 { Null, Bool, Number, String, Array, Object } type = Null;
  std::string_view key;     // its name in the enclosing object
  std::string_view text;    // its source (a string's without the quotes), which must outlive it
  std::vector<Json> items;  // an array's or object's members

  static Json parse(std::string_view source);

  const Json &operator[](std::string_view name) const;
  const Json &operator[](size_t i) const { return items.at(i); }
  bool has(std::string_view name) const { return (*this)[name].type != Null; }
  size_t size() const { return items.size(); }
  auto begin() const { return items.begin(); }
  auto end() const { return items.end(); }

  i64 num(i64 missing = 0) const;  // modulo 2^64; also reads decimal strings and booleans
  Fe fe(i64 missing = 0) const;    // an integer of any size, modulo p
  double real(double missing = 0) const;
  bool flag() const { return num() != 0; }
  std::string str() const { return std::string(text); }
  std::vector<i64> nums() const;
};
