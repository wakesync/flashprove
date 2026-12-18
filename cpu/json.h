// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// As much JSON as a program file needs. Numbers are kept as text, and escapes are not decoded.
#pragma once
#include <cstring>

#include "field.h"

struct Json {
  string key, text;    // key: this value's name in the object that holds it
  vector<Json> items;  // of an array or an object

  static Json parse(const char*& p, int depth = 0) {
    Json j;
    if (depth > 99) fail("bad JSON");
    p += strspn(p, " \t,:");
    if (*p == '{' || *p == '[') {
      bool object = *p++ == '{';
      while (p += strspn(p, " \t,"), *p != '}' && *p != ']') {
        if (object && *p == '"' && memchr(p + 1, '\\', strcspn(p + 1, "\""))) fail("a key has an escape");
        string key = object ? parse(p, depth + 1).text : "";
        j.items.push_back(parse(p, depth + 1));
        j.items.back().key = key;
      }
      p++;
    } else if (*p == '"') {
      for (p++; *p != '"'; j.text += *p++) {
        if (*p == '\\') p++;
        if (!*p) fail("a string has no end");
      }
      p++;
    } else {
      j.text = string(p, strcspn(p, " \t,]}"));
      if (j.text.empty()) fail("bad JSON");
      p += j.text.size();
    }
    return j;
  }

  auto begin() const { return items.begin(); }
  auto end() const { return items.end(); }
  const Json* find(const char* name) const {
    for (auto& j : items)
      if (j.key == name && j.text != "null") return &j;
    return nullptr;
  }
  const Json& operator[](const char* name) const {
    if (!find(name)) fail(string("missing: ") + name);
    return *find(name);
  }

  // The value as an integer type, or mod p.
  template <class T>
  T as() const {
    if (text.empty() || text.find_first_not_of("-0123456789") != string::npos) fail("not an integer: " + key + " " + text);
    T x = 0;
    for (char c : text)
      if (c != '-') {
        if constexpr (std::is_class_v<T>) x = x * 10 + (c - '0');
        else if (__builtin_mul_overflow(x, 10, &x) || __builtin_add_overflow(x, c - '0', &x)) fail("too large: " + key + " " + text);
      }
    return text[0] == '-' ? 0 - x : x;
  }
  i64 num(const char* name) const { return (*this)[name].as<i64>(); }
  template <class T = i64>
  T num(const char* name, int otherwise) const {
    return find(name) ? find(name)->as<T>() : T(otherwise);
  }
  bool flag(const char* name) const { return find(name) && find(name)->text == "true"; }
  vector<i64> nums(const char* name) const {
    vector<i64> out;
    if (find(name))
      for (auto& j : *find(name)) out.push_back(j.as<i64>());
    return out;
  }
};

#ifdef CHAIN
template <>
inline G Json::as<G>() const {
  if (as<u128>() >> 127) fail("not an element of G: " + text);
  return G::reduce(as<u128>());
}
#endif
