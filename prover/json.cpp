// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The reader of json.h.
#include "json.h"

#include <algorithm>
#include <cstring>

#include "machine.h"

namespace {

struct Parser {
  const char *at, *end;

  char next() {
    while (at < end && (*at == ' ' || *at == ',' || *at == ':' || *at == '\n' || *at == '\r' || *at == '\t')) at++;
    if (at >= end) fail("the JSON ends early");
    return *at;
  }

  std::string_view string() {
    const char *start = ++at;
    while (at < end && *at != '"') at += *at == '\\' ? 2 : 1;
    if (at >= end) fail("the JSON ends early");
    if (std::adjacent_find(start, at + 1, [](u8 x, u8 y) { return x < 32 || (x == 0xc2 && y < 0xa0); }) <= at) fail("the JSON has a control character");
    return {start, at++};
  }

  void value(Json &j, int depth = 0) {
    if (depth > 99) fail("the JSON is too deep");
    char first = next();
    const char *start = at;
    if (first == '"') {
      j.type = Json::String, j.text = string();
      return;
    }
    if (first == '{' || first == '[') {
      j.type = first == '{' ? Json::Object : Json::Array;
      j.items.reserve(4);
      for (at++; next() != (first == '{' ? '}' : ']');) {
        Json &item = j.items.emplace_back();
        if (first == '{') item.key = string();
        if (item.key.find('\\') != item.key.npos) fail("a key of the JSON has an escape");
        value(item, depth + 1);
      }
      at++;
    } else {
      j.type = first == 'n' ? Json::Null : first == 't' || first == 'f' ? Json::Bool : Json::Number;
      while (at < end && (isalnum(*at) || *at == '-' || *at == '+' || *at == '.')) at++;
      if (at == start) fail("a stray %c in the JSON", first);
    }
    if (j.type != Json::Null) j.text = {start, at};
  }
};

}  // namespace

Json Json::parse(std::string_view source) {
  Json j;
  Parser{source.data(), source.data() + source.size()}.value(j);
  return j;
}

const Json &Json::operator[](std::string_view name) const {
  static const Json missing;
  for (const Json &item : items)
    if (item.key == name) return item;
  return missing;
}

template <class T> static T decimal(std::string_view text) {
  T x{};
  for (char digit : text.substr(text.starts_with('-'))) {
    if (digit < '0' || digit > '9') fail("%.40s is no integer", std::string(text).c_str());
    x = x * T{10} + T{u64(digit - '0')};
  }
  return text.starts_with('-') ? -x : x;
}

i64 Json::num(i64 missing) const { return type == Null ? missing : type == Bool ? text == "true" : decimal<u64>(text); }
Fe Json::fe(i64 missing) const { return text.size() < 19 ? fromSigned(num(missing)) : decimal<Fe>(text); }
double Json::real(double missing) const { return type == Null ? missing : std::stod(str()); }

std::vector<i64> Json::nums() const {
  std::vector<i64> all;
  for (const Json &item : items) all.push_back(item.num());
  return all;
}
