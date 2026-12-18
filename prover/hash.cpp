// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The host's side of hash.h.
#include "hash.h"

Digest digestOf(const Octets &bytes) {
  Blake state;
  size_t done = 0;
  do {
    u64 m[16] = {};
    done += bytes.copy((char *)m, sizeof m, done);
    state.block(m, done, done == bytes.size());
  } while (done < bytes.size());
  return state.digest();
}

Digest digestOf(Octets bytes, Tag tag) { return digestOf(bytes += bytes.size() % 2 ? octets(u16((tag + 128) << 8)) : octets(u8(tag))); }

std::string hex(const Octets &bytes) {
  std::string digits;
  for (u8 byte : bytes) digits += {"0123456789abcdef"[byte / 16], "0123456789abcdef"[byte % 16]};
  return digits;
}

void Transcript::chain(const std::string &name, const Octets &bytes) { s = digestOf(octets(s) + octets(u32(name.size())) + name + bytes, TAG_CHAIN); }

void Transcript::flush() {
  if (!pending.empty()) chain("m", pending), pending.clear();
}

void Transcript::toss(const Octets &nonce) {
  flush();
  if (!nonce.empty()) chain("c", nonce);
  seed = s;
  chain("drawn", "");
}
