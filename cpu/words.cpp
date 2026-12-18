// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// HIDING.md, section 6: the model's words.
#include "machine.h"

static const string& words() {
  static const string file = read_file(options.count("--words") ? options["--words"] : options["program"] + ".words");
  return file;
}

INSTRUCTION(bind) { transcript.chain("words", H(words(), WHOLE_FILE)); }

INSTRUCTION(words) {
  i64 first = op.num("first"), n = op.num("n"), all = words().size() / 8;
  if (first + n > all) fail("the file has too few words");
  F* out = View(op["out"]).shared(n);
  for (i64 i = 0; i < n; i++) {
    i128 x = 0;
    for (int d = 8; d--;) x = x * 256 + (int8_t)words()[d * all + first + i];
    out[i] = x;
  }
}
