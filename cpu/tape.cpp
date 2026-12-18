// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The tape: MACHINE.md, section 17. The inputs come from a verifier's run on the proof so far.
#include "machine.h"

INSTRUCTION(handover) {
  const string prefix = options["proof"] + ".begun", file = options["proof"] + ".inputs";
  anew(file);
  if (op.find("folder") && op["folder"].text.find("..") + 1) fail("no such folder");
  write_file(prefix, transcript.proof);
  for (auto& [name, value] : options) setenv(("O_" + name.substr(name.rfind('-') + 1)).c_str(), value.c_str(), 1);  // The shell reads no path as code.
  string command = R"("$O_verifier" "$O_program.thin" "$O_proof.begun" --keep "$O_keep" --inputs > "$O_proof.inputs")";
  if (options.count("--second")) command += R"( --head "safeguard=$O_second/safeguard.index" --names "safeguard=$O_second/public/safeguard.names")";
  if (header.find("index")) command += options.count("--index") ? R"( --seal "$O_index/index.seal")" : R"( --seal "$O_keep/index.seal")";
  if (options.count("--layout")) command += R"( --layout "$O_layout")";
  if (WEXITSTATUS(system(command.c_str())) != 4) fail("no inputs");
  const string x = read_file(file), steps = read_file(options["--weights"] + "/" + (op.find("folder") ? op["folder"].text : "tape") + "/steps");
  remove(prefix.c_str()), remove(file.c_str());

  const Json& tape = header["tape"];
  const i64 U = 1ll << tape.num("unit"), outputs = cards * tape.num("outputs"), fan[] = {16, 2, 1, 0};
  i64 cell[5] = {}, gate[5] = {}, done[] = {outputs, 0, 0};
  for (int b = 0; b < 4; b++) cell[b + 1] = cell[b] + U * tape.nums("blocks")[b], gate[b + 1] = gate[b] + fan[b] * (cell[b + 1] - cell[b]);
  const i64 room = 1ll << log2_up(cell[4]), G = gate[4];
  F* W = View(op["cells"]).shared(cards * room);
  const u32* a = View(op["addresses"]).run<u32>("list", 0, 2 * cards * G);
  std::fill_n(W, cards * room, F(0));
  if (x.size() / 16 > cards * (cell[4] - cell[3])) fail("too many inputs");
  for (i64 r = 0; r < x.size() / 16; r++) W[r % cards * room + cell[3] + r / cards].v = item<u128>(x, r);
  for (i64 k = 0, n = U * tape.num("words", 0); k < cards && n; k++) std::copy_n(View(op["words"]).shared(cards * n) + k * n, n, W + k * room + cell[4] - n);
  auto records = [&](int b, i64 from, i64 to) {
    if (to > cards * (cell[b + 1] - cell[b])) fail("a block is too small");
    for (i64 r = from; r < to; r++)
      for (i64 k = r % cards, i = gate[b] + r / cards * fan[b], end = i + fan[b]; i < end; i++)
        W[k * room + cell[b] + r / cards] += W[a[2 * k * G + i] % (cards * room)] * W[a[(2 * k + 1) * G + i] % (cards * room)];
  };
  for (i64 step = 0; step < steps.size() / 16; step++)
    for (int b = 3; b--;) records(b, done[b], item<u32>(steps, 4 * step + 1 + b)), done[b] = item<u32>(steps, 4 * step + 1 + b);
  records(0, 0, outputs);
  if (!options.count("--check")) return;

  for (int k = 0; k < cards; k++) {
    std::copy_n(W + k * room + cell[3], buffer(op["x"]).n, View(op["x"]).field(k, buffer(op["x"]).n));
    const F* out = W + k * room;
    for (auto& part : op["outs"]) {
      if (memcmp(out, View(part["spot"]).field(k, part.num("n")), 16 * part.num("n"))) fail("the tape gives other weights");
      out += part.num("n");
    }
  }
  if (W[outputs / cards - 1].v != View(op["phi"]).shared(1)->v) fail("the tape gives another phi");
}

INSTRUCTION(feed) {}
