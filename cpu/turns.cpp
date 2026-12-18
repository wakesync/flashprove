// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Turns: MACHINE.md, section 10.
#include "machine.h"

INSTRUCTION(reveal) {}

template <class F>
void take_turns(const Json& op, vector<F> message, int number) {
  static u64 fillers;
  size_t fill = op.find("fills") ? op.nums("fills").at(number) : op.num("fill", message.size());
  while (message.empty() || message.size() % fill) message.push_back(element<F>(secret_keys["proof"], fillers++));
  for (size_t i = 0; i < message.size(); i += fill) {
    transcript.send(bytes_of(&message[i], fill));
    transcript.work(op.num("work"));
  }
}
template void take_turns(const Json&, vector<F>, int);
#ifdef CHAIN
template void take_turns(const Json&, vector<G>, int);
#endif

INSTRUCTION(turns) {
  for (i64 i = 0; i < op.num("n"); i++) take_turns<F>(op, {});
}
