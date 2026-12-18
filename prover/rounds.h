// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The host's side of a sum-check (spec/MACHINE.md, section 6): masks, messages, coins and outputs.
// Every card's thread makes the same calls.
#pragma once
#include "machine.h"

// Every card's elements, card after card, and their totals. Neither touches a GPU.
PER_FIELD std::vector<Fe> gatherOnHost(Card &c, const std::vector<Fe> &mine);
PER_FIELD std::vector<Fe> totalOnHost(Card &c, const std::vector<Fe> &mine);

void useSpareTime(Card &c);  // spare.cpp

// Sends a message, with filler up to so many elements, and does the work.
PER_FIELD void sendTurns(Card &c, std::vector<Fe> message, size_t fill, int work);

// Host memory that kernels can reach. The sizing pass grows it, so the addresses of the second pass stay good.
struct PER_FIELD PinnedElements {
  Fe *data = nullptr;
  size_t capacity = 0;
  Fe *atLeast(size_t n);
};

class PER_FIELD Rounds {
 public:
  // While loading. Takes the number of rounds, their degree and, for every entry of coef, whether its operand is masked.
  Rounds(Card &c, const Json &j, int k, int degree, std::vector<bool> masked = {false});

  // Asks the card for the masks. Call it before launching the first round's kernels.
  void start();
  // Sends mu and draws eps, unless that is done or the line is bare. It can be called while those kernels run; next() calls it too.
  void open();
  // Takes this card's share of the summands' round polynomial, from X^0 up, and returns the round's coin.
  Fe next(std::vector<Fe> share);
  // Steps 3 and 4. Takes a masked operand's v_u, pi c_S for a linear one, and pi times the other summands' total.
  void finish(std::vector<Fe> ends, Fe products = {});

  Fe xi(int u) const { return masks[sigmas() + u]; }
  Fe bend() const { return r[k - 1] * r[k - 1] - r[k - 1]; }
  void report(const std::string &what, Fe value) const;  // a line of --balance

  bool balance, bare;  // A bare line has no masks: all count as 0, and eps as 1.
  std::vector<Fe> r, coef;

 private:
  // The mask polynomial's part with one exponent e, around the current round.
  struct Part {
    Fe early;  // the sum of sigma[i][e] r_i r_(i+1) ..., over the i so far
    Fe bound;  // P_e's terms at the coins so far
    // Entry i sums sigma[i..k][e]'s monomials over the variables from i on: alone, and times P_e's terms in those.
    std::vector<Fe> late, lateTerms;
  };
  static constexpr int STEEP = 5;  // rounds
  int variables(int e) const { return e < degree ? k : STEEP; }  // of P_e
  int sigmasBefore(int i) const { return i * degree + std::min(i, STEEP + 1) * (steep - degree); }
  int sigmas() const { return sigmasBefore(k + 1) + last - degree; }
  Fe sigmaLast(int e) const { return masks[sigmasBefore(k + 1) + e - degree]; }  // of X_(k-1)^(e+1)
  Fe sigma(int i, int e) const { return masks[sigmasBefore(i) + e]; }
  bool hasTerm(int a, int e) const { return e && a < variables(e); }
  void send(const std::vector<Fe> &message) { sendTurns(c, message, fills.empty() ? 0 : fills[sent++ % fills.size()], work); }

  Card &c;
  std::string tag;
  int k, degree, steep, last, work;
  std::vector<i64> fills;
  size_t sent = 0;
  std::vector<bool> masked;
  Fe *masksIn, *rOut, *coefOut, *maskwOut, *pinned;
  Fe *phi;   // null without --check
  Mail mail;
  Fe eps;  // 0 until it is drawn
  Fe T;    // the verifier's, without eps phi, which would come out as phi again
  std::vector<Fe> masks;
  std::vector<Part> parts;

  // Samples that go along with the rounds.
  int along;
  Fe *alongIn[3], *toldOut;
  std::vector<Fe> values, told;
  void addSlopes(std::vector<Fe> &message);
  Fe lastOnes;  // the sum of sigmaLast
};
