// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The first rounds of a sum-check on the entrywise product of two integer arrays, or on the square of one.
#pragma once
#include "sumcheck.h"

// Made at load. In every batch: message() and bind() for each of its rounds, then fold() for each int or coded operand.
struct IntegerRounds {
  // How many of the summand's variables it binds, from the first, and never all.
  // No field operand has more than six of them.
  int rounds;
  // The variables before which it waits for the card. If it lists them, its kernels but fold()'s run beside other summands'.
  std::vector<int> stops;

  // Launches its first kernels, unless message() does.
  virtual void start() {}
  // This card's round polynomial for the product of all operands, from X^0 up, without masks or missing variables.
  virtual std::vector<Fe> message() = 0;
  virtual void bind(Fe r) = 0;
  // Writes an int operand at the coins so far, row-major and without gaps.
  virtual void fold(int operand, Fe *out) = 0;
  // While loading: where a fold will go, and then that all of the sum-check is planned.
  virtual void willFold(int operand, Fe *out) {}
  virtual void ready() {}
  virtual bool folds(int operand) const { return false; }  // a field operand too
  virtual ~IntegerRounds() = default;
};

// Null if the summand isn't of this kind.
std::unique_ptr<IntegerRounds> integerRounds(Card &c, const Summand &summand);

// A function's own come first, and modulo q they are all.
#define FIRST_ROUNDS(name) OFFER(std::unique_ptr<IntegerRounds>, rounds_##name, const Summand &, summand)
