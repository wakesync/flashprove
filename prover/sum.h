// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "sum", for other instructions to build on. Here every card sums for itself.
#pragma once
#include "forms.h"
#include "views.h"

struct PER_FIELD Sum {
  Dims dims;
  View out;
  std::vector<View> in;
  Fe scale{1};  // a kernel reads it through signedScale
  bool add = false, sparse = false;
};

// Whether two kept indices may name one entry of the output.
inline bool mayMeet(const Sum &s) {
  i64 span = 0;
  for (int d : memoryOrder(s.dims, s.out)) {
    i64 stride = std::abs(s.out.stride(d));
    if (listHas(s.out, d) || (stride && stride <= span)) return true;
    span += stride * (s.dims[d] - 1);
  }
  return false;
}

// On a shared buffer of which each card holds only its own term.
struct InParts {
  bool is;
};

// On a buffer that one sum fills: so many neighbours at a time are equal.
struct EqualRuns {
  i64 run = 1;
};

#define SUM_PATH(name) OFFER(Step, sum_##name, const Sum &, s)

// Tries those paths, then prepareFold, then the general path.
Step prepareSum(Card &c, Sum s);
Step prepareGeneralSum(Card &c, Sum s);
// The fast paths for one large int operand or a pair of forms, or no step if none fits. The sum is simplified and has some index.
Step prepareFold(Card &c, const Sum &s);
// Shortens the dims that run into an operand's padding (padding.h). The step, if any, zeroes what that leaves of out.
Step skipPadding(Card &c, Sum &s);
