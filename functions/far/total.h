// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the link's calls do in the total program.
//
#pragma once
#include "looks.cuh"

namespace far {

inline bool isTotal(const Card &c) { return c.config()["total"].flag(); }
Step totalReach(Card &c, const Json &j);
Step totalCodes(Card &c, const Json &j);
Step totalLay(Card &c, const Json &j);
Step totalRows(Card &c, const Json &bufs, const Frame &f, const Passes &looks);
Step totalKeys(Card &c, const Json &bufs, const Frame &f, const Passes &looks);
Step totalLook(Card &c, const Json &args, const Json &bufs, const Json &looks, Fe *out, i64 n);

}  // namespace far
