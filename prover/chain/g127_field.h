// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The field G under the names of field.h, of which this is a part, for the sources that define MOD_G.
//
#pragma once

HD Bin inG(Fe a) { return {a.lo, a.hi}; }
HD Fe fromG(Bin a) { return {a.lo, a.hi}; }

HD constexpr u128 fieldSize() { return SIZE_OF_G; }
HD Fe fromSigned(i128 x) { return Fe{u64(x) & 1}; }
HD Fe operator+(Fe a, Fe b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
HD Fe operator-(Fe a, Fe b) { return a + b; }
HD Fe mulAdd(Fe a, Fe b, Fe c) { return fromG(mulAdd(inG(a), inG(b), inG(c))); }
HD Fe reduceShort(u128 low, u64) { return narrow(low % SIZE_OF_G); }  // reads sixteen bytes in G
HD Fe signedScale(Fe scale) { return scale; }

struct Acc : BinAcc {
  HD void add(Fe a, Fe b) { BinAcc::add(inG(a), inG(b)); }
  HD Fe value() const { return fromG(BinAcc::value()); }
};
