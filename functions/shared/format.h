// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Types and counts that several functions share.
#pragma once
#include <type_traits>

#include "padding.h"

namespace floats {

constexpr int EXPERTS = 256;

HD constexpr int digits(int bits) { return bits / 8 + 1; }

// The narrowest types for so many bits. Int has a sign besides.
template <int BITS> using Int = std::conditional_t<BITS < 32, i32, std::conditional_t<BITS < 64, i64, i128>>;
template <int BITS> using Unsigned = std::conditional_t<BITS <= 32, u32, std::conditional_t<BITS <= 64, u64, u128>>;

}  // namespace floats
