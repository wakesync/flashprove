// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The products of product.cu, compiled again for odd moduli.
#pragma nv_diag_suppress 2908, 20012
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/gemm/device/gemm_universal_adapter.h"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"

#include "odd_product.cuh"

#define floats bf16
#include "product.cu"
