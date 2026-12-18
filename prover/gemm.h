// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Products of byte matrices, by cuBLASLt.
#pragma once
#include <cublasLt.h>

#include "machine.h"

// out[i n + j] = sum over l < k of a[i lda + l] * b[j ldb + l], for i < m and j < n.
// n, k, the strides and the addresses are multiples of 16.
struct GemmShape {
  i64 m, n, k, lda = k, ldb = k;
  i64 batch = 1, strideA = 0, strideB = 0, strideOut = m * n;
  bool doubles = false, turned = false;  // doubles in place of bytes; their b may lie as b[l ldb + j]

  auto operator<=>(const GemmShape &) const = default;
};

class Gemm {
  static constexpr size_t WORKSPACE = 32 << 20;
  struct Library {
    cublasLtHandle_t handle;
    void *workspace;
    std::map<GemmShape, Gemm> known;

    Library() { check(cublasLtCreate(&handle)), CUDA(cudaMalloc(&workspace, WORKSPACE)); }
  };
  static void check(cublasStatus_t status) {
    if (status) fail("cuBLASLt: %s", cublasLtGetStatusString(status));
  }

  Library *library;
  cublasLtMatmulDesc_t operation;
  cublasLtMatrixLayout_t a, b, out;
  cublasLtMatmulHeuristicResult_t choice;

 public:
  // While loading. The products of a track share one workspace.
  static const Gemm *prepare(Card &c, const GemmShape &s) {
    Library &library = c.state<std::map<int, Library>>()[c.track];
    if (library.known.empty()) alsoWipe(c, library.workspace, WORKSPACE);
    return &library.known.try_emplace(s, &library, s).first->second;
  }

  // A product that may go to a side needs its own.
  void *ownWorkspace(Card &c) const { return c.scratch<u8>(choice.workspaceSize); }

  template <class T> void run(const void *x, const void *y, T *z, cudaStream_t stream, void *own = nullptr) const {
    T one = 1, zero = 0;
    check(cublasLtMatmul(library->handle, operation, &one, y, b, x, a, &zero, z, out, z, out, &choice.algo,
                         own ? own : library->workspace, own ? choice.workspaceSize : WORKSPACE, stream));
  }

  Gemm(Library *library, const GemmShape &s) : library(library) {
    auto layout = [batch = (int)s.batch](cudaDataType type, i64 length, i64 rows, i64 ld, i64 stride) {
      cublasLtMatrixLayout_t l;
      check(cublasLtMatrixLayoutCreate(&l, type, length, rows, ld));
      check(cublasLtMatrixLayoutSetAttribute(l, CUBLASLT_MATRIX_LAYOUT_BATCH_COUNT, &batch, sizeof batch));
      check(cublasLtMatrixLayoutSetAttribute(l, CUBLASLT_MATRIX_LAYOUT_STRIDED_BATCH_OFFSET, &stride, sizeof stride));
      return l;
    };
    const cudaDataType factors = s.doubles ? CUDA_R_64F : CUDA_R_8I, sums = s.doubles ? CUDA_R_64F : CUDA_R_32I;
    a = layout(factors, s.k, s.m, s.lda, s.strideA);
    b = layout(factors, s.turned ? s.n : s.k, s.turned ? s.k : s.n, s.ldb, s.strideB);
    out = layout(sums, s.n, s.m, s.n, s.strideOut);
    cublasOperation_t transposed = s.turned ? CUBLAS_OP_N : CUBLAS_OP_T;
    check(cublasLtMatmulDescCreate(&operation, s.doubles ? CUBLAS_COMPUTE_64F : CUBLAS_COMPUTE_32I, sums));
    check(cublasLtMatmulDescSetAttribute(operation, CUBLASLT_MATMUL_DESC_TRANSA, &transposed, sizeof transposed));

    cublasLtMatmulPreference_t wish;
    auto ask = [&](auto what, auto value) { check(cublasLtMatmulPreferenceSetAttribute(wish, what, &value, sizeof value)); };
    check(cublasLtMatmulPreferenceCreate(&wish));
    ask(CUBLASLT_MATMUL_PREF_MAX_WORKSPACE_BYTES, WORKSPACE);
    ask(CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES, 16u), ask(CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES, 16u);
    ask(CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES, 16u), ask(CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES, 16u);
    int found = 0;
    check(cublasLtMatmulAlgoGetHeuristic(library->handle, operation, b, a, out, out, wish, 1, &choice, &found));
    check(cublasLtMatmulPreferenceDestroy(wish));
    REQUIRE(found);
  }
};
