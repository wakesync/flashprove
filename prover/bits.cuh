// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Products of 0/1 matrices by CUTLASS's loop.
//
// CUTLASS.md says what is CUTLASS's.
#pragma once
#include <cute/tensor.hpp>
#include <cutlass/gemm/dispatch_policy.hpp>
#include <cutlass/gemm/collective/collective_mma_decl.hpp>
#include <cutlass/gemm/collective/sm80_mma_multistage.hpp>
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"

#include "machine.h"

// The 1-bit instruction, described to CUTLASS as one on 32-bit words, so that its loop reads a table as it lies.
namespace cute {
struct CommonBits : SM80_16x8x256_S32U1U1S32_TN_ANDPOPC {};
template <> struct MMA_Traits<CommonBits> : MMA_Traits<SM80_16x8x8_F32TF32TF32F32_TN> {
  using ValTypeA = u32;
  using ValTypeB = u32;
  using ValTypeC = i32;
  using ValTypeD = i32;
};
}  // namespace cute

namespace bits {
using namespace cute;

using Fetch = Copy_Atom<SM80_CP_ASYNC_CACHEGLOBAL<uint128_t>, u32>;

// Two layouts for a side of the product. In the first, a place's N words lie together, and ABREAST threads fetch them.
// They are staged SHIFT words further on than usual.
template <int N, class Piece, int ABREAST, int SHIFT = 0> struct ByPlace {
  static constexpr int SIZE = N, GRAIN = 8;
  template <int THREADS> using Copy = decltype(make_tiled_copy(Fetch{}, Layout<Shape<Int<ABREAST>, Int<THREADS / ABREAST>>>{}, Layout<Shape<_4, _1>>{}));
  using Staged = ComposedLayout<Swizzle<2, 3, 2>, Int<SHIFT>, Layout<Shape<_32, _8>>>;
  using Load = Copy_Atom<UniversalCopy<Piece>, u32>;
  const u32 *words;
  i64 stride;
  int used;
  __device__ auto strides(auto depth) const { return make_stride(_1{}, stride, depth * stride); }
};

// In the second, a column's words of one step lie together.
struct ByStep {
  static constexpr int SIZE = 128, GRAIN = 16, used = SIZE;
  template <int THREADS> using Copy = decltype(make_tiled_copy(Fetch{}, Layout<Shape<Int<THREADS / 4>, _4>, Stride<_4, _1>>{}, Layout<Shape<_1, _4>>{}));
  using Staged = decltype(composition(Swizzle<2, 2, 3>{}, Layout<Shape<_8, _16>, Stride<_16, _1>>{}));
  using Load = Copy_Atom<SM75_U32x4_LDSM_N, u32>;
  const u32 *words;
  __device__ auto strides(auto depth) const { return make_stride(depth, _1{}, Int<SIZE>{} * depth); }
};

// DOWN x ACROSS warps run CUTLASS's loop, DEPTH places a step. A thread then has four counts of each *patch* of 16 DOWN
// left rows and 8 ACROSS right rows. If wanted(the patch's corner), it calls use(m, n, the counts of left row m with
// right rows n and n + 1). Other patches aren't used.
template <int DOWN, int ACROSS, int DEPTH, int STAGES, class Left, class Right>
__device__ __forceinline__ void multiply(Left left, Right right, int places, auto order, u32 *stages, auto wanted, auto use) {
  constexpr int THREADS = 32 * DOWN * ACROSS;
  using Mma = TiledMMA<MMA_Atom<CommonBits>, Layout<Shape<Int<DOWN>, Int<ACROSS>, _1>>,
                       Tile<Layout<Shape<_8, _2, Int<DOWN>>, Stride<_2, _1, _16>>, Int<ACROSS * Right::GRAIN>, _8>>;
  using Area = Shape<Int<Left::SIZE>, Int<Right::SIZE>>;
  using Depth = Int<DEPTH>;
  using Loop = cutlass::gemm::collective::CollectiveMma<
      cutlass::gemm::MainloopSm80CpAsync<STAGES>, decltype(append(Area{}, Depth{})),
      u32, decltype(left.strides(Depth{})), u32, decltype(right.strides(Depth{})), Mma,
      typename Left::template Copy<THREADS>, typename Left::Staged, typename Left::Load, identity,
      typename Right::template Copy<THREADS>, typename Right::Staged, typename Right::Load, identity>;

  static_assert(DEPTH % size<1>(typename Left::template Copy<THREADS>::Tiler_MN{}) == 0);

  int steps = (places + DEPTH - 1) / DEPTH;
  __builtin_assume(steps > 0);
  auto tensor = [&]<class Side>(Side side) {
    asm("" : "+l"(side.words));  // or the loop works this address out anew for each fetch
    return make_tensor(make_gmem_ptr(side.words), make_shape(Int<Side::SIZE>{}, Depth{}, steps), side.strides(Depth{}));
  };
  auto edges = make_tuple(+left.used, +right.used, places - steps * DEPTH);
  auto counts = partition_fragment_C(Mma{}, Area{});
  clear(counts);
  Loop{}(counts, tensor(left), tensor(right), counts, order, steps, edges, threadIdx.x, (char *)stages);

  auto where = Mma{}.get_thread_slice(threadIdx.x).partition_C(make_identity_tensor(Area{}));
#pragma unroll
  for (int i = 0; i < size(counts); i += 2) {
    constexpr int PATCHES = Left::SIZE / 16 / DOWN;
    if (wanted(i / 4 % PATCHES * 16 * DOWN, i / 4 / PATCHES * 8 * ACROSS)) use(get<0>(where(i)), get<1>(where(i)), make_uint2(counts(i), counts(i + 1)));
  }
}

}  // namespace bits
