// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Rows times rows: a CUTLASS product on all pairs of digits, whose epilogue joins them and hands the exact sums to
// a functor. The epilogue's frame is that of functions/ints/linear.cuh.
#pragma once
#pragma nv_diag_suppress 2908, 20012
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/gemm/device/gemm_universal_adapter.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"

#include "linear.h"

namespace super {

using cute::_0, cute::_1, cute::_2, cute::_4, cute::_8, cute::_128, cute::get, cute::make_tuple, cute::Shape;

constexpr int STAGED = 20;

DEVICE uint4 *staging() {
  __shared__ uint4 all[64][STAGED];
  return all[threadIdx.x / 4 % 64];
}

// Four neighbouring threads write runs of N words that follow one another. They first trade pieces, so that each
// instruction fills whole sectors of memory. "active" names the threads of the warp that call this.
template <int N> DEVICE void storeTogether(void *own, const u32 (&w)[N], u32 active) {
  constexpr int PIECES = N / 4;
  const int q = threadIdx.x % 4;
  uint4 *staged = staging(), *out = (uint4 *)own - (PIECES - 1) * q;
  UNROLL for (int first = 0; first < 4 * PIECES; first += STAGED) {
    UNROLL for (int i = 0; i < PIECES; i++) {
      const u32 at = PIECES * q + i - first;
      if (at < STAGED) staged[at] = make_uint4(w[4 * i], w[4 * i + 1], w[4 * i + 2], w[4 * i + 3]);
    }
    __syncwarp(active);
    UNROLL for (int i = 0; i < STAGED && first + i < 4 * PIECES; i += 4) out[first + i] = staged[i + q];
    __syncwarp(active);
  }
}

template <class Task> struct Frame {
  using EpilogueSchedule = cutlass::gemm::EpilogueDefault;
  using DispatchPolicy = EpilogueSchedule;
  using ThreadEpilogueOp = cutlass::epilogue::thread::LinearCombination<i32, 1, i32, i32>;
  using ElementC = i32;
  using ElementD = i32;
  using StrideC = cute::Stride<i64, _1, i64>;
  using StrideD = StrideC;
  using Arguments = Task;
  using Params = Task;
  struct SharedStorage {};

  static Params to_underlying_arguments(auto, const Task &task, void *) { return task; }
  static size_t get_workspace_size(auto...) { return 0; }
  static cutlass::Status initialize_workspace(auto...) { return cutlass::Status::kSuccess; }
  static bool can_implement(auto...) { return true; }

  Task task;
  HD Frame(const Task &task) : task(task) {}
};

// a has two digits and b two or three. Of a tile's sums a thread gets two rows, eight apart, in every 128, and two
// neighbouring columns in every eight. The operands are read in an order that makes these all digits of a row of a,
// and of RUN consecutive rows of b.
template <int DIGITS, class Use> struct Linear {
  static constexpr int REPEAT = DIGITS - 1, RUN = 32 / REPEAT;

  static auto shape(int m, int n, int length) {
    return make_tuple(make_tuple(8, 2, (m + 7) / 8), make_tuple(make_tuple(2, (n + RUN - 1) / RUN), DIGITS, RUN / 2), length, 1);
  }
  static auto stridesOfA(i64 length, i64 next) { return make_tuple(make_tuple(length, next, 8 * length), _1{}, _0{}); }
  static auto stridesOfB(i64 length, i64 next) { return make_tuple(make_tuple(make_tuple(length, RUN * length), next, 2 * length), _1{}, _0{}); }

  struct Task {
    Use use;
    int m, n;
  };

  using Adapter = cutlass::epilogue::collective::detail::Sm90TmaWarpSpecializedAdapter<Frame<Task>>;
  struct Epilogue : Adapter {
    using Adapter::Adapter;

    DEVICE auto store(auto, auto loads, auto, auto stores, auto, auto, auto where, const auto &sums, auto, int thread, auto &&...) {
      using Sum = typename Use::Sum;
      const bool padding = get<0, 0>(where) || get<0, 1>(where) || get<1, 1>(where) || get<1, 2>(where);
      const int j = RUN * (4 * get<1, 0, 1>(where) + thread % 4);
      UNROLL for (int r = 0; r < REPEAT; r++) {
        const int i = 64 * (REPEAT * get<0, 2>(where) + r) + thread / 4;
        Sum v[RUN];
        UNROLL for (int k = 0; k < RUN; k++) {
          i32 parts[DIGITS + 1] = {};
          UNROLL for (int d = 0; d < 2 * DIGITS; d++) parts[d / 2 + d % 2] += sums(2 * DIGITS * (RUN * r + (k & ~1)) + 2 * d + k % 2);
          std::make_unsigned_t<Sum> total = 0;
          UNROLL for (int d = 0; d <= DIGITS; d++) total += (Sum)parts[d] << 8 * d;
          v[k] = total;
        }
        const bool wanted = !padding && i < this->task.m && j < this->task.n;
        const u32 active = __ballot_sync(~0u, wanted);
        if (wanted) this->task.use(i, j, v, active);
      }
      return make_tuple(loads, stores);
    }
  };

  using Tile = Shape<Shape<_8, _2, cute::Int<8 * REPEAT>>, Shape<Shape<_2, _4>, cute::Int<DIGITS>, cute::Int<RUN / 2>>, _128>;
  using Loop = typename cutlass::gemm::collective::CollectiveBuilder<
      cutlass::arch::Sm90, cutlass::arch::OpClassTensorOp, i8, decltype(stridesOfA(0, 0)), 16, i8, decltype(stridesOfB(0, 0)), 16, i32, Tile,
      Shape<_2, _1, _1>, cutlass::gemm::collective::StageCountAutoCarveout<1024>, cutlass::gemm::KernelTmaWarpSpecializedCooperative>::CollectiveOp;
  using Device = cutlass::gemm::device::GemmUniversalAdapter<cutlass::gemm::kernel::GemmUniversal<decltype(shape(0, 0, 0)), Loop, Epilogue>>;

  // Calls use(i, j, sums, active) for row i < m of a and RUN rows of b from j < n on. Both are read to a multiple of 32 rows.
  static void run(Card &c, cudaStream_t stream, Rows a, Rows b, int m, int n, int length, Use use) {
    typename Device::Arguments args{cutlass::gemm::GemmUniversalMode::kGemm, shape(m, n, length),
                                    {a.p, stridesOfA(length, a.next), b.p, stridesOfB(length, b.next)}, {use, m, n}};
    using Order = decltype(args.scheduler.raster_order);
    args.hw_info.sm_count = c.sms;
    args.scheduler.raster_order = DIGITS == 2 ? Order::AlongN : Order::AlongM;  // along the weights
    args.scheduler.max_swizzle_size = std::min(m, n) * length > 4 << 20 ? 8 : 1;
    REQUIRE(a.digits == 2 && b.digits == DIGITS && length % 16 == 0 && length <= 1 << 15);
    REQUIRE(!Device::get_workspace_size(args) && Device().run(args, nullptr, stream) == cutlass::Status::kSuccess);
  }
};

}  // namespace super
