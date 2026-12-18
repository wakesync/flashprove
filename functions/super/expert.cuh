// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A CUTLASS product of bytes for one expert.
#pragma once
#include "linear.cuh"

namespace super {

// A tile has 128 rows of a for each team of 128 threads that works on it. Single teams take turns, so that one's
// epilogue runs beside the other's product. Four neighbouring threads, a quad, share four rows of a.
template <int TEAMS> struct Quads {
  static constexpr int QUADS = 32 * TEAMS;
  using Schedule = std::conditional_t<TEAMS == 1, cutlass::gemm::KernelTmaWarpSpecializedPingpong, cutlass::gemm::KernelTmaWarpSpecializedCooperative>;

  static DEVICE int row(int quad, int k) { return k / 2 * 2 * QUADS + quad / 8 * 16 + k % 2 * 8 + quad % 8; }
  // A thread has N sums of its row k: two neighbouring columns in every eight.
  template <int N> static DEVICE i32 sum(const auto &sums, int k, int i) { return sums(k / 2 * 2 * N + i / 2 * 4 + k % 2 * 2 + i % 2); }
};

// Calls use(where, sums, thread) for each tile. The experts' rows are those of a if Use::SIDE is 0, else those of b.
template <class Use> struct OfExpert {
  static constexpr int SIDE = Use::SIDE;
  using Loop = typename cutlass::gemm::collective::CollectiveBuilder<
      cutlass::arch::Sm90, cutlass::arch::OpClassTensorOp, i8, typename Use::StridesOfA, 16, typename Use::ByteOfB, typename Use::StridesOfB, 16, i32,
      typename Use::TileShape, Shape<cute::Int<1 + SIDE>, cute::Int<2 - SIDE>, _1>,
      cutlass::gemm::collective::StageCountAutoCarveout<Use::STAGING + 1024>, typename Use::Schedule>::CollectiveOp;

  using Adapter = cutlass::epilogue::collective::detail::Sm90TmaWarpSpecializedAdapter<Frame<Use>>;
  struct Epilogue : Adapter {
    using Adapter::Adapter;

    DEVICE auto store(auto, auto loads, auto, auto stores, auto, auto, auto where, const auto &sums, auto, int thread, auto &&...) {
      this->task(where, sums, thread);
      return make_tuple(loads, stores);
    }
  };

  static void run(Card &c, auto shape, typename Loop::Arguments operands, int swizzle, Use use) {
    using Device = cutlass::gemm::device::GemmUniversalAdapter<cutlass::gemm::kernel::GemmUniversal<decltype(shape), Loop, Epilogue>>;
    typename Device::Arguments args{cutlass::gemm::GemmUniversalMode::kGemm, shape, operands, use};
    using Order = decltype(args.scheduler.raster_order);
    args.hw_info.sm_count = c.sms;
    args.scheduler.raster_order = SIDE ? Order::AlongM : Order::AlongN;  // along the weights
    args.scheduler.max_swizzle_size = swizzle;
    REQUIRE(!Device::get_workspace_size(args) && Device().run(args, nullptr, c.stream) == cutlass::Status::kSuccess);
  }
};

}  // namespace super
