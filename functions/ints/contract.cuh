// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// CUTLASS's byte product on operands with several modes, ending in a custom epilogue.
// prover/CUTLASS.md says what is CUTLASS's.
#pragma once
#pragma nv_diag_suppress 2908, 20012
#include "cutlass/cutlass.h"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/gemm/device/gemm_universal_adapter.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"
// CUTLASS has a Step of its own, so it must come before machine.h.
#include "common.cuh"

namespace ints {

using cute::_0, cute::_1, cute::_2, cute::_4, cute::_8, cute::_32, cute::_64, cute::_128, cute::Int, cute::get, cute::tuple;
namespace GMMA = cute::GMMA;

// An epilogue may ask for shared memory, and for registers that last from one tile to the next.
template <class End> struct Memory {
  struct Shared {};
  struct Own {};
};
template <class End> requires requires { typename End::Shared; } struct Memory<End> : End {};

DEVICE void meetInEpilogue() { cutlass::arch::NamedBarrier::sync(256, 0); }  // both warp groups of a cooperative loop

// Calls end(sums, tile, thread). sums(4 j + 2 e + d) is the tile's row 16 warp + 8 e + lane / 4 and column
// 8 j + 2 (lane % 4) + d. Further blocks of rows follow.
template <class End> struct TileEnd {
  using DispatchPolicy = cutlass::gemm::EpilogueDefault;
  using ThreadEpilogueOp = cutlass::epilogue::thread::LinearCombination<i32, 1, i32, i32>;
  using ElementC = i32;
  using ElementD = i32;
  using StrideC = cute::Stride<i64, cute::_1, i64>;
  using StrideD = StrideC;
  using GmemTiledCopyC = void;
  using GmemTiledCopyD = void;
  using SharedStorage = typename Memory<End>::Shared;
  using Arguments = End;
  using Params = End;

  static Params to_underlying_arguments(const auto &, const End &end, void *) { return end; }
  static size_t get_workspace_size(const auto &...) { return 0; }
  static cutlass::Status initialize_workspace(const auto &...) { return cutlass::Status::kSuccess; }

  const End &end;
  typename Memory<End>::Own own{};

  HD TileEnd(const End &end) : end(end) {}
};

template <class End, class Adapter = cutlass::epilogue::collective::detail::Sm90TmaWarpSpecializedAdapter<TileEnd<End>>> struct Epilogue : Adapter {
  using Adapter::Adapter;

  DEVICE auto store(auto, auto loads, auto, auto stores, auto, auto, auto tile, const auto &sums, auto, int thread, auto &shared, auto...) {
    if constexpr (std::is_empty_v<typename Adapter::SharedStorage>) {
      this->end(sums, tile, thread);
    } else {
      this->end(sums, tile, thread, shared, this->own);
    }
    return cute::make_tuple(loads, stores);
  }
};

// Takes a list of tiles in its order, for one slot after the other. Each has some turns, whose heads lie a step apart.
// Rows and columns have three modes, and the batch is (head, slot).
struct ListedTiles : cutlass::gemm::kernel::detail::PersistentTileSchedulerSm90 {
  using Base = PersistentTileSchedulerSm90;
  struct List {
    const int4 *tiles;  // row, column, head, and a number for the epilogue
    u32 count, slots, turns = 1, step = 0;
  };
  struct Arguments : Base::Arguments {
    List list;
  };
  struct Params : Base::Params {
    List list;
  };
  struct Walk {
    u32 at = 0, slot = 0, left = 0;
    int4 tile{};

    // Returns the turn.
    DEVICE u32 next(const List &list) {
      tile.z += list.step;
      if (!left) {
        const u32 own = blockIdx.x + blockIdx.y * gridDim.x;
        for (; at + own >= list.count; at -= list.count) slot++;
        tile = __ldg(list.tiles + (at + own)), left = list.turns, at += gridDim.x * gridDim.y;
      }
      return list.turns - left--;
    }
  };
  // By modes, which spares CUTLASS its divisions.
  using Flat = Base::WorkTileInfo;
  struct WorkTileInfo : Flat {
    tuple<int, int, int> M_idx, N_idx;
    tuple<int, int> L_idx;
  };

  static Params to_underlying_arguments(auto shape, auto tile, auto cluster, const auto &card, const Arguments &a, auto...) {
    return {Base::to_underlying_arguments(shape, tile, cluster, card, {1, RasterOrderOptions::AlongN}), a.list};
  }

  List list;
  Walk walk;

  DEVICE ListedTiles(const Params &p) : list(p.list) {}
  template <class Cluster> DEVICE WorkTileInfo initial_work_tile_info(Cluster) {
    walk.next(list);
    return {{0, 0, 0, walk.slot < list.slots}, {0, 0, walk.tile.x}, {0, walk.tile.y, 0}, {walk.tile.z, (int)walk.slot}};
  }
  template <class... Unused> DEVICE auto fetch_next_work(Unused &&...) { return cute::make_tuple(initial_work_tile_info(0), true); }
};

// The library's order. With a split, each tile comes twice: first with the depth from that step on, then with the rest.
struct Twice : cutlass::gemm::kernel::detail::PersistentTileSchedulerSm90 {
  using Base = PersistentTileSchedulerSm90;
  enum { EARLY = 1 };  // in place of a tile's batch
  struct Arguments : Base::Arguments {
    int split;
  };
  struct Params : Base::Params {
    int split, depth;
  };
  using Where = Base::WorkTileInfo;
  struct WorkTileInfo : Where {
    int first, end;
  };

  static Params to_underlying_arguments(auto shape, auto tile, auto cluster, const auto &card, const Arguments &a, auto...) {
    return {Base::to_underlying_arguments(shape, tile, cluster, card, a), a.split, (int)ceilDiv(get<2>(shape), get<2>(tile))};
  }
  static DEVICE int get_work_k_tile_start(const WorkTileInfo &w) { return w.first; }
  template <class... Unused> static DEVICE int get_work_k_tile_count(const WorkTileInfo &w, Unused...) { return w.end - w.first; }

  const Params &p;

  DEVICE Twice(const Params &p) : Base(p), p(p) {}
  template <class Cluster> DEVICE WorkTileInfo initial_work_tile_info(Cluster) {
    const Where w = get_current_work();
    return {{w.M_idx, w.N_idx, p.split > 0, w.is_valid()}, p.split, p.depth};
  }
  template <class... Unused> DEVICE auto fetch_next_work(WorkTileInfo w, Unused &&...) {
    if (w.L_idx) return cute::make_tuple(WorkTileInfo{{w.M_idx, w.N_idx, 0, true}, 0, p.split}, true);
    advance_to_next_work();
    return cute::make_tuple(initial_work_tile_info(0), true);
  }
};

using Raster = cutlass::gemm::kernel::detail::RasterOrderOptions;

// The library's largest swizzle that adds few empty tiles, for so many clusters down and across.
inline int swizzleFor(i64 m, i64 n) {
  int size = 8;
  while (50 * roundUp(m, size) * roundUp(n, size) > 51 * m * n) size /= 2;
  return size;
}

// Kind names the types Shape, Tile, Cluster, StrideA, StrideB, Schedule and Order (ListedTiles, Twice or void), and
// SwizzleA, how a tile of A lies in shared memory. It is also the epilogue.
template <class Kind, class A = i8> class Contraction {
  using Tile = typename Kind::Tile;
  using Flat = typename cutlass::gemm::collective::CollectiveBuilder<
      cutlass::arch::Sm90, cutlass::arch::OpClassTensorOp, A, cutlass::layout::RowMajor, 16, i8, cutlass::layout::ColumnMajor, 16, i32,
      decltype(cute::product_each(Tile{})), typename Kind::Cluster,
      cutlass::gemm::collective::StageCountAutoCarveout<1023 + sizeof(typename Memory<Kind>::Shared)>, typename Kind::Schedule>::CollectiveOp;
  using Loop = cutlass::gemm::collective::CollectiveMma<
      typename Flat::DispatchPolicy, Tile, A, typename Kind::StrideA, i8, typename Kind::StrideB, typename Flat::TiledMma,
      typename Flat::GmemTiledCopyA, typename Kind::SwizzleA, void, cute::identity,
      typename Flat::GmemTiledCopyB, typename Flat::SmemLayoutAtomB, void, cute::identity>;
  using Kernel = cutlass::gemm::kernel::GemmUniversal<typename Kind::Shape, Loop, Epilogue<Kind>, typename Kind::Order>;

 public:
  static Step prepare(Card &c, const Kind &end, typename Kind::Shape shape, const A *a, typename Kind::StrideA strideA, const i8 *b,
                      typename Kind::StrideB strideB, typename Kernel::TileSchedulerArguments order = {}) {
    if (c.sizing) return [] {};
    typename Kernel::Arguments arguments{cutlass::gemm::GemmUniversalMode::kGemm, shape, {a, strideA, b, strideB}, end, {}, order};
    arguments.hw_info.sm_count = c.sms, arguments.hw_info.max_active_clusters = c.sms / cute::size(typename Kind::Cluster{});
    auto gemm = std::make_shared<cutlass::gemm::device::GemmUniversalAdapter<Kernel>>();
    REQUIRE(gemm->initialize(arguments) == cutlass::Status::kSuccess);
    auto described = [](const auto &load) { return *(const u64 *)load.get_tma_descriptor() != 0; };
    REQUIRE(described(gemm->params().mainloop.tma_load_a) && described(gemm->params().mainloop.tma_load_b));
    return [gemm, &c] { REQUIRE(gemm->run(c.stream) == cutlass::Status::kSuccess); };
  }
};

}  // namespace ints

template <class Arch, class Tile, class Cluster, uint32_t STAGES>
struct cutlass::gemm::kernel::detail::TileSchedulerSelector<ints::ListedTiles, Arch, Tile, Cluster, STAGES> {
  using Scheduler = ints::ListedTiles;
};
template <class Arch, class Tile, class Cluster, uint32_t STAGES>
struct cutlass::gemm::kernel::detail::TileSchedulerSelector<ints::Twice, Arch, Tile, Cluster, STAGES> {
  using Scheduler = ints::Twice;
};
