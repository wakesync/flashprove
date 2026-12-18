// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Products of lines by lines that never reach memory: CUTLASS's loop, with another schedule and epilogue (prover/chain/CUTLASS.md).
// The frame and the shuffled lines follow ints/linear.cuh and ints/contract.cuh.
//
// A square is 256 *kept* lines by 256 *passing* lines. Two blocks walk a *strip* of squares with the same kept lines,
// so sums over the passing lines can stay in registers. An End says what to do:
//
//   types Product, Column, Table and State, which may be Nothing
//   Strip strip(int number) const;
//   Visit visit(const Strip &, int at) const;   optional: which square comes at this step of a strip
//   Column column(int line) const;      what the epilogue needs of a passing line; a spare warp fetches it
//   const Table *table;                 unless Nothing; copied to shared memory
//   void operator()(Square<End> &, State &) const;     State lasts from square to square
#pragma once
#pragma nv_diag_suppress 2908, 20012
#include <cuda_pipeline.h>

#include <map>

#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/gemm/device/gemm_universal_adapter.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"
// CUTLASS has a Step of its own, so it must come before machine.h.
#include "squares.h"

namespace far {

using Persistent = cutlass::gemm::kernel::detail::PersistentTileSchedulerSm90;
struct TileWithDepth : Persistent::WorkTileInfo {
  int start, depth;
};

template <class End> class Squares {
  using Product = typename End::Product;
  using Column = typename End::Column;
  using Table = typename End::Table;
  using _0 = cute::_0;
  using _1 = cute::_1;
  template <int N> using Int = cute::Int<N>;
  template <class... T> using Tuple = cute::tuple<T...>;

  static constexpr int LINES = SIDE / 2;  // a block's

 public:
  // The batch coordinate of a tile moves no operand. It carries the strip's number and two flags.
  struct Order : Persistent {
    using OfSquares = void;
    struct Strips {
      End end;
      int count;
    };
    struct Arguments : Persistent::Arguments {
      Strips strips;
    };
    struct Params : Persistent::Params {
      Strips strips;
    };
    using WorkTileInfo = TileWithDepth;

    static Params to_underlying_arguments(auto, auto, auto, const auto &, const Arguments &a, auto...) { return {{}, a.strips}; }
    static dim3 get_grid_shape(const Params &p, auto, auto, auto, const auto &card, auto...) { return 2 * std::min(card.sm_count / 2, p.strips.count); }
    static DEVICE int get_work_k_tile_count(const WorkTileInfo &work, auto, auto) { return (work.depth + Product::SLICE - 1) / Product::SLICE; }
    static DEVICE int get_work_k_tile_start(const WorkTileInfo &work) { return work.start / Product::SLICE; }

    const Strips &strips;
    int number = blockIdx.x / 2, at = 0;
    Strip strip;

    DEVICE Order(const Params &p) : strips(p.strips), strip(p.strips.end.strip(number)) {}
    DEVICE WorkTileInfo get_current_work() const {
      const int flags = 2 * (at == 0) + (at == strip.count - 1);
      const Visit x = visitOf(strips.end, strip, at);
      return {{2 * x.kept + int(blockIdx.x % 2), x.passing, 4 * number + flags, number < strips.count}, x.start, x.depth};
    }
    DEVICE void advance_to_next_work(int steps = 1) {
      at += steps;
      if (at < strip.count) return;
      at -= strip.count, number += gridDim.x / 2;
      if (number < strips.count) strip = strips.end.strip(number);
    }
    DEVICE WorkTileInfo initial_work_tile_info(auto) const { return get_current_work(); }
    DEVICE auto fetch_next_work(auto &&...) { return advance_to_next_work(), cute::make_tuple(get_current_work(), true); }
    DEVICE bool is_last_tile(auto...) const { return false; }
  };

 private:
  struct Frame {
    using EpilogueSchedule = cutlass::gemm::EpilogueDefault;
    using DispatchPolicy = EpilogueSchedule;
    using ThreadEpilogueOp = cutlass::epilogue::thread::LinearCombination<i32, 1, i32, i32>;
    using ElementC = i32;
    using ElementD = i32;
    using StrideC = Tuple<i64, _1, i64>;
    using StrideD = StrideC;
    using Arguments = End;
    using Params = End;
    struct SharedStorage {
      struct alignas(16) Quarter {
        Column columns[64];
        char skew[16];  // so that the four quarters lie in different banks
      } stages[2][4];
      alignas(16) Table table;
    };

    static Params to_underlying_arguments(auto, const End &end, void *) { return end; }
    static size_t get_workspace_size(auto...) { return 0; }
    static cutlass::Status initialize_workspace(auto...) { return cutlass::Status::kSuccess; }

    const End &end;
    HD Frame(const End &end) : end(end) {}
  };

  using Adapter = cutlass::epilogue::collective::detail::Sm90TmaWarpSpecializedAdapter<Frame>;

 public:
  struct Epilogue : Adapter {
    using Adapter::Adapter;
    using LoadPipeline = cutlass::PipelineTransactionAsync<2>;
    using LoadPipelineState = cutlass::PipelineState<2>;
    using PipelineStorage = typename LoadPipeline::SharedStorage;

    typename End::State state;
    bool hasTable = false;

    DEVICE bool is_producer_load_needed() const { return true; }
    DEVICE auto load_tail(auto, auto at) { return at; }

    DEVICE auto load(auto pipeline, auto at, auto, auto, auto where, auto, int lane, auto &shared, auto...) {
      if constexpr (!std::is_empty_v<Table>) {
        static_assert(sizeof(Table) % 16 == 0);
        for (int i = lane; !hasTable && i < sizeof(Table) / 16; i += 32) {
          __pipeline_memcpy_async((uint4 *)&shared.table + i, (const uint4 *)this->end.table + i, 16);
        }
        __pipeline_commit(), __pipeline_wait_prior(0), hasTable = true;
      }
      pipeline.producer_acquire(at);
#pragma unroll(sizeof(Column) > 8 ? 2 : 8)
      for (int n = 0; n < SIDE / 32; n++) {
        int i = 32 * n + lane;
        shared.stages[at.index()][i / 16 % 4].columns[i / 64 * 16 + i % 16] = this->end.column(SIDE * cute::get<1, 1>(where) + i);
      }
      pipeline.producer_commit(at), ++at;
      return at;
    }

    DEVICE auto store(auto pipeline, auto at, auto, auto stores, auto, auto, auto where, auto &sums, auto, int thread, auto &shared, auto...) {
      int batch = cute::get<3>(where);
      Square<End> square{{}, batch / 4, bool(batch & 2), bool(batch & 1), cute::get<0>(where) * LINES + thread / 32 * 16 + thread / 4 % 8,
                         SIDE * cute::get<1, 1>(where) + thread % 4 * 16, shared.stages[at.index()][thread % 4].columns, shared.table};
      UNROLL for (int i = 0; i < 128; i++) square.sums[i / 2 % 2][i / 4 * 2 + i % 2] = __builtin_bit_cast(i32, sums(i));
      pipeline.consumer_wait(at);
      this->end(square, state);
      pipeline.consumer_release(at), ++at;
      return cute::make_tuple(at, stores);
    }
    DEVICE auto store_tail(auto, auto at, auto, auto stores) { return cute::make_tuple(at, stores); }
  };

 private:
  // The hardware gives a thread two neighbouring columns in every eight. This order makes them 16 consecutive lines.
  using Shuffle = Tuple<Int<2>, Int<4>, Int<8>>;
  using Kept = typename Product::Kept;
  using Passing = typename Product::Passing;
  using Flat = typename cutlass::gemm::collective::CollectiveBuilder<
      cutlass::arch::Sm90, cutlass::arch::OpClassTensorOp, Kept, cutlass::layout::RowMajor, 16 / sizeof(Kept), Passing, cutlass::layout::ColumnMajor,
      16 / sizeof(Passing), typename Product::Sum, Tuple<Int<LINES>, Int<SIDE>, Int<Product::SLICE>>, Tuple<Int<2>, _1, _1>,
      cutlass::gemm::collective::StageCountAutoCarveout<sizeof(typename Frame::SharedStorage) + 512>,
      cutlass::gemm::KernelTmaWarpSpecializedCooperative>::CollectiveOp;
  using Loop = cutlass::gemm::collective::CollectiveMma<
      typename Flat::DispatchPolicy, Tuple<Int<LINES>, Tuple<Shuffle, Int<4>>, Int<Product::SLICE>>, Kept, Tuple<i64, _1, _0>, Passing,
      Tuple<Tuple<Tuple<i64, i64, i64>, i64>, _1, _0>, typename Flat::TiledMma, typename Flat::GmemTiledCopyA, typename Flat::SmemLayoutAtomA, void,
      cute::identity, typename Flat::GmemTiledCopyB, typename Flat::SmemLayoutAtomB, void, cute::identity>;
  using Kernel = cutlass::gemm::kernel::GemmUniversal<Tuple<int, Tuple<Shuffle, int>, int, int>, Loop, Epilogue, Order>;

 public:
  // Lines have "depth" entries and lie that or "pitch" apart. The passing ones are a multiple of 64. Lines past the ends
  // count as 0, but column() is still asked for them.
  static void run(const auto &c, const End &end, int strips, const Kept *kept, int keptLines, const Passing *passing, int passingLines, i64 depth,
                  i64 pitch = 0) {
    if (!strips) return;
    if (!pitch) pitch = depth;
    REQUIRE(passingLines % 64 == 0 && strips < 1 << 28);
    // The operands' descriptions are kept.
    using Adapter = cutlass::gemm::device::GemmUniversalAdapter<Kernel>;
    thread_local std::map<std::array<i64, 6>, typename Kernel::Params> known;
    const auto [found, isNew] = known.try_emplace({(i64)kept, keptLines, (i64)passing, passingLines, depth, pitch});
    typename Kernel::Params &params = found->second;
    if (isNew) {
      typename Kernel::Arguments arguments{cutlass::gemm::GemmUniversalMode::kGemm,
                                           {keptLines, {{}, passingLines / 64}, (int)depth, 1 << 30},
                                           {kept, {pitch, {}, {}}, passing, {{{pitch, 16 * pitch, 2 * pitch}, 64 * pitch}, {}, {}}},
                                           end,
                                           {},
                                           {{}, {end, strips}}};
      arguments.hw_info.sm_count = c.sms, arguments.hw_info.max_active_clusters = c.sms / 2;
      Adapter adapter;
      REQUIRE(adapter.initialize(arguments, nullptr, c.stream) == cutlass::Status::kSuccess);
      std::construct_at(&params, adapter.params());
    }
    std::construct_at(&params.epilogue, end), std::construct_at(&params.scheduler.strips, typename Order::Strips{end, strips});
    REQUIRE(Adapter::run(params, c.stream) == cutlass::Status::kSuccess);
  }
};

}  // namespace far

template <class Order, class Arch, class Tile, class Cluster, uint32_t STAGES>
  requires requires { typename Order::OfSquares; }
struct cutlass::gemm::kernel::detail::TileSchedulerSelector<Order, Arch, Tile, Cluster, STAGES> {
  using Scheduler = Order;
};
