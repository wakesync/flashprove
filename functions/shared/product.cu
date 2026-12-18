// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Products of bytes by CUTLASS, reduced as they are written.
#pragma nv_diag_suppress 2908, 20012
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/gemm/device/gemm_universal_adapter.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"

#include "product.cuh"

namespace floats {
namespace gemm {

namespace epilogue = cutlass::epilogue;
using cute::_1, cute::get, cute::Int, cute::Shape;
using Strides = cute::Stride<i64, _1, i64>;
using Plain = epilogue::collective::DefaultEpilogue<u8, Strides, Strides, epilogue::thread::LinearCombination<u8, 1, i32, i32>, cutlass::gemm::EpilogueDefault>;

// Writes the sums' residues straight from the registers.
struct Reduce : Plain {
  struct Arguments {
    Matrices out;
    u32 batch, powers[MODULI];  // the residues of 256^0 to 256^3
    float reciprocals[MODULI];  // rounded up
  };
  using Params = Arguments;
  const Params &params;

  static Params to_underlying_arguments(auto, const Arguments &args, void *) { return args; }
  static size_t get_workspace_size(auto...) { return 0; }
  static cutlass::Status initialize_workspace(auto...) { return cutlass::Status::kSuccess; }
  static bool can_implement(auto...) { return true; }
  CUTLASS_HOST_DEVICE Reduce(const Params &params, const SharedStorage & = {}) : Plain(Plain::Params{}), params(params) {}

  // Of every 16 rows and 8 columns, a thread has two columns in two rows. Four threads trade these, so that each writes 16 bytes.
  template <class Sizes, class Tile, class Place, class Sums, class Mma, class Rest>
  DEVICE void operator()(Sizes sizes, Tile tile, Place place, const Sums &sums, Mma mma, Rest, u32 thread, char *) const {
    const u32 matrix = get<3>(place), powers = params.powers[matrix / params.batch], q = 256 - (powers >> 8 & 255);
    const float reciprocal = params.reciprocals[matrix / params.batch];
    const bool odd = thread & 1, upper = thread & 2;
    const int left = get<1>(place) * get<1>(tile) + thread % 4 * 16;
    UNROLL for (int r = 0; r < 2 * cute::size<1>(sums); r++) {
      const int row = get<0>(place) * get<0>(tile) + r / 2 * cute::size(mma) / 2 + thread / 32 * 16 + r % 2 * 8 + thread / 4 % 8;
      u8 *out = params.out.rows ? (u8 *)__ldg((const u64 *)params.out.rows + min(row, get<0>(sizes) - 1)) : params.out.p + row * params.out.row;
      out += matrix * params.out.stride + left;
      UNROLL for (int column = 0; column < get<1>(tile); column += 64) {
        u32 w[4] = {};
        UNROLL for (int i = 0; i < 16; i++) {
          // A short integer reads as a subnormal float, whose products are rounded to integers.
          u32 x = __dp4a((u32)sums(column / 2 + i / 2 * 4 + r % 2 * 2 + i % 2, r / 2, 0), powers, 0u);
          w[i / 4] += (x - q * __float_as_uint(__fmul_rd(__uint_as_float(x), reciprocal))) << i % 4 * 8;
        }
        UNROLL for (int i = 0; i < 4; i += 2) {
          u32 own = odd ? w[i + 1] : w[i], other = __shfl_xor_sync(~0u, odd ? w[i] : w[i + 1], 1);
          w[i] = __byte_perm(own, other, odd ? 0x1054 : 0x5410), w[i + 1] = __byte_perm(own, other, odd ? 0x3276 : 0x7632);
        }
        u32 a = __shfl_xor_sync(~0u, upper ? w[0] : w[2], 2), b = __shfl_xor_sync(~0u, upper ? w[1] : w[3], 2);
        if (row < get<0>(sizes) && left + column < get<1>(sizes)) *(uint4 *)(out + column) = upper ? uint4{a, w[2], b, w[3]} : uint4{w[0], a, w[1], b};
      }
    }
  }
};

// A cluster of tiles has so many down and across.
template <int WIDTH, int DOWN, int ACROSS, class Schedule, int HEIGHT = 128> struct Kernel {
  using Loop = typename cutlass::gemm::collective::CollectiveBuilder<
      cutlass::arch::Sm90, cutlass::arch::OpClassTensorOp, u8, cutlass::layout::RowMajor, 16, u8, cutlass::layout::ColumnMajor, 16, i32,
      Shape<Int<HEIGHT>, Int<WIDTH>, Int<128>>, Shape<Int<DOWN>, Int<ACROSS>, _1>, cutlass::gemm::collective::StageCountAuto, Schedule>::CollectiveOp;
  using Device = cutlass::gemm::device::GemmUniversalAdapter<
      cutlass::gemm::kernel::GemmUniversal<Shape<int, int, int, int>, Loop, epilogue::collective::detail::Sm90TmaWarpSpecializedAdapter<Reduce>>>;
};
using Together = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
using InTurns = cutlass::gemm::KernelTmaWarpSpecializedPingpong;

}  // namespace gemm

void ResidueProduct::run(int m, int n, int k, Matrices a, Matrices b, Matrices out, cudaStream_t stream) const {
  using namespace gemm;
  Reduce::Arguments reduce{out, (u32)batch};
  for (int i = 0; i < moduli; i++) {
    for (int d = 0; d < 32; d += 8) reduce.powers[i] |= (1 << d) % modulus(i) << d;
    reduce.reciprocals[i] = std::nextafter(1.f / modulus(i), 1.f);
  }
  auto launch = [&]<class K>(K) {
    using Device = typename K::Device;
    typename Device::Arguments args{cutlass::gemm::GemmUniversalMode::kGemm, {m, n, k, moduli * batch},
                                    {a.p, Strides{a.row, {}, a.stride}, b.p, Strides{b.row, {}, b.stride}}, reduce};
    args.hw_info.sm_count = sms;
    // Tokens come a few thousand at a time, so they stay in the cache while the weights pass once.
    if (k >= 2048) args.scheduler.raster_order = decltype(args.scheduler.raster_order)::AlongM;
    REQUIRE(k <= 32768 && n % 16 == 0 && Device::can_implement(args) == cutlass::Status::kSuccess && !Device::get_workspace_size(args));
    REQUIRE(Device().run(args, nullptr, stream) == cutlass::Status::kSuccess);
  };
#ifdef floats
  if (narrow) return launch(Kernel<64, 1, 1, InTurns>{});
#endif
  if (n % 256 || k < 2048) launch(Kernel<128, 1, 1, InTurns>{});
  else if (out.rows && ceilDiv(m, 128) % 4 == 0) launch(Kernel<192, 2, 1, Together, 256>{});
  else if (ceilDiv(m, 128) % 2) launch(Kernel<256, 1, 2, Together>{});
  else launch(Kernel<256, 2, 1, Together>{});
}

}  // namespace floats
