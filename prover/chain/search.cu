// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Long proofs of work. All cards' threads go through the nonces side by side, and one that finds a nonce tells all cards.
//
#include "runtime.h"

namespace {

constexpr int BLOCK = 256, NONCE_BITS = 40;
constexpr int ROOM = 116 << 10;  // unused, so that blocks don't crowd together where another stream leaves room first

// A find is noted as "end - nonce", where end grows from search to search. So the largest note is the least nonce of
// the latest search. The last block mails it.
__global__ void __launch_bounds__(BLOCK) sweepKernel(Digest s, u32 mask, u64 bound, u64 end, Peers<Control> controls, Control *own,
                                                     int id, int cards, Mail mail) {
  volatile unsigned long long *found = &own->found;
  u64 least = bound;
  for (u64 nonce = (blockIdx.x * cards + id) * BLOCK + threadIdx.x; __syncthreads_or(nonce < least); nonce += gridDim.x * cards * BLOCK) {
    least = min(bound, end - (u64)*found);
    if (hashNumber(s, nonce, TAG_WORK).w[0] & mask) continue;
#pragma unroll
    for (int k = 0; k < MAX_CARDS; k++)
      if (k < cards) atomicMax_system(&controls.p[k]->found, (unsigned long long)(end - nonce));
    __threadfence();
  }
  if (threadIdx.x || atomicInc(&own->blocks, gridDim.x - 1) != gridDim.x - 1) return;
  __threadfence();
  mail.data[0] = Fe{end - *found};
  mail.post();
}

}  // namespace

u64 searchTogether(Card &c, int bits) {
  static thread_local u64 end;
  end += 1024ull << bits;
  REQUIRE(end >= 1024ull << bits && bits + 9 < NONCE_BITS);
  u64 least = 512ull << bits;
  Control *own = (Control *)c.arenas[c.id];
  Mail mail = c.mail();
  CUDA(cudaFuncSetAttribute(sweepKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, ROOM));
  sweepKernel<<<c.sms, BLOCK, ROOM, c.stream>>>(c.transcript.s, (1u << bits) - 1, least, end, c.peers(own), own, c.id, c.cards, mail);
  for (int k = 0; k < c.cards; k++) least = std::min(least, c.await(mail, k)->lo);
  return least;
}
