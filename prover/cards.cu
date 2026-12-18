// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Between the cards: barriers and totals. Also the instructions const, spread, aside and join (spec/MACHINE.md, sections 2 and 3).
#include "runtime.h"
#include "sides.h"
#ifdef CHAIN
#include "chain/g127.h"
#endif

namespace {

thread_local bool onSide;

struct Barrier {
  Peers<Control> control;
  int id, cards, track;
  volatile u32 *fault;
  double most = 25e9 * patience();

  Barrier(const Card &c) : control(c.peers((Control *)c.arenas[c.id])), id(c.id), cards(c.cards), track(c.track), fault(c.fault) {}

  // For a whole block. It gives up after about 15 seconds, or when the prover has stopped.
  __device__ void wait() const {
    volatile Control *mine = control.p[id];
    const u64 count = mine->barriers[track] + 1;
    __syncthreads();
    if (threadIdx.x < cards) {
      __threadfence_system();
      ((volatile Control *)control.p[threadIdx.x])->arrived[track][id] = count;
      const i64 start = clock64();
      for (u32 spins = 1; mine->arrived[track][threadIdx.x] < count; spins++) {
        if (spins % 4096) continue;
        if (*fault) break;
        if (clock64() - start > most) *fault = ~1u;
      }
      __threadfence_system();
      if (threadIdx.x == 0) mine->barriers[track] = count;
    }
    __syncthreads();
  }
};

__global__ void barrierKernel(Barrier barrier) { barrier.wait(); }

__device__ Fe total(const Peers<const Fe> &in, int cards, i64 i, Fe modulus) {
  ulonglong2 parts[MAX_CARDS] = {};
#pragma unroll
  for (int k = 0; k < MAX_CARDS; k++)
    if (k < cards) parts[k] = __ldcv((const ulonglong2 *)in.p[k] + i);
  u128 sum = 0;
#pragma unroll
  for (int k = 0; k < MAX_CARDS; k++) {
    const u128 part = wide({parts[k].x, parts[k].y}), room = wide(modulus) - part;
#ifdef CHAIN
    sum = wide(modulus) == SIZE_OF_G ? sum ^ part : sum < room ? sum + part : sum - room;
#else
    sum = sum < room ? sum + part : sum - room;
#endif
  }
  return narrow(sum);
}

__global__ void totalKernel(Peers<Fe> out, int copies, Peers<const Fe> in, int cards, i64 n, Fe modulus) {
  i64 i = blockIdx.x * (i64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  Fe sum = total(in, cards, i, modulus);
#pragma unroll
  for (int k = 0; k < MAX_CARDS; k++)
    if (k < copies) out.p[k][i] = sum;
}

__global__ void barrierAndTotal(Barrier barrier, Fe *out, Peers<const Fe> in, int n, Fe modulus) {
  barrier.wait();
  for (int i = threadIdx.x; i < n; i += blockDim.x) out[i] = total(in, barrier.cards, i, modulus);
  barrier.wait();
}

// For kernels that wait for each other. Some calls wait for another card to fall idle, so no thread
// may make one while only some of these kernels are launched.
void launchTogether(Card &c, auto launch) { REQUIRE(!onSide), c.hostBarrier(), launch(), c.hostBarrier(); }

struct Tracks {
  cudaStream_t streams[TRACKS];
  cudaEvent_t event;
  int sms = 0;  // A track may spare some for the others.

  Tracks() {
    for (int track = 1; track < TRACKS; track++) CUDA(cudaStreamCreateWithPriority(streams + track, cudaStreamNonBlocking, -(track == 1)));
    CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming));
  }
  void follow(int track, int leader) const { CUDA(cudaEventRecord(event, streams[leader])), CUDA(cudaStreamWaitEvent(streams[track], event)); }
};

}  // namespace

Sides::Sides() : depth(given("one-track")) {
  int least, greatest;
  CUDA(cudaDeviceGetStreamPriorityRange(&least, &greatest));
  for (int side = 0; side < COUNT; side++) CUDA(cudaStreamCreateWithPriority(streams + side, cudaStreamNonBlocking, greatest + (side < SLOW)));
  for (cudaEvent_t *event : {&forked, &ended}) CUDA(cudaEventCreateWithFlags(event, cudaEventDisableTiming));
}

void Sides::fork(Card &c) {
  if (++depth == 1 && !c.track) CUDA(cudaEventRecord(forked, c.stream));
}

void Sides::run(Card &c, int side, const Step &step) {
  if (depth > 1 || c.track) return step();
  if (!busy[side]) CUDA(cudaStreamWaitEvent(streams[side], forked));
  std::swap(c.stream, streams[side]), onSide = busy[side] = true;
  step();
  std::swap(c.stream, streams[side]), onSide = false;
}

void Sides::join(Card &c) {
  if (--depth) return;
  for (int side = 0; side < COUNT; side++)
    if (busy[side]) busy[side] = false, CUDA(cudaEventRecord(ended, streams[side])), CUDA(cudaStreamWaitEvent(c.stream, ended));
}

void Card::barrier() {
  if (cards == 1) return;
  if (mayWait) {
    launchTogether(*this, [&] { barrierKernel<<<1, 32, 0, stream>>>(*this); });
  } else {
    CUDA(cudaStreamSynchronize(stream));
    hostBarrier();
  }
}

Step Card::recorded(const Step &step) {
  if (sizing || !mayWait) return step;  // Another card's wait for the same GPU would break the recording.
  cudaGraph_t graph;
  cudaGraphExec_t ready;
  CUDA(cudaStreamBeginCapture(stream, cudaStreamCaptureModeRelaxed));
  step();
  CUDA(cudaStreamEndCapture(stream, &graph));
  CUDA(cudaGraphInstantiate(&ready, graph));
  CUDA(cudaGraphDestroy(graph));
  CUDA(cudaGraphUpload(ready, stream));
  return [this, ready] { CUDA(cudaGraphLaunch(ready, stream)); };
}

void Card::sumOverCards(Fe *out, const Fe *in, i64 n, u128 modulus) {
  if (mayWait && n <= 2048) {
    launchTogether(*this, [&] { barrierAndTotal<<<1, 512, 0, stream>>>(*this, out, peers(in), n, narrow(modulus)); });
    return;
  }
  barrier();
  if (size_t((char *)out - arenas[id]) < program.arenaBytes) {
    // Each card adds up one share and hands it to all.
    i64 share = ceilDiv(n, cards), first = share * id;
    totalKernel<<<share / 256 + 1, 256, 0, stream>>>(peers(out + first), cards, peers(in + first), cards, std::min(share, n - first), narrow(modulus));
  } else {
    totalKernel<<<n / 256 + 1, 256, 0, stream>>>({out}, 1, peers(in), cards, n, narrow(modulus));
  }
  barrier();
}

INSTRUCTION(spread) {
  i64 n = j["n"].num();
  Fe *out = c.at<Fe>(j["out"]);
  View in = c.view(j["in"]);
  Peers<const Fe> from = c.peers((const Fe *)in.p + n * c.id);
  for (int k = 0; k < c.cards; k++) from.p[k] += in.c * (k - c.id);
  return [=, &c, late = j.has("prime")] {
    c.barrier();
    u128 size = late ? drawnPrime() : fieldSize();
#ifdef CHAIN
    if (in.b->kind == Buffer::G127) size = SIZE_OF_G;
#endif
    totalKernel<<<n / 256 + 1, 256, 0, c.stream>>>({out}, 1, from, c.cards, n, narrow(size));
    c.barrier();
  };
}

INSTRUCTION(aside) {
  Tracks &tracks = c.state<Tracks>();
  tracks.streams[0] = c.stream;
  tracks.sms = std::max(tracks.sms, c.sms);
  return [&c, &tracks, track = c.track = trackOf(j), sms = c.sms = tracks.sms - j["spare"].num()] {
    if (c.sms = sms; track) tracks.follow(track, 0);
    c.stream = tracks.streams[c.track = track];
  };
}

INSTRUCTION(join) {
  return [&tracks = c.state<Tracks>(), track = trackOf(j)] { tracks.follow(0, track); };
}

INSTRUCTION(const) {
  View out = c.view(j["out"]);
  const Block *fixed = static_cast<const Block *>(out.b)->fixed;
  if (c.sizing || (fixed && fixed != out.b)) return {};
  std::string bytes;
  for (const Json &entry : j["data"]) {
    Fe x = out.b->kind == Buffer::List ? Fe{(u64)entry.num()} : entry.fe();
    bytes.append((char *)&x, out.b->entryBytes());
  }
  REQUIRE(bytes.size() <= out.b->bytes);
  if (fixed) {
    c.fills.push_back([&c, to = out.p, bytes] { CUDA(cudaMemcpyAsync(to, bytes.data(), bytes.size(), cudaMemcpyHostToDevice, c.stream)); });
    return {};
  }
  return [&c, to = out.p, from = c.constant(bytes.data(), bytes.size()), n = bytes.size()] {
    CUDA(cudaMemcpyAsync(to, from, n, cudaMemcpyDeviceToDevice, c.stream));
  };
}
