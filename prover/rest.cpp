// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// With --rest, buffers go to the host and back beside the work. The card's other copies wait for one that has begun,
// so a thread for each direction hands these over in small pieces.
#include <unistd.h>

#include <condition_variable>
#include <mutex>
#include <thread>

#include "care.h"
#include "runtime.h"

namespace {

struct Load {
  char *to;
  const char *from;
  size_t bytes;
  cudaEvent_t ready;
  std::atomic<bool> underWay;
};

struct Porter {
  std::mutex mutex;
  std::condition_variable_any added;
  std::deque<Load *> queue;
  std::jthread thread;
  double seconds = 0, bytes = 0;

  void start(const Card &c) {
    int device;
    CUDA(cudaGetDevice(&device));
    thread = std::jthread([=, this, &c, piece = std::stoul(c.option("piece", "16")) << 20, depth = std::stoi(c.option("depth", "1"))](std::stop_token stop) {
      cudaStream_t stream;
      cudaEvent_t passed[2];
      c.pinHelper();
      CUDA(cudaSetDevice(device));
      CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
      for (cudaEvent_t &event : passed) CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming));
      for (std::unique_lock lock(mutex); added.wait(lock, stop, [&] { return !queue.empty(); }); lock.lock()) {
        Load &load = *queue.front();
        queue.pop_front(), lock.unlock();
        while (cudaEventQuery(load.ready) == cudaErrorNotReady) usleep(200);
        const double start = now();
        for (size_t done = 0; done < load.bytes; done += piece) {
          mayLaunch(true);
          CUDA(cudaMemcpyAsync(load.to + done, load.from + done, std::min(piece, load.bytes - done), cudaMemcpyDefault, stream));
          CUDA(cudaEventRecord(passed[done / piece % 2], stream)), mayLaunch(false);
          CUDA(cudaEventSynchronize(passed[(done / piece + depth + 1) % 2]));
        }
        CUDA(cudaStreamSynchronize(stream)), mayLaunch(false);
        seconds += now() - start, bytes += load.bytes;
        load.underWay = false;
      }
    });
  }
};

struct Porters {
  Porter ways[2];
  std::map<const Stay *, Load *> latest;
  double waited = 0;
};

}  // namespace

Step carry(Card &c, const Stay *stay, bool down, char *to, const char *from, size_t bytes) {
  Porter &porter = c.state<Porters>().ways[down];
  if (!porter.thread.joinable()) porter.start(c);
  Load *load = c.state<Porters>().latest[stay] = new Load{to, from, bytes};
  CUDA(cudaEventCreateWithFlags(&load->ready, cudaEventDisableTiming));
  return [=, &porter, main = c.stream] {
    CUDA(cudaEventRecord(load->ready, main));
    load->underWay = true;
    std::lock_guard lock(porter.mutex);
    porter.queue.push_back(load), porter.added.notify_one();
  };
}

Step awaitCarried(Card &c, const Stay *stay) {
  return [&c, &all = c.state<Porters>(), load = c.state<Porters>().latest.at(stay)] {
    const double start = now();
    spinUntil(c, [=] { return !load->underWay; });
    all.waited += now() - start;
  };
}

void tellCarried(Card &c) {
  const auto &[ways, latest, waited] = c.state<Porters>();
  if (latest.size())
    TELL("card %d: %.1f GB/s from the host and %.1f to it; its thread waited %.2f s\n", c.id, ways[0].bytes / ways[0].seconds / 1e9,
         ways[1].bytes / ways[1].seconds / 1e9, waited);
}
