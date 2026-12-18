// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The rounds of rounds.h (spec/MACHINE.md, section 6).
#include "rounds.h"

#include <atomic>
#include <cstdio>
#include <cstring>
#include <thread>

#include "care.h"
#include "runtime.h"

namespace {

// A thread is at most one exchange ahead of the others, so it needs two trays.
struct alignas(64) Tray {
  static constexpr size_t CAPACITY = 255;
  std::atomic<u64> ticket;
  Fe data[CAPACITY];
} trays[MAX_CARDS][2];
thread_local u64 exchanges;

struct Staging : PinnedElements {};

__global__ void postMasks(Fe *out, const Fe *masks, int n, Mail mail) {
  for (int i = threadIdx.x; i < n; i += blockDim.x) out[i] = masks[i];
  __syncthreads();
  if (threadIdx.x == 0) mail.post();
}

// A piece of r, coef and maskw, which travel side by side as a kernel's arguments.
struct Piece {
  static constexpr size_t CAPACITY = 192;
  Fe data[CAPACITY];
};

__global__ void putOutputs(Piece piece, int start, Fe *r, int rounds, Fe *coef, int secrets, Fe *maskw, Fe *phi, Fe factor, Fe gain) {
  int i = start + blockIdx.x;
  if (phi && i == 0) *phi = DRAWN_PRIME ? mulAdd(*phi, factor, gain) : *phi + gain;
  (i < rounds ? r[i] : i < rounds + secrets ? coef[i - rounds] : maskw[i - rounds - secrets]) = piece.data[blockIdx.x];
}

}  // namespace

std::vector<Fe> gatherOnHost(Card &c, const std::vector<Fe> &mine) {
  if (!exchanges)
    for (Tray &tray : trays[c.id]) wipeOnHost(c, tray.data, sizeof tray.data);
  std::vector<Fe> all(c.cards * mine.size());
  for (size_t done = 0; done < mine.size(); done += Tray::CAPACITY) {
    size_t n = std::min(Tray::CAPACITY, mine.size() - done);
    u64 ticket = ++exchanges;
    std::copy_n(&mine[done], n, trays[c.id][ticket % 2].data);
    trays[c.id][ticket % 2].ticket.store(ticket, std::memory_order_release);
    for (u64 spins = 0, ready = 0; ready < c.cards; spins++) {
      if (spins > 100000) std::this_thread::yield(), *c.fault ? checkHealth(c, now()) : void();
      ready = 0;
      for (int k = 0; k < c.cards; k++) ready += trays[k][ticket % 2].ticket.load(std::memory_order_acquire) == ticket;
    }
    for (int k = 0; k < c.cards; k++) std::copy_n(trays[k][ticket % 2].data, n, &all[k * mine.size() + done]);
  }
  return all;
}

std::vector<Fe> totalOnHost(Card &c, const std::vector<Fe> &mine) {
  std::vector<Fe> all = gatherOnHost(c, mine);
  for (size_t i = all.size(); i-- > mine.size();) all[i - mine.size()] += all[i];
  all.resize(mine.size());
  return all;
}

Fe *PinnedElements::atLeast(size_t n) {
  if (n > capacity) {
    if (data) CUDA(cudaFreeHost(data));
    else wipeOnHost(0, [this] { explicit_bzero(data, capacity * sizeof(Fe)); });
    capacity = 2 * n + 4096;
    CUDA(cudaMallocHost(&data, capacity * sizeof(Fe)));
  }
  return data;
}

Rounds::Rounds(Card &c, const Json &j, int k, int degree, std::vector<bool> masked)
    : balance(c.option("balance", "0") != "0"), bare(!j.has("masks")), c(c), tag(j["tag"].str()), k(k), degree(degree), steep(j["steep"].num(degree)), last(j["last"].num(degree)), work(j["work"].num()),
      fills(j["fills"].nums()), masked(masked), masksIn(bare ? nullptr : c.at<Fe>(j["masks"])), rOut(c.at<Fe>(j["r"])),
      coefOut(c.at<Fe>(j["coef"])), maskwOut(bare ? nullptr : c.at<Fe>(j["maskw"])) {
  REQUIRE(steep >= degree && last >= degree && steep < 99 && last < 99), masks.resize(sigmas() + std::count(masked.begin(), masked.end(), true));
#if defined MOD_Q || defined MOD_G
  REQUIRE(!bare);
#endif
  REQUIRE(!bare || (j["op"].text == "sumcheck" && !j.has("maskw")));
  REQUIRE(!j.has("along") || j["op"].text == "lanes");
  phi = c.option("check").empty() ? nullptr : c.at<Fe>(j["phi"]);
  if ((along = j["along"].num())) alongIn[0] = c.at<Fe>(j["values"]), alongIn[1] = c.at<Fe>(j["at"]), alongIn[2] = c.at<Fe>(j["pads"]), toldOut = c.at<Fe>(j["told"]);
  values.resize(along ? (along << k) + 2 * along * k : 0);
  pinned = c.state<Staging>().atLeast(masks.size() + values.size());
}

void sendTurns(Card &c, std::vector<Fe> message, size_t fill, int work) {
  while (message.size() < fill) message.push_back(reduceShort(wide(nextFiller(c)), 0));
  c.send(message.data(), message.size() * sizeof(Fe)), c.work(work);
}

void Rounds::report(const std::string &what, Fe value) const {
  if (c.id == 0) printf("balance %s %s %016lx%016lx\n", tag.c_str(), what.c_str(), value.hi, value.lo);
}

void Rounds::start() {
  c.atEnd([this] {
    std::ranges::fill(masks, Fe{}), std::ranges::fill(values, Fe{}), parts.clear(), lastOnes = {};
  });
  mail = c.mail();
  for (size_t i = 0, at = masks.size(), n = along ? along << k : 0; i < 3 && along; i++, at += n, n = along * k)
    CUDA(cudaMemcpyAsync(pinned + at, alongIn[i], n * sizeof(Fe), cudaMemcpyDeviceToHost, c.stream));
  told.clear();
  postMasks<<<1, 256, 0, c.stream>>>(pinned, masksIn, bare ? 0 : masks.size(), mail);
  eps = {};
  r.clear();
}

void Rounds::open() {
  if (eps != Fe{}) return;
  c.await(mail, c.id);
  if (!bare) std::copy_n(pinned, masks.size(), masks.begin());
  std::copy_n(pinned + masks.size(), values.size(), values.begin());
  Fe mu{};
  parts.assign(steep, {});
  for (int e = 0; e < steep; e++) {
    Part &p = parts[e];
    p.bound = Fe{e == 0};
    p.late.resize(k + 2), p.lateTerms.resize(k + 2);
    u64 terms = 0;
    for (int i = variables(e); i >= 0; i--) {
      terms += hasTerm(i, e);
      p.late[i] = sigma(i, e) + p.late[i + 1] + p.late[i + 1];
      p.lateTerms[i] = sigma(i, e) * fromSigned(terms) + p.lateTerms[i + 1] + p.lateTerms[i + 1];
      if (hasTerm(i, e)) p.lateTerms[i] += p.late[i + 1];
    }
    mu += p.late[0] * p.bound + p.lateTerms[0];
  }
  lastOnes = {};
  for (int e = degree; e < last; e++) lastOnes += sigmaLast(e);
  if (bare) return T = {}, void(eps = Fe{1});
  send({T = mu + lastOnes * Fe{1ull << (k - 1)}});
  eps = c.coins().coin(0);
}

// A sample's values shrink to the first half of their room in each round.
void Rounds::addSlopes(std::vector<Fe> &message) {
  const int a = r.size();
  for (int j = 0; j < along; j++) {
    Fe *x = &values[j << k], *at = &values[(along << k) + j * k];
    for (int i = 0; a && i < 1 << (k - a); i++) x[i] = x[2 * i] + r.back() * (x[2 * i + 1] - x[2 * i]);
    std::vector<Fe> y(x, x + (1 << (k - a)));
    for (int b = k - 1; b > a; b--)
      for (int i = 0, half = 1 << (b - a); i < half; i++) y[i] += at[b] * (y[half + i] - y[i]);
    message.push_back(y[1] - y[0] + values[(along << k) + along * k + a * along + j]);
    told.push_back(message.back());
  }
}

Fe Rounds::next(std::vector<Fe> share) {
  open();
  const int a = r.size(), degree = a < STEEP ? steep : this->degree;
  const int top = a == k - 1 ? last : degree;
  share.resize(top + 1);
  std::vector<Fe> h = totalOnHost(c, share);
  if (balance && a == 0) {
    Fe sum = h[0];
    for (Fe x : h) sum += x;
    report("before first round", sum);
  }
  for (Fe &x : h) x *= eps;
  for (int e = 0; e < degree; e++) {
    Part &p = parts[e];
    p.early += sigma(a, e);
    if (hasTerm(a, e)) h[e] += p.late[a + 1], h[e + 1] += p.early;
    h[0] += p.late[a + 1] * p.bound + p.lateTerms[a + 1];
  }
  if (a < k - 1) h[0] += lastOnes * Fe{1ull << (k - 2 - a)};
  for (int e = degree; e < top; e++) h[e + 1] += sigmaLast(e);
  h.erase(h.begin() + 1);
  addSlopes(h);
  send(h);
  Fe coin = c.coins().coin(0), raised{1};
  T = h[0] + (T - h[0] - h[0]) * coin;
  for (int e = 0; e < top; e++, raised *= coin) {
    if (phi) T += h[e] * (raised * coin - coin);
    if (e >= degree) continue;
    parts[e].early *= coin;
    if (hasTerm(a, e)) parts[e].bound += raised;
  }
  r.push_back(coin);
  return coin;
}

void Rounds::finish(std::vector<Fe> ends, Fe products) {
  Fe pi{1};
  for (Fe x : r) pi *= x;
  Fe weight = DRAWN_PRIME ? Fe{1} : inverse(eps * pi), factor = weight * eps * pi, overPi = weight * eps, gain = T * weight - products * overPi;

  std::vector<Fe> values;
  for (size_t i = 0; i < ends.size(); i++)
    if (masked[i]) values.push_back(ends[i]);
  if (!values.empty()) send(values);

  if (DRAWN_PRIME) ends.push_back(factor);
  std::vector<Fe> outputs(k + ends.size() + masks.size());
  Fe *maskw = &outputs[k + ends.size()];
  coef = std::move(ends);
  for (size_t i = 0, u = 0; i < coef.size() - DRAWN_PRIME; i++) {
    coef[i] = masked[i] ? c.coins().coin(u) : coef[i] * overPi;
    if (masked[i]) gain += coef[i] * values[u], maskw[sigmas() + u++] = coef[i] * bend();
  }
  Fe raised = weight * r[k - 1];
  for (int e = 1; e < last; e++)
    if (raised *= r[k - 1]; e >= degree) maskw[sigmasBefore(k + 1) + e - degree] = raised;
  for (int i = k; i >= 0; i--) {
    if (i < k) weight *= r[i];
    for (int e = 0; e < steep && i <= variables(e); e++) maskw[sigmasBefore(i) + e] = weight * parts[e].bound;
  }
  std::copy(coef.begin(), coef.end(), std::copy(r.begin(), r.end(), outputs.begin()));
  for (size_t done = 0, all = outputs.size() - bare * masks.size(); done < all; done += Piece::CAPACITY) {
    Piece piece;
    int n = std::min(Piece::CAPACITY, all - done);
    std::copy_n(&outputs[done], n, piece.data);
    putOutputs<<<n, 1, 0, c.stream>>>(piece, done, rOut, k, coefOut, coef.size(), maskwOut, phi, factor, gain);
  }
  if (along) c.upload(toldOut, told);
  if (balance) {
    Fe sum{};
    for (size_t i = 0; i < masks.size(); i++) sum += masks[i] * maskw[i];
    report("after masks", sum);
  }
}
