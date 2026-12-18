// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// --profile FILE: where the first card's time goes, from CUPTI's records of its kernels.
// The file has tables by op, by tag and by kernel; FILE.lines has a row for each instruction, and FILE.spans one for
// each kernel. Small tasks that share a launch count for one of their lines, unless --no-fuse is given.
#include <cupti.h>
#include <cxxabi.h>

#include <cstring>
#include <mutex>
#include <regex>
#include <thread>

#include "files.h"
#include "runtime.h"

namespace {

struct Span {
  u64 start, end;
  u32 launch;
  const char *name;
};

// "waits" is time in barriers, and "idle" the gap before a kernel starts.
struct Times {
  double busy, waits, idle;
  int kernels, lines;

  double all() const { return busy + waits + idle; }
  void operator+=(const Times &t) { busy += t.busy, waits += t.waits, idle += t.idle, kernels += t.kernels, lines += t.lines; }
};

std::mutex mutex;
std::vector<Span> spans;
std::vector<std::pair<u32, const Line *>> launches;
std::thread::id driver;
CUpti_SubscriberHandle subscriber;
u64 began;
constexpr CUpti_ActivityKind KINDS[] = {CUPTI_ACTIVITY_KIND_CONCURRENT_KERNEL, CUPTI_ACTIVITY_KIND_MEMCPY, CUPTI_ACTIVITY_KIND_MEMSET};

void onCall(void *, CUpti_CallbackDomain, CUpti_CallbackId, const void *data) {
  auto &call = *(const CUpti_CallbackData *)data;
  if (call.callbackSite == CUPTI_API_ENTER && std::this_thread::get_id() == driver && currentLine)
    launches.emplace_back(call.correlationId, currentLine);
}

void giveBuffer(u8 **buffer, size_t *size, size_t *records) { *buffer = (u8 *)calloc(*size = 16 << 20, 1), *records = 0; }

void takeBuffer(CUcontext, u32, u8 *buffer, size_t, size_t filled) {
  std::lock_guard lock(mutex);
  auto keep = [](auto *r, const char *name) { spans.push_back({r->start, r->end, r->correlationId, name}); };
  for (CUpti_Activity *r = nullptr; cuptiActivityGetNextRecord(buffer, filled, &r) == CUPTI_SUCCESS;) {
    if (r->kind == CUPTI_ACTIVITY_KIND_CONCURRENT_KERNEL) keep((CUpti_ActivityKernel9 *)r, ((CUpti_ActivityKernel9 *)r)->name);
    if (r->kind == CUPTI_ACTIVITY_KIND_MEMCPY) keep((CUpti_ActivityMemcpy5 *)r, "(copy)");
    if (r->kind == CUPTI_ACTIVITY_KIND_MEMSET) keep((CUpti_ActivityMemset4 *)r, "(fill)");
  }
  free(buffer);
}

std::string plainName(const char *symbol) {
  char *demangled = abi::__cxa_demangle(symbol, nullptr, nullptr, nullptr);
  std::string name = std::string(demangled ? demangled : symbol).substr(0, 300);
  free(demangled);
  static const std::regex clutter(R"(^void |\(anonymous namespace\)::|\([^)]*\)(?=\d))");
  name = std::regex_replace(name, clutter, "");
  return name.substr(0, std::min<size_t>(name.find('(', 1), 90));
}

void print(FILE *file, const std::string &name, const Times &t) {
  fprintf(file, "%10.3f %9.3f %9.3f %7d %7d  %s\n", t.busy, t.waits, t.idle, t.lines, t.kernels, name.c_str());
}

void print(FILE *file, const char *title, const std::map<std::string, Times> &table) {
  std::vector<std::pair<std::string, Times>> rows(table.begin(), table.end());
  std::ranges::sort(rows, {}, [](auto &row) { return -row.second.all(); });
  fprintf(file, "   busy ms     waits      idle   lines kernels  %s\n", title);
  Times total{};
  for (auto &[name, t] : rows) print(file, name, t), total += t;
  print(file, "(total)\n", total);
}

}  // namespace

void startProfile() {
  driver = std::this_thread::get_id();
  launches.reserve(1 << 22);
  REQUIRE(!cuptiSubscribe(&subscriber, onCall, nullptr) && !cuptiEnableDomain(1, subscriber, CUPTI_CB_DOMAIN_DRIVER_API));
  REQUIRE(!cuptiActivityRegisterCallbacks(giveBuffer, takeBuffer));
  for (auto kind : KINDS) REQUIRE(!cuptiActivityEnable(kind));
  cuptiGetTimestamp(&began);
}

void endProfile(const std::string &path) {
  REQUIRE(!cuptiActivityFlushAll(CUPTI_ACTIVITY_FLAG_FLUSH_FORCED) && !cuptiUnsubscribe(subscriber));
  for (auto kind : KINDS) REQUIRE(!cuptiActivityDisable(kind));
  FILE *file = fopen(anew(path).c_str(), "w"), *rows = fopen(anew(path + ".lines").c_str(), "w"), *all = fopen(anew(path + ".spans").c_str(), "w");
  REQUIRE(file && rows && all);
  std::lock_guard lock(mutex);
  std::ranges::sort(spans, {}, &Span::start);
  std::unordered_map<u32, const Line *> lineOf(launches.begin(), launches.end());
  std::map<const Line *, Times> byLine;
  std::map<std::string_view, Times> bySymbol;
  u64 clock = began;
  for (const Span &span : spans) {
    if (!lineOf.count(span.launch) || !span.end) continue;
    // Time in which kernels overlap goes to the one that began first.
    u64 start = std::max(clock, span.start), end = std::max(clock, span.end);
    Times t{.idle = (start - clock) / 1e6, .kernels = 1};
    (strstr(span.name, "barrier") ? t.waits : t.busy) = (end - start) / 1e6;
    byLine[lineOf[span.launch]] += t, bySymbol[span.name] += t, clock = end;
    fprintf(all, "%lu %lu %d %.160s\n", span.start - began, span.end - began, lineOf[span.launch]->number, span.name);
  }

  std::map<std::string, Times> byOp, byTag, byKernel;
  const std::regex layer(R"(layer\d+)");
  for (const Line &line : program.lines) byLine[&line].lines = 1;
  for (auto &[line, t] : byLine) {
    std::string tag = line->json["tag"].str();
    byOp[line->op] += t, byTag[std::regex_replace(tag, layer, "layer")] += t;
    print(rows, std::to_string(line->number) + " " + tag + " " + line->op + ", host " + std::to_string(line->hostTime * 1e3), t);
  }
  for (auto &[symbol, t] : bySymbol) byKernel[plainName(symbol.data())] += t;
  print(stdout, "op", byOp);
  print(file, "op", byOp), print(file, "tag", byTag), print(file, "kernel", byKernel);
  fclose(file), fclose(rows), fclose(all);
}
