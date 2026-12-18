// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Calls: the built-in ones, and a function's own by way of files (TRACE.md).
#include <sys/socket.h>
#include <unistd.h>

#include <filesystem>

#include "machine.h"

static void noise(Buffer& b, const Json& args) {
  for (int card = 0; card < b.copies(); card++) {
    u64 seed = mix(8 * args.num("seed", 0) + card);
    if (b.kind == "field")
      for (i64 i = 0; i < b.n; i++) b.on<F>(card)[i] = F::reduce(u128(mix(seed + 2 * i + 1)) << 64 | mix(seed + 2 * i));
#ifdef CHAIN
    else if (b.kind == "g127")
      for (i64 i = 0; i < b.n; i++) b.on<G>(card)[i] = G::reduce(u128(mix(seed + 2 * i + 1)) << 64 | mix(seed + 2 * i));
#endif
    else if (b.bf16.size())  // from 2^-7 to 2 in size, or with a width over 8 any finite number
      for (i64 i = 0; i < b.n; i++) {
        u64 x = mix(seed + i);
        b.on<uint16_t>(card)[i] = args.num("width") > 8 ? (x & 0x8000) | (x >> 16) % 0x7f80 : (x & 0x83ff) | 0x3c00;
      }
    else if (b.kind == "int")
      for (u64 i = 0, range = 1ull << args.num("width"); i < b.n; i++) b.set_integer(card, i, i128(mix(seed + i) % range) - range / 2);
    else if (b.kind == "list")
      for (u64 i = 0, bound = args.num("bound"); i < b.n; i++) b.on<u32>(card)[i] = mix(seed + i) % bound;
    else if (b.kind == "raw")
      for (i64 i = 0; i < b.n; i++) b.on<u8>(card)[i] = mix(seed + i);
    else
      for (i64 i = 0; i < b.size() / 4; i++) b.on<u32>(card)[i] = mix(seed + i);
  }
}

// With "unit" and "live", an int's entries aren't negative, and they are 0 outside these runs.
static void noise_in_runs(Buffer& b, const Json& args) {
  const i64 unit = args.num("unit");
  for (int card = 0; card < b.copies(); card++)
    for (i64 k = 0; i64 run : args.nums("live"))
      for (i64 i = 0; i < unit; i++) b.set_integer(card, run * unit + i, mix(mix(8 * args.num("seed") + card) + k++) % (1ull << args.num("width")));
}

static string read_for(const Buffer& b, const string& path) {
  string bytes = read_file(path, 0, b.data.size());
  if (std::filesystem::file_size(path) != bytes.size()) fail(path + " should have " + to_string(bytes.size()) + " bytes");
  return bytes;
}

static string read_padded(const Buffer& b, const Json& padding) {
  string bytes(b.data.size(), 0);
  const vector<i64> own = padding.nums("own"), room = padding.nums("room"), blocks = padding.nums("blocks");
  const i128 at = padding.num("at", 0), gap = padding.num("gap", 0), stride = own.at(1) + gap;
  if (std::min<i128>({own[0], own[1], at, gap}) < 0 || own[0] > room.at(0) || own[1] > room.at(1) || gap >> 40 ||
      room[0] > bytes.size() || room[1] > bytes.size() || i128(room[0]) * room[1] * blocks.size() > bytes.size())
    fail("the padding doesn't fit " + b.name);
  for (i64 k = 0; k < blocks.size(); k++) {
    if (blocks[k] < 0 || !own[0]) continue;
    const i128 from = at + i128(u32(blocks[k])) * own[0] * stride, n = own[0] * stride - gap;
    if (blocks[k] >> 32 || (from + n) >> 62) fail("the padding doesn't fit " + b.name);
    const string file = read_file(options["--weights"] + "/" + padding["file"].text, from, n);
    for (i64 i = 0; i < own[0]; i++) file.copy(&bytes[(k * room[0] + i) * room[1]], own[1], i * stride);
  }
  return bytes;
}

static void fetch(Buffer& b, const string& file) {
  if (file.find("..") + 1) fail("no such file");
  const Json* padding = &config;
  for (const char* key : {"padding", file.c_str()}) padding = padding ? padding->find(key) : nullptr;
  string bytes = padding ? read_padded(b, *padding) : read_for(b, options["--weights"] + "/" + file);
  i64 arrays = b.arrays(), size = b.size() / arrays;
  for (int card = 0; card < b.copies(); card++)
    for (int d = 0; d < arrays; d++) bytes.copy(b.on<char>(card) + d * size, size, (d * b.copies() + card) * size);
}

static std::map<string, vector<char>> parked;

static void unpark(Buffer& b, const string& key) {
  if (parked[key].size() != b.data.size()) fail("no buffer of this size is parked as " + key);
  b.data = parked[key];
}

// Tells calls.py the line's number, and waits until it has made that line's files.
static void ask_model() {
  static int ends[2];
  if (!ends[0]) {
    string script = std::filesystem::read_symlink("/proc/self/exe").replace_filename("calls.py");
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends)) fail("no socket");
    if (!fork()) {
      dup2(ends[1], 0);
      execlp("python3", "python3", script.c_str(), options["program"].c_str(), options["--model"].c_str(), options["--replay"].c_str(),
             options["--requests"].c_str(), options["--weights"].c_str(), nullptr);
      fail("can't start python3");
    }
    close(ends[1]);
  }
  char done;
  if (write(ends[0], &line_number, 8) != 8 || read(ends[0], &done, 1) != 1) fail("the model stopped");
}

INSTRUCTION(call) {
  const string& name = op["name"].text;
  if (name == "noise" && op["args"].find("unit")) return noise_in_runs(buffer(op["bufs"]["out"]), op["args"]);
  if (name == "noise") return noise(buffer(op["bufs"]["out"]), op["args"]);
  if (name == "fetch" && op["bufs"]["out"].text.starts_with("packed ")) return;
  if (name == "fetch" || name == "unpack") return fetch(buffer(op["bufs"]["out"]), op["args"]["file"].text);
  if (name == "park") return void(parked[op["args"]["key"].text] = buffer(op["bufs"]["in"]).data);
  if (name == "unpark") return unpark(buffer(op["bufs"]["out"]), op["args"]["key"].text);
  if (name == "await") return;

  if (!options.count("--replay")) fail("the call " + name + " needs --replay");
  string prefix = options["--replay"] + "/" + to_string(line_number) + ".";
  if (options.count("--model")) {
    for (auto& role : op["bufs"]) write_file(prefix + role.key + ".in", bytes_of(buffer(role).data.data(), buffer(role).data.size()));
    ask_model();
  }
  for (auto& role : op["writes"]) {
    Buffer& b = buffer(op["bufs"][role.text.c_str()]);
    read_for(b, prefix + role.text).copy(b.data.data(), b.data.size());
  }
}
