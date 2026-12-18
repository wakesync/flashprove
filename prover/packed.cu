// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// --packed: weights that pack.py has packed come to the cards in that form, and are unpacked where they are awaited.
// A file has one share for each card.
#ifdef LONG
// long/packed.cu takes this file's place.
#else
#include <filesystem>

#include "files.h"
#include "packed.cuh"
#include "runtime.h"

void Program::usePacked() {
  namespace fs = std::filesystem;
  std::set<std::string_view> optional;
  for (const Line &line : lines)
    if (line.op == "call await" && line.json["args"].has("if")) optional.insert(line.json["bufs"]["out"].text);
  auto set = [](const Json &j, const std::string &text) { const_cast<Json &>(j).text = *new std::string(text); };
  std::map<std::string_view, Json> coming;
  std::vector<Line> all;
  for (Line &old : lines) {
    Line &line = all.emplace_back(std::move(old));
    const Json out = line.json["bufs"]["out"], &file = line.json["args"]["file"];
    if (line.op == "call fetch" && !optional.count(out.text) && !(*config)["padding"].has(file.text)) {
      fs::path plain = options["weights"] + "/" + file.str();
      while (fs::is_symlink(plain) && fs::exists(plain) && !fs::exists(plain.string() + ".packed")) plain = plain.parent_path() / fs::read_symlink(plain);
      const std::string path = plain.string() + ".packed";
      if (const Block *b = names.at(out.text); !b->each || !fs::exists(path)) continue;
      if (fs::last_write_time(path) < fs::last_write_time(plain)) fail("%s is older than its weights", path.c_str());
      Block &b = buffers.emplace_back();
      b.kind = Buffer::Raw, b.name = file.str() + "/packed." + std::to_string(line.number), b.each = true, b.digits = 1;
      b.bytes = b.n = fs::file_size(path) / cards, b.offset = buffers.size() << 37, names[b.name] = &b;
      set(line.json["bufs"]["out"], b.name), set(file, fs::relative(path, options["weights"]));
      coming[out.text] = line.json;
    } else if (line.op == "call await" && coming.count(out.text)) {
      Json unpack = line.json = coming.extract(out.text).mapped();
      const_cast<Json &>(unpack["bufs"]).items.emplace_back(out).key = "to", set(unpack["writes"].items.at(0), "to");
      all.emplace_back(unpack, old.number, "call unpack_weights");
    }
  }
  lines = std::move(all);
}

CALL(unpack_weights) {
  const Json &from = j["bufs"]["out"], &to = j["bufs"]["to"];
  const std::string path = c.option("weights") + "/" + j["args"]["file"].str();
  Head head;
  File(path).read(&head, sizeof head, 0);
  if (2 * head.n != c.buffer(to).bytes || head.list() + 8 * head.others != c.buffer(from).bytes) fail("%s was packed for another program", path.c_str());
  REQUIRE((head.bits == 10 || head.bits == 12) && head.n % 128 == 0 && head.apart && head.n % head.apart == 0 && (head.apart == 1 || head.apart % 16 == 0));
  return [&c, head, to = c.at<u8>(to), from = c.at<u8>(from), last = endsAwaits()] {
    unpack(c, to, from, head, {u32(head.n / 16)});
    if (last) c.barrier();  // Cards lend each other experts.
  };
}
#endif
