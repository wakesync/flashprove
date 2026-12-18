// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// --packed: weights that pack.py has packed come to the cards in that form, and are unpacked where they are awaited.
//
// A file has one share for each card: a head, a book of 2^bits pairs of bytes, the low byte of each weight's number in
// the book, the numbers' other bits, and for each pair outside the book (its index << 16 | the pair).
#include <filesystem>

#include "files.h"
#include "padding.h"
#include "runtime.h"

namespace {

struct Head {
  static constexpr size_t BYTES = 256;
  u64 n, apart, bits, others;  // A pair's two bytes lie so far apart.

  HD size_t lows() const { return BYTES + (2 << bits); }
  HD size_t list() const { return lows() + n * bits / 8; }
};

// Where a byte of the file's share goes, if the buffer pads it (functions/padding.py).
struct Padded {
  const u32 *blocks = nullptr;  // the place of each block
  u64 digit, line, lines, digitRoom, lineRoom, linesRoom;

  __device__ u64 operator[](u64 at) const {
    if (!blocks) return at;
    const u64 row = at % digit / line;
    return at / digit * digitRoom + (blocks[row / lines] * linesRoom + row % lines) * lineRoom + at % line;
  }
};

// The places of a card's blocks, if these are its share of the file in all digits.
std::vector<u32> placesOfBlocks(const Json &pad, const Block &b, int card) {
  const std::vector<i64> blocks = pad["blocks"].nums();
  const i64 shares = b.digits * program.cards, each = blocks.size() / shares, own = (std::ranges::max(blocks) + 1) / shares;
  std::vector<u32> places(own, each);
  for (i64 i = 0; i < each; i++)
    for (i64 d = 0, first = blocks[card * each + i]; d < b.digits; d++) {
      if (blocks[(d * program.cards + card) * each + i] != (first < 0 ? -1 : first + d * program.cards * own) || (first >= 0 && first / own != card)) return {};
      if (first >= 0) places[first % own] = i;
    }
  const bool plain = blocks.size() % shares == 0 && !pad["at"].num() && !pad["gap"].num() && (pad["own"][1].num() | pad["room"][1].num()) % 16 == 0;
  return plain && !std::ranges::count(places, each) ? places : std::vector<u32>();
}

// A thread takes 16 pairs at a time, whose upper bits fill one High.
template <class High> __global__ void __launch_bounds__(256) unpackPairs(uint4 *to, const u8 *from, Head head, Padded padded) {
  constexpr int BITS = sizeof(High) / 2;
  __shared__ u16 book[256 << BITS];
  for (int i = threadIdx.x; i < 256 << BITS; i += 256) book[i] = ((const u16 *)(from + Head::BYTES))[i];
  __syncthreads();
  const u32 apart = (head.apart + 15) / 16;
  for (u32 unit = blockIdx.x * 256 + threadIdx.x; unit < head.n / 16; unit += gridDim.x * 256) {
    const uint4 lows = ((const uint4 *)(from + head.lows()))[unit];
    const High high = ((const High *)(from + head.lows() + head.n))[unit];
    u32 low[4] = {lows.x, lows.y, lows.z, lows.w}, x[8] = {};
#pragma unroll
    for (int i = 0; i < 16; i++) x[i / 2] |= (u32)book[u8(low[i / 4] >> i % 4 * 8) | u32(high >> BITS * i) % (1 << BITS) << 8] << i % 2 * 16;
    auto bytes = [&](u32 s) { return uint4{__byte_perm(x[0], x[1], s), __byte_perm(x[2], x[3], s), __byte_perm(x[4], x[5], s), __byte_perm(x[6], x[7], s)}; };
    const u64 first = unit + unit / apart * apart;
    if (head.apart == 1) to[first] = {x[0], x[1], x[2], x[3]}, to[first + 1] = {x[4], x[5], x[6], x[7]};
    else to[padded[16 * first] / 16] = bytes(0x6420), to[padded[16 * (first + apart)] / 16] = bytes(0x7531);
  }
}

__global__ void unpackOthers(u8 *to, const u8 *from, Head head, Padded padded) {
  const u32 k = blockIdx.x * blockDim.x + threadIdx.x;
  if (k >= head.others) return;
  const u64 entry = ((const u64 *)(from + head.list()))[k], i = entry >> 16, first = i + i / head.apart * head.apart;
  if (i < head.n) to[padded[first]] = entry, to[padded[first + head.apart]] = entry >> 8;
}

__global__ void __launch_bounds__(256) placeLines(uint4 *to, const uint4 *from, u32 n, Padded padded) {
  for (u32 unit = blockIdx.x * 256 + threadIdx.x; unit < n; unit += gridDim.x * 256) to[padded[16ull * unit] / 16] = from[unit];
}

// A warp clears what the file leaves of one line.
__global__ void __launch_bounds__(256) clearRest(uint4 *to, const u8 *used, u32 lines, Padded padded) {
  const u32 line = blockIdx.x * 8 + threadIdx.x / 32, room = padded.lineRoom / 16;
  if (line >= lines) return;
  to += blockIdx.y * padded.digitRoom / 16 + (u64)line * room;
  for (u32 i = (used[line / padded.linesRoom] && line % padded.linesRoom < padded.lines ? padded.line / 16 : 0) + threadIdx.x % 32; i < room; i += 32) to[i] = {};
}

}  // namespace

// The packed form of a file, if it serves this buffer, or else what stands in for it.
static std::string packedPath(const Block &b, std::string_view file, bool orPlain = false) {
  namespace fs = std::filesystem;
  const Json &pad = (*program.config)["padding"][file];
  if (!b.each || !(orPlain || given("packed"))) return "";
  for (int card = 0; card < program.cards && pad.has("file"); card++)
    if (placesOfBlocks(pad, b, card).empty()) return "";
  fs::path plain = options["weights"] + "/" + std::string(pad.has("file") ? pad["file"].text : file);
  while (fs::is_symlink(plain) && fs::exists(plain) && !fs::exists(plain.string() + ".packed")) plain = plain.parent_path() / fs::read_symlink(plain);
  const std::string path = plain.string() + ".packed";
  if (!given("packed") || !fs::exists(path)) return orPlain && fs::exists(plain) && fs::file_size(plain) % (16 * program.cards * b.digits) == 0 ? plain.string() : "";
  if (fs::exists(plain) && fs::last_write_time(path) < fs::last_write_time(plain)) fail("%s is older than its weights", path.c_str());
  return path;
}

// A call "unpack" makes weights from a form that the program holds: the packed file, or the file without padding.
void Program::usePacked() {
  namespace fs = std::filesystem;
  std::set<std::string_view> optional;
  std::map<std::string_view, std::string> forms;
  for (const Line &line : lines) {
    if (line.op == "call await" && line.json["args"].has("if")) optional.insert(line.json["bufs"]["out"].text);
    if (line.op == "call unpack") {
      const Block &to = *names.at(line.json["bufs"]["out"].text);
      Block &form = *names.at(line.json["bufs"]["in"].text);
      if (!(forms[form.name] = packedPath(to, line.json["args"]["file"].text, true)).ends_with(".packed")) form.kind = Buffer::Int, form.digits = to.digits;
    }
  }
  auto set = [](const Json &j, const std::string &text) { const_cast<Json &>(j).text = *new std::string(text); };
  auto readPacked = [&](Line &line, Block &b, const std::string &path) {
    const_cast<Json &>(line.json["args"]).items.emplace_back(Json(line.json["args"]["file"])).key = "padded";
    set(line.json["args"]["file"], fs::relative(path, options["weights"]));
    b.bytes = fs::file_size(path) / cards, b.n = b.whole = b.bytes / b.digits;
  };
  std::map<std::string_view, Json> coming;
  std::vector<Line> all;
  for (Line &old : lines) {
    Line &line = all.emplace_back(std::move(old));
    const Json out = line.json["bufs"]["out"], &file = line.json["args"]["file"];
    if (line.op == "call unpack") {
      Json &bufs = const_cast<Json &>(line.json["bufs"]);
      if (const std::string &path = forms.at(bufs["in"].text); path.empty()) {
        std::erase_if(bufs.items, [](const Json &x) { return x.key == "in"; });
        set(line.json["name"], "fetch"), line.op = "call fetch";
        set(all.emplace_back(Json(line.json), old.number, "call await").json["name"], "await");
      } else {
        readPacked(line, *names.at(bufs["in"].text), path), line.op = "call unpack_weights", set(line.json["writes"].items.at(0), "to");
        for (Json &role : bufs.items) role.key = role.key == "in" ? "out" : "to";
      }
    } else if (const auto form = forms.find(out.text); form != forms.end()) {
      if (form->second.empty()) all.pop_back();
      else if (line.op == "call fetch") readPacked(line, *names.at(out.text), form->second);
    } else if (line.op == "call fetch" && !optional.count(out.text)) {
      const std::string path = packedPath(*names.at(out.text), file.text);
      if (path.empty()) continue;
      Block &b = buffers.emplace_back();
      b.kind = Buffer::Raw, b.name = file.str() + "/packed." + std::to_string(line.number), b.each = true, b.digits = 1;
      b.offset = buffers.size() << 37, names[b.name] = &b;
      readPacked(line, b, path), set(line.json["bufs"]["out"], b.name);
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
  const bool plain = c.buffer(from).kind == Buffer::Int;
  Head head{c.buffer(from).bytes / 2, 16};
  if (!plain) File(path).read(&head, sizeof head, 0);
  const Block &b = (const Block &)c.buffer(to);
  const Json &pad = c.config()["padding"][j["args"]["padded"].text];
  Padded padded{};
  std::vector<u8> used;
  if (pad.has("file")) {
    const std::vector<u32> places = placesOfBlocks(pad, b, c.id);
    const u64 lines = pad["own"][0].num(), line = pad["own"][1].num(), linesRoom = pad["room"][0].num(), lineRoom = pad["room"][1].num();
    padded = {c.constant(places), places.size() * lines * line, line, lines, (u64)b.n, lineRoom, linesRoom};
    REQUIRE(head.apart > 1 && (std::ranges::max(places) + 1) * linesRoom * lineRoom <= b.n);
    c.attached<Live>(to) = liveOf(c, to);
    if (b.n % lineRoom == 0) used.resize(ceilDiv(b.n, linesRoom * lineRoom));
    for (u32 place : places)
      if (used.size()) used[place] = 1;
  }
  if (2 * head.n != (padded.digit ? padded.digit * b.digits : b.bytes) || (!plain && head.list() + 8 * head.others != c.buffer(from).bytes)) fail("%s was packed for another program", path.c_str());
  REQUIRE(plain || ((head.bits == 10 || head.bits == 12) && head.n % 128 == 0 && head.apart && head.n % head.apart == 0 && (head.apart == 1 || head.apart % 16 == 0)));
  REQUIRE(head.n / 8 >> 32 == 0);
  return [&c, &b, plain, head, padded, to = c.at<u8>(to), from = c.at<u8>(from), last = endsAwaits() && !c.track, used = used.size() ? c.constant(used) : nullptr] {
    if (used) clearRest<<<dim3(ceilDiv(b.n / padded.lineRoom, 8), b.digits), 256, 0, c.stream>>>((uint4 *)to, used, b.n / padded.lineRoom, padded);
    else if (padded.blocks) CUDA(cudaMemsetAsync(to, 0, b.bytes, c.stream));
    if (plain) placeLines<<<8 * c.sms, 256, 0, c.stream>>>((uint4 *)to, (const uint4 *)from, head.n / 8, padded);
    else (head.bits == 10 ? unpackPairs<u32> : unpackPairs<u64>)<<<8 * c.sms, 256, 0, c.stream>>>((uint4 *)to, from, head, padded);
    if (!plain) unpackOthers<<<head.others / 256 + 1, 256, 0, c.stream>>>(to, from, head, padded);
    if (last) c.barrier();  // Cards lend each other experts.
  };
}
