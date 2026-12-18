// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The stacks, which a setup program makes once (MACHINE.md section 5). Their files, under --keep or --second:
//
//   STACK.head     sizes, and the seal: its salt, the root, the sample and the answers
//   STACK.tree.K   the top nodes, then card K's subtrees without a large tree's lowest levels, then its leaves;
//                  further cosets count on from the last card
//   STACK.index    the start of the proof that ties this copy to its master
//   key            the tails' secret key, the form of its streams, then what each stack's tails hide and how much of them is used up
//   master/        the same for the master
//   public/        each stack's ID and names; only this folder goes to the verifier
//
// The index is public. Under --index it has its head, its tree and index.seal, and no key, copy or count.
#include <filesystem>
#include <future>

#include "blocks.cuh"
#include "care.h"
#include "commit.h"
#include "early.h"
#include "files.h"
#include "limbs.cuh"
#include "runtime.h"

namespace {

constexpr int REPLACE = O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW;
constexpr int SALT_AT = 32, ROOT_AT = 64, SAMPLE_AT = 96, INDEX_AT = 66, SAMPLES = 16;

std::string pathOf(const Card &c, const std::string &name) {
  REQUIRE(name.find("..") == name.npos);
  return folderOf(c, name) + name;
}
std::string treePath(const Card &c, const Json &j, int coset) { return pathOf(c, j["stack"].str() + ".tree." + std::to_string(coset * c.cards + c.id)); }
Octets headOf(const Card &c, const std::string &stack) { return File(pathOf(c, stack + ".head")).all(); }
Octets indexOf(const Card &c, const std::string &stack) { return File(pathOf(c, stack + ".index")).all(); }
std::map<std::string, Octets> begun;  // heads up to their answers; a tree that is sealed again keeps its head until the new one is whole
Octets newestHead(const Card &c, const std::string &stack) { return begun.count(stack) ? begun[stack] : headOf(c, stack); }
Octets rootOf(const Card &c, const std::string &stack) { return newestHead(c, stack).substr(ROOT_AT, sizeof(Digest)); }
Octets namesOf(const Card &c, const std::string &stack) { return octets(u32(1)) + rootOf(c, stack); }
Octets frameOf(const std::string &stack) { return program.header[stack == "safeguard" || stack == "index" ? stack.c_str() : "model"].str(); }
Octets idOf(const std::string &stack, const Octets &index) { return tagged(frameOf(stack) + index.substr(2, sizeof(Digest)), TAG_ID); }
Octets indexId(const Card &c) { return tagged(frameOf("index") + tagged(headOf(c, "index").substr(ROOT_AT), TAG_FILE), TAG_ID); }
Octets sizesOf(const Card &c, const Json &j) { return octets(std::array<i64, 4>{c.cards, j["total"].num(), j["n"].num(), j["tails"].num()}); }

void putPoints(Card &c, Fe *z, const Octets &bytes) {
  u128 numbers[2];
  bytes.copy((char *)numbers, sizeof numbers);
  c.upload(z, std::vector{reduceShort(numbers[0], 0), reduceShort(numbers[1], 0)});
}

void save(const Card &c, const std::string &name, const Octets &bytes) {
  makeFolder(std::filesystem::path(pathOf(c, name)).parent_path());
  File(pathOf(c, name), REPLACE).write(bytes.data(), bytes.size());
}

bool counts(const std::string &stack) { return !given("test-keys") && given("keep") && stack != "index"; }
int folderEnd(const std::string &stack) { return stack.starts_with("master/") ? 7 : 0; }
std::string keyOf(const Card &c, const std::string &stack) { return folderOf(c, stack) + stack.substr(0, folderEnd(stack)) + "key"; }
Octets nameOf(const std::string &stack) { return tagged(stack.substr(folderEnd(stack)), TAG_NAME); }

// Books t more shown values; a pad's points also count apart. The counts lie in the key's own file, so that they can't be lost while the key lasts.
void spend(const Card &c, const Json &j, i64 t) {
  const std::string stack = j["stack"].str();
  const i64 tails = j["tails"].num();
  REQUIRE(!j.has("pad"));
  if (counts(stack)) book(keyOf(c, stack), nameOf(stack) + rootOf(c, stack), t, tails - std::max<i64>(16, tails / 256), stack);
}
void spendPad(const Card &c, const Json &j) {
  const std::string stack = j["stack"].str();
  spend(c, j, 2);
  if (counts(stack) && j.has("skip") && !order().trial) book(keyOf(c, stack), tagged("pad" + nameOf(stack), TAG_NAME) + rootOf(c, stack), 2, SAMPLES, stack);
}

Digest readNode(const Tree &tree, const File &file, u64 node) {
  const bool stored = node < 2 * tree.n >> tree.dropped;
  if (!stored && node < tree.n) return hashNode(readNode(tree, file, 2 * node), readNode(tree, file, 2 * node + 1));
  i64 at = node < 2 * tree.subtrees() ? node * sizeof(Digest) : tree.topBytes() + tree.local(node) * sizeof(Digest);
  Digest d;
  file.read(&d, sizeof d, stored ? at : at + tree.nodeBytes() - tree.share() * sizeof d);
  return d;
}

// A coset's root, or a node above those.
Digest overCosets(const Card &c, const Json &j, const Tree &tree, i64 node) {
  if (const i64 coset = node - j["cosets"].num(1); coset >= 0) return readNode(tree, File(treePath(c, j, coset)), 1);
  return hashNode(overCosets(c, j, tree, 2 * node), overCosets(c, j, tree, 2 * node + 1));
}

// A helper fills in this card's siblings from the trees' files.
void readSiblings(Card &c, const Json &j, const Tree &tree, std::vector<u64> nodes, u8 *to) {
  c.help([=, &c, &j] {
    for (u64 cosets = j["cosets"].num(1), coset = 0; coset < cosets; coset++) {
      File file(treePath(c, j, coset));
      if (file.size() != tree.topBytes() + tree.nodeBytes() + tree.share() * sizeof(Digest)) fail("%s is for other sizes", treePath(c, j, coset).c_str());
      for (size_t i = 0; i < nodes.size(); i++) {
        const u64 width = std::bit_floor(nodes[i]) / cosets, node = width | (nodes[i] & (width - 1));  // in its coset's tree
        if (width ? nodes[i] / width == cosets + coset && c.id == (node < 2 * tree.subtrees() ? 0 : tree.owner(node)) : !coset && !c.id)
          memcpy(to + i * sizeof(Digest), (width ? readNode(tree, file, node) : overCosets(c, j, tree, nodes[i])).w, sizeof(Digest));
      }
    }
  });
}

// An open's columns need the rows, so the next batch may write them.
struct Columns {
  std::array<i64, 3> sizes{};  // of its early, if it has one
  Opening opening;
  Stream coins;
  u8 *place = nullptr;
};
Columns &deferredOf(Card &c, const Json &j) { return c.state<std::map<std::string, Columns>>()[j["keep"].str()]; }

std::function<void(const Columns &)> prepareKeptColumns(Card &c, const Json &j) {
  Fe *values = c.scratch<Fe>(j["rows"].num() * j["t"].num());
  return [=, &c, evaluate = prepareColumns(c, j, values), t = j["t"].num()](const Columns &wanted) {
    evaluate(wanted.coins);
    wanted.opening.move(c, wanted.place, values, t, 1);
  };
}

// Appends to a file, through pinned memory.
struct Saver {
  static constexpr size_t ROOM = 256 << 20;
  u8 *pinned;

  Saver() { CUDA(cudaMallocHost(&pinned, ROOM)); }
  void add(Card &c, const File &file, const void *from, size_t bytes) {
    c.atEnd([this] { explicit_bzero(pinned, ROOM); });
    for (size_t done = 0, n; done < bytes; done += n) {
      CUDA(cudaMemcpyAsync(pinned, (const u8 *)from + done, n = std::min(ROOM, bytes - done), cudaMemcpyDefault, c.stream));
      CUDA(cudaStreamSynchronize(c.stream));
      file.write(pinned, n);
    }
  }
};

}  // namespace

std::string folderOf(const Card &c, const std::string &name) {
  const char *own = name.starts_with("index") ? "index" : name.find("safeguard") + 1 ? "second" : "keep";
  return c.option(given(own) ? own : "keep", ".") + "/";
}

std::vector<Fe> Opening::points(const Json &j) const {
  static const Fe root = rootOfUnity(1ul << 32);
  std::vector<Fe> all;
  for (u64 position : drawn) all.push_back(pointAt(position, cosetSize(j), root));
  return all;
}

void Opening::setPos(Card &c, const Json &j, void *pos) const {
  if (j.has("cosets")) c.upload((Fe *)pos, points(j));
  else c.upload((u32 *)pos, positions);
}

static bool hides(const Json &j) { return j["stack"].text == "index" || (j.has("salt") && j["tails"].num()); }

Step commitKept(Card &c, const Json &j) {
  REQUIRE(hides(j) || j["again"].flag());
  if (const std::string stack = j["stack"].str(); c.sizing && !c.id && !j["again"].flag() && counts(stack) && !doorsOpen() && (c.key("weights"), booked(keyOf(c, stack), nameOf(stack))))
    fail("a stack is committed here already; start from an empty folder");
  auto tree = std::make_shared<Tree>(c, j);
  auto seal = [=, &c, &j, z = c.at<Fe>(j["z"]), stack = j["stack"].str()] {
    const Octets root = octets(overCosets(c, j, *tree, 1));
    Transcript fresh;
    fresh.chain(stack == "safeguard" ? "sample2" : stack == "index" ? "sample3" : "sample", root + frameOf(stack));
    const Octets sample = octets(hashNumber(fresh.s, 0, TAG_SAMPLE));
    const Octets salt = octets(j.has("salt") ? c.secrets(stack == "safeguard" ? "weights2" : "weights", j["salt"].num()).block(j["n"].num()).digest() : Digest{});
    putPoints(c, z, sample);
    if (c.id == 0) begun[stack] = sizesOf(c, j) + salt + root + sample, j["again"].flag() ? void() : save(c, stack + ".head", begun[stack]), spend(c, j, 0);
    c.hostBarrier();
  };
  if (j["again"].flag()) return seal;
  std::vector<Row> rows = parseRows(c, j);
  tree->nodes = c.scratch<Digest>(tree->nodeBytes() / sizeof(Digest)), tree->unfinished = c.at<void>(j["leaves"]);
  REQUIRE(c.buffer(j["leaves"]).n == tree->share() * (c.cards == 8 ? 64 : 176));
  Step build = prepareTree(c, j, rows, *tree);
  if (j["start"].num() + std::ssize(rows) < j["total"].num()) return [build, tree] { build(); };

#ifdef LONG
  if (c.sizing) noteSaved(tree->topBytes() + tree->nodeBytes() + tree->share() * sizeof(Digest));
#endif
  makeFolder(folderOf(c, j["stack"].str()));
  if (const auto head = pathOf(c, j["stack"].str() + ".head"); !given("test-keys") && std::filesystem::exists(head)) fail("%s exists; run the setup in an empty folder", head.c_str());
  return [=, &c, &j, &saver = c.state<Saver>()] {
    CUDA(cudaMemsetAsync(tree->nodes, 0, tree->blocks * sizeof(Digest), c.stream));  // No kernel writes these.
    build();
    File file(treePath(c, j, j["coset"].num()), REPLACE | (tree->n >= 1 << 30 ? O_DIRECT : 0));  // such trees would push the weights out of the file cache
    saver.add(c, file, tree->top.data(), tree->topBytes());
    saver.add(c, file, tree->nodes, tree->nodeBytes());
    saver.add(c, file, tree->unfinished, tree->share() * sizeof(Digest));
    c.hostBarrier();
    if (j["coset"].num() + 1 >= j["cosets"].num()) seal();
  };
}

INSTRUCTION(deal) {
  const Buffer &b = c.buffer(j["out"]);
  u8 *out = c.at<u8>(j["out"]);
  i64 across = j["across"].num(), length = c.cards * across, R = b.n / length, row = 0;
  std::vector<std::tuple<u8 *, const u8 *, i64, Bf16>> copies;
  std::vector<Step> gathers;
  for (const Json &part : j["parts"]) {
    if (part.has("blocks")) {
      const Blocks blocks(c, part);
      REQUIRE(blocks.len <= across && row + std::ssize(blocks.rows) <= R * c.cards);
      for (i64 i = 0; auto [len, digits] : blocks.rows) {
        REQUIRE(digits <= b.digits);
        if (len) gathers.push_back(blocks.gather(c, c.peer((i8 *)out + row % R * length + c.id * across, row / R), digits, b.n, 1, len, len, i * blocks.len));
        i++, row++;
      }
      continue;
    }
    View v = c.view(part);
    REQUIRE(b.bf16 == v.b->bf16);
    REQUIRE(v.b->kind == Buffer::Int && v.b->digits <= b.digits && part["len"].num() <= across && row + part["rows"].num() <= R * c.cards);
    for (i64 i = 0; i < part["rows"].num(); i++, row++)
      for (int d = 0; d < v.b->digits; d++)
        copies.emplace_back(c.peer(out + (d * b.n + row % R * length + c.id * across) * b.entryBytes(), row / R),
                            (u8 *)v.p + d * v.b->n + i * part["stride"].num() * v.b->entryBytes(), part["len"].num(), v.b->bf16);
  }
  return [=, &c, &b] {
    CUDA(cudaMemsetAsync(out, 0, b.bytes, c.stream));
    c.barrier();
    for (auto &gather : gathers) gather();
    for (auto [to, from, n, bf16] : copies) {
      if (bf16.is) dealLimbs((u16 *)to, (u16 *)from, n, across / LIMBS, c.stream);
      else CUDA(cudaMemcpyAsync(to, from, n * b.entryBytes(), cudaMemcpyDefault, c.stream));
    }
    c.barrier();
  };
}

INSTRUCTION(evaluate) {
  return [&c, z = c.at<Fe>(j["z"]), answer = prepareAnswers(c, parseRows(c, j), c.at<Fe>(j["answers"]), 2)] {
    const Fe *points = (const Fe *)c.fetch(z, 2 * sizeof(Fe), false);
    answer({points, points + 2});
  };
}

INSTRUCTION(save) {
  return [&c, &j, in = c.at<Fe>(j["in"]), stack = j["stack"].str()] {
    const Octets answers = fetchAnswers(c, in, j["total"].num(), 2);
    if (c.id) return;
    const std::string head = mine(pathOf(c, stack + ".head")), part = pathOf(c, stack + ".part");
    spendPad(c, j), save(c, stack + ".part", newestHead(c, stack) + answers), File(part).sync();
    std::filesystem::rename(part, head), begun.erase(stack);
    if (stack == "index") save(c, "index.seal", headOf(c, stack).substr(ROOT_AT));
  };
}

INSTRUCTION(once) {
  return [&c, stack = j["stack"].str(), link = program.header["link"].flag()] {
    const Octets head = headOf(c, "master/" + stack), seal = head.substr(ROOT_AT) + head.substr(SALT_AT, sizeof(Digest)) + Octets(6, 0);
    const Octets roots = tagged(seal, TAG_LEAF) + tagged(rootOf(c, stack), TAG_COPY);
    const Octets index = program.header.has("index") ? statementOf(c, "index") : "";
    c.transcript.chain(stack == "safeguard" ? link ? "link2" : "safeguard" : link ? "link" : "weights", program.plan + index + frameOf(stack) + program.optionBytes() + roots);
    const Octets start = roots + Octets(head.size() - SAMPLE_AT, 0) + head.substr(SALT_AT);  // "tie" fills in the index
    c.write(start.data(), start.size());
  };
}

INSTRUCTION(tie) {
  return [&c, &j, z = c.at<Fe>(j["z"]), in = c.at<Fe>(j["in"]), stack = j["stack"].str()] {
    const Octets points((const char *)c.fetch(z, 2 * sizeof(Fe), false), 2 * sizeof(Fe)), answers = fetchAnswers(c, in, j["total"].num(), 2);
    c.send(answers.data(), answers.size());
    if (c.id) return;
    spendPad(c, j);
    const Octets index = Octets(proofSoFar().substr(0, INDEX_AT)) + points + answers;
    index.copy((char *)proofSoFar().data(), index.size());
    save(c, stack + ".index", index);
    save(c, "public/" + stack + ".names", namesOf(c, stack));
    save(c, "public/" + stack + ".id", idOf(stack, index));
    followProof(c);
  };
}

Octets statementOf(const Card &c, const std::string &stack) {
  if (stack == "index") return indexId(c) + headOf(c, stack).substr(SAMPLE_AT, sizeof(Digest));
  const Octets index = indexOf(c, stack);
  return idOf(stack, index) + tagged(index, TAG_FILE) + tagged(namesOf(c, stack), TAG_FILE);
}

INSTRUCTION(given) {
  return [&c, &j, z = c.at<Fe>(j["z"]), answers = c.view(j["answers"]), stack = j["stack"].str(), index = std::make_shared<Octets>()] {
    if (index->empty()) {
      const Octets head = headOf(c, stack);
      *index = stack.starts_with("master/") || stack == "index" ? head.substr(SAMPLE_AT) : indexOf(c, stack).substr(INDEX_AT);
      if (!head.starts_with(sizesOf(c, j)) || std::ssize(*index) != 32 * (1 + c.cards * j["total"].num())) fail("%s has other sizes", stack.c_str());
    }
    putPoints(c, z, *index);
    putAnswers(c, answers, index->substr(32), j["start"].num(), j["rows"].num(), 2);
  };
}

Step openKept(Card &c, const Json &j) {
  REQUIRE(hides(j));
  auto write = prepareKeptColumns(c, j);
  const std::array sizes{j["rows"].num(), j["n"].num(), j["t"].num()};
  Columns *deferred = deferredOf(c, j).sizes[1] ? &deferredOf(c, j) : nullptr;
  if (deferred && deferred->sizes != sizes) fail("this open's early has other sizes");

  return [=, &c, &j, tree = Tree(c, j), pos = c.at<void>(j["pos"])] {
    const Opening opening(c, j);
    const Columns wanted{sizes, opening, c.coins(j["first"].num()), opening.reserve(c, j)};
    if (opening.bytes) readSiblings(c, j, tree, opening.missing, opening.siblings(wanted.place));
    if (opening.bytes && c.id == 0 && !order().trial) c.help([&c, &j] { spend(c, j, j["t"].num()); });
    if (!deferred || !c.deferring) return write(wanted);
    REQUIRE(!deferred->place);
    *deferred = wanted;
    opening.setPos(c, j, pos);
  };
}

INSTRUCTION(early) {
  const Step onlyFold = j.has("rest") ? prepareLimbRows(c, j) : Step();
  if (c.option("defer") == "") return onlyFold;
  Columns &deferred = deferredOf(c, j);
  deferred.sizes = {j["rows"].num(), j["n"].num(), j["t"].num()};
  auto points = [&deferred, &j] { return deferred.place ? deferred.opening.points(j) : std::vector<Fe>(); };
  for (auto &part : j["parts"]) {
    if (c.sizing || !part["len"].num() || part["o"].num() || part["c"].num() || part["stride"].num() != part["len"].num()) continue;
    EarlyPart &early = c.attached<EarlyPart>(part) = {points, part["rows"].num(), part["len"].num()};
    CUDA(cudaMalloc(&early.values, early.rows * deferred.sizes[2] * sizeof(Fe)));
  }
  return [&deferred, onlyFold, write = prepareKeptColumns(c, j)] {
    if (deferred.place) write(deferred);
    else if (onlyFold) onlyFold();
    deferred.place = nullptr;
  };
}
