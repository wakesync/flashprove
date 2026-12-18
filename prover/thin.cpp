// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The direct verifier as the prover's helper (spec/MACHINE.md, section 17). It reads the proof as that is written, and answers with the
// tape's inputs. With --check it later judges the whole proof.
#include <spawn.h>
#include <sys/socket.h>
#include <sys/wait.h>

#include <cstring>
#include <filesystem>
#include <thread>

#include "files.h"
#include "runtime.h"

namespace {

using Words = std::vector<std::string>;
constexpr int YES = 0, NO = 1, GAVE_INPUTS = 4;  // its exit codes

std::span<Fe> inputs;
std::atomic<int> answered;  // batches

Words commandFor(const Card &c) {
  const auto usual = std::filesystem::canonical("/proc/self/exe").replace_filename("../verifier/target/release/verifier");
  Words words = {c.option("thin", usual), c.option("program") + ".thin", "-", "--keep", c.option("keep", "."), "--toy"};
  if (const std::string folder = folderOf(c, "safeguard"); given("second"))
    words.insert(words.end(), {"--head", "safeguard=" + folder + "safeguard.index", "--names", "safeguard=" + folder + "public/safeguard.names"});
  if (program.header.has("index")) words.insert(words.end(), {"--seal", folderOf(c, "index") + "index.seal"});
  if (given("layout")) words.insert(words.end(), {"--layout", c.path("layout")});
  return words;
}

// One socket is its standard input and output.
class Child {
  pid_t pid;
  int ends[2];

 public:
  explicit Child(Words words) {
    pinToSpareCpus();
    std::vector<char *> argv;
    for (std::string &word : words) argv.push_back(word.data());
    argv.push_back(nullptr);
    REQUIRE(!socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends));
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    for (int number : {0, 1}) posix_spawn_file_actions_adddup2(&actions, ends[1], number);
    char *none[] = {nullptr};
    if (int error = posix_spawn(&pid, argv[0], &actions, nullptr, argv.data(), none)) fail("%s: %s", argv[0], strerror(error));
    posix_spawn_file_actions_destroy(&actions), close(ends[1]);
  }

  void write(std::string_view bytes) const {
    for (ssize_t n; !bytes.empty() && (n = send(ends[0], bytes.data(), bytes.size(), MSG_NOSIGNAL)) > 0;) bytes.remove_prefix(n);
  }

  // Up to the end of its output, or of the room.
  void read(char *to, size_t room) const {
    for (ssize_t n; room && (n = recv(ends[0], to, room, 0)) > 0;) to += n, room -= n;
  }

  bool endsWith(int code, bool *refused = nullptr) const {
    std::string said;
    char part[4096];
    int status = -1;
    shutdown(ends[0], SHUT_WR);
    for (ssize_t n; (n = recv(ends[0], part, sizeof part, 0)) > 0;) said.append(part, n);  // All of it, or its last lines meet a closed socket.
    close(ends[0]), waitpid(pid, &status, 0);
    if (status != code << 8) fputs(said.substr(said.size() - std::min<size_t>(said.size(), 1000)).c_str(), stderr);
    if (refused) *refused = status == NO << 8;
    return status == code << 8;
  }
};

}  // namespace

void wantInputs(std::span<Fe> room) { inputs = room; }

void followProof(Card &c) {
  if (inputs.empty() || c.id) return;
  Words words = commandFor(c);
  words.push_back("--inputs");
  c.help([words, proof = proofSoFar().data(), batch = c.batch] {
    const Child child(words);
    const std::jthread reader([&] { child.read((char *)inputs.data(), inputs.size_bytes()), answered++; });
    std::string told;
    for (size_t ready; ready = finalBytes(), answered == batch; usleep(100))
      if (const size_t sent = told.size(); ready > sent) child.write(std::string_view(told.append(proof + sent, ready - sent)).substr(sent));
    if (!child.endsWith(GAVE_INPUTS)) fail("the verifier gave no inputs");
    if (const size_t same = std::mismatch(told.begin(), told.end(), proof).second - proof; same < told.size()) fail("byte %zu of the proof wasn't final", same);
  });
}

void awaitInputs(Card &c) {
  spinUntil(c, [&] { return answered > c.batch; });
}

Step thinCheck(Card &c) {
  return [&c, words = commandFor(c), proof = proofSoFar()] {
    bool refused;
    auto passes = [&] {
      const Child child(words);
      return child.write(proof), child.endsWith(YES, &refused);
    };
    if (!passes() && (refused || !passes())) *c.fault = CHECK_FAILS;  // It may have lacked memory or threads.
  };
}
