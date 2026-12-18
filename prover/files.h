// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Pieces of files. Any error stops the prover.
#pragma once
#include <fcntl.h>
#include <grp.h>
#include <pwd.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cerrno>
#include <cstring>
#include <deque>
#include <filesystem>
#include <mutex>

#include "machine.h"

// The mode's bits for other accounts. A group that has this account's name and no members is its own.
inline mode_t strangers(const struct stat &x) {
  static std::mutex asking;
  std::lock_guard lock(asking);
  const group *all = x.st_mode & 070 ? getgrgid(x.st_gid) : nullptr;
  const passwd *own = all ? getpwuid(geteuid()) : nullptr;
  return (own && !*all->gr_mem && !strcmp(all->gr_name, own->pw_name) ? x.st_mode : x.st_mode | x.st_mode >> 3) & 7;
}

// No folder on the way is another account's, or open to others.
inline void sheltered(const std::filesystem::path &path) {
  namespace fs = std::filesystem;
  struct stat x, top;
  if (path.empty() || getenv("ONE_USER") || stat("/", &top)) return;
  fs::path at, closed;
  const fs::path whole = fs::absolute(path).parent_path();
  std::deque<fs::path> left(whole.begin(), whole.end());
  for (int links = 40; !left.empty();) {
    at = left[0] == ".." ? at.parent_path() : left[0] == "." || left[0].empty() ? at : at / left[0];
    left.pop_front();
    if (lstat(at.c_str(), &x)) return;
    const bool seen = closed.empty() || !(at / "").string().starts_with((closed / "").string());
    if (seen && ((x.st_uid && x.st_uid != geteuid() && x.st_uid != top.st_uid) || (S_ISDIR(x.st_mode) && !(x.st_mode & S_ISVTX) && strangers(x) & 2)))
      fail("other accounts can change %s", at.c_str());
    if (S_ISLNK(x.st_mode)) {
      const fs::path behind = fs::read_symlink(at);
      left.insert(left.begin(), behind.begin(), behind.end());
      at = at.parent_path();
      if (!links--) fail("the way to %s is too long", path.c_str());
    } else if (seen && x.st_uid == geteuid() && !(strangers(x) & 1)) {
      closed = at;
    }
  }
}

inline bool makeFolder(const std::filesystem::path &folder) { return !exists(folder) && (sheltered(folder), create_directories(folder)); }

// A file to write is no link, has one name and is this account's.
inline const std::string &mine(const std::string &path) {
  struct stat x;
  sheltered(path);
  if (path != "/dev/null" && path != "/dev/stdout" && !lstat(path.c_str(), &x) && (!S_ISREG(x.st_mode) || x.st_nlink > 1 || x.st_uid != geteuid()))
    fail("%s is a link, has a second name or is another account's, so it stays as it is", path.c_str());
  return path;
}

// A name under which an open file is opened again, whatever takes its place in the folder.
struct Held : std::string {
  const int file;
  Held(const std::string &name, int file) : std::string(name), file(file) {}
  Held(const Held &) = delete;
  ~Held() { file < 0 || close(file); }
};

// The same, and one that others may have opened goes first.
inline Held anew(const std::string &path) {
  if (struct stat x; !lstat(mine(path).c_str(), &x) && S_ISREG(x.st_mode) && x.st_mode & 077 && unlink(path.c_str())) fail("can't write %s", path.c_str());
  if (path == "/dev/null" || path == "/dev/stdout") return {path, -1};
  int file = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);  // whatever the folder's default rights
  if (struct stat x; file < 0 && errno == EEXIST &&
      ((file = open(path.c_str(), O_WRONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC)) < 0 || fstat(file, &x) || !S_ISREG(x.st_mode) || x.st_mode & 077 || x.st_nlink > 1 || x.st_uid != geteuid()))
    fail("another program took the name %s", path.c_str());
  const std::string same = "/proc/self/fd/" + std::to_string(file);
  return {file < 0 || access(same.c_str(), W_OK) ? path : same, file};
}

class File {
  std::string path;
  int fd;

  i64 checked(i64 result) const {
    if (result < 0) fail("%s: %s", path.c_str(), strerror(errno));
    return result;
  }

  int opened(int flags) const {
    const Held name = flags & O_TRUNC ? anew(path) : Held(flags & O_CREAT ? mine(path) : path, -1);
    return checked(open(name.c_str(), (name == path ? flags : flags & ~O_NOFOLLOW) | O_CLOEXEC | (flags & O_WRONLY ? 0 : O_NONBLOCK), 0600));
  }

 public:
  explicit File(const std::string &path, int flags = O_RDONLY) : path(path), fd(opened(flags)) {
    if (struct stat x; !(flags & O_WRONLY) && (fstat(fd, &x) || !S_ISREG(x.st_mode))) fail("%s is no plain file", path.c_str());
  }
  File(const File &) = delete;
  ~File() { close(fd); }

  void lock() const { checked(flock(fd, LOCK_EX)); }
  void syncAll() const { checked(fsync(fd)); }
  void sync() const { checked(fdatasync(fd)); }
  void seek(i64 offset) const { checked(lseek(fd, offset, SEEK_SET)); }
  u8 *map() const { return (u8 *)checked((i64)mmap(nullptr, size(), PROT_READ, MAP_SHARED, fd, 0)); }
  i64 size() const { return checked(lseek(fd, 0, SEEK_END)); }

  void read(void *to, i64 n, i64 offset) const {
    for (i64 done = 0, got; done < n; done += got) {
      got = checked(pread(fd, (char *)to + done, n - done, offset + done));
      if (!got) fail("%s is too short", path.c_str());
    }
  }

  std::string all() const {
    if (size() >> 32) fail("%s is too long", path.c_str());
    std::string bytes(size(), 0);
    read(bytes.data(), bytes.size(), 0);
    return bytes;
  }

  void write(const void *from, i64 n) const {
    for (i64 done = 0; done < n;) done += checked(::write(fd, (const char *)from + done, n - done));
  }
};
