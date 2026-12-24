"""Offline FP2 witness. Run in an isolated checkout, not as a security sandbox.

Verification samples sum 16 full fv or 32 indexer runs without cached heads.
Neither CLI accepts a job count: both inherit the selected Linux CPU mask.
fv's stored toy YES is exit 4, unrelated to this driver's hostile exit 4.
Single-case corpus deferral relative to issue #318: only one frozen offline
stored case (examples/stored) is staged here (honest corpus_cases: 1),
deferring multi-key and multi-shape corpus expansion. Counts are unique inputs,
never repetitions. The 11 shared refusals include both names; indexer also
takes proof.thin directly, unlike fv (12 refusals).

Shared versioned output contract (fp2_schema: 1), flat numeric single-line JSON:
- Common keys (both profiles): fp2_schema, bench_reps, pinned, j1_cpus, j8_cpus,
  alike_ok, corpus_cases, honest_verified, differential_identical,
  altered_rejected, peak_rss_kib, build_wall_s, verify_wall_s,
  verify_wall_min_s, verify_wall_max_s.
- proved-fast adds: same_simd_ok, verify_j1_wall_s, verify_j8_wall_s,
  fv_verify_j1_wall_s, fv_verify_j8_wall_s.
- verifier-indexer adds: verifier_batch_wall_s, compile_circuit_wall_s.
Integers are int (flags 0/1; fp2_schema=1, pinned=1, same_simd_ok=1 for fast);
timings are finite positive floats; verify_wall_min_s <= verify_wall_s <=
verify_wall_max_s; verify_wall_s equals the pack primary metric
(verify_j1_wall_s for proved-fast, verifier_batch_wall_s for verifier-indexer).
fv_verify_jN_wall_s aliases verify_jN_wall_s. On one CPU reuse j1 and report
j8_cpus=1. peak_rss_kib covers measured verify runs only. alike_ok=0 means
skipped. Failure has no stdout.

CPU build scope: frozen() verifies FILES and every in-scope CPU entry
(CPU_SCOPE_FILES + CPU_SCOPE_TREES, matching the SwarmLab fp2-cpu-mirror scope)
so the benchmark runs identically in a full checkout or a narrow CPU mirror.

--require-alike provisioning: running proved/alike.sh offline requires both the
pinned charon_rust toolchain from proved/pins and vendored Rust library crates
at proved/out/crates (provisioned ahead of time via `sh proved/build.sh fetch`
on a connected host). Without --require-alike, alike.sh runs only when both
charon_rust and proved/out/crates are present.

SIMD parity: this driver independently derives the expected host SIMD kind set
from /proc/cpuinfo and proved/fast/*.flags and verifies proved/build.sh test
completion against it. Because same_simd compiles candidate proved/fast/*.rs
code, marker integrity relies on SwarmLab Surface B static checks (no print,
IO, exit, abort, process, env, fs, net, FFI, asm, include, libc, or syscall
escapes in proved/fast/) and process/VM isolation.

Split stages (docs/FP2_SPLIT_WITNESS.md has the interface): without --stage the
script does everything in one process, as described above. --stage qualify does
all of it except the timed batches and exports the sealed binary it checked with
a manifest. --stage time builds nothing: it takes the manifest's digest from its
caller, checks the bundle against it and this checkout, and times those bytes
between the same two adversarial gates. A digest is no signature. This script
doesn't authenticate who qualified a bundle, can't tell a first timing from a
replay, and doesn't isolate itself from a candidate that runs as the same user.
The caller must provide all three.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import re
import select
import shutil
import signal
import site
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import suppress
from pathlib import Path

FP2_SCHEMA = 1
DEFAULT_TOTAL_TIMEOUT_S = 900
FV_BATCH = 16
INDEX_BATCH = 32
FILES_SHA256 = "f18bd1aa7434ca7db03f6bb3798004255600aa77eb88f605e6c090180d47f085"
CORPUS_SHA256 = "d86db626131041a88cb0d684b6c8e3147b4b789b22d418832433bafd2faa7109"
FLAGS = {
    "proved/flags": "0482a97306e5e73ea06c604c5e9ce492e90610e79a8cf4e39b7e320e208098f3",
    "proved/fast/aarch64-aes.flags": "89ec86e988b47a80509e7dd9da38f2eed9f58073598fd2439029b9f4c6e65198",
    "proved/fast/x86_64-v3.flags": "cbf1b7cb15000571a6df94ccb5c997957231e9c9e4a26319544d2bfacb9e9994",
    "proved/fast/x86_64-v4.flags": "f43896bd251fec929247c30a3f0d5a99fd89a74d06d331583620d90ff60de399",
}
CPU_SCOPE_FILES = frozenset(
    {
        "VERSION",
        "SUMS",
        "build.sh",
        "check.py",
        "batches.py",
        "kit.py",
        "own.py",
        "pack.py",
        "start.py",
        "fp",
        "rust-toolchain.toml",
        "proved/FV/Lower/Note.lean",
        "proved/FV/Lower/Twin.lean",
        "proved/FV/Exe/Lower.lean",
        "proved/FV/Sources.lean",
        "proved/build.sh",
        "proved/flags",
        "proved/pins",
        "proved/alike.sh",
        "proved/alike.awk",
        "proved/names.txt",
        "proved/names.awk",
        "proved/unpack.sh",
        "proved/programs.sums",
    }
)
CPU_SCOPE_TREES = (
    "verifier/",
    "client/",
    "cpu/",
    "plan/",
    "statement/",
    "functions/",
    "reference/",
    "examples/",
    "tests/",
    "third_party/",
    "prover/",
    "proved/src/",
    "proved/fast/",
    "proved/bin/",
    "proved/tests/",
    "proved/web/",
    "proved/stored/",
)

SPLIT_SCHEMA = 1
MANIFEST_KIND = "flashprove.fp2_split.manifest"
MANIFEST = "manifest.json"
# Every file that a bundle may hold beside its manifest, and its most bytes.
BUNDLE_LIMITS = {
    "proved-fast": {"candidate": 32 << 20},
    "verifier-indexer": {"candidate": 32 << 20, "program": 8 << 20},
}
MANIFEST_LIMIT = 256 << 10
SOURCE_MARK = "@SOURCE@"  # stands for the staged checkout in the oracle's lines
# What build.sh, proved/build.sh and proved/fast/*.flags ask of a processor, as /proc/cpuinfo names it.
CPU_FEATURES = frozenset(
    "abm aes avx2 avx512bw avx512cd avx512dq avx512f avx512vl bmi1 bmi2 f16c fma movbe pclmulqdq pmull popcnt".split()
)

ROOT = Path(__file__).resolve().parents[1]
FV = Path("proved/out/fv")
V = Path("verifier/target/release/verifier")


def in_cpu_scope(name):
    return name in CPU_SCOPE_FILES or name.startswith(CPU_SCOPE_TREES)


def commands(x, root):
    ids = json.loads((x / "ids").read_text())
    plan, _, _, _, folder = next(
        line.split() for line in (root / "proved/programs.sums").read_text().splitlines() if " plan stored " in line
    )
    g = x / "given"
    k = g / "keep"
    f = [
        FV,
        "verify",
        root / "proved/stored" / folder,
        "plan=" + plan,
        "toy=yes",
        "id=" + ids["weights"],
        "gid=" + ids["safeguard"],
    ]
    v = [V, x / "kit/proof.thin", g / "proof", "--toy"]
    for prefix, key in [("", "weights"), ("g", "safeguard")]:
        for field, option, ext in [("weights", "--head", "proof"), ("names", "--names", "names")]:
            path = k / f"{key}.{ext}"
            f.append(f"{prefix}{field}={path}")
            v.extend([option, f"{key}={path}"])
    f.extend([f"batch={g}/proof", f"receipts={g}/receipts", f"requests={x}/requests"])
    v.extend(["--receipts", g / "receipts", "--requests", x / "requests"])
    return f, v


class Failure(Exception):
    def __init__(self, message, code=1):
        super().__init__(message)
        self.code = code


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise Failure("not a regular file: " + path.name, 4)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frozen(root, index, dest=None, record=None):
    manifest = root / "FILES"
    if digest(manifest) != FILES_SHA256:
        raise Failure("FILES mismatch", 4)
    if set((root / "proved/fast").glob("*.flags")) != {root / f for f in FLAGS if f.endswith(".flags")}:
        raise Failure("flag set mismatch", 4)
    for name, expected in FLAGS.items():
        if digest(root / name) != expected:
            raise Failure("flag digest mismatch: " + name, 4)
    fast = {f"proved/fast/{f}.rs" for f in ("par", "simd", "simd_clmul", "heap")}
    staged = {}
    seen_scope = set()
    for line in manifest.read_text().splitlines():
        expected, name = line.split(maxsplit=1)
        if not in_cpu_scope(name):
            continue
        seen_scope.add(name)
        source = root / name
        editable = name.startswith("verifier/src/") if index else name in fast
        observed = digest(source)
        if not editable and observed != expected:
            raise Failure("frozen mismatch: " + name, 4)
        if record is not None:
            record[name] = observed
        # Only in-scope manifest inputs enter the build. No targets, caches or local configs.
        if dest:
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(source, target)
            target.chmod(target.stat().st_mode | 0o200)
            staged[target] = observed
            if digest(target) != observed:
                raise Failure("copy mismatch: " + name, 4)
    if not CPU_SCOPE_FILES <= seen_scope:
        raise Failure("missing CPU scope entries in FILES", 4)
    return staged


def chmod_readonly(base, writable_dirs=(), writable_files=()):
    w_dirs = {p.resolve() for p in writable_dirs}
    w_files = {p.resolve() for p in writable_files}
    dirs = [base]
    for path in base.rglob("*"):
        if path.is_symlink():
            continue
        if path.is_dir():
            dirs.append(path)
        elif path.resolve() not in w_files:
            path.chmod(path.stat().st_mode & ~0o222)
    for folder in sorted(dirs, key=lambda p: len(p.parts), reverse=True):
        if folder.resolve() not in w_dirs:
            folder.chmod(folder.stat().st_mode & ~0o222)


def chmod_writable(base):
    if base.is_symlink() or not base.exists():
        return
    if base.is_dir():
        with suppress(OSError):
            base.chmod(base.stat().st_mode | 0o700)
        for folder in (p for p in base.rglob("*") if not p.is_symlink() and p.is_dir()):
            with suppress(OSError):
                folder.chmod(folder.stat().st_mode | 0o700)
        for path in base.rglob("*"):
            if not path.is_symlink() and path.is_file():
                with suppress(OSError):
                    path.chmod(path.stat().st_mode | 0o200)
    elif base.is_file():
        with suppress(OSError):
            base.chmod(base.stat().st_mode | 0o200)


def affinity(threads):
    return sorted(os.sched_getaffinity(0), key=lambda n: (n == 0, n))[: min(threads, 8)]


def cleanup(p, fd=None, wait_s=5.0):
    pgid = p.pid
    leader_timed_out = False
    try:
        if p.returncode is None:
            with suppress(ProcessLookupError):
                os.killpg(pgid, signal.SIGKILL)
            # Neither pidfd_open nor select needs to have succeeded.
            try:
                p.wait(timeout=wait_s)
            except subprocess.TimeoutExpired:
                leader_timed_out = True
        # Bounded reap of any direct children that belong exclusively to pgid.
        # group_reaped confirms no direct children remain in pgid (ECHILD).
        deadline = time.monotonic() + min(wait_s, 1.0)
        group_reaped = False
        while True:
            try:
                reaped, status = os.waitpid(-pgid, os.WNOHANG)
            except ChildProcessError:
                group_reaped = True
                break
            if reaped == pgid:
                p.returncode = os.waitstatus_to_exitcode(status)
            if reaped == 0:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                with suppress(ProcessLookupError):
                    os.killpg(pgid, signal.SIGKILL)
                time.sleep(min(0.01, remaining))
            if time.monotonic() >= deadline:
                break
        if leader_timed_out or p.returncode is None or not group_reaped:
            raise Failure(f"cleanup incomplete for process group {pgid}")
    finally:
        if fd is not None:
            os.close(fd)


class Runner:
    def __init__(self, timeout, tmp, root):
        self.deadline = time.monotonic() + timeout
        self.root, self.tmp = root, tmp
        self.logs_dir = tmp / "logs"
        self.logs_dir.mkdir(exist_ok=True)
        self.pins = {}
        self.trees = {}
        self.rss = 0
        self.env = dict(
            os.environ,
            PYTHONPATH=str(root),
            PYTHONUSERBASE=site.getuserbase(),  # retain installed packages under scratch HOME
            PYTHONDONTWRITEBYTECODE="1",
            RUSTUP_HOME=os.environ.get("RUSTUP_HOME", str(Path.home() / ".rustup")),
            HOME=str(tmp),
            TMPDIR=str(tmp),
            CARGO_HOME=str(tmp / "cargo"),
            XDG_CACHE_HOME=str(tmp / "cache"),
            XDG_STATE_HOME=str(tmp / "state"),
            XDG_CONFIG_HOME=str(tmp / "config"),
            XDG_DATA_HOME=str(tmp / "data"),
            XDG_RUNTIME_DIR=str(tmp / "runtime"),
        )

    def seal(self, source, name):
        expected = digest(source)
        folder = self.tmp / name
        folder.mkdir()
        target = folder / source.name
        shutil.copyfile(source, target)
        target.chmod(0o500)
        folder.chmod(0o500)
        self.pins[target] = expected
        self.check()
        return target

    def pin_tree(self, base, allowed_symlinks=()):
        if base.is_symlink() or not base.is_dir():
            raise Failure("fixture tree invalid: " + base.name, 4)
        allowed = frozenset(allowed_symlinks)
        files = set(base.rglob("*"))
        if not allowed <= files or any(not p.is_symlink() for p in allowed):
            raise Failure("symlink integrity mismatch: " + base.name, 4)
        dirs = frozenset(p for p in files if not p.is_symlink() and p.is_dir())
        for p in files:
            if p.is_symlink():
                if p not in allowed:
                    raise Failure("unexpected symlink in tree: " + p.name, 4)
                if p not in self.pins or not isinstance(self.pins[p], tuple):
                    raise Failure("unpinned symlink in tree: " + p.name, 4)
            elif not p.is_dir():
                observed = digest(p)
                if p in self.pins and self.pins[p] != observed:
                    raise Failure("integrity mismatch: " + p.name, 4)
                self.pins[p] = observed
        self.trees[base] = (files, allowed, dirs)

    def observed(self, path):
        return digest(path)

    def check(self):
        if self.logs_dir.is_symlink() or not self.logs_dir.is_dir() or any(self.logs_dir.iterdir()):
            raise Failure("fixture tree changed", 4)
        for base, (files, allowed, dirs) in self.trees.items():
            if base.is_symlink() or not base.is_dir() or set(base.rglob("*")) != files:
                raise Failure("fixture tree changed", 4)
            if any(p.is_symlink() for p in files - allowed) or any(
                p.is_symlink() or not p.is_dir() for p in dirs
            ):
                raise Failure("fixture tree changed", 4)
        for path, expected in self.pins.items():
            if isinstance(expected, tuple):
                target, target_digest = expected
                if not path.is_symlink() or Path(os.readlink(path)) != target:
                    raise Failure("symlink integrity mismatch: " + path.name, 4)
                if target_digest is None:
                    if target.is_symlink() or not target.is_dir():
                        raise Failure("symlink target mismatch: " + path.name, 4)
                elif self.observed(target) != target_digest:
                    raise Failure("integrity mismatch: " + path.name, 4)
            elif self.observed(path) != expected:
                raise Failure("integrity mismatch: " + path.name, 4)

    def run(self, cmd, cpus=None, budget=30, check=True):
        self.check()
        self.rss = 0
        start = time.monotonic()
        end = min(start + budget, self.deadline)
        if end <= start:
            raise Failure("deadline exceeded", 124)
        with tempfile.TemporaryFile(dir=self.logs_dir) as log:
            mask = os.sched_getaffinity(0)
            p = fd = None
            primary_exc = None
            try:
                try:
                    if cpus:
                        os.sched_setaffinity(0, cpus)
                    p = subprocess.Popen(
                        cmd,
                        cwd=self.root,
                        stdin=subprocess.DEVNULL,
                        stdout=log,
                        stderr=subprocess.STDOUT,
                        start_new_session=True,
                        env=self.env,
                    )
                finally:
                    if cpus:
                        os.sched_setaffinity(0, mask)
                fd = os.pidfd_open(p.pid)
                timed_out = (
                    not select.select([fd], [], [], max(0.0, end - time.monotonic()))[0]
                    or time.monotonic() > end
                )
                elapsed = time.monotonic() - start
                # Kill the entire owned process group before reaping the leader
                # so pid/pgid cannot be recycled while descendants survive.
                with suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)
                if timed_out:
                    raise Failure(f"timeout: {cmd[0]}", 124)
                _, status, usage = os.wait4(p.pid, 0)
                rc = p.returncode = os.waitstatus_to_exitcode(status)
                self.rss = usage.ru_maxrss
            except BaseException as exc:
                primary_exc = exc
                raise
            finally:
                if p is not None:
                    if primary_exc is None:
                        cleanup(p, fd)
                    else:
                        try:
                            cleanup(p, fd)
                        except Exception as cleanup_exc:
                            note = f"cleanup error: {cleanup_exc}"
                            if hasattr(primary_exc, "add_note"):
                                primary_exc.add_note(note)
                            else:
                                primary_exc.__notes__ = [*getattr(primary_exc, "__notes__", ()), note]
            self.check()
            if not check and log.seek(0, 2) > 65536:
                raise Failure("oversized verifier output")
            log.seek(max(0, log.tell() - 65536))
            text = log.read(65536).decode(errors="replace")
            if check and rc:
                raise Failure(f"{cmd[0]} exited {rc}: {text[-1500:]}", 3 if rc == 3 else 1)
            return rc, text, elapsed


class CachedRunner(Runner):
    """Checks all that Runner does, but reads a file again only if its inode has changed since it was last read.

    A change by a call sets the inode's ctime, which an unprivileged process can't set back. A process that left its
    group and kept a writable mapping can still change bytes unseen until recheck(), and undo that before it. The
    caller's guest has to rule such processes out: see docs/FP2_SPLIT_WITNESS.md.
    """

    SETTLED_NS = 100_000_000  # far above a clock tick, within which two changes can have one ctime

    def __init__(self, *args):
        super().__init__(*args)
        self.known = {}

    def observed(self, path):
        def mark():
            x = os.lstat(path)
            return x.st_dev, x.st_ino, x.st_mode, x.st_nlink, x.st_size, x.st_mtime_ns, x.st_ctime_ns

        now, before = time.time_ns(), mark()
        known = self.known.get(path)
        if known and known[0] == before:
            return known[1]
        value = digest(path)
        if now - before[-1] > self.SETTLED_NS and mark() == before:
            self.known[path] = before, value
        else:
            self.known.pop(path, None)
        return value

    def recheck(self):
        """A check that reads every file again. It also finds a write through a mapping by an escaped process."""
        self.known.clear()
        self.check()


def cache_obstacle(folder, status=None, mounts=None, euid=None):
    """Why ctimes below folder can't be relied on, or None. It sees this process and mount, not the whole guest."""
    status = Path("/proc/self/status").read_text() if status is None else status
    mounts = Path("/proc/self/mountinfo").read_text() if mounts is None else mounts
    fields = dict(line.split(":", 1) for line in status.splitlines() if ":" in line)
    if (os.geteuid() if euid is None else euid) == 0:
        return "runs as root"
    if any(int(fields.get(key, "1"), 16) for key in ("CapInh", "CapPrm", "CapEff", "CapAmb")):
        return "has capabilities"
    if fields.get("NoNewPrivs", "").strip() != "1":
        return "can gain privileges"
    # A shared mapping of a file on tmpfs changes its bytes without its ctime, so only these are known to do.
    device = folder.stat().st_dev
    kinds = {
        line.split(" - ", 1)[1].split()[0]
        for line in mounts.splitlines()
        if line.split()[2] == f"{os.major(device)}:{os.minor(device)}"
    }
    return None if kinds and kinds <= {"ext4", "xfs"} else "scratch is not on ext4 or xfs"


def renounce_privileges():
    """No child of this process can gain privileges by a set-user-ID program. This can't be undone."""
    ctypes.CDLL(None, use_errno=True).prctl(38, 1, 0, 0, 0)  # PR_SET_NO_NEW_PRIVS; cache_obstacle() sees a failure


def corpus_digest(root):
    manifest = hashlib.sha256()
    for path in sorted((root / "examples/stored").rglob("*"), key=str):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise Failure("nonregular fixture", 4)
        if path.is_file():
            h = hashlib.sha256(path.read_bytes()).hexdigest()
            manifest.update(f"{h}  {path.relative_to(root)}\n".encode())
    return manifest.hexdigest()


def prepare(tmp, root):
    if corpus_digest(root) != CORPUS_SHA256:
        raise Failure("stored fixture mismatch", 4)
    x = shutil.copytree(root / "examples/stored", tmp / "stored", copy_function=shutil.copyfile)
    path = x / "requests"
    path.write_text(json.dumps(dict(json.loads(path.read_text()), number=0, stops=[])) + "\n")
    return x


def cases(x, index):
    proof = x / "given/proof"
    data = proof.read_bytes()
    for i in (0, len(data) // 2, len(data) - 1):
        changed = bytearray(data)
        changed[i] ^= 1
        yield f"flip {i}", proof, changed
    yield "short", proof, data[:-1]
    yield "trailing", proof, data + b"junk"
    yield "foreign proof", proof, (x / "given/keep/safeguard.proof").read_bytes()
    head = x / "given/keep/weights.proof"
    changed = bytearray(head.read_bytes())
    changed[16] ^= 1
    yield "commitment", head, changed
    path = x / "requests"
    req = json.loads(path.read_text())
    req["prompt"].reverse()
    yield "other request", path, json.dumps(req).encode() + b"\n"
    path = x / "given/receipts"
    receipt = json.loads(path.read_text())
    opening = receipt["opening"]
    receipt["opening"] = opening[:8] + opening[72:136] + opening[8:72] + opening[136:]
    yield "swap opening blocks", path, json.dumps(receipt).encode() + b"\n"

    for key in ("weights", "safeguard"):
        path = x / f"given/keep/{key}.names"
        yield key, path, path.read_bytes()[:-1]
    if index:
        path = x / "kit/proof.thin"
        yield "program", path, path.read_bytes()[:-1]


def adversarial(runner, x, cmd, mask, index=False):
    refusals = {}
    runner.check()
    for label, path, data in cases(x, index):
        old = path.read_bytes()
        expected = runner.pins[path]
        try:
            path.write_bytes(data)
            runner.pins[path] = hashlib.sha256(data).hexdigest()
            rc, text, _ = runner.run(cmd, mask, check=False)
            lines = text.splitlines()
            if rc in (0, 2, 4, 5) or any("YES" in line for line in lines):
                raise Failure("accepted " + label, 4)
            if rc != 1 or not lines or not lines[-1].startswith("NO:"):
                raise Failure(f"{label}: no refusal ({rc})")
            refusals[label] = lines[-1]
        finally:
            path.write_bytes(old)
            runner.pins[path] = expected
    return refusals


def honest(run, cmd, mask, index=False):
    rc, text, elapsed = run(cmd, mask, check=False)
    lines = text.splitlines()
    if index:
        # Pin every stable line from the frozen stored baseline, including
        # batch, both columns of each head, index, scores and revealed bits.
        stable = hashlib.sha256("\n".join(lines[:-1]).encode()).hexdigest()
        ok = (
            rc == 0
            and stable == "2bd3739273779c70eb482fbfa758148f7c94fce19f5536471cca6c9f901d9ae7"
            and re.fullmatch(r"YES TOY UNCERTIFIED: 1783474 bytes, 4 checks, 1 requests, [0-9]+\.[0-9]+ s", lines[-1])
        )
    else:
        ok = (
            rc == 4
            and len(lines) >= 3
            and lines[1].startswith("fv ")
            and lines[-2] == "slot 0: YES, m 4, G 0, K 0, E 0, passed, bits 7"
            and lines[-1].startswith("YES: 1 clients, of which 1 passed")
        )
    if not ok:
        raise Failure(f"honest proof failed ({rc}): {text[-300:]}")
    return lines, elapsed


def parity(ref, actual, index, receipt):
    if index:
        # Both commands consume the same pinned receipt (including opening).
        # fv reports m and pass, indexer reports check count and toy YES.
        score = ", ".join(f"{k} {v}" for k, v in zip("GKE", receipt["score"], strict=True))
        bits = f"bits {receipt['bits']}"
        program = actual[2].split()[-1]
        identity = actual[-2].split()[1]
        if (
            actual[:2] == [f"request 0: {score}", f"request 0: {bits}"]
            and ref[-2] == f"slot 0: YES, m 4, {score}, passed, {bits}"
            and any(line.startswith("batch.program binds " + program) for line in ref)
            and ref[2].endswith(", index " + identity)
        ):
            return
    elif ref[:1] + ref[2:] == actual[:1] + actual[2:]:
        return
    raise Failure("differential mismatch")


def suite(run, tmp, verifier):
    tmp.mkdir()
    # own.scratch authorizes reuse by the successive upstream tests.
    (tmp / ".scratch").touch()

    def test(name, *args):
        # Bound OpenMP for the untimed CPU prover tests, not measured verifiers.
        run([sys.executable, "-B", f"tests/{name}.py", *args], affinity(2), budget=120)

    for name, args in [("binary", []), ("ops", ["bare"])]:
        test(name, *args, "--cards", "2", "--dir", tmp, "--verifier", verifier)
    test("tick", tmp / "tick", "--cards", "2")
    test("form", tmp)
    test(
        "tick",
        tmp / "circuit",
        "--cards",
        "2",
        "--set",
        json.dumps(dict(tape="11 4 22 68 9", position_bits=6, weight_running=2048)),
    )


def compile_circuit(run, suite_dir, tape_parent, mask, verifier):
    if tape_parent.resolve() == suite_dir.resolve():
        raise Failure("tape parent must be distinct from suite", 4)
    if tape_parent.is_symlink() or not tape_parent.is_dir() or list(tape_parent.iterdir()):
        raise Failure("tape scratch changed", 4)
    tape_parent.chmod(0o700)
    folder = Path(tempfile.mkdtemp(dir=tape_parent))
    try:
        tape_parent.chmod(0o500)
        rc, text, elapsed = run(
            [verifier, suite_dir / "circuit/program", "--tape", folder, "--blind", "1"], mask, check=False
        )
        if folder.is_symlink() or not folder.is_dir():
            raise Failure("tape scratch changed", 4)
        if rc != 6 or "THE TAPE AGREES in 2422 outputs" not in text:
            raise Failure("compiler: " + text[-300:])
        for name, expected in {
            "addresses": "8d26e7377262641541058e5a55f6bcff298e9e06a70f11a1e7debd0048b9313e",
            "steps": "2a4eb19bca3dfbd2040f86ade94f050cac0801a73ff2e855c6a655442633084f",
        }.items():
            if digest(folder / name) != expected:
                raise Failure("circuit mismatch: " + name)
        return elapsed
    finally:
        tape_parent.chmod(0o700)
        chmod_writable(folder)
        if folder.is_symlink():
            folder.unlink()
        elif folder.exists():
            shutil.rmtree(folder)
        tampered = tape_parent.is_symlink() or not tape_parent.is_dir() or bool(list(tape_parent.iterdir()))
        with suppress(OSError):
            tape_parent.chmod(0o500)
        if tampered:
            raise Failure("tape scratch changed", 4)


def expected_simd_kinds(root, machine=None, cpuinfo=None):
    machine = machine or os.uname().machine
    text = Path("/proc/cpuinfo").read_text() if cpuinfo is None else cpuinfo
    features = set(re.findall(r"[A-Za-z0-9_]+", text))
    kinds = []
    for path in sorted((root / "proved/fast").glob(f"{machine}-*.flags")):
        raw = path.read_text().strip().split("=", 1)[-1]
        tokens = []
        for tok in raw.replace("+", " ").replace(",", " ").split():
            if tok == "lzcnt":
                tokens.append("abm")
            elif tok == "aes":
                tokens.extend(("aes", "pmull"))
            else:
                tokens.append(tok)
        if all(tok in features for tok in tokens):
            kinds.append(path.stem)
    return kinds


def simd(run, native, expected):
    if not expected:
        raise Failure(f"no supported fast SIMD kind on {os.uname().machine} host", 3)
    if native != expected[-1]:
        raise Failure(f"native SIMD kind mismatch: got {native}, expected {expected[-1]}")
    _, log, _ = run(["sh", "proved/build.sh", "test"], budget=180)
    lines = log.splitlines()
    prefix = "fast/ was compared with src/ for:"
    summaries = [line for line in lines if line.startswith(prefix)]
    kinds = lines[-1].removeprefix(prefix).split() if lines else []
    reported_native = [k for k in kinds if k != "web"]
    if (
        not lines
        or summaries != [lines[-1]]
        or reported_native != expected
        or kinds.count("web") > 1
        or ("web" in kinds and kinds[-1] != "web")
        or lines.count("fast agrees with src") != len(kinds)
        or any(f"proved/fast/{kind}.flags" not in FLAGS for kind in reported_native)
    ):
        raise Failure("same_simd incomplete")


class Session:
    """A checked candidate in locked scratch, ready for the gates and the timed batches."""

    def __init__(self, a, tmp, runner, index, x, cmd, ref, refusals, result):
        self.reps, self.warmup = a.reps, a.warmup
        self.tmp, self.runner, self.index = tmp, runner, index
        self.mask = affinity(a.threads)
        self.x, self.cmd, self.ref, self.refusals = x, cmd, ref, refusals
        self.receipt = json.loads((x / "given/receipts").read_text())
        self.result = result
        self.suite_dir, self.tape_parent = tmp / "suite", tmp / "tape-run"
        self.qualified_refusals = None  # the time stage sets them
        self.costs = {}  # wall seconds by phase; only the time stage reports them

    def lock(self, root, scratch_links):
        # Lock the verify/timing environment and pin every scratch tree so no state
        # or disk cache can persist across gate(), warmup, batch(), or compile_circuit().
        runner, tmp = self.runner, self.tmp
        ro_home = tmp / "ro-home"
        ro_home.mkdir(mode=0o500)
        runner.pin_tree(ro_home)
        runner.env.update(
            HOME=str(ro_home),
            TMPDIR=str(ro_home),
            CARGO_HOME=str(ro_home),
            XDG_CACHE_HOME=str(ro_home),
            XDG_STATE_HOME=str(ro_home),
            XDG_CONFIG_HOME=str(ro_home),
            XDG_DATA_HOME=str(ro_home),
            XDG_RUNTIME_DIR=str(ro_home),
        )
        if self.index:
            self.tape_parent.mkdir(mode=0o500)
        skip_lock = {root, self.x, runner.logs_dir, ro_home, self.tape_parent}
        for entry in sorted(tmp.iterdir(), key=str):
            if entry in skip_lock:
                continue
            if entry.is_symlink():
                raise Failure("unexpected symlink in scratch: " + entry.name, 4)
            if entry.is_dir():
                chmod_readonly(entry)
                runner.pin_tree(entry, allowed_symlinks=scratch_links.get(entry, ()))
            else:
                entry.chmod(entry.stat().st_mode & ~0o222)
                runner.pins[entry] = digest(entry)
        self.tmp_entries = set(tmp.iterdir())
        tmp.chmod(0o500)
        runner.check()

    def verify(self, cpus):
        actual, elapsed = honest(self.runner.run, self.cmd, cpus, self.index)
        parity(self.ref, actual, self.index, self.receipt)
        return elapsed

    def gate(self):
        mask, index = self.mask, self.index
        for cpus in [mask] if index or len(mask) == 1 else [mask, mask[:1]]:
            rejected = adversarial(self.runner, self.x, self.cmd, cpus, index)
            if not index and rejected != self.refusals:
                raise Failure("refusal mismatch")
            if not self.refusals.keys() <= rejected.keys():
                raise Failure("missing refusal")
            self.verify(cpus)
        return rejected

    def batch(self, cpus, record_rss):
        total = 0.0
        for _ in range(INDEX_BATCH if self.index else FV_BATCH):
            total += self.verify(cpus)
            if record_rss:
                self.result["peak_rss_kib"] = max(self.result["peak_rss_kib"], self.runner.rss)
        return total

    def circuit(self):
        return compile_circuit(self.runner.run, self.suite_dir, self.tape_parent, self.mask, self.cmd[0])

    def spend(self, phase, call, *args):
        start = time.monotonic()
        value = call(*args)
        self.costs[phase] = self.costs.get(phase, 0.0) + time.monotonic() - start
        return value

    def close(self, before):
        """The second gate, and that nothing in scratch has changed since the lock."""
        tape_parent = self.tape_parent
        if self.gate() != before:
            raise Failure("refusals changed", 4)
        if set(self.tmp.iterdir()) != self.tmp_entries:
            raise Failure("scratch directory changed", 4)
        if self.index and (tape_parent.is_symlink() or not tape_parent.is_dir() or list(tape_parent.iterdir())):
            raise Failure("tape scratch changed", 4)
        self.runner.check()

    def measure(self):
        mask, index, result = self.mask, self.index, self.result
        before = self.spend("gate_before_s", self.gate)
        if self.qualified_refusals not in (None, before):
            raise Failure("refusals differ from the qualified ones", 4)
        result["altered_rejected"] = len(before)
        primary, secondary = [], []
        for i in range(-self.warmup, self.reps):
            measured = i >= 0
            phase = "reps" if measured else "warmup"
            first = self.spend(phase + "_primary_s", self.batch, mask if index else mask[:1], measured)
            if index:
                second = sum((self.spend(phase + "_circuit_s", self.circuit) for _ in range(2)), 0.0)
            elif len(mask) > 1:
                second = self.spend(phase + "_secondary_s", self.batch, mask, measured)
            else:
                second = first
            if measured:
                primary.append(first)
                secondary.append(second)
        self.spend("gate_after_s", self.close, before)
        first, second = map(statistics.median, (primary, secondary))
        result.update(verify_wall_s=first, verify_wall_min_s=min(primary), verify_wall_max_s=max(primary))
        if index:
            result.update(verifier_batch_wall_s=first, compile_circuit_wall_s=second)
        else:
            result.update(
                verify_j1_wall_s=first,
                verify_j8_wall_s=second,
                fv_verify_j1_wall_s=first,
                fv_verify_j8_wall_s=second,
            )
        if time.monotonic() > self.runner.deadline:
            raise Failure("total timeout", 124)
        return result


def counters(a):
    return dict(
        fp2_schema=FP2_SCHEMA,
        bench_reps=a.reps,
        pinned=1,
        j1_cpus=1,
        j8_cpus=len(affinity(a.threads)),
        alike_ok=0,
        corpus_cases=1,
        honest_verified=1,
        differential_identical=1,
        peak_rss_kib=0,
    )


def build_session(a, tmp):
    """Builds the oracle and the candidate, and runs every check that comes before the first gate."""
    index = a.profile == "verifier-indexer"
    root = tmp / "source"
    plain = tmp / "plain"
    runner = Runner(a.timeout, tmp, root)
    run = runner.run
    mask = affinity(a.threads)
    staged = frozen(ROOT, index, root)
    runner.pins.update(staged)

    # Plain never compiles fast/. Copy before symlinking outputs or locking root read-only.
    plain.mkdir()
    for name in ("VERSION", "rust-toolchain.toml"):
        shutil.copy(root / name, plain)

    def exclude_fast(folder, names):
        return {"heap.rs", "par.rs", "simd.rs", "simd_clmul.rs"} if Path(folder).name == "fast" else set()

    for name in ("proved", "third_party"):
        shutil.copytree(root / name, plain / name, ignore=exclude_fast)
    plain_out = tmp / "plain-out"
    plain_out.mkdir()
    (plain / "proved/out").symlink_to(plain_out)
    chmod_readonly(
        plain,
        writable_dirs=[plain / f"proved/{d}" for d in ("bin", "fast", "tests", "web")],
    )

    # Route build outputs into scratch directories and pin those links.
    proved_out = tmp / "proved-out"
    verifier_target = tmp / "verifier-target"
    root_out = tmp / "root-out"
    for folder in (proved_out, verifier_target, root_out):
        folder.mkdir()
    root_links = frozenset({root / "proved/out", root / "verifier/target", root / "out"})
    for link, target in (
        (root / "proved/out", proved_out),
        (root / "verifier/target", verifier_target),
        (root / "out", root_out),
    ):
        link.symlink_to(target)
        runner.pins[link] = (target, None)

    # Make staged trees read-only everywhere the build does not need to write.
    if index:
        cpu_writable = [root / "cpu"]
        if (root / "cpu/chain").is_dir():
            cpu_writable.append(root / "cpu/chain")
        chmod_readonly(root, writable_dirs=cpu_writable)
    else:
        # proved/build.sh lay() copies these dirs/files into scratch and overlays src/.
        lay_dirs = [root / f"proved/{d}" for d in ("bin", "fast", "tests", "web")]
        lay_files = [root / f"proved/src/{f}.rs" for f in ("par", "simd", "simd_clmul")]
        chmod_readonly(root, writable_dirs=lay_dirs, writable_files=lay_files)
    runner.pin_tree(root, allowed_symlinks=root_links)

    x = prepare(tmp, root)
    f, v = commands(x, root)
    for base in (x, f[2]):
        runner.pin_tree(base)

    run(["sh", plain / "proved/build.sh", "plain"], budget=180)
    oracle = [runner.seal(plain / FV, "oracle"), *f[1:]]
    ref, _ = honest(run, oracle, mask[:1])
    refusals = adversarial(runner, x, oracle, mask[:1])
    result = counters(a)
    suite_dir = tmp / "suite"
    if index:
        _, _, build = run(["sh", "build.sh", "verifier"], budget=350)
        v[0] = runner.seal(root / V, "candidate")
        (root / V).unlink()
        (root / V).symlink_to(v[0])  # plan.blind uses this fixed path
        v_pin = (v[0], runner.pins[v[0]])
        runner.pins[root / V] = v_pin
        runner.pins[verifier_target / "release/verifier"] = v_pin
        chmod_readonly(verifier_target)
        runner.pin_tree(verifier_target, allowed_symlinks={verifier_target / "release/verifier"})
        runner.check()
        # make -C cpu prove writes cpu/*.o and cpu/prove; allow additions only under root/cpu.
        before_cpu = runner.trees.pop(root)[0]
        run(["make", "-C", "cpu", "-j", str(len(affinity(6))), "prove"], budget=240)
        after_cpu = set(root.rglob("*"))
        if not before_cpu <= after_cpu or any(not p.is_relative_to(root / "cpu") for p in after_cpu - before_cpu):
            raise Failure("unexpected file outside cpu/", 4)
        runner.pins[root / "cpu/prove"] = digest(root / "cpu/prove")
        chmod_readonly(root / "cpu")
        runner.pin_tree(root, allowed_symlinks=root_links)
        run(["sh", "build.sh", "test"], budget=300)
        suite(run, suite_dir, v[0])
        runner.pins[suite_dir / "circuit/program"] = digest(suite_dir / "circuit/program")
    else:
        host_simd = expected_simd_kinds(root)
        if not host_simd:
            raise Failure(f"no supported fast SIMD kind on {os.uname().machine} host", 3)
        _, _, build = run(["sh", "proved/build.sh", "native"], budget=180)
        f[0] = runner.seal(root / FV, "candidate")
        pin = next(
            line.split("=")[1]
            for line in (root / "proved/pins").read_text().splitlines()
            if line.startswith("charon_rust=")
        )
        has_charon = run(["rustup", "run", pin, "rustc", "--version"], check=False)[0] == 0
        crates_src = ROOT / "proved/out/crates"
        if a.require_alike:
            if not has_charon:
                raise Failure(f"missing charon_rust toolchain {pin} for --require-alike", 3)
            if not crates_src.is_dir():
                raise Failure(
                    "missing proved/out/crates for --require-alike (provision via: sh proved/build.sh fetch)",
                    3,
                )
        if a.require_alike or (has_charon and crates_src.is_dir()):
            # The offline web MIR leg needs vendored sources, not compiled outputs.
            shutil.copytree(crates_src, proved_out / "crates")
            run(["sh", "proved/alike.sh"], budget=450)
            result["alike_ok"] = 1
        chmod_readonly(root)
        native = honest(run, f, mask)[0][1].split(" for ")[-1].split(",")[0]
        simd(run, native, host_simd)
        result["same_simd_ok"] = 1
    result["build_wall_s"] = build

    session = Session(a, tmp, runner, index, x, v if index else f, ref, refusals, result)
    session.staged = tuple(staged)
    runner.pins[plain / "proved/out"] = (plain_out, None)
    session.lock(
        root,
        {
            plain: frozenset({plain / "proved/out"}),
            verifier_target: frozenset({verifier_target / "release/verifier"}) if index else frozenset(),
        },
    )
    return session


def bench(a, tmp):
    try:
        return build_session(a, tmp).measure()
    finally:
        chmod_writable(tmp)


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False).encode() + b"\n"


def source_record(names, index):
    """Names the staged checkout: every file by one digest, and those that a patch may change one by one."""
    lines = "".join(f"{names[name]}  {name}\n" for name in sorted(names))
    fast = {f"proved/fast/{f}.rs" for f in ("par", "simd", "simd_clmul", "heap")}
    return dict(
        file_count=len(names),
        tree_sha256=hashlib.sha256(lines.encode()).hexdigest(),
        editable={k: v for k, v in names.items() if (k.startswith("verifier/src/") if index else k in fast)},
    )


def policy_record(index):
    return dict(
        fp2_schema=FP2_SCHEMA,
        batch=INDEX_BATCH if index else FV_BATCH,
        files_sha256=FILES_SHA256,
        corpus_sha256=CORPUS_SHA256,
        flags=FLAGS,
    )


def cpu_record(machine=None, cpuinfo=None):
    text = Path("/proc/cpuinfo").read_text() if cpuinfo is None else cpuinfo
    features = CPU_FEATURES & set(re.findall(r"[A-Za-z0-9_]+", text))
    return dict(machine=machine or os.uname().machine, features=sorted(features))


def make_manifest(profile, source, blobs, ref, refusals, rejected, qualified):
    """The manifest's bytes. It holds no time, path or name of a host, so equal bytes are equally qualified."""
    return canonical(
        dict(
            kind=MANIFEST_KIND,
            schema=SPLIT_SCHEMA,
            profile=profile,
            driver_sha256=digest(Path(__file__).resolve()),
            source=source,
            policy=policy_record(profile == "verifier-indexer"),
            cpu=cpu_record(),
            files={k: dict(size=len(v), sha256=hashlib.sha256(v).hexdigest()) for k, v in blobs.items()},
            oracle=dict(lines=ref, refusals=refusals),
            candidate_refusals=rejected,
            qualified=qualified,
        )
    )


def read_regular(folder, name, limit):
    """All bytes of a plain file in the open directory folder. No link is followed, and no more than limit is read."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY | os.O_CLOEXEC
    with os.fdopen(os.open(name, flags, dir_fd=folder), "rb", buffering=0) as file:
        about = os.fstat(file.fileno())
        if not stat.S_ISREG(about.st_mode) or about.st_nlink != 1:
            raise Failure("bundle entry is no plain file: " + name, 4)
        if not 0 < about.st_size <= limit:
            raise Failure("bundle entry has a wrong size: " + name, 4)
        data = bytearray()
        while len(data) <= about.st_size:
            chunk = file.read(min(1 << 20, about.st_size + 1 - len(data)))
            if not chunk:
                break
            data += chunk
        after = os.fstat(file.fileno())
        if len(data) != about.st_size or (about.st_mtime_ns, about.st_ctime_ns, about.st_nlink, about.st_size) != (
            after.st_mtime_ns,
            after.st_ctime_ns,
            after.st_nlink,
            after.st_size,
        ):
            raise Failure("bundle entry changed while it was read: " + name, 4)
        return bytes(data)


def read_bundle(path, profile, expected):
    """A bundle's manifest and files, all read once into memory and checked against the caller's digest."""
    limits = BUNDLE_LIMITS[profile]
    wanted = {MANIFEST, *limits}

    def listed(folder):
        names = set()
        with os.scandir(folder) as entries:
            for entry in entries:
                names.add(entry.name)
                if entry.name not in wanted:
                    raise Failure("unexpected entry in bundle", 4)
        return names

    try:
        folder = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
        try:
            # The manifest comes first: the caller's digest speaks for the profile, and so for the names.
            text = read_regular(folder, MANIFEST, MANIFEST_LIMIT)
            if hashlib.sha256(text).hexdigest() != expected:
                raise Failure("manifest digest mismatch", 4)
            manifest = parse_manifest(text, profile)
            if listed(folder) != wanted:
                raise Failure("missing entry in bundle", 4)
            blobs = {}
            for name, limit in limits.items():
                blobs[name] = data = read_regular(folder, name, limit)
                if manifest["files"][name] != dict(size=len(data), sha256=hashlib.sha256(data).hexdigest()):
                    raise Failure("bundle digest mismatch: " + name, 4)
            if listed(folder) != wanted:
                raise Failure("bundle changed while it was read", 4)
        finally:
            os.close(folder)
    except OSError as e:
        raise Failure(f"bundle can't be read: {e.strerror}", 4) from e
    return manifest, blobs


def parse_manifest(text, profile):
    """Checks a manifest's form, and all in it that doesn't need the staged checkout."""
    try:
        m = json.loads(text)
        same = canonical(m) == text  # also refuses second keys, NaN and other spellings
    except (ValueError, RecursionError) as e:
        raise Failure("manifest is malformed", 4) from e
    keys = "kind schema profile driver_sha256 source policy cpu files oracle candidate_refusals qualified"
    if not same or not isinstance(m, dict) or set(m) != set(keys.split()):
        raise Failure("manifest is malformed", 4)
    index = profile == "verifier-indexer"
    if type(m["schema"]) is not int or (m["kind"], m["schema"], m["profile"]) != (MANIFEST_KIND, SPLIT_SCHEMA, profile):
        raise Failure("manifest is for another profile or schema", 4)
    if m["driver_sha256"] != digest(Path(__file__).resolve()):
        raise Failure("manifest is from another driver", 4)
    if m["policy"] != policy_record(index):
        raise Failure("manifest is from another policy", 4)
    if m["cpu"] != cpu_record():
        raise Failure("manifest is from another kind of processor", 4)
    files, oracle, qualified = m["files"], m["oracle"], m["qualified"]
    if not isinstance(files, dict) or set(files) != set(BUNDLE_LIMITS[profile]):
        raise Failure("manifest inventory mismatch", 4)
    flags = {"alike_ok"} if index else {"alike_ok", "same_simd_ok"}
    if (
        not isinstance(qualified, dict)
        or set(qualified) != flags
        or any(type(x) is not int or x not in (0, 1) for x in qualified.values())
        or qualified.get("same_simd_ok", 1) != 1
    ):
        raise Failure("manifest lacks a qualification", 4)
    if (
        not isinstance(oracle, dict)
        or set(oracle) != {"lines", "refusals"}
        or not isinstance(oracle["lines"], list)
        or len(oracle["lines"]) < 3
        or not all(isinstance(line, str) for line in oracle["lines"])
    ):
        raise Failure("manifest lacks the oracle's answers", 4)
    for refusals in (oracle["refusals"], m["candidate_refusals"]):
        if not isinstance(refusals, dict) or not all(
            isinstance(x, str) and x.startswith("NO:") for x in refusals.values()
        ):
            raise Failure("manifest lacks a refusal", 4)
    return m


def qualify(a, tmp):
    """Every check of bench() but the timed batches. Returns the manifest, the bundle's files and the metrics."""
    try:
        session = build_session(a, tmp)
        runner, root, index = session.runner, tmp / "source", session.index
        before = session.gate()
        if index:
            session.circuit()
        session.close(before)

        sealed = dict(candidate=session.cmd[0])
        if index:
            sealed["program"] = session.suite_dir / "circuit/program"
        blobs = {}
        for name, path in sealed.items():
            blobs[name] = data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != runner.pins[path]:
                raise Failure("integrity mismatch: " + path.name, 4)
            if not 0 < len(data) <= BUNDLE_LIMITS[a.profile][name]:
                raise Failure("too large to export: " + name)
        if any(SOURCE_MARK in line for line in session.ref):
            raise Failure("oracle's lines hold the mark of the checkout")
        staged = {path.relative_to(root).as_posix(): runner.pins[path] for path in session.staged}
        session.result["altered_rejected"] = len(before)
        flags = {k: session.result[k] for k in ("alike_ok", "same_simd_ok") if k in session.result}
        kept = "fp2_schema corpus_cases honest_verified differential_identical altered_rejected build_wall_s"
        metrics = {**{k: session.result[k] for k in kept.split()}, **flags}
        manifest = make_manifest(
            a.profile,
            source_record(staged, index),
            blobs,
            [line.replace(str(root), SOURCE_MARK) for line in session.ref],
            session.refusals,
            before,
            flags,
        )
        if len(manifest) > MANIFEST_LIMIT:
            raise Failure("too large to export: " + MANIFEST)
        if time.monotonic() > runner.deadline:
            raise Failure("total timeout", 124)
        return manifest, blobs, metrics
    finally:
        chmod_writable(tmp)


def publish(manifest, blobs, target):
    """Writes a bundle beside target and moves it there whole. The parent must be the caller's alone."""
    if os.path.lexists(target):
        raise Failure("export exists already", 2)
    partial = Path(tempfile.mkdtemp(prefix=".fp2-partial-", dir=target.parent))
    try:
        for name, data in {**blobs, MANIFEST: manifest}.items():
            with open(partial / name, "xb") as file:
                file.write(data)
                file.flush()
                os.fsync(file.fileno())
            (partial / name).chmod(0o444)  # not executable: no one should run it from here
        partial.chmod(0o555)
        os.rename(partial, target)
    except BaseException:
        chmod_writable(partial)
        shutil.rmtree(partial, ignore_errors=True)
        raise


def place(runner, folder, name, data, mode):
    """Writes bytes that were checked in memory to private scratch, and pins them."""
    folder.mkdir(parents=True)
    path = folder / name
    with open(path, "xb") as file:
        file.write(data)
    path.chmod(mode)
    folder.chmod(0o500)
    runner.pins[path] = hashlib.sha256(data).hexdigest()
    return path


def stage_inputs(runner, record, tmp, root):
    """Copies what the candidate reads, and no more of the checkout, and compares each copy with the record."""
    for name in record:
        if name == "proved/programs.sums" or name.startswith("proved/stored/"):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, root / name)
            runner.pins[root / name] = record[name]
    x = prepare(tmp, ROOT)
    for path in x.rglob("*"):
        # prepare() has rewritten requests, so the record can't speak for it. No candidate has run yet.
        if path.is_file() and path != x / "requests":
            runner.pins[path] = record["examples/stored/" + path.relative_to(x).as_posix()]
    chmod_readonly(root)
    # The gates replace files in x, but only this process may.
    for base in (root, x):
        runner.pin_tree(base)  # reads every copy, and compares it with its pin
    return x


def time_bundle(a, tmp):
    """Times a qualified binary between both gates. It builds nothing, and launches nothing that it hasn't checked.

    The whole checkout is read once here and once more by main() at the end. Between launches only the scratch is
    checked, which holds all that the candidate is told of: its own file, the proof's files and the stored plan.
    """
    start = time.monotonic()
    index = a.profile == "verifier-indexer"
    root = tmp / "source"
    try:
        renounce_privileges()
        obstacle = cache_obstacle(tmp)
        if a.require_cached_checks and obstacle:
            raise Failure("--require-cached-checks: this process " + obstacle, 3)
        runner = (Runner if obstacle else CachedRunner)(a.timeout, tmp, root)
        manifest, blobs = read_bundle(a.bundle, a.profile, a.manifest_sha256)
        if a.require_alike and manifest["qualified"]["alike_ok"] != 1:
            raise Failure("bundle was qualified without alike.sh", 4)
        record = {}
        frozen(ROOT, index, record=record)
        if manifest["source"] != source_record(record, index):
            raise Failure("bundle is from another source", 4)
        x = stage_inputs(runner, record, tmp, root)
        for altered, refusals in ((False, manifest["oracle"]["refusals"]), (index, manifest["candidate_refusals"])):
            if set(refusals) != {label for label, _, _ in cases(x, altered)}:
                raise Failure("manifest lacks a refusal", 4)
        f, v = commands(x, root)
        cmd = v if index else f
        # The same names below scratch as in a combined run, so that the candidate sees the same arguments.
        cmd[0] = place(runner, tmp / "candidate", (V if index else FV).name, blobs["candidate"], 0o500)
        if index:
            place(runner, tmp / "suite/circuit", "program", blobs["program"], 0o400)
        ref = [line.replace(SOURCE_MARK, str(root)) for line in manifest["oracle"]["lines"]]
        result = counters(a)
        del result["alike_ok"]  # the qualification's to report
        session = Session(a, tmp, runner, index, x, cmd, ref, manifest["oracle"]["refusals"], result)
        session.qualified_refusals = manifest["candidate_refusals"]
        session.lock(root, {})
        costs = dict(setup_s=time.monotonic() - start)
        result = session.measure()
        session.spend("scratch_after_s", runner.check if obstacle else runner.recheck)
        if session.spend("bundle_after_s", read_bundle, a.bundle, a.profile, a.manifest_sha256) != (manifest, blobs):
            raise Failure("bundle changed", 4)
        costs.update(session.costs)
        return manifest, result, dict(checks="full: " + obstacle if obstacle else "cached", costs=costs)
    finally:
        chmod_writable(tmp)


def report(a, manifest_sha256, candidate_sha256, metrics, **more):
    return dict(
        fp2_split_schema=SPLIT_SCHEMA,
        stage=a.stage,
        profile=a.profile,
        manifest_sha256=manifest_sha256,
        candidate_sha256=candidate_sha256,
        metrics=metrics,
        **more,
    )


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure(message, 2)


def main(argv=None):
    try:
        p = Parser()
        p.add_argument("--profile", choices=["proved-fast", "verifier-indexer"], required=True)
        for key, value in [("reps", 5), ("warmup", 1), ("threads", 8), ("timeout", DEFAULT_TOTAL_TIMEOUT_S)]:
            p.add_argument("--" + key, type=float if key == "timeout" else int, default=value)
        p.add_argument("--require-alike", action="store_true")
        p.add_argument("--json", action="store_true")
        p.add_argument("--work-dir", type=Path)
        p.add_argument("--stage", choices=["qualify", "time"])
        p.add_argument("--export", type=Path)
        p.add_argument("--bundle", type=Path)
        p.add_argument("--manifest-sha256")
        p.add_argument("--require-cached-checks", action="store_true")
        a = p.parse_args(argv)
        if a.reps > 100 or min(a.threads, a.reps, a.timeout) <= 0 or a.warmup < 0 or not math.isfinite(a.timeout):
            p.error("invalid benchmark bounds")
        work = (a.work_dir or Path(tempfile.gettempdir())).resolve()
        if work.is_relative_to(ROOT):
            p.error("scratch must be outside checkout")
        if (a.export is not None) != (a.stage == "qualify"):
            p.error("--export goes with --stage qualify, which needs it")
        if (a.bundle is not None) != (a.stage == "time") or (a.manifest_sha256 is not None) != (a.stage == "time"):
            p.error("--bundle and --manifest-sha256 go with --stage time, which needs both")
        if a.require_cached_checks and a.stage != "time":
            p.error("--require-cached-checks goes with --stage time")
        if a.manifest_sha256 is not None and not re.fullmatch("[0-9a-f]{64}", a.manifest_sha256):
            p.error("--manifest-sha256 must be 64 lowercase hex digits")
        if a.export is not None:
            a.export = a.export.parent.resolve() / a.export.name
            if not a.export.name or a.export.is_relative_to(ROOT) or not a.export.parent.is_dir():
                p.error("export must be a new folder outside checkout, in one that exists")
            if os.path.lexists(a.export):
                p.error("export exists already")
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="fp2-", dir=work) as tmp:
            try:
                if a.stage == "qualify":
                    manifest, blobs, metrics = qualify(a, Path(tmp))
                elif a.stage == "time":
                    manifest, metrics, more = time_bundle(a, Path(tmp))
                    result = report(a, a.manifest_sha256, manifest["files"]["candidate"]["sha256"], metrics, **more)
                else:
                    result = bench(a, Path(tmp))
            finally:
                after = time.monotonic()
                frozen(ROOT, a.profile == "verifier-indexer")
        if time.monotonic() - start > a.timeout:
            raise Failure("total timeout", 124)
        if a.stage == "time":
            result["costs"].update(checkout_after_s=time.monotonic() - after, total_s=time.monotonic() - start)
        if a.stage == "qualify":
            # Only now has every check passed, the last one on the checkout included.
            publish(manifest, blobs, a.export)
            sums = [hashlib.sha256(x).hexdigest() for x in (manifest, blobs["candidate"])]
            result = report(a, *sums, metrics)
        print(json.dumps(result, allow_nan=False, separators=(",", ":")))
        return 0
    except Exception as e:
        print(" ".join(str(e).split()) or type(e).__name__, file=sys.stderr)
        for note in getattr(e, "__notes__", ()):
            collapsed = " ".join(str(note).split())
            if collapsed:
                print(collapsed, file=sys.stderr)
        return e.code if isinstance(e, Failure) else 3 if isinstance(e, FileNotFoundError) else 1


if __name__ == "__main__":
    sys.exit(main())
