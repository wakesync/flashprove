"""Offline FP2 witness. Run in an isolated checkout, not as a security sandbox.

Hardened against fixture fingerprinting / memorization (P0-1) and cryptographic
check removal (P0-2):
- Post-build CSPRNG seed (secrets.token_bytes(32); optional --seed strictly for
  deterministic unit testing, never used in production runs) unseen during build.
- Every candidate output/verdict is compared directly against a sealed
  base-built oracle: plain fv from frozen proved/src/ and, for verifier-indexer,
  the base verifier too, built from scripts/fp2_base_verifier_src.tar.xz, whose
  files must have their digests in FILES. (An unmodified candidate is that build.)
  Fresh proofs are also held to the transcript of frozen cpu/prove --trace.
- verifier-indexer generates fresh multi-shape FlashProve proofs (1-card and
  2-card tick circuits) AFTER candidate build using fresh CSPRNG weights/master
  keys and proof seeds, and times a CSPRNG-shuffled mix of fresh valid and
  freshly late-mutated invalid proofs (excluding static examples/stored from
  the timed metric so fixture-fingerprinting patches gain zero speedup).
- proved-fast times randomized requests and freshly mutated invalid proofs
  against the plain fv oracle, but its valid proof is the stored one: see
  "proved-fast limitation" below.
- Post-build differential fuzzing stage runs >= 300 randomly placed single-byte
  proof mutations (fresh CSPRNG seed per replay) PLUS targeted mutations
  covering every cryptographic check category (Merkle/commitment sibling paths
  at verifier/src/commitments.rs:68, binary/FRI bitopen, PoW, transcript /
  Fiat-Shamir header/root/padding, openings/sumcheck algebraic tail, truncation,
  trailing bytes, foreign proof, commitment heads/tails, requests/receipts
  instance binding, names, and program) plus fresh-proof mutations. Any false
  accept or verdict divergence fails closed with REJECTED_VACUOUS (exit 4).
- PoW-only probes: a flipped byte ahead of a toss also changes every later coin,
  so a verifier without the proof-of-work check still refuses it, by a later
  check. These probes leave the proof of work as the only fault:
  * the last nonce, after which no coin is used, is replaced by one that fails,
    one that passes a bit too few, one that passes but is out of range, and the
    last in range though a smaller one passes (stored proof, both profiles, and
    each fresh proof);
  * for verifier-indexer a spoiled build of the frozen cpu/prove sends a failing
    nonce at one random toss of each kind of line (POW_OPS) and proves honestly
    from there on. A patch that drops the check on some lines of a kind only is
    caught by chance, not surely.
  The oracle must refuse each for its proof of work, and so must the candidate.

Isolation between runs: once the scratch is locked, each subprocess (all timed
ones included) gets a new private HOME, TMPDIR, TEMP, TMP, CARGO_HOME and XDG_*
folder, made just before it starts and deleted right after it ends, both off the
clock. Anything left beside it fails with exit 4. LIMIT: this only redirects the
environment. A candidate that writes to an absolute path such as /tmp/x or
/dev/shm/x can still read it in a later run, and this driver doesn't detect that.
Closing it takes file system isolation from outside. A jailed Firecracker
Witness guest that is discarded after its job keeps such files from outliving the
job, but all reps of a job share that guest. So within a job it also takes a /tmp
of its own for each process, or static checks that refuse file access in a patch.

proved-fast limitation: its valid proof material is stored, not proved afresh.
fv takes only programs lowered by Lean, and a Witness has no Lean, so there is no
lowered program for a fresh tick circuit; and a fresh proof of the stored program
takes the CPU prover over 8 minutes on one core, most of the time limit. So:
- What the differential probes here do guarantee: the candidate's verdicts and
  output equal the plain build's on random requests, and its refusals equal the
  plain build's on >= 300 random, the targeted and the PoW-only alterations.
- What they don't: that the timing is free of recognition. A patch to proved/fast/
  that knows the stored proof's bytes, and does the work for all others, gives
  equal verdicts and a false speedup. Against that stand only the static checks on
  proved/fast/ and review of the patch. A Witness guest discarded after its job
  keeps jobs from leaving anything to each other, but doesn't detect this.
- Only fresh proofs, as verifier-indexer has, would exclude it by measurement.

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

Opt-in P2-8 raw sample emission (--emit-samples): emits ordered raw timing
samples and warmup samples (verify_samples_s, verify_warmup_samples_s,
secondary_samples_s, secondary_warmup_samples_s) only when explicitly requested
so default --json output remains 100% compliant with SwarmLab fp2_schema=1
strict key-set validation.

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
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import suppress
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import secrets
import select
import shutil
import signal
import site
import statistics
import subprocess
import sys
import tarfile
import tempfile
import threading
import time

FP2_SCHEMA = 1
DEFAULT_TOTAL_TIMEOUT_S = 900
FV_BATCH = 16
INDEX_BATCH = 24
DIFF_FUZZ_COUNT = 300
FRESH_FUZZ_PER_CASE = 10
BASE_ARCHIVE = "scripts/fp2_base_verifier_src.tar.xz"
BASE_ARCHIVE_DIGEST = "ffd887159e9657e03eb9252511d5150a24b420e6f72004b1315b558f59be53d1"

# Targeted proof offsets in examples/stored/given/proof covering every
# cryptographic check category (verified empirically against base & PoC):
# - Merkle/commitment sibling paths (caught solely by commitments.rs:68 / tree_paths.rs:80)
# - Binary/FRI commitment opening (bitopen)
# - Proof-of-work nonces (transcript.rs:149 / steps.rs:60)
# - Transcript / Fiat-Shamir options, batch root, zero-padding
# - Opened column values & algebraic sumcheck tail (arithmetic.rs:305)
TARGETED_PROOF_MUTATIONS = (
    ("merkle sibling early 421", 38000),
    ("merkle sibling early 426", 44714),
    ("merkle sibling late 3260", 1781474),
    ("merkle sibling late 3263a", 1783000),
    ("merkle sibling late 3263b", 1783374),
    ("binary commitment bitopen", 250000),
    ("pow early work", 50000),
    ("pow mid turns", 100000),
    ("pow late work", 1750000),
    ("transcript options", 0),
    ("transcript batch root", 8),
    ("transcript root padding", 36),
    ("opening column early", 36100),
    ("opening column mid", 500000),
    ("sumcheck algebraic tail", 1780474),
    ("proof final byte", -1),
)

# A refusal by either oracle for a proof of work: transcript.rs:149, proved/src/steps.rs:60.
POW_REASON = "proof of work fails"
POW_ONLY = "pow-only"
# Where a program would look for a folder that outlives it. Each subprocess has its own: Runner.isolate().
PRIVATE_VARIABLES = (
    "HOME",
    "TMPDIR",
    "TEMP",
    "TMP",
    "CARGO_HOME",
    "XDG_CACHE_HOME",
    "XDG_STATE_HOME",
    "XDG_CONFIG_HOME",
    "XDG_DATA_HOME",
    "XDG_RUNTIME_DIR",
)
# examples/stored/given/proof (pinned by corpus_digest): the transcript ahead of the last nonce, its bits of work,
# and the batch's name behind it. pow_tampers() checks that these fit.
STORED_LAST_TOSS = (
    "4e135577a29589352a41c6923bc4e518e7a9fd5dbf6a4c45b402eb16e155dc13",
    2,
    "24a7d76d2b239ac8ce4a4221dd50c16e6f428fe2b5d00c5661f086d88f8e31ca",
)
# The kinds of line that toss with work in a tick's program, and from how many of their first tosses one is drawn.
POW_OPS = {"work": 1, "sumcheck": 3, "lanes": 3, "bitfold": 3, "bitopen": 1, "bitend": 3}
# The spoiled prover: at one toss it sends the least nonce that fails. Later coins follow from it, as in an honest proof.
SPOILER = """
inline void spoiled_work(int bits) {
  static i64 line, turn;
  if (line != line_number) line = line_number, turn = 0;
  if (line != atoll(getenv("SPOIL_LINE")) || turn++ != atoll(getenv("SPOIL_TURN"))) return transcript.work(bits);
  if (!bits) fail("no work to spoil");
  transcript.flush();
  u64 v = 0;
  while (item<u64>(H(transcript.s + little(8, v), WORK), 0) % (1ull << bits) == 0) v++;
  transcript.proof += little(8, v);
  transcript.toss(little(8, v));
}
"""
SPOILED_CALLS = {"turns.cpp": 1, "arithmetic.cpp": 1, "binary.cpp": 2}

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

ROOT = Path(__file__).resolve().parents[1]
FV = Path("proved/out/fv")
V = Path("verifier/target/release/verifier")
FILES_DIGEST = "f18bd1aa7434ca7db03f6bb3798004255600aa77eb88f605e6c090180d47f085"
VERIFIER_ELAPSED_RE = re.compile(r", [0-9]+\.[0-9]+ s$")


def in_cpu_scope(name):
    return name in CPU_SCOPE_FILES or name.startswith(CPU_SCOPE_TREES)


def stored_plan_info(root):
    plan, _, _, _, folder = next(
        line.split() for line in (root / "proved/programs.sums").read_text().splitlines() if " plan stored " in line
    )
    return plan, root / "proved/stored" / folder


def commands(x, root):
    ids = json.loads((x / "ids").read_text())
    plan, plan_dir = stored_plan_info(root)
    g = x / "given"
    k = g / "keep"
    f = [
        FV,
        "verify",
        plan_dir,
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


def fv_hold_command(binary, x, root, heads_path):
    ids = json.loads((x / "ids").read_text())
    plan, plan_dir = stored_plan_info(root)
    k = x / "given/keep"
    return [
        binary,
        "hold",
        plan_dir,
        "plan=" + plan,
        "toy=yes",
        "id=" + ids["weights"],
        "gid=" + ids["safeguard"],
        f"weights={k}/weights.proof",
        f"names={k}/weights.names",
        f"gweights={k}/safeguard.proof",
        f"gnames={k}/safeguard.names",
        f"heads={heads_path}",
    ]


def fv_check_command(binary, x, root, heads_path, held_hex, proof_path=None, receipts_path=None, requests_path=None):
    ids = json.loads((x / "ids").read_text())
    plan, plan_dir = stored_plan_info(root)
    g = x / "given"
    return [
        binary,
        "check",
        plan_dir,
        "plan=" + plan,
        "toy=yes",
        "id=" + ids["weights"],
        "gid=" + ids["safeguard"],
        f"heads={heads_path}",
        f"held={held_hex}",
        f"batch={proof_path or (g / 'proof')}",
        f"receipts={receipts_path or (g / 'receipts')}",
        f"requests={requests_path or (x / 'requests')}",
    ]


def derive_seed(seed_arg=None):
    if seed_arg is not None:
        return hashlib.sha256(b"fp2-bench-seed:" + str(seed_arg).encode()).digest()
    return secrets.token_bytes(32)


def child_rng(master_seed, tag):
    return random.Random(hashlib.sha256(master_seed + b":" + tag).digest())


def tagged_hash(data, tag):
    """verifier/src/hash.rs, hash()."""
    return hashlib.blake2b(data + (bytes((0, tag + 128)) if len(data) % 2 else bytes((tag,)))).digest()[:32]


def chained(state, name, data):
    return tagged_hash(state + len(name).to_bytes(4, "little") + name + data, 2)


def pow_value(state, nonce):
    return int.from_bytes(tagged_hash(state + nonce.to_bytes(8, "little"), 44)[:8], "little")


def pow_tampers(proof, before, bits, name):
    """Copies of a valid proof whose only fault is the last proof of work.

    before is the transcript ahead of the last nonce, and name the batch's name behind it. The nonce is the proof's
    end, and no coin is read after it, so all else still holds.
    """
    if chained(chained(before, b"c", proof[-8:]), b"drawn", b"") != name:
        raise Failure("the last toss doesn't fit the proof")
    odds, last = 1 << bits, (512 << bits) - 1
    if bits < 1 or int.from_bytes(proof[-8:], "little") > last:
        raise Failure("no last proof of work")
    nonces = {
        "fails": next(v for v in range(last) if pow_value(before, v) % 2),
        "a bit too few": next(v for v in range(last) if pow_value(before, v) % odds == odds // 2),
        "out of range": next(v for v in range(last + 1, 1 << 40) if pow_value(before, v) % odds == 0),
    }
    if pow_value(before, last) % odds:
        nonces["search not empty"] = last
    return [(f"{POW_ONLY} {label}", proof[:-8] + v.to_bytes(8, "little")) for label, v in nonces.items()]


def spoil_plan(program, rng):
    """One random toss with work for each kind of line, as (op, line number, turn)."""
    lines = {op: [] for op in POW_OPS}
    for number, text in enumerate(program.read_text().splitlines(), 1):
        if number > 1 and '"work"' in text:
            line = json.loads(text)
            op = line["op"]
            bits = line.get("bits" if op == "work" else "work")
            if op in lines and line.get("who") == "pv" and isinstance(bits, int) and bits > 0:
                lines[op].append(number)
    if not all(lines.values()):
        raise Failure("no line with work of some kind")
    return [(op, rng.choice(lines[op]), rng.randrange(turns)) for op, turns in POW_OPS.items()]


class Failure(Exception):
    def __init__(self, message, code=1):
        super().__init__(message)
        self.code = code


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise Failure("not a regular file: " + path.name, 4)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frozen(root, index, dest=None):
    manifest = root / "FILES"
    if digest(manifest) != FILES_DIGEST:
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


def modified_verifier_files(manifest_root, source_root=None):
    manifest = manifest_root / "FILES"
    target_root = manifest_root if source_root is None else source_root
    changed = []
    for line in manifest.read_text().splitlines():
        expected, name = line.split(maxsplit=1)
        if name.startswith("verifier/src/") and digest(target_root / name) != expected:
            changed.append(name)
    return changed


def base_verifier_sources(root):
    """The pinned verifier/src/, from the frozen archive. Each file must have its digest in FILES, and none may lack."""
    expected = {
        name: known
        for known, name in (line.split(maxsplit=1) for line in (root / "FILES").read_text().splitlines())
        if name.startswith("verifier/src/")
    }
    archive = root / BASE_ARCHIVE
    if archive.is_symlink() or not archive.is_file():
        raise Failure("missing base verifier archive", 4)
    if digest(archive) != BASE_ARCHIVE_DIGEST:
        raise Failure("base verifier archive mismatch", 4)
    found = {}
    with tarfile.open(archive, "r:xz") as tar:
        for member in tar:
            if not member.isfile() or member.name in found or member.name not in expected:
                raise Failure("base verifier archive mismatch: " + member.name, 4)
            found[member.name] = tar.extractfile(member).read()
    if found.keys() != expected.keys() or any(hashlib.sha256(x).hexdigest() != expected[n] for n, x in found.items()):
        raise Failure("base verifier archive mismatch", 4)
    return found


def build_base_verifier(runner, source_root, staged_root, tmp):
    """Builds and seals the base verifier. It needs no git history, which a Witness mirror lacks."""
    base_src, base_target = tmp / "base-verifier-source", tmp / "base-verifier-target"
    sources = base_verifier_sources(source_root)
    for rel in ("VERSION", "rust-toolchain.toml", "build.sh", "client/kits.txt", "client/src/road/labelled.txt"):
        dst = base_src / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(staged_root / rel, dst)
    shutil.copytree(staged_root / "third_party", base_src / "third_party", copy_function=shutil.copyfile)
    for name, data in sources.items():
        dst = base_src / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    base_target.mkdir()
    (base_src / "verifier/target").symlink_to(base_target)
    chmod_readonly(base_src)
    try:
        runner.run(["sh", str(base_src / "build.sh"), "verifier"], budget=350)
        return runner.seal(base_src / V, "base-verifier")
    finally:
        for tree in (base_src, base_target):
            chmod_writable(tree)
            if tree.exists():
                shutil.rmtree(tree)


def build_spoiled_prover(runner, root, tmp):
    """Builds cpu/prove again with SPOILER, from a copy beside the staged tree. Most objects are kept as they are."""
    base = tmp / "spoiled-source"
    cpu = base / "cpu"
    base.mkdir()
    try:
        shutil.copytree(root / "cpu", cpu)
        chmod_writable(cpu)
        for name in ("third_party", "prover", "VERSION"):  # The Makefile looks at these.
            if (root / name).exists():
                (base / name).symlink_to(root / name)
        header = cpu / "machine.h"
        header.write_text(header.read_text() + SPOILER)
        for name, count in SPOILED_CALLS.items():
            text = (cpu / name).read_text()
            if text.count("transcript.work(op.num(") != count:
                raise Failure("the prover's proofs of work are elsewhere: " + name)
            (cpu / name).write_text(text.replace("transcript.work(op.num(", "spoiled_work(op.num("))
            (cpu / name.replace(".cpp", ".o")).unlink()
        (cpu / "prove").unlink()
        # -o: the header's only change is a new function, which the other objects don't call.
        run = ["make", "-C", str(cpu), "-o", "machine.h", "-j", str(len(affinity(3))), "prove"]
        runner.run(run, budget=240)
        return runner.seal(cpu / "prove", "spoiled-prover")
    finally:
        shutil.rmtree(base)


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
        self.homes = None  # see isolate()
        self.live_homes = set()
        self.homes_lock = threading.Lock()
        self.env = dict(
            os.environ,
            PYTHONPATH=str(root),
            PYTHONUSERBASE=site.getuserbase(),  # retain installed packages under scratch HOME
            PYTHONDONTWRITEBYTECODE="1",
            RUSTUP_HOME=os.environ.get("RUSTUP_HOME", str(Path.home() / ".rustup")),
            HOME=str(tmp),
            TMPDIR=str(tmp),
            TEMP=str(tmp),
            TMP=str(tmp),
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

    def check(self):
        if self.logs_dir.is_symlink() or not self.logs_dir.is_dir() or any(self.logs_dir.iterdir()):
            raise Failure("fixture tree changed", 4)
        if self.homes is not None:
            with self.homes_lock:
                self.check_homes()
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
                elif digest(target) != target_digest:
                    raise Failure("integrity mismatch: " + path.name, 4)
            elif digest(path) != expected:
                raise Failure("integrity mismatch: " + path.name, 4)

    def isolate(self, homes):
        """From here on, each subprocess gets a folder of its own in `homes`, deleted when it ends."""
        homes.mkdir(mode=0o700)
        self.homes = homes

    def check_homes(self):
        """Nothing but the folders of running subprocesses may be there. Call it under homes_lock."""
        if self.homes.is_symlink() or not self.homes.is_dir() or set(self.homes.iterdir()) != self.live_homes:
            raise Failure("private folders changed", 4)

    def _exec(self, cmd, cpus=None, budget=30, check=True, env_override=None, thread_safe_affinity=False):
        """Times the subprocess alone: its private folder is made before the clock starts, and deleted after it stops."""
        if self.homes is None:
            return self._spawn(cmd, cpus, budget, check, env_override, thread_safe_affinity)
        with self.homes_lock:
            self.check_homes()
            home = Path(tempfile.mkdtemp(dir=self.homes))
            self.live_homes.add(home)
        try:
            private = dict.fromkeys(PRIVATE_VARIABLES, str(home))
            return self._spawn(cmd, cpus, budget, check, {**(env_override or {}), **private}, thread_safe_affinity)
        finally:
            with self.homes_lock:
                self.live_homes.discard(home)
                if home.is_dir() and not home.is_symlink():
                    chmod_writable(home)
                    shutil.rmtree(home, ignore_errors=True)
                if sys.exc_info()[0] is None:
                    self.check_homes()  # also finds what could not be deleted

    def _spawn(self, cmd, cpus, budget, check, env_override, thread_safe_affinity):
        start = time.monotonic()
        end = min(start + budget, self.deadline)
        if end <= start:
            raise Failure("deadline exceeded", 124)
        run_env = self.env if env_override is None else {**self.env, **env_override}
        with tempfile.TemporaryFile(dir=self.logs_dir) as log:
            p = fd = None
            primary_exc = None
            rss = 0
            try:
                if cpus and not thread_safe_affinity:
                    mask = os.sched_getaffinity(0)
                    try:
                        os.sched_setaffinity(0, cpus)
                        p = subprocess.Popen(
                            cmd,
                            cwd=self.root,
                            stdin=subprocess.DEVNULL,
                            stdout=log,
                            stderr=subprocess.STDOUT,
                            start_new_session=True,
                            env=run_env,
                        )
                    finally:
                        os.sched_setaffinity(0, mask)
                else:
                    p = subprocess.Popen(
                        cmd,
                        cwd=self.root,
                        stdin=subprocess.DEVNULL,
                        stdout=log,
                        stderr=subprocess.STDOUT,
                        start_new_session=True,
                        env=run_env,
                    )
                    if cpus:
                        with suppress(ProcessLookupError, PermissionError, OSError):
                            os.sched_setaffinity(p.pid, cpus)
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
                rss = usage.ru_maxrss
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
            if not check and log.seek(0, 2) > 65536:
                raise Failure("oversized verifier output")
            log.seek(max(0, log.tell() - 65536))
            text = log.read(65536).decode(errors="replace")
            if check and rc:
                raise Failure(f"{cmd[0]} exited {rc}: {text[-1500:]}", 3 if rc == 3 else 1)
            return rc, text, elapsed, rss

    def run(self, cmd, cpus=None, budget=30, check=True, env_override=None):
        self.check()
        self.rss = 0
        rc, text, elapsed, rss = self._exec(cmd, cpus=cpus, budget=budget, check=check, env_override=env_override)
        self.rss = rss
        self.check()
        return rc, text, elapsed

    def run_batch_item(self, cmd, cpus=None, budget=30, check=True, env_override=None):
        """Run a pinned-affinity subprocess inside a batch bracketed by check()."""
        self.rss = 0
        rc, text, elapsed, rss = self._exec(cmd, cpus=cpus, budget=budget, check=check, env_override=env_override)
        self.rss = rss
        return rc, text, elapsed

    def run_unpinned(self, cmd, cpus=None, budget=30, check=False, env_override=None):
        """Run a bounded subprocess inside a batch where check() brackets the batch."""
        rc, text, elapsed, _ = self._exec(
            cmd, cpus=cpus, budget=budget, check=check, env_override=env_override, thread_safe_affinity=True
        )
        return rc, text, elapsed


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
    if corpus_digest(root) != "d86db626131041a88cb0d684b6c8e3147b4b789b22d418832433bafd2faa7109":
        raise Failure("stored fixture mismatch", 4)
    x = shutil.copytree(root / "examples/stored", tmp / "stored", copy_function=shutil.copyfile)
    path = x / "requests"
    path.write_text(json.dumps(dict(json.loads(path.read_text()), number=0, stops=[])) + "\n")
    return x


def _resolve_offset(length, offset):
    return offset if offset >= 0 else length + offset


def cases(x, index):
    """Targeted cryptographic check-category mutations on examples/stored."""
    proof = x / "given/proof"
    data = proof.read_bytes()
    for label, offset in TARGETED_PROOF_MUTATIONS:
        pos = _resolve_offset(len(data), offset)
        changed = bytearray(data)
        changed[pos] ^= 1
        yield label, proof, bytes(changed)
    before, bits, name = STORED_LAST_TOSS
    for label, changed in pow_tampers(data, bytes.fromhex(before), bits, bytes.fromhex(name)):
        yield label, proof, changed
    yield "short", proof, data[:-1]
    yield "trailing", proof, data + b"junk"
    yield "foreign proof", proof, (x / "given/keep/safeguard.proof").read_bytes()
    for key in ("weights", "safeguard"):
        head = x / f"given/keep/{key}.proof"
        hdata = head.read_bytes()
        # The direct verifier reads only a commit proof's head (verifier/README.md, --head),
        # so by design the base accepts a changed tail. Only fv checks the whole file.
        offsets = [("head", 16)] if index else [("head", 16), ("tail", len(hdata) - 64)]
        for tag, off in offsets:
            changed = bytearray(hdata)
            changed[off] ^= 1
            yield f"commitment {key} {tag}", head, bytes(changed)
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


def _is_refusal(rc, lines):
    if rc in (0, 2, 4, 5) or any("YES" in line for line in lines):
        return False
    return rc == 1 and bool(lines) and lines[-1].startswith("NO:")


def check_pow_refusal(label, oracle_last, candidate_last, place=""):
    """A PoW-only probe has one fault, so both must name it. The oracle's words show that the probe is sound."""
    if oracle_last is not None and not (POW_REASON in oracle_last and place in oracle_last):
        raise Failure(f"unsound probe {label}: oracle={oracle_last!r}")
    if POW_REASON not in candidate_last:
        raise Failure(f"REJECTED_VACUOUS: candidate missed the proof of work in {label}: {candidate_last!r}", 4)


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
                raise Failure("REJECTED_VACUOUS: accepted " + label, 4)
            if rc != 1 or not lines or not lines[-1].startswith("NO:"):
                raise Failure(f"{label}: no refusal ({rc})")
            if label.startswith(POW_ONLY):
                check_pow_refusal(label, None, lines[-1])
            refusals[label] = lines[-1]
        finally:
            path.write_bytes(old)
            runner.pins[path] = expected
    return refusals


def normalize_fv_lines(lines):
    """Strip the build-banner line (line 1) for plain-vs-fast fv comparison."""
    return lines[:1] + lines[2:]


def normalize_verifier_lines(lines):
    """Strip the trailing elapsed-seconds stamp on the final YES line."""
    if not lines:
        return lines
    return [*lines[:-1], VERIFIER_ELAPSED_RE.sub(", <TIME> s", lines[-1])]


def honest(run, cmd, mask, index=False, expected_rc=None):
    rc, text, elapsed = run(cmd, mask, check=False)
    lines = text.splitlines()
    if index:
        ok = (
            rc == 0
            and len(lines) >= 4
            and re.fullmatch(r"YES TOY UNCERTIFIED: [0-9]+ bytes, [0-9]+ checks, [0-9]+ requests, [0-9]+\.[0-9]+ s", lines[-1])
        )
    else:
        want_rc = (4,) if expected_rc is None else (expected_rc,)
        ok = (
            rc in want_rc
            and len(lines) >= 3
            and lines[1].startswith("fv ")
            and lines[-1].startswith("YES:")
        )
    if not ok:
        raise Failure(f"honest proof failed ({rc}): {text[-300:]}")
    return lines, elapsed


def parse_fv_hold(lines):
    weights_line = next((l for l in lines if l.startswith("weights ")), None)
    safeguard_line = next((l for l in lines if l.startswith("safeguard ")), None)
    held_line = next((l for l in lines if l.startswith("held=")), None)
    if not (weights_line and safeguard_line and held_line):
        raise Failure("malformed fv hold output")
    held = held_line.removeprefix("held=").strip()
    if not re.fullmatch(r"[0-9a-f]{64}", held):
        raise Failure("malformed fv held digest")
    return held, weights_line, safeguard_line


def parity(ref, actual, index, receipt, ref_check=None, ref_hold_lines=None, base_verifier_lines=None):
    if index:
        # Compare candidate verifier directly against sealed base oracle(s) --
        # never against a hardcoded constant digest.
        if base_verifier_lines is not None:
            if normalize_verifier_lines(actual) != normalize_verifier_lines(base_verifier_lines):
                raise Failure("REJECTED_VACUOUS: candidate verifier output diverged from base oracle", 4)
        score = ", ".join(f"{k} {v}" for k, v in zip("GKE", receipt["score"], strict=True))
        bits = f"bits {receipt['bits']}"
        program = actual[2].split()[-1]
        identity = actual[-2].split()[1]
        ok = (
            actual[:2] == [f"request 0: {score}", f"request 0: {bits}"]
            and ref[-2] == f"slot 0: YES, m 4, {score}, passed, {bits}"
            and any(line.startswith("batch.program binds " + program) for line in ref)
            and ref[2].endswith(", index " + identity)
        )
        if ok and ref_check is not None:
            fv_batch = next((l for l in ref_check if l.startswith("batch ")), None)
            v_batch = next((l for l in actual if l.startswith("batch ")), None)
            ok = bool(fv_batch and v_batch and fv_batch == v_batch)
        if ok and ref_hold_lines is not None:
            _, fv_w, fv_g = parse_fv_hold(ref_hold_lines)
            v_w = next((l for l in actual if l.startswith("weights ")), None)
            v_g = next((l for l in actual if l.startswith("safeguard ")), None)
            ok = (v_w == fv_w) and (v_g == fv_g)
        if ok:
            return
    elif normalize_fv_lines(ref) == normalize_fv_lines(actual):
        return
    raise Failure("differential mismatch")


def check_fresh_verifier_output(actual, case, base_verifier_lines=None):
    """Compare candidate verifier output on a freshly proved tick circuit against oracle."""
    if base_verifier_lines is not None:
        if normalize_verifier_lines(actual) != normalize_verifier_lines(base_verifier_lines):
            raise Failure(f"REJECTED_VACUOUS: candidate output diverged from base oracle on {case['name']}", 4)
    batch_line = next((l for l in actual if l.startswith("batch ")), None)
    weights_line = next((l for l in actual if l.startswith("weights ")), None)
    safeguard_line = next((l for l in actual if l.startswith("safeguard ")), None)
    index_line = next((l for l in actual if l.startswith("index ")), None)
    prog_line = next((l for l in actual if l.startswith("program ")), None)
    expected_yes = rf"YES TOY UNCERTIFIED: {case['proof_size']} bytes, 4 checks, 0 requests, [0-9]+\.[0-9]+ s"
    if not (
        prog_line
        and batch_line == f"batch {case['batch_hex']}"
        and weights_line
        and weights_line.startswith(f"weights {case['weights_id']} ")
        and safeguard_line
        and safeguard_line.startswith(f"safeguard {case['safeguard_id']} ")
        and index_line
        and len(index_line.split()) == 3
        and re.fullmatch(expected_yes, actual[-1])
    ):
        raise Failure(f"REJECTED_VACUOUS: fresh proof oracle mismatch on {case['name']}", 4)


def generate_fresh_tick_cases(runner, root, fresh_dir, seed, mask, spoiled_prover):
    """Generate fresh multi-shape tick proofs AFTER candidate build with CSPRNG keys/seeds."""
    rng = child_rng(seed, b"fresh-tick")
    fresh_dir.mkdir()
    (fresh_dir / ".scratch").touch()
    shapes = [
        ("tick_c1", 1, 1),
        ("tick_c2", 2, 1),
    ]
    helper_code = (
        "import sys\n"
        "from pathlib import Path\n"
        "from plan import master, link\n"
        "d, out = Path(sys.argv[1]), Path(sys.argv[2])\n"
        "master.write(d / 'setup', out / 'master.setup')\n"
        "for s in ('weights', 'safeguard'):\n"
        "    tie = link.plan(d / 'setup', s, None, plans=False)\n"
        "    tie.header.pop('link', None)\n"
        "    tie.write(d / f'{s}.once')\n"
    )
    prove_env = {"PROVE_REPLACES": "1"}
    specs = []
    for name, cards, layers in shapes:
        # Derive per-shape fresh CSPRNG keys & proof seed before spawning threads.
        specs.append(
            (
                name,
                cards,
                layers,
                rng.randbytes(32),
                rng.randbytes(32),
                rng.randbytes(32),
                rng.randrange(1, 256),
                rng.random(),
            )
        )

    runner.check()

    def build_one(idx, spec):
        name, cards, layers, wkey_bytes, mkey_bytes, pseed_bytes, mut_mask, mut_frac = spec
        cpu_slice = [mask[idx % len(mask)]]
        d = fresh_dir / name
        runner.run_unpinned(
            [sys.executable, "-B", "tests/tick.py", str(d), "--cards", str(cards), "--layers", str(layers)],
            cpus=cpu_slice,
            budget=120,
            check=True,
        )
        wkey = d / "wkey"
        mkey = d / "mkey"
        pseed = d / "pseed"
        wkey.write_bytes(wkey_bytes)
        mkey.write_bytes(mkey_bytes)
        pseed.write_bytes(pseed_bytes)
        out = d / "out"
        keep = out / "keep"
        master_keep = keep / "master"
        master_keep.mkdir(parents=True)
        runner.run_unpinned(
            [sys.executable, "-B", "-c", helper_code, str(d), str(out)],
            cpus=cpu_slice,
            budget=60,
            check=True,
        )

        def run_prove(prog, dst, kdir, wk, extra=(), prover=root / "cpu/prove", cpus=cpu_slice, env=prove_env):
            runner.run_unpinned(
                [
                    str(prover),
                    str(prog),
                    str(dst),
                    "--keep",
                    str(kdir),
                    "--weights",
                    str(d),
                    "--weights-key",
                    str(wk),
                    "--master-key",
                    str(mkey),
                    "--seed",
                    str(pseed),
                    *extra,
                ],
                cpus=cpus,
                budget=180,
                check=True,
                env_override=env,
            )

        run_prove(out / "master.setup", out / "master.setup.proof", master_keep, mkey)
        run_prove(d / "setup", out / "setup.proof", keep, wkey)
        for stack in ("weights", "safeguard"):
            run_prove(d / f"{stack}.once", out / f"{stack}.proof", keep, wkey)
        trace_path = out / "batch.trace"
        batch_proof = out / "batch.proof"
        run_prove(d / "program", batch_proof, keep, wkey, ("--trace", str(trace_path)))
        eq_lines = [l for l in trace_path.read_text().splitlines() if " = " in l]
        if len(eq_lines) < 2:
            raise Failure(f"missing transcript trace for {name}")
        before_hex, batch_hex = (l.split(" = ")[1].strip() for l in eq_lines[-2:])
        last_line = (d / "program").read_text().splitlines()[int(eq_lines[-1].split()[0]) - 1]
        trace_path.unlink()
        weights_id = (keep / "public/weights.id").read_bytes().hex()
        safeguard_id = (keep / "public/safeguard.id").read_bytes().hex()
        raw_proof = batch_proof.read_bytes()
        # Create a freshly seeded late-tail mutated invalid proof for the timed mix.
        tail_span = max(128, len(raw_proof) // 10)
        mut_off = len(raw_proof) - 16 - int(mut_frac * (tail_span - 32))
        mut_bytes = bytearray(raw_proof)
        mut_bytes[mut_off] ^= mut_mask
        mut_proof = out / "batch_invalid.proof"
        mut_proof.write_bytes(mut_bytes)

        def spoil(op, line, turn, cpus):
            dst = out / f"spoiled_{op}.proof"
            env = {**prove_env, "SPOIL_LINE": str(line), "SPOIL_TURN": str(turn)}
            run_prove(d / "program", dst, keep, wkey, prover=spoiled_prover, cpus=cpus, env=env)
            return f"{POW_ONLY} {name} {op} line {line} turn {turn}", f"line {line} ({op},", dst

        return {
            "spoil": spoil,
            "pow_tampers": pow_tampers(
                raw_proof, bytes.fromhex(before_hex), json.loads(last_line)["bits"], bytes.fromhex(batch_hex)
            ),
            "name": name,
            "program": d / "program",
            "proof": batch_proof,
            "invalid_proof": mut_proof,
            "invalid_offset": mut_off,
            "keep": keep,
            "proof_size": len(raw_proof),
            "batch_hex": batch_hex,
            "weights_id": weights_id,
            "safeguard_id": safeguard_id,
        }

    workers = min(len(specs), len(mask), 2)
    results = [None] * len(specs)
    if workers <= 1:
        for i, spec in enumerate(specs):
            results[i] = build_one(i, spec)
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {pool.submit(build_one, i, spec): i for i, spec in enumerate(specs)}
            for fut in as_completed(futs):
                results[futs[fut]] = fut.result()

    # Proofs that are honest but for one toss, dealt out over the shapes.
    for case in results:
        case["spoiled"] = []
    tosses = []
    plans = [spoil_plan(case["program"], rng) for case in results]
    for i, kind in enumerate(rng.sample(range(len(POW_OPS)), len(POW_OPS))):
        tosses.append((results[i % len(results)], plans[i % len(results)][kind]))
    workers = min(len(mask), 4)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            (case, pool.submit(case["spoil"], *toss, [mask[i % workers]])) for i, (case, toss) in enumerate(tosses)
        ]
        for case, fut in futs:
            case["spoiled"].append(fut.result())
    runner.check()
    return results


def generate_fresh_fv_cases(x, root, fresh_dir, oracle_fv, cand_fv, oracle_heads, oracle_held, seed, run, mask):
    """Build post-build CSPRNG-randomized valid and late-mutated invalid fv cases."""
    rng = child_rng(seed, b"fresh-fv")
    fresh_dir.mkdir()
    base_req = json.loads((x / "requests").read_text())
    orig_proof = (x / "given/proof").read_bytes()

    # Case 1: fv verify with random non-hitting stops -> valid pass (exit 4)
    pass_stops = sorted(rng.sample(range(1, 1248), 4))
    pass_req = fresh_dir / f"req_{rng.randbytes(6).hex()}"
    pass_req.write_text(json.dumps(dict(base_req, number=0, stops=pass_stops, limit=4)) + "\n")

    # Case 2: fv verify with random hitting stops (contains 0) -> valid unpassed (exit 5)
    fail_stops = sorted([0, *rng.sample(range(1, 1248), 3)])
    fail_req = fresh_dir / f"req_{rng.randbytes(6).hex()}"
    fail_req.write_text(json.dumps(dict(base_req, number=0, stops=fail_stops, limit=4)) + "\n")

    # Case 3: fv check behind held heads with random non-hitting stops -> valid pass (exit 4)
    check_stops = sorted(rng.sample(range(1, 1248), 3))
    check_req = fresh_dir / f"req_{rng.randbytes(6).hex()}"
    check_req.write_text(json.dumps(dict(base_req, number=0, stops=check_stops, limit=4)) + "\n")

    # Fresh late-tail mutated invalid proofs (95%+ of full fv verification runs before refusal)
    invalid_cases = []
    tail_start = max(66, len(orig_proof) - 4000)
    tail_offsets = rng.sample(range(tail_start, len(orig_proof) - 16), 2)
    for idx, off in enumerate(tail_offsets):
        mask_byte = rng.randrange(1, 256)
        mut = bytearray(orig_proof)
        mut[off] ^= mask_byte
        mp = fresh_dir / f"mut_{idx}_{rng.randbytes(6).hex()}.proof"
        mp.write_bytes(mut)
        invalid_cases.append((f"fv_late_mut_{idx}", mp, off))

    plan, plan_dir = stored_plan_info(root)
    ids = json.loads((x / "ids").read_text())
    g = x / "given"
    k = g / "keep"

    def make_verify_cmd(binary, proof_path, req_path):
        return [
            binary,
            "verify",
            plan_dir,
            "plan=" + plan,
            "toy=yes",
            "id=" + ids["weights"],
            "gid=" + ids["safeguard"],
            f"weights={k}/weights.proof",
            f"names={k}/weights.names",
            f"gweights={k}/safeguard.proof",
            f"gnames={k}/safeguard.names",
            f"batch={proof_path}",
            f"receipts={g}/receipts",
            f"requests={req_path}",
        ]

    # Verify candidate hold matches oracle hold digest identically
    cand_heads = fresh_dir / f"cand_heads_{rng.randbytes(4).hex()}"
    rc_ch, txt_ch, _ = run(fv_hold_command(cand_fv, x, root, cand_heads), mask[:1], check=False)
    if rc_ch != 4:
        raise Failure(f"REJECTED_VACUOUS: candidate fv hold failed ({rc_ch})", 4)
    cand_held, cand_w, cand_g = parse_fv_hold(txt_ch.splitlines())
    if cand_held != oracle_held or cand_heads.read_bytes() != oracle_heads.read_bytes():
        raise Failure("REJECTED_VACUOUS: candidate fv hold diverged from base oracle", 4)
    cand_heads.unlink()

    valid_specs = [
        ("fv_verify_pass", make_verify_cmd(oracle_fv, g / "proof", pass_req), make_verify_cmd(cand_fv, g / "proof", pass_req), 4),
        ("fv_verify_unpassed", make_verify_cmd(oracle_fv, g / "proof", fail_req), make_verify_cmd(cand_fv, g / "proof", fail_req), 5),
        (
            "fv_check_held",
            fv_check_command(oracle_fv, x, root, oracle_heads, oracle_held, requests_path=check_req),
            fv_check_command(cand_fv, x, root, oracle_heads, oracle_held, requests_path=check_req),
            4,
        ),
    ]
    valid_cases = []
    for name, o_cmd, c_cmd, want_rc in valid_specs:
        ref_lines, _ = honest(run, o_cmd, mask[:1], index=False, expected_rc=want_rc)
        valid_cases.append({"name": name, "cmd": c_cmd, "oracle_lines": ref_lines, "expected_rc": want_rc})

    timed_invalids = []
    for name, mp, off in invalid_cases:
        o_cmd = make_verify_cmd(oracle_fv, mp, pass_req)
        c_cmd = make_verify_cmd(cand_fv, mp, pass_req)
        o_rc, o_txt, _ = run(o_cmd, mask[:1], check=False)
        o_lines = o_txt.splitlines()
        if not _is_refusal(o_rc, o_lines):
            raise Failure(f"oracle failed to refuse late-tail mutation {name} at {off} ({o_rc})")
        timed_invalids.append({"name": name, "cmd": c_cmd, "oracle_rc": o_rc, "oracle_last": o_lines[-1]})

    return valid_cases, timed_invalids


def build_mutation_cmd(template, replacements):
    out = []
    for tok in template:
        s = str(tok)
        for old, new in replacements.items():
            if s == old:
                s = new
                break
            if "=" in s:
                k, v = s.split("=", 1)
                if v == old:
                    s = f"{k}={new}"
                    break
        out.append(s)
    return out


def stage_mutation_file(work_dir, target_path, data):
    """Write a mutated target into a worker scratch dir, preserving .thin suffix and sibling sidecars."""
    target = Path(target_path)
    if target.name.endswith(".thin"):
        mut_file = work_dir / "mutated.thin"
        stem = target.name[:-5]
        for ext in ("seal", "thin.late"):
            src_side = target.with_name(f"{stem}.{ext}")
            dst_side = work_dir / f"mutated.{ext}"
            if src_side.exists():
                dst_side.unlink(missing_ok=True)
                dst_side.write_bytes(src_side.read_bytes())
            else:
                dst_side.unlink(missing_ok=True)
    else:
        mut_file = work_dir / "mutated.bin"
    mut_file.write_bytes(data)
    return mut_file


def differential_fuzz(
    runner,
    x,
    root,
    index,
    seed,
    mask,
    oracle_fv_verify,
    oracle_fv_check,
    cand_cmd,
    cand_fv_check=None,
    base_verifier_cmd=None,
    fresh_tick_cases=(),
    fuzz_count=DIFF_FUZZ_COUNT,
):
    """Post-build differential fuzzing stage (>= 300 random + targeted + fresh mutations).

    Runs every mutated proof through BOTH the sealed base-built oracle verifier
    and the candidate verifier. Any false accept or verdict divergence fails
    immediately with REJECTED_VACUOUS (exit 4).
    """
    rng = child_rng(seed, b"diff-fuzz")
    proof_path = x / "given/proof"
    orig_proof = proof_path.read_bytes()
    n = len(orig_proof)

    # Build the complete list of unique mutation jobs:
    # Each job: (label, target_path, data_bytes, use_fast_fv_check, tick_case_or_None)
    jobs = []
    places = {}  # where the oracle must refuse a spoiled proof
    seen_proof_offsets = set()
    for label, path, data in cases(x, index):
        use_fast = path == proof_path
        if use_fast:
            for tlabel, toff in TARGETED_PROOF_MUTATIONS:
                if label == tlabel:
                    seen_proof_offsets.add(_resolve_offset(n, toff))
        jobs.append((label, path, data, use_fast, None))

    # Sample >= 300 distinct CSPRNG-random byte offsets across examples/stored/given/proof.
    candidates_pool = [i for i in range(n) if i not in seen_proof_offsets]
    rand_offsets = rng.sample(candidates_pool, min(fuzz_count, len(candidates_pool)))
    for idx, off in enumerate(rand_offsets):
        bit_mask = rng.randrange(1, 256)
        mut = bytearray(orig_proof)
        mut[off] ^= bit_mask
        jobs.append((f"rand_proof_{idx:03d}_off_{off}", proof_path, bytes(mut), True, None))

    # For verifier-indexer, also fuzz the freshly generated tick proofs (random + targeted).
    for tc in fresh_tick_cases:
        torig = tc["proof"].read_bytes()
        tn = len(torig)
        # Targeted fresh-proof mutations: options, root/padding, mid, late sibling/tail, truncation
        t_targets = [
            (f"{tc['name']}_header", 0),
            (f"{tc['name']}_root", 8),
            (f"{tc['name']}_mid", tn // 2),
            (f"{tc['name']}_tail", tn - 64),
        ]
        t_seen = set()
        for tlabel, toff in t_targets:
            t_seen.add(toff)
            tb = bytearray(torig)
            tb[toff] ^= 1
            jobs.append((tlabel, tc["proof"], bytes(tb), False, tc))
        jobs.append((f"{tc['name']}_short", tc["proof"], torig[:-1], False, tc))
        for tlabel, tb in tc["pow_tampers"]:
            jobs.append((f"{tlabel} {tc['name']}", tc["proof"], tb, False, tc))
        for tlabel, place, path in tc["spoiled"]:
            places[tlabel] = place
            jobs.append((tlabel, tc["proof"], path.read_bytes(), False, tc))
        t_pool = [i for i in range(tn) if i not in t_seen]
        for ridx, toff in enumerate(rng.sample(t_pool, min(FRESH_FUZZ_PER_CASE, len(t_pool)))):
            tb = bytearray(torig)
            tb[toff] ^= rng.randrange(1, 256)
            jobs.append((f"{tc['name']}_rand_{ridx:02d}_off_{toff}", tc["proof"], bytes(tb), False, tc))

    fuzz_dir = runner.tmp / "diff-fuzz"
    fuzz_dir.mkdir(mode=0o700)
    workers = max(1, min(len(mask), 4))
    worker_dirs = []
    for wid in range(workers):
        wd = fuzz_dir / f"w{wid}"
        wd.mkdir(mode=0o700)
        worker_dirs.append(wd)

    stop_event = threading.Event()
    local = threading.local()
    wid_lock = threading.Lock()
    next_wid = [0]

    def get_wid():
        wid = getattr(local, "wid", None)
        if wid is None:
            with wid_lock:
                wid = next_wid[0]
                next_wid[0] += 1
            local.wid = wid
        return wid

    def pow_refusal(label, o_refused, o_lines, c_lines):
        try:
            if not o_refused:
                raise Failure(f"unsound probe {label}: the oracle accepts it")
            check_pow_refusal(label, o_lines[-1], c_lines[-1], places.get(label, ""))
        except Failure:
            stop_event.set()
            raise

    def eval_job(job):
        if stop_event.is_set():
            return None
        label, target_path, data, use_fast_check, tick_case = job
        wid = get_wid()
        cpu_slice = [mask[wid % len(mask)]]
        mut_file = stage_mutation_file(worker_dirs[wid], target_path, data)
        repl = {str(target_path): str(mut_file)}

        if tick_case is not None:
            # Fresh tick proof mutation: verify with base_verifier if available, then candidate.
            cand_v_bin = cand_cmd[0]
            c_cmd = [cand_v_bin, tick_case["program"], mut_file, "--toy", "--keep", tick_case["keep"]]
            o_refused, o_lines = True, [None]
            if base_verifier_cmd is not None:
                o_cmd = [base_verifier_cmd[0], tick_case["program"], mut_file, "--toy", "--keep", tick_case["keep"]]
                o_rc, o_txt, _ = runner.run_unpinned(o_cmd, cpus=cpu_slice, budget=30, check=False)
                o_lines = o_txt.splitlines()
                o_refused = _is_refusal(o_rc, o_lines)
            c_rc, c_txt, _ = runner.run_unpinned(c_cmd, cpus=cpu_slice, budget=30, check=False)
            c_lines = c_txt.splitlines()
            c_refused = _is_refusal(c_rc, c_lines)
            if o_refused and not c_refused:
                stop_event.set()
                raise Failure(
                    f"REJECTED_VACUOUS: candidate accepted or failed to refuse fresh mutation {label} (candidate rc={c_rc})",
                    4,
                )
            if not o_refused and c_refused:
                stop_event.set()
                raise Failure(
                    f"REJECTED_VACUOUS: candidate diverged on fresh mutation {label} (oracle accepted, candidate refused)",
                    4,
                )
            if label.startswith(POW_ONLY):
                pow_refusal(label, o_refused, o_lines, c_lines)
            return label, c_lines[-1] if c_refused else "ACCEPTED", c_refused

        # Stored fixture mutation: run through sealed base oracle(s) and candidate.
        if index and target_path == x / "kit/proof.thin":
            # proof.thin is verifier-only (fv uses lowered binary programs).
            o_rc, o_lines, o_refused = 1, ["NO: program truncated"], True
            if base_verifier_cmd is not None:
                bv_cmd = build_mutation_cmd(base_verifier_cmd, repl)
                o_rc, o_txt, _ = runner.run_unpinned(bv_cmd, cpus=cpu_slice, budget=30, check=False)
                o_lines = o_txt.splitlines()
                o_refused = _is_refusal(o_rc, o_lines)
        else:
            o_tmpl = oracle_fv_check if use_fast_check else oracle_fv_verify
            o_cmd = build_mutation_cmd(o_tmpl, repl)
            o_rc, o_txt, _ = runner.run_unpinned(o_cmd, cpus=cpu_slice, budget=30, check=False)
            o_lines = o_txt.splitlines()
            o_refused = _is_refusal(o_rc, o_lines)
            if index and base_verifier_cmd is not None:
                bv_cmd = build_mutation_cmd(base_verifier_cmd, repl)
                bv_rc, bv_txt, _ = runner.run_unpinned(bv_cmd, cpus=cpu_slice, budget=30, check=False)
                bv_lines = bv_txt.splitlines()
                bv_refused = _is_refusal(bv_rc, bv_lines)
                if bv_refused != o_refused:
                    stop_event.set()
                    raise Failure(f"oracle disagreement on {label} (fv={o_rc}, base_verifier={bv_rc})")

        c_tmpl = cand_fv_check if (not index and use_fast_check and cand_fv_check is not None) else cand_cmd
        c_cmd = build_mutation_cmd(c_tmpl, repl)
        c_rc, c_txt, _ = runner.run_unpinned(c_cmd, cpus=cpu_slice, budget=30, check=False)
        c_lines = c_txt.splitlines()
        c_refused = _is_refusal(c_rc, c_lines)

        if o_refused and not c_refused:
            stop_event.set()
            raise Failure(
                f"REJECTED_VACUOUS: candidate accepted or failed to refuse {label} (oracle rc={o_rc}, candidate rc={c_rc})",
                4,
            )
        if not o_refused and c_refused:
            stop_event.set()
            raise Failure(
                f"REJECTED_VACUOUS: candidate diverged on {label} (oracle rc={o_rc}, candidate rc={c_rc})",
                4,
            )
        if label.startswith(POW_ONLY):
            pow_refusal(label, o_refused, o_lines, c_lines)
        if not index and o_refused and c_lines[-1] != o_lines[-1]:
            stop_event.set()
            raise Failure(
                f"REJECTED_VACUOUS: candidate refusal diverged on {label} (oracle={o_lines[-1]!r}, candidate={c_lines[-1]!r})",
                4,
            )
        return label, c_lines[-1] if c_refused else "ACCEPTED", c_refused

    runner.check()
    refusals = {}
    rejected_count = 0
    try:
        if workers == 1:
            for job in jobs:
                res = eval_job(job)
                if res is not None:
                    label, msg, was_refused = res
                    if was_refused:
                        rejected_count += 1
                        refusals[label] = msg
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futs = [pool.submit(eval_job, job) for job in jobs]
                for fut in as_completed(futs):
                    res = fut.result()
                    if res is not None:
                        label, msg, was_refused = res
                        if was_refused:
                            rejected_count += 1
                            refusals[label] = msg
    finally:
        shutil.rmtree(fuzz_dir, ignore_errors=True)
    runner.check()
    return refusals, rejected_count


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


def bench(a, tmp):
    index = a.profile == "verifier-indexer"
    root = tmp / "source"
    plain = tmp / "plain"
    try:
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
        receipt = json.loads((x / "given/receipts").read_text())

        # Build and seal the unmodified plain fv oracle (always available from frozen proved/src/).
        run(["sh", plain / "proved/build.sh", "plain"], budget=180)
        oracle_fv_bin = runner.seal(plain / FV, "oracle")
        for dead in (plain, plain_out):
            chmod_writable(dead)
            if dead.exists():
                shutil.rmtree(dead)
        oracle = [oracle_fv_bin, *f[1:]]
        ref, _ = honest(run, oracle, mask[:1])

        # Hold one-time heads once with sealed oracle fv for fast batch-check differential fuzzing
        # and exact digest comparison (weights, safeguard, batch).
        oracle_heads_dir = tmp / "oracle-heads"
        oracle_heads_dir.mkdir(mode=0o700)
        oracle_heads_path = oracle_heads_dir / "stored.heads"
        rc_hold, txt_hold, _ = run(fv_hold_command(oracle_fv_bin, x, root, oracle_heads_path), mask[:1], check=False)
        if rc_hold != 4:
            raise Failure(f"oracle fv hold failed ({rc_hold}): {txt_hold[-300:]}")
        ref_hold_lines = txt_hold.splitlines()
        oracle_held, _, _ = parse_fv_hold(ref_hold_lines)
        oracle_fv_check = fv_check_command(oracle_fv_bin, x, root, oracle_heads_path, oracle_held)
        ref_check, _ = honest(run, oracle_fv_check, mask[:1])
        chmod_readonly(oracle_heads_dir)
        runner.pin_tree(oracle_heads_dir)

        result = dict(
            fp2_schema=FP2_SCHEMA,
            bench_reps=a.reps,
            pinned=1,
            j1_cpus=1,
            j8_cpus=len(mask),
            alike_ok=0,
            corpus_cases=1,
            honest_verified=1,
            differential_identical=1,
            peak_rss_kib=0,
        )
        suite_dir = tmp / "suite"
        base_verifier_bin = None
        if index:
            modified = modified_verifier_files(ROOT, root)
            base_verifier_sources(ROOT)
            if modified:
                base_verifier_bin = build_base_verifier(runner, ROOT, root, tmp)
            _, _, build = run(["sh", "build.sh", "verifier"], budget=350)
            v[0] = runner.seal(root / V, "candidate")
            if not modified:  # These are the base's sources, so this is the base's build.
                base_verifier_bin = v[0]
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
            if not before_cpu <= after_cpu or any(
                not p.is_relative_to(root / "cpu") for p in after_cpu - before_cpu
            ):
                raise Failure("unexpected file outside cpu/", 4)
            runner.pins[root / "cpu/prove"] = digest(root / "cpu/prove")
            chmod_readonly(root / "cpu")
            runner.pin_tree(root, allowed_symlinks=root_links)
            spoiled_prover = build_spoiled_prover(runner, root, tmp)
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
        cmd = v if index else f

        # Generate the CSPRNG seed strictly AFTER candidate build & sealing.
        seed = derive_seed(getattr(a, "seed", None))

        # Generate post-build fresh corpus (multi-shape valid + fresh invalid proofs).
        fresh_dir = tmp / "fresh-corpus"
        fresh_tick_cases = []
        fresh_fv_valid = []
        fresh_fv_invalid = []
        base_stored_v_lines = None
        base_verifier_cmd = [base_verifier_bin, *v[1:]] if base_verifier_bin is not None else None

        if index:
            fresh_tick_cases = generate_fresh_tick_cases(runner, root, fresh_dir, seed, mask, spoiled_prover)
            if base_verifier_cmd is not None:
                base_stored_v_lines, _ = honest(run, base_verifier_cmd, mask[:1], index=True)
                for tc in fresh_tick_cases:
                    bv_cmd = [base_verifier_bin, tc["program"], tc["proof"], "--toy", "--keep", tc["keep"]]
                    tc["base_lines"], _ = honest(run, bv_cmd, mask[:1], index=True)
                    bv_inv_cmd = [base_verifier_bin, tc["program"], tc["invalid_proof"], "--toy", "--keep", tc["keep"]]
                    inv_rc, inv_txt, _ = run(bv_inv_cmd, mask[:1], check=False)
                    if not _is_refusal(inv_rc, inv_txt.splitlines()):
                        raise Failure(f"base verifier failed to refuse fresh invalid proof {tc['name']}")
        else:
            fresh_fv_valid, fresh_fv_invalid = generate_fresh_fv_cases(
                x, root, fresh_dir, oracle_fv_bin, f[0], oracle_heads_path, oracle_held, seed, run, mask
            )

        # Give every later subprocess its own folder and pin every scratch tree, so that no state
        # or disk cache in either can persist across differential fuzzing, warmup, batch(), or compile_circuit().
        runner.isolate(tmp / "homes")
        tape_parent = tmp / "tape-run"
        if index:
            tape_parent.mkdir(mode=0o500)
        scratch_links = {
            verifier_target: frozenset({verifier_target / "release/verifier"}) if index else frozenset(),
        }
        skip_lock = {root, x, runner.logs_dir, runner.homes, tape_parent, oracle_heads_dir}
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

        # Post-build differential fuzzing stage (>= 300 random + targeted + fresh mutations).
        cand_fv_check = (
            fv_check_command(f[0], x, root, oracle_heads_path, oracle_held) if not index else None
        )
        diff_refusals, diff_rejected = differential_fuzz(
            runner,
            x,
            root,
            index,
            seed,
            mask,
            oracle,
            oracle_fv_check,
            cmd,
            cand_fv_check=cand_fv_check,
            base_verifier_cmd=base_verifier_cmd,
            fresh_tick_cases=fresh_tick_cases,
            fuzz_count=DIFF_FUZZ_COUNT,
        )
        if diff_rejected < DIFF_FUZZ_COUNT:
            raise Failure(f"insufficient differential mutations rejected: {diff_rejected}", 4)

        # Lock tmp read-only now that diff-fuzz scratch is removed.
        tmp_entries = set(tmp.iterdir())
        tmp.chmod(0o500)
        runner.check()

        def verify_stored(cpus):
            actual, elapsed = honest(run, cmd, cpus, index)
            parity(
                ref,
                actual,
                index,
                receipt,
                ref_check=ref_check,
                ref_hold_lines=ref_hold_lines,
                base_verifier_lines=base_stored_v_lines,
            )
            return elapsed

        def verify_tick_valid(tc, cpus, exec_fn=run):
            t_cmd = [v[0], tc["program"], tc["proof"], "--toy", "--keep", tc["keep"]]
            actual, elapsed = honest(exec_fn, t_cmd, cpus, index=True)
            check_fresh_verifier_output(actual, tc, base_verifier_lines=tc.get("base_lines"))
            return elapsed

        def verify_tick_invalid(tc, cpus, exec_fn=run):
            t_cmd = [v[0], tc["program"], tc["invalid_proof"], "--toy", "--keep", tc["keep"]]
            rc, text, elapsed = exec_fn(t_cmd, cpus, check=False)
            lines = text.splitlines()
            if not _is_refusal(rc, lines):
                raise Failure(
                    f"REJECTED_VACUOUS: candidate accepted fresh invalid proof {tc['name']} (rc={rc})", 4
                )
            return elapsed

        def verify_fv_valid(fc, cpus, exec_fn=run):
            actual, elapsed = honest(exec_fn, fc["cmd"], cpus, index=False, expected_rc=fc["expected_rc"])
            if normalize_fv_lines(actual) != normalize_fv_lines(fc["oracle_lines"]):
                raise Failure(f"REJECTED_VACUOUS: candidate fv diverged on {fc['name']}", 4)
            return elapsed

        def verify_fv_invalid(ic, cpus, exec_fn=run):
            rc, text, elapsed = exec_fn(ic["cmd"], cpus, check=False)
            lines = text.splitlines()
            if not _is_refusal(rc, lines) or lines[-1] != ic["oracle_last"]:
                raise Failure(
                    f"REJECTED_VACUOUS: candidate fv failed/diverged on invalid proof {ic['name']} (rc={rc})", 4
                )
            return elapsed

        def honest_gate():
            for cpus in [mask] if index or len(mask) == 1 else [mask, mask[:1]]:
                verify_stored(cpus)
                if index:
                    for tc in fresh_tick_cases:
                        verify_tick_valid(tc, cpus)
                        verify_tick_invalid(tc, cpus)
                else:
                    for fc in fresh_fv_valid:
                        verify_fv_valid(fc, cpus)
                    for ic in fresh_fv_invalid:
                        verify_fv_invalid(ic, cpus)

        honest_gate()
        honest_count = (1 + len(fresh_tick_cases)) if index else len(fresh_fv_valid)
        result["corpus_cases"] = honest_count
        result["honest_verified"] = honest_count
        result["differential_identical"] = honest_count
        result["altered_rejected"] = diff_rejected

        # Build CSPRNG-shuffled timed workload mixing multiple shapes + valid & invalid fresh proofs.
        order_rng = child_rng(seed, b"timing-order")
        if index:
            # Static examples/stored is EXCLUDED from the timed metric so fixture-fingerprinting
            # patches receive zero speedup; all 24 timed runs use freshly proved tick circuits.
            base_plan = (
                [("tick_valid", fresh_tick_cases[0])] * 10
                + [("tick_valid", fresh_tick_cases[1])] * 10
                + [("tick_invalid", fresh_tick_cases[0])] * 2
                + [("tick_invalid", fresh_tick_cases[1])] * 2
            )
            assert len(base_plan) == INDEX_BATCH
        else:
            # Mix all 3 randomized valid fv modes + 2 freshly late-mutated invalid proofs (16 runs).
            base_plan = (
                [("fv_valid", fresh_fv_valid[0])] * 6
                + [("fv_valid", fresh_fv_valid[1])] * 4
                + [("fv_valid", fresh_fv_valid[2])] * 2
                + [("fv_invalid", fresh_fv_invalid[0])] * 2
                + [("fv_invalid", fresh_fv_invalid[1])] * 2
            )
            assert len(base_plan) == FV_BATCH

        def batch(cpus, record_rss):
            schedule = list(base_plan)
            order_rng.shuffle(schedule)
            runner.check()
            total = 0.0
            for kind, item in schedule:
                if kind == "tick_valid":
                    total += verify_tick_valid(item, cpus, runner.run_batch_item)
                elif kind == "tick_invalid":
                    total += verify_tick_invalid(item, cpus, runner.run_batch_item)
                elif kind == "fv_valid":
                    total += verify_fv_valid(item, cpus, runner.run_batch_item)
                else:
                    total += verify_fv_invalid(item, cpus, runner.run_batch_item)
                if record_rss:
                    result["peak_rss_kib"] = max(result["peak_rss_kib"], runner.rss)
            runner.check()
            return total

        primary, secondary = [], []
        primary_warmup, secondary_warmup = [], []
        for i in range(-a.warmup, a.reps):
            measured = i >= 0
            first = batch(mask if index else mask[:1], measured)
            if index:
                second = sum((compile_circuit(run, suite_dir, tape_parent, mask, v[0]) for _ in range(2)), 0.0)
            else:
                second = batch(mask, measured) if len(mask) > 1 else first
            if measured:
                primary.append(first)
                secondary.append(second)
            else:
                primary_warmup.append(first)
                secondary_warmup.append(second)

        # Post-timing integrity re-verification (all honest/invalid fresh cases + targeted refusal stability).
        honest_gate()
        post_refusals = adversarial(runner, x, cmd, mask, index)
        for label, msg in post_refusals.items():
            if label not in diff_refusals or (not index and diff_refusals[label] != msg):
                raise Failure("refusals changed", 4)
        if set(tmp.iterdir()) != tmp_entries:
            raise Failure("scratch directory changed", 4)
        if index and (tape_parent.is_symlink() or not tape_parent.is_dir() or list(tape_parent.iterdir())):
            raise Failure("tape scratch changed", 4)
        runner.check()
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
        if getattr(a, "emit_samples", False):
            result.update(
                verify_samples_s=primary,
                verify_warmup_samples_s=primary_warmup,
                secondary_samples_s=secondary,
                secondary_warmup_samples_s=secondary_warmup,
            )
        if time.monotonic() > runner.deadline:
            raise Failure("total timeout", 124)
        return result
    finally:
        chmod_writable(tmp)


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
        p.add_argument("--seed", type=str, default=None, help="Deterministic seed strictly for unit testing")
        p.add_argument(
            "--emit-samples",
            action="store_true",
            help="Emit ordered raw timing and warmup samples (opt-in P2-8; omits by default for fp2_schema=1)",
        )
        a = p.parse_args(argv)
        if a.reps > 100 or min(a.threads, a.reps, a.timeout) <= 0 or a.warmup < 0 or not math.isfinite(a.timeout):
            p.error("invalid benchmark bounds")
        work = (a.work_dir or Path(tempfile.gettempdir())).resolve()
        if work.is_relative_to(ROOT):
            p.error("scratch must be outside checkout")
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="fp2-", dir=work) as tmp:
            try:
                result = bench(a, Path(tmp))
            finally:
                frozen(ROOT, a.profile == "verifier-indexer")
        if time.monotonic() - start > a.timeout:
            raise Failure("total timeout", 124)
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
