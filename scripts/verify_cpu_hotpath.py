#!/usr/bin/env python3
# Copyright 2026 FlashProve contributors
# SPDX-License-Identifier: Apache-2.0
"""Frozen CPU verifier hot-path benchmark and correctness gate.

Builds cp_verify via the pinned verifier/build.sh into a private output
directory, verifies every stored proof in examples/, checks timing-free
normalized output identical on the 9 differential cases against the frozen
reference outputs in research/performance/real/results/differential-final/,
runs a private snapshot of examples/rejected-proofs/try_altered_copies.py
(requiring all 10 altered proofs to be rejected), and measures median
single-thread verification wall and CPU time (-j 1).

Prints exactly one flat numeric JSON line to stdout on success. Any failed
check writes a single-line diagnostic to stderr and exits nonzero immediately
with empty stdout.

Optional environment variables:
  FLASHPROVE_BENCH_REPS          Number of timed single-thread runs
                                 (default: 5, range: [1, 100]).
  FLASHPROVE_BENCH_WARMUP        Number of untimed warmup runs
                                 (default: 1, range: [0, 50]).
  FLASHPROVE_TOTAL_TIMEOUT_S     Whole-job wall deadline in seconds
                                 (default: 900, range: [10, 7200]).
  FLASHPROVE_ALLOW_UNPINNED      Set to 1 to allow running without CPU pinning
                                 when taskset or affinity is unavailable
                                 (emits "pinned": 0; default fails closed).
  FLASHPROVE_HELDOUT_PROOF_DIR   Optional path to an outer held-out proof
                                 directory to time instead of
                                 examples/accepted-proof (emits
                                 "heldout_used": 1).
  FLASHPROVE_HELDOUT_REF_STDOUT  Optional path to reference stdout for the
                                 held-out proof (normalized timing-free
                                 comparison on every timed rep).
  FLASHPROVE_HELDOUT_PROOF_ID    Optional 64-hex expected commitment ID for
                                 the held-out proof.

Threat model and isolation boundaries:
  Enforced in-script:
    - Pre-execution regular-file (no-symlink) and SHA-256 verification against
      embedded pinned digests for verifier/build.sh, results.json, all 9
      *-stock.stdout references, try_altered_copies.py, altered_copies.tsv,
      all 4 examples/*/SHA256SUMS manifests, and every file listed in them.
    - Verify-while-copying snapshot into a private 0700 directory before any
      candidate code executes, plus a post-run re-hash tripwire on the in-tree
      frozen files.
    - Build provenance: stale bin/cp_verify removed, pinned build.sh executed
      into a private 0700 output dir, output verified as a regular executable
      ELF binary and staged read-only (0500 dir/file), Python-recomputed
      source digest matched against both build.sh build=<hex> and every
      cp_verify result-v1 build=<hex>.
    - Bounded streaming stdout/stderr capture with per-stream byte caps,
      process-group isolation (start_new_session + SIGKILL process group
      cleanup), per-call timeouts, whole-job deadline, sanitized minimal child
      environment, and explicit UTF-8 decoding.
    - Single-thread checks: taskset pinning to the last allowed CPU (fail
      closed unless FLASHPROVE_ALLOW_UNPINNED=1), child CPU time via
      resource.getrusage(RUSAGE_CHILDREN), and cpu/wall <= 1.15 check.
    - Anti-memoization: each warmup/timed rep runs on a fresh randomized
      read-only copy (0500 dir, 0444 files) with fresh empty cwd/HOME/TMPDIR,
      strict result-v1 parsing, and timing-free normalized stdout comparison.

  Requires outer Firecracker / harness isolation:
    - Separate unprivileged UID and PID namespace for candidate processes so
      same-UID descendants cannot open /proc/<ppid>/fd/1 or inspect parent
      memory.
    - Read-only mount of the repository and oracle outside candidate write
      permissions.
    - Kernel cgroup cpuset or 1-vCPU VM quota (taskset alone can be overridden
      by an unprivileged sched_setaffinity call within the host cpuset).
    - Private held-out proof pool mounted only at grading time and injected
      via FLASHPROVE_HELDOUT_PROOF_DIR.
"""

from __future__ import annotations

from contextlib import contextmanager
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import secrets
import selectors
import shutil
import signal
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Iterator, NamedTuple, NoReturn

REPO_ROOT = Path(__file__).resolve().parent.parent
DIFFERENTIAL_REF_REL = "research/performance/real/results/differential-final"
DIFFERENTIAL_REF_DIR = REPO_ROOT / DIFFERENTIAL_REF_REL

EXPECTED_ALTERED_REJECTED = 10
EXPECTED_DIFFERENTIAL_CASES = 9

DEFAULT_BENCH_REPS = 5
MIN_BENCH_REPS = 1
MAX_BENCH_REPS = 100

DEFAULT_BENCH_WARMUP = 1
MIN_BENCH_WARMUP = 0
MAX_BENCH_WARMUP = 50

DEFAULT_TOTAL_TIMEOUT_S = 900
MIN_TOTAL_TIMEOUT_S = 10
MAX_TOTAL_TIMEOUT_S = 7200

BUILD_TIMEOUT_S = 300
VERIFY_SMALL_TIMEOUT_S = 120
VERIFY_FULL_TIMEOUT_S = 240
ALTERED_TIMEOUT_S = 180
TASKSET_PROBE_TIMEOUT_S = 10
KILL_REAP_TIMEOUT_S = 5.0

BUILD_STDOUT_MAX_BYTES = 16 * 1024 * 1024
VERIFY_STDOUT_MAX_BYTES = 8 * 1024 * 1024
ALTERED_STDOUT_MAX_BYTES = 8 * 1024 * 1024
STDERR_MAX_BYTES = 2 * 1024 * 1024
MAX_ENV_INT_LEN = 10

MAX_CPU_WALL_RATIO = 1.15
CPU_RATIO_MIN_WALL_S = 0.05

SANDBOX_PATH = "/usr/bin:/bin"
ELF_MAGIC = b"\x7fELF"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ALTERED_SUMMARY_RE = re.compile(r"^(\d+) altered sets: all rejected$")
BUILD_DIGEST_LINE_RE = re.compile(r"^build=([0-9a-f]{64})(?:\s+dw=[0-9]+)?$")
RESULT_KEY_RE = re.compile(r"^[A-Za-z0-9_-]+$")
SHA256SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")

PUBLIC_PREFIXES = (
    "accounting:",
    "commitment:",
    "proof of work:",
    "covered:",
    "result-v1",
    "YES",
    "NO:",
)

PINNED_FROZEN_SHA256: dict[str, str] = {
    "verifier/build.sh": (
        "82d48c5a21a47524da7fc37e1962d37b6a313d6a306c4d8107e5cf4be4588321"
    ),
    f"{DIFFERENTIAL_REF_REL}/results.json": (
        "64630bb3c8c09e633b8c8fb7040960db02c016311efff6f7dd7fbe487914b230"
    ),
    f"{DIFFERENTIAL_REF_REL}/honest-stock.stdout": (
        "dcdb2e68097cf3f8d9ced469a1ca20213629cdbadde90627034a6e09b6dbd829"
    ),
    f"{DIFFERENTIAL_REF_REL}/key-middle-stock.stdout": (
        "4b2fc0cf81823ce27fc42785507b9943c07a4fcf000594ace50b0173357e2a0b"
    ),
    f"{DIFFERENTIAL_REF_REL}/leaf-middle-stock.stdout": (
        "1a501b7386f9e0e0fb227ccadef38a93a369caa7f386a9304cdcbb767ef1efd6"
    ),
    f"{DIFFERENTIAL_REF_REL}/policy-invalid-stock.stdout": (
        "9fe83ab39717c57f9040724499669e892e1a5c418f4f5398b92450e18740d2c3"
    ),
    f"{DIFFERENTIAL_REF_REL}/proof-middle-stock.stdout": (
        "41f86b19693caa0a91ad560edf660edb2eff4897c359501bbbd5b68876cbfbf5"
    ),
    f"{DIFFERENTIAL_REF_REL}/proof-truncated-stock.stdout": (
        "f550784be82e355c7b839086b7c99083abb2542a07a21cd476e3906dffb5b528"
    ),
    f"{DIFFERENTIAL_REF_REL}/reply-token-stock.stdout": (
        "5c68826842b5fe3f54ee0dba2ab0f86878076c2c89f116cef888674d988268f3"
    ),
    f"{DIFFERENTIAL_REF_REL}/request-token-stock.stdout": (
        "d74d1f3874677db4d9323cce076466292e6123cb97bbe06d7f307a56f032a397"
    ),
    f"{DIFFERENTIAL_REF_REL}/wrong-id-stock.stdout": (
        "4d47ef317b987adb641d4f6e3239df7e2fe1aad8fa375897607df9074a56c0b4"
    ),
    "examples/rejected-proofs/try_altered_copies.py": (
        "491ecfd101c3a511bb8c935a23565eac4eee8aca8bced37426803c6a17fed2ab"
    ),
    "examples/rejected-proofs/altered_copies.tsv": (
        "1e42f941527bce1e0da727963a8e3efcb87493404190ba2b37bc04ee86c91a59"
    ),
    "examples/accepted-proof/SHA256SUMS": (
        "da8f5562eaa27e177b3b8aa39366d913befdfdc3114786907750ed5c0c18ecea"
    ),
    "examples/accepted-proof-clipped-gap/SHA256SUMS": (
        "db1d6449464ae8bdd7540a448d3005c4a3245cf88ea99b9a26981e1667468db0"
    ),
    "examples/full-size/SHA256SUMS": (
        "50e8f55509a516389b54893caf80bef9a42f36faf1fb4259875c758eb3cda760"
    ),
    "examples/full-size-clipped-gap/SHA256SUMS": (
        "18138aac1d6292670c8c6d94e83aa4b74a46f03301c1dd9aaa0af08f5b8d41dd"
    ),
}


class StoredProofCase(NamedTuple):
    rel_dir: str
    policy: str | None
    expected_last: str
    expected_claim: str
    full_size: bool


class CommandResult(NamedTuple):
    returncode: int
    stdout: str
    stderr: str
    wall_s: float
    cpu_s: float


class FrozenSnapshot(NamedTuple):
    root: Path
    build_sh: Path
    ref_dir: Path
    try_altered_py: Path
    altered_tsv: Path
    examples_dir: Path
    heldout_dir: Path | None
    heldout_ref_stdout: str | None
    heldout_id: str | None
    tripwire_files: dict[Path, str]


STORED_PROOFS: tuple[StoredProofCase, ...] = (
    StoredProofCase(
        rel_dir="examples/accepted-proof",
        policy=None,
        expected_last="YES",
        expected_claim="exact-match",
        full_size=False,
    ),
    StoredProofCase(
        rel_dir="examples/accepted-proof-clipped-gap",
        policy="clipped-gap,9244130,323343,1,16,8",
        expected_last="WITHIN LIMITS: clipped-gap C=9244130 theta=323343 cap=1 s=16 sh=8",
        expected_claim="policy",
        full_size=False,
    ),
    StoredProofCase(
        rel_dir="examples/full-size",
        policy=None,
        expected_last="YES",
        expected_claim="exact-match",
        full_size=True,
    ),
    StoredProofCase(
        rel_dir="examples/full-size-clipped-gap",
        policy="clipped-gap,25856,512,1,15,8",
        expected_last="WITHIN LIMITS: clipped-gap C=25856 theta=512 cap=1 s=15 sh=8",
        expected_claim="policy",
        full_size=True,
    ),
)

DIFFERENTIAL_CASES: tuple[tuple[str, str | None, str | None], ...] = (
    ("honest", None, None),
    ("proof-middle", "example.proof", "flip"),
    ("proof-truncated", "example.proof", "truncate"),
    ("key-middle", "ivk/key.bin", "flip"),
    ("leaf-middle", "ivk/leaf/0.bin", "flip"),
    ("request-token", "example.req", "flip"),
    ("reply-token", "example.y", "flip"),
    ("wrong-id", None, None),
    ("policy-invalid", "config/policy.txt", "policy"),
)

REQUIRED_EXAMPLE_FILES: tuple[str, ...] = (
    "config/policy.txt",
    "config/KL.bin",
    "config/layout.txt",
    "ivk/key.bin",
    "ivk/leaf/0.bin",
    "example.req",
    "example.y",
    "example.proof",
    "ID.txt",
)


class VerifierCheckError(RuntimeError):
    """Raised when any build, correctness, differential, or timing check fails."""


def fail(message: str) -> NoReturn:
    raise VerifierCheckError(message)


def parse_env_int(name: str, default: int, minimum: int, maximum: int) -> int:
    raw = os.environ.get(name)
    if raw is None or raw == "":
        return default
    raw = raw.strip()
    if len(raw) > MAX_ENV_INT_LEN:
        fail(
            f"{name} value length exceeds {MAX_ENV_INT_LEN} characters: "
            f"{raw[:20]!r}..."
        )
    if not re.fullmatch(r"[0-9]+", raw):
        fail(f"{name} must be an integer in [{minimum}, {maximum}], got {raw!r}")
    value = int(raw)
    if value < minimum or value > maximum:
        fail(f"{name} must be in [{minimum}, {maximum}], got {value}")
    return value


def parse_env_flag(name: str) -> bool:
    raw = os.environ.get(name)
    if raw is None or raw == "":
        return False
    val = raw.strip()
    if val == "1":
        return True
    if val == "0":
        return False
    fail(f"{name} must be '0', '1', or unset, got {raw!r}")


def _chmod_tree_writable(root: Path) -> None:
    if not root.exists() and not root.is_symlink():
        return
    try:
        os.chmod(root, 0o700)
    except OSError:
        pass
    for dirpath, dirnames, filenames in os.walk(root, topdown=True, followlinks=False):
        dp = Path(dirpath)
        try:
            os.chmod(dp, 0o700)
        except OSError:
            pass
        for name in dirnames:
            sub = dp / name
            if not sub.is_symlink():
                try:
                    os.chmod(sub, 0o700)
                except OSError:
                    pass
        for name in filenames:
            fp = dp / name
            if not fp.is_symlink():
                try:
                    os.chmod(fp, 0o600)
                except OSError:
                    pass


@contextmanager
def private_tempdir(prefix: str) -> Iterator[Path]:
    raw_dir = tempfile.mkdtemp(prefix=prefix)
    path = Path(raw_dir)
    try:
        os.chmod(path, 0o700)
        yield path
    finally:
        _chmod_tree_writable(path)
        shutil.rmtree(path, ignore_errors=True)


def _check_no_symlinks_under(base: Path, rel: Path, context: str) -> Path:
    if rel.is_absolute() or ".." in rel.parts:
        fail(f"{context}: unsafe relative path {rel!r}")
    cur = base
    for part in rel.parts:
        cur = cur / part
        try:
            st = os.lstat(cur)
        except OSError as exc:
            fail(f"{context}: missing or unreadable path {cur}: {exc}")
        if stat.S_ISLNK(st.st_mode):
            fail(f"{context}: symlink not permitted at {cur}")
    return cur


def _open_regular_nofollow(path: Path, context: str) -> int:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        fail(f"{context}: cannot open regular file {path}: {exc}")
    try:
        st = os.fstat(fd)
    except OSError as exc:
        os.close(fd)
        fail(f"{context}: cannot fstat {path}: {exc}")
    if not stat.S_ISREG(st.st_mode):
        os.close(fd)
        fail(f"{context}: not a regular file: {path}")
    return fd


def hash_regular_file(path: Path, context: str) -> str:
    fd = _open_regular_nofollow(path, context)
    h = hashlib.sha256()
    try:
        with os.fdopen(fd, "rb", closefd=True) as fh:
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
    except OSError as exc:
        fail(f"{context}: error reading {path}: {exc}")
    return h.hexdigest()


def verify_and_copy_file(
    src_base: Path,
    rel_path: str,
    dest_path: Path,
    expected_sha256: str | None,
    *,
    mode: int,
    context: str,
) -> tuple[Path, str]:
    src = _check_no_symlinks_under(src_base, Path(rel_path), context)
    fd = _open_regular_nofollow(src, context)
    dest_path.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    try:
        with os.fdopen(fd, "rb", closefd=True) as rfh, dest_path.open("wb") as wfh:
            while True:
                chunk = rfh.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                wfh.write(chunk)
    except OSError as exc:
        fail(f"{context}: error snapshotting {src} -> {dest_path}: {exc}")
    digest = h.hexdigest()
    if expected_sha256 is not None and digest != expected_sha256:
        fail(
            f"{context}: SHA-256 mismatch for {src}: "
            f"expected {expected_sha256}, got {digest}"
        )
    os.chmod(dest_path, mode)
    return src, digest


def parse_sha256sums_manifest(manifest_path: Path, context: str) -> dict[str, str]:
    try:
        text = manifest_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        fail(f"{context}: cannot read SHA256SUMS manifest {manifest_path}: {exc}")
    entries: dict[str, str] = {}
    for line_no, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        match = SHA256SUMS_LINE_RE.fullmatch(line)
        if match is None:
            fail(f"{context}: malformed SHA256SUMS line {line_no} in {manifest_path}: {raw_line!r}")
        digest, rel = match.group(1), match.group(2)
        rel_p = Path(rel)
        if rel_p.is_absolute() or ".." in rel_p.parts or "\\" in rel:
            fail(f"{context}: unsafe entry path {rel!r} in {manifest_path}")
        if rel in entries:
            fail(f"{context}: duplicate entry {rel!r} in {manifest_path}")
        entries[rel] = digest
    missing_req = [req for req in REQUIRED_EXAMPLE_FILES if req not in entries]
    if missing_req:
        fail(f"{context}: SHA256SUMS missing required files {missing_req} in {manifest_path}")
    return entries


def snapshot_frozen_inputs(
    repo_root: Path,
    ref_dir: Path,
    snapshot_root: Path,
    *,
    pinned_hashes: dict[str, str],
) -> FrozenSnapshot:
    tripwire_files: dict[Path, str] = {}

    def pin(rel_key: str) -> str:
        if rel_key not in pinned_hashes:
            fail(f"missing pinned SHA-256 entry for {rel_key!r}")
        digest = pinned_hashes[rel_key]
        if not HEX64_RE.fullmatch(digest):
            fail(f"malformed pinned SHA-256 for {rel_key!r}: {digest!r}")
        return digest

    # 1. verifier/build.sh
    build_sh_dest = snapshot_root / "verifier" / "build.sh"
    src_build, d_build = verify_and_copy_file(
        repo_root,
        "verifier/build.sh",
        build_sh_dest,
        pin("verifier/build.sh"),
        mode=0o500,
        context="pin verifier/build.sh",
    )
    tripwire_files[src_build] = d_build

    # 2. Differential references: results.json + all 9 *-stock.stdout
    snap_ref_dir = snapshot_root / "refs"
    snap_ref_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(snap_ref_dir, 0o700)

    src_results, d_results = verify_and_copy_file(
        ref_dir,
        "results.json",
        snap_ref_dir / "results.json",
        pin(f"{DIFFERENTIAL_REF_REL}/results.json"),
        mode=0o400,
        context="pin results.json",
    )
    tripwire_files[src_results] = d_results

    for name, _, _ in DIFFERENTIAL_CASES:
        fname = f"{name}-stock.stdout"
        src_ref, d_ref = verify_and_copy_file(
            ref_dir,
            fname,
            snap_ref_dir / fname,
            pin(f"{DIFFERENTIAL_REF_REL}/{fname}"),
            mode=0o400,
            context=f"pin {fname}",
        )
        tripwire_files[src_ref] = d_ref

    # 3. Altered-proof checker script and table
    snap_examples_dir = snapshot_root / "examples"
    snap_rejected_dir = snap_examples_dir / "rejected-proofs"
    snap_rejected_dir.mkdir(parents=True, exist_ok=True)

    try_altered_dest = snap_rejected_dir / "try_altered_copies.py"
    src_try, d_try = verify_and_copy_file(
        repo_root,
        "examples/rejected-proofs/try_altered_copies.py",
        try_altered_dest,
        pin("examples/rejected-proofs/try_altered_copies.py"),
        mode=0o500,
        context="pin try_altered_copies.py",
    )
    tripwire_files[src_try] = d_try

    altered_tsv_dest = snap_rejected_dir / "altered_copies.tsv"
    src_tsv, d_tsv = verify_and_copy_file(
        repo_root,
        "examples/rejected-proofs/altered_copies.tsv",
        altered_tsv_dest,
        pin("examples/rejected-proofs/altered_copies.tsv"),
        mode=0o400,
        context="pin altered_copies.tsv",
    )
    tripwire_files[src_tsv] = d_tsv

    # 4. All 4 stored proof directories via pinned SHA256SUMS manifests
    for case in STORED_PROOFS:
        manifest_rel = f"{case.rel_dir}/SHA256SUMS"
        manifest_dest = snapshot_root / manifest_rel
        src_manifest, d_manifest = verify_and_copy_file(
            repo_root,
            manifest_rel,
            manifest_dest,
            pin(manifest_rel),
            mode=0o400,
            context=f"pin {manifest_rel}",
        )
        tripwire_files[src_manifest] = d_manifest

        entries = parse_sha256sums_manifest(manifest_dest, context=f"manifest {manifest_rel}")
        for rel_file, expected_file_sha in sorted(entries.items()):
            full_rel = f"{case.rel_dir}/{rel_file}"
            src_ex, d_ex = verify_and_copy_file(
                repo_root,
                full_rel,
                snapshot_root / full_rel,
                expected_file_sha,
                mode=0o400,
                context=f"pin {full_rel}",
            )
            tripwire_files[src_ex] = d_ex

    # 5. Optional outer held-out proof snapshot (before candidate code executes)
    heldout_dir_raw = os.environ.get("FLASHPROVE_HELDOUT_PROOF_DIR", "").strip()
    heldout_ref_raw = os.environ.get("FLASHPROVE_HELDOUT_REF_STDOUT", "").strip()
    heldout_id_raw = os.environ.get("FLASHPROVE_HELDOUT_PROOF_ID", "").strip()

    if not heldout_dir_raw and (heldout_ref_raw or heldout_id_raw):
        fail(
            "FLASHPROVE_HELDOUT_REF_STDOUT / FLASHPROVE_HELDOUT_PROOF_ID require "
            "FLASHPROVE_HELDOUT_PROOF_DIR"
        )

    heldout_snap_dir: Path | None = None
    heldout_ref_stdout: str | None = None
    heldout_id: str | None = None

    if heldout_dir_raw:
        heldout_src = Path(heldout_dir_raw)
        if not heldout_src.exists() or heldout_src.is_symlink() or not heldout_src.is_dir():
            fail(f"FLASHPROVE_HELDOUT_PROOF_DIR is not a real directory: {heldout_src}")
        heldout_snap_dir = snapshot_root / "heldout-proof"
        heldout_snap_dir.mkdir(parents=True, exist_ok=True)
        for rel_file in REQUIRED_EXAMPLE_FILES:
            verify_and_copy_file(
                heldout_src,
                rel_file,
                heldout_snap_dir / rel_file,
                None,
                mode=0o400,
                context=f"snapshot heldout {rel_file}",
            )
        file_id = read_commitment_id(heldout_snap_dir)
        if heldout_id_raw:
            if not HEX64_RE.fullmatch(heldout_id_raw):
                fail(f"FLASHPROVE_HELDOUT_PROOF_ID is not a 64-hex digest: {heldout_id_raw!r}")
            if heldout_id_raw != file_id:
                fail(
                    f"FLASHPROVE_HELDOUT_PROOF_ID ({heldout_id_raw}) does not match "
                    f"held-out ID.txt ({file_id})"
                )
            heldout_id = heldout_id_raw
        else:
            heldout_id = file_id

        if heldout_ref_raw:
            ref_src = Path(heldout_ref_raw)
            if ref_src.is_symlink() or not ref_src.is_file():
                fail(f"FLASHPROVE_HELDOUT_REF_STDOUT is not a regular file: {ref_src}")
            fd = _open_regular_nofollow(ref_src, "snapshot heldout ref stdout")
            try:
                with os.fdopen(fd, "rb", closefd=True) as fh:
                    raw_bytes = fh.read(VERIFY_STDOUT_MAX_BYTES + 1)
            except OSError as exc:
                fail(f"cannot read FLASHPROVE_HELDOUT_REF_STDOUT {ref_src}: {exc}")
            if len(raw_bytes) > VERIFY_STDOUT_MAX_BYTES:
                fail(
                    f"FLASHPROVE_HELDOUT_REF_STDOUT exceeds {VERIFY_STDOUT_MAX_BYTES} byte limit"
                )
            try:
                heldout_ref_stdout = raw_bytes.decode("utf-8")
            except UnicodeDecodeError as exc:
                fail(f"FLASHPROVE_HELDOUT_REF_STDOUT is not valid UTF-8: {exc}")

    return FrozenSnapshot(
        root=snapshot_root,
        build_sh=build_sh_dest,
        ref_dir=snap_ref_dir,
        try_altered_py=try_altered_dest,
        altered_tsv=altered_tsv_dest,
        examples_dir=snap_examples_dir,
        heldout_dir=heldout_snap_dir,
        heldout_ref_stdout=heldout_ref_stdout,
        heldout_id=heldout_id,
        tripwire_files=tripwire_files,
    )


def verify_tripwire(snapshot: FrozenSnapshot) -> None:
    """Re-hash all in-tree frozen files after execution to detect tampering."""
    for src_path, expected_sha in sorted(snapshot.tripwire_files.items()):
        try:
            st = os.lstat(src_path)
        except OSError as exc:
            fail(f"post-run tripwire: frozen file missing or unreadable {src_path}: {exc}")
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
            fail(f"post-run tripwire: frozen file replaced with non-regular file: {src_path}")
        actual_sha = hash_regular_file(src_path, "post-run tripwire")
        if actual_sha != expected_sha:
            fail(
                f"post-run tripwire: frozen file tampered during run: {src_path} "
                f"(expected {expected_sha}, got {actual_sha})"
            )


def compute_source_digest(repo_root: Path) -> str:
    """Recompute VF_SOURCE_DIGEST matching verifier/build.sh line 311 exactly.

    Matches:
      cd verifier/src && export LC_ALL=C &&
      { sha256sum * ../../prover/*/plan_rounds.h ../../prover/hiding/token_plan.h;
        cd ../../blocks && find . -type f -name '*.h' ! -path '*/tests/*' |
          sort | xargs sha256sum; } | sha256sum | cut -c1-64
    """
    src_dir = _check_no_symlinks_under(repo_root, Path("verifier/src"), "source digest")
    if not src_dir.is_dir():
        fail(f"source digest: missing directory {src_dir}")

    lines: list[str] = []

    # 1. verifier/src/* in LC_ALL=C byte order (non-dot entries)
    try:
        src_entries = sorted(src_dir.iterdir(), key=lambda p: p.name.encode("utf-8"))
    except OSError as exc:
        fail(f"source digest: cannot list {src_dir}: {exc}")
    src_files = [p for p in src_entries if not p.name.startswith(".")]
    if not src_files:
        fail(f"source digest: no files in {src_dir}")
    for entry in src_files:
        if entry.is_symlink() or not entry.is_file():
            fail(f"source digest: non-regular entry in verifier/src: {entry}")
        digest = hash_regular_file(entry, f"source digest {entry.name}")
        lines.append(f"{digest}  {entry.name}\n")

    # 2. ../../prover/*/plan_rounds.h in LC_ALL=C byte order
    prover_dir = _check_no_symlinks_under(repo_root, Path("prover"), "source digest")
    if not prover_dir.is_dir():
        fail(f"source digest: missing directory {prover_dir}")
    try:
        prover_children = sorted(prover_dir.iterdir(), key=lambda p: p.name.encode("utf-8"))
    except OSError as exc:
        fail(f"source digest: cannot list {prover_dir}: {exc}")
    plan_matches: list[tuple[str, Path]] = []
    for child in prover_children:
        if child.name.startswith("."):
            continue
        if child.is_symlink() or not child.is_dir():
            continue
        cand = child / "plan_rounds.h"
        if cand.exists() or cand.is_symlink():
            if cand.is_symlink() or not cand.is_file():
                fail(f"source digest: non-regular plan_rounds.h at {cand}")
            plan_matches.append((f"../../prover/{child.name}/plan_rounds.h", cand))
    if not plan_matches:
        fail("source digest: no prover/*/plan_rounds.h files matched")
    for rel, path in plan_matches:
        digest = hash_regular_file(path, f"source digest {rel}")
        lines.append(f"{digest}  {rel}\n")

    # 3. ../../prover/hiding/token_plan.h
    token_plan = _check_no_symlinks_under(
        repo_root, Path("prover/hiding/token_plan.h"), "source digest"
    )
    digest = hash_regular_file(token_plan, "source digest prover/hiding/token_plan.h")
    lines.append(f"{digest}  ../../prover/hiding/token_plan.h\n")

    # 4. blocks: find . -type f -name '*.h' ! -path '*/tests/*' | sort | xargs sha256sum
    blocks_dir = _check_no_symlinks_under(repo_root, Path("blocks"), "source digest")
    if not blocks_dir.is_dir():
        fail(f"source digest: missing directory {blocks_dir}")
    block_files: list[tuple[str, Path]] = []
    for dirpath, dirnames, filenames in os.walk(blocks_dir, followlinks=False):
        dirnames.sort()
        dp = Path(dirpath)
        for fname in filenames:
            if not fname.endswith(".h"):
                continue
            full = dp / fname
            rel_posix = "./" + full.relative_to(blocks_dir).as_posix()
            if "/tests/" in rel_posix:
                continue
            if full.is_symlink() or not full.is_file():
                fail(f"source digest: non-regular header in blocks: {full}")
            if any(ch.isspace() for ch in rel_posix):
                fail(f"source digest: whitespace not permitted in blocks path: {rel_posix!r}")
            block_files.append((rel_posix, full))
    if not block_files:
        fail("source digest: no blocks/**/*.h files matched")
    block_files.sort(key=lambda item: item[0].encode("utf-8"))
    for rel_posix, full in block_files:
        digest = hash_regular_file(full, f"source digest {rel_posix}")
        lines.append(f"{digest}  {rel_posix}\n")

    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


def make_minimal_env(home_dir: Path, tmp_dir: Path) -> dict[str, str]:
    return {
        "PATH": SANDBOX_PATH,
        "LC_ALL": "C",
        "LANG": "C",
        "HOME": str(home_dir),
        "TMPDIR": str(tmp_dir),
    }


def _kill_process_group(pgid: int) -> None:
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def _ensure_process_group_empty(pgid: int, *, wait_s: float = 0.5) -> bool:
    """Return True if process group was already empty, False if stragglers were killed."""
    # Brief check whether group is already empty right after wait().
    for _ in range(4):
        try:
            os.killpg(pgid, 0)
        except ProcessLookupError:
            return True
        except PermissionError:
            return True
        time.sleep(0.005)

    # Stragglers survived child exit: kill the process group until gone.
    deadline = time.monotonic() + wait_s
    while True:
        _kill_process_group(pgid)
        try:
            os.killpg(pgid, 0)
        except (ProcessLookupError, PermissionError):
            break
        if time.monotonic() >= deadline:
            break
        time.sleep(0.01)
    return False


def run_bounded_command(
    cmd: list[str],
    *,
    cwd: Path,
    timeout_s: float,
    job_deadline: float,
    stdout_cap: int,
    stderr_cap: int,
    context: str,
    measure_cpu: bool = False,
) -> CommandResult:
    """Execute cmd in an isolated process group with strict caps and timeouts."""
    remaining = job_deadline - time.monotonic()
    if remaining <= 0.0:
        fail(f"{context}: whole-job deadline exceeded before launch")
    effective_timeout = min(timeout_s, remaining)
    call_deadline = time.monotonic() + effective_timeout

    with private_tempdir("fp-runenv-") as env_root:
        home_dir = env_root / "home"
        tmp_dir = env_root / "tmp"
        home_dir.mkdir(mode=0o700)
        tmp_dir.mkdir(mode=0o700)
        child_env = make_minimal_env(home_dir, tmp_dir)

        ru_before = resource.getrusage(resource.RUSAGE_CHILDREN) if measure_cpu else None
        t0 = time.perf_counter()
        try:
            proc = subprocess.Popen(
                cmd,
                cwd=cwd,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=child_env,
                start_new_session=True,
                close_fds=True,
            )
        except OSError as exc:
            fail(f"{context}: failed to launch command: {exc}")

        pgid = proc.pid
        stdout_buf = bytearray()
        stderr_buf = bytearray()
        timed_out = False
        cap_error: str | None = None
        lingering_detected = False
        rc: int | None = None
        wall_s = 0.0
        cpu_s = 0.0

        sel = selectors.DefaultSelector()
        try:
            assert proc.stdout is not None and proc.stderr is not None
            os.set_blocking(proc.stdout.fileno(), False)
            os.set_blocking(proc.stderr.fileno(), False)
            sel.register(proc.stdout, selectors.EVENT_READ, ("stdout", stdout_buf, stdout_cap))
            sel.register(proc.stderr, selectors.EVENT_READ, ("stderr", stderr_buf, stderr_cap))

            while sel.get_map():
                wait_left = call_deadline - time.monotonic()
                if wait_left <= 0.0:
                    timed_out = True
                    break
                events = sel.select(timeout=min(wait_left, 0.2))
                for key, _ in events:
                    stream_name, buf, cap = key.data
                    try:
                        chunk = os.read(key.fd, 65536)
                    except BlockingIOError:
                        continue
                    except OSError:
                        sel.unregister(key.fileobj)
                        continue
                    if not chunk:
                        sel.unregister(key.fileobj)
                        continue
                    buf.extend(chunk)
                    if len(buf) > cap:
                        cap_error = f"{stream_name} exceeded {cap} byte cap"
                        break
                if cap_error is not None:
                    break

            if not timed_out and cap_error is None:
                wait_left = max(0.05, call_deadline - time.monotonic())
                try:
                    rc = proc.wait(timeout=wait_left)
                except subprocess.TimeoutExpired:
                    timed_out = True
                else:
                    wall_s = time.perf_counter() - t0
                    if not _ensure_process_group_empty(pgid):
                        lingering_detected = True
                    if measure_cpu and ru_before is not None:
                        ru_after = resource.getrusage(resource.RUSAGE_CHILDREN)
                        raw_cpu = (
                            (ru_after.ru_utime - ru_before.ru_utime)
                            + (ru_after.ru_stime - ru_before.ru_stime)
                        )
                        cpu_s = max(0.0, raw_cpu)
        finally:
            sel.close()
            _kill_process_group(pgid)
            if proc.stdout is not None:
                try:
                    proc.stdout.close()
                except OSError:
                    pass
            if proc.stderr is not None:
                try:
                    proc.stderr.close()
                except OSError:
                    pass
            if rc is None:
                try:
                    proc.wait(timeout=KILL_REAP_TIMEOUT_S)
                except subprocess.TimeoutExpired:
                    _kill_process_group(pgid)
            _ensure_process_group_empty(pgid)

    if cap_error is not None:
        fail(f"{context}: {cap_error}")
    if timed_out:
        kind = "whole-job deadline" if time.monotonic() >= job_deadline else f"timeout ({timeout_s}s)"
        fail(f"{context}: exceeded {kind}")
    if lingering_detected:
        fail(f"{context}: lingering descendant process survived exit in process group")
    assert rc is not None

    try:
        stdout_text = bytes(stdout_buf).decode("utf-8")
    except UnicodeDecodeError as exc:
        fail(f"{context}: stdout is not valid UTF-8: {exc}")
    try:
        stderr_text = bytes(stderr_buf).decode("utf-8")
    except UnicodeDecodeError as exc:
        fail(f"{context}: stderr is not valid UTF-8: {exc}")

    return CommandResult(
        returncode=rc,
        stdout=stdout_text,
        stderr=stderr_text,
        wall_s=wall_s,
        cpu_s=cpu_s,
    )


def read_commitment_id(example_dir: Path) -> str:
    id_path = _check_no_symlinks_under(example_dir, Path("ID.txt"), "read commitment ID")
    fd = _open_regular_nofollow(id_path, "read commitment ID")
    try:
        with os.fdopen(fd, "rb", closefd=True) as fh:
            raw = fh.read(256)
    except OSError as exc:
        fail(f"cannot read commitment ID file {id_path}: {exc}")
    try:
        ident = raw.decode("utf-8").strip()
    except UnicodeDecodeError as exc:
        fail(f"non-UTF-8 commitment ID in {id_path}: {exc}")
    if not HEX64_RE.fullmatch(ident):
        fail(f"malformed commitment ID in {id_path}: {ident!r}")
    return ident


def extract_public_lines(stdout: str) -> list[str]:
    return [
        line.split(" build=")[0]
        for line in stdout.splitlines()
        if line.startswith(PUBLIC_PREFIXES)
    ]


def normalize_timing_free(text: str) -> list[str]:
    """Mask source build digest and timing figures using differential.py rules."""
    out: list[str] = []
    for line in text.splitlines():
        line = re.sub(r" build=[0-9a-f]{64}", " build=<digest>", line)
        line = re.sub(r"build=[0-9a-f]{64}", "build=<digest>", line)
        line = re.sub(r"\b\d+\.\d{3} s\b", "<t> s", line)
        if (
            "seconds" in line
            or line.startswith("---- stage")
            or line.startswith("read:")
            or line.startswith("ok public inputs")
        ):
            line = re.sub(r"\b\d+\.\d{3}\b", "<t>", line)
        out.append(line)
    return out


def remove_stale_repo_binary(repo_root: Path) -> None:
    """Remove repo_root/bin/cp_verify before building; reject unsafe symlinks."""
    bin_dir = repo_root / "bin"
    if bin_dir.is_symlink():
        fail(f"refusing symlinked bin directory: {bin_dir}")
    if not bin_dir.exists():
        return
    if not bin_dir.is_dir():
        fail(f"unexpected non-directory bin path: {bin_dir}")

    existing = bin_dir / "cp_verify"
    if existing.is_symlink():
        repo_resolved = repo_root.resolve()
        target_resolved = existing.resolve(strict=False)
        try:
            target_resolved.relative_to(repo_resolved)
        except ValueError:
            fail(f"refusing symlink bin/cp_verify pointing outside repository: {existing}")
        try:
            existing.unlink()
        except OSError as exc:
            fail(f"cannot remove stale symlink {existing}: {exc}")
        return

    if existing.exists():
        if not existing.is_file():
            fail(f"unexpected non-file bin/cp_verify: {existing}")
        try:
            existing.unlink()
        except OSError as exc:
            fail(f"cannot remove stale binary {existing}: {exc}")


def stage_built_binary(
    built_binary: Path,
    stage_dir: Path,
    *,
    require_elf: bool,
) -> Path:
    """Verify built binary is a regular executable ELF and stage it read-only."""
    try:
        st = os.lstat(built_binary)
    except OSError as exc:
        fail(f"built verifier binary missing: {built_binary}: {exc}")
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        fail(f"built verifier binary is not a regular file: {built_binary}")
    if not os.access(built_binary, os.X_OK):
        fail(f"built verifier binary is not executable: {built_binary}")

    stage_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(stage_dir, 0o700)
    staged = stage_dir / "cp_verify"

    fd = _open_regular_nofollow(built_binary, "stage built binary")
    first_bytes = b""
    try:
        with os.fdopen(fd, "rb", closefd=True) as rfh, staged.open("wb") as wfh:
            while True:
                chunk = rfh.read(1 << 20)
                if not chunk:
                    break
                if len(first_bytes) < len(ELF_MAGIC):
                    need = len(ELF_MAGIC) - len(first_bytes)
                    first_bytes += chunk[:need]
                wfh.write(chunk)
    except OSError as exc:
        fail(f"failed to stage built verifier binary: {exc}")

    if require_elf and first_bytes != ELF_MAGIC:
        fail(
            f"built verifier binary is not an ELF executable "
            f"(magic={first_bytes!r}): {built_binary}"
        )

    os.chmod(staged, 0o500)
    os.chmod(stage_dir, 0o500)
    return staged


def build_cp_verify(
    repo_root: Path,
    snapshot: FrozenSnapshot,
    stage_root: Path,
    *,
    job_deadline: float,
    require_elf: bool,
) -> tuple[Path, float, str]:
    remove_stale_repo_binary(repo_root)
    expected_digest = compute_source_digest(repo_root)

    with private_tempdir("fp-build-") as build_root:
        build_verifier_dir = build_root / "verifier"
        build_verifier_dir.mkdir(mode=0o700)
        private_build_sh = build_verifier_dir / "build.sh"
        shutil.copyfile(snapshot.build_sh, private_build_sh)
        os.chmod(private_build_sh, 0o500)

        os.symlink((repo_root / "verifier" / "src").resolve(), build_verifier_dir / "src")
        os.symlink((repo_root / "prover").resolve(), build_root / "prover")
        os.symlink((repo_root / "blocks").resolve(), build_root / "blocks")

        build_out_dir = build_root / "out"
        build_out_dir.mkdir(mode=0o700)

        build_cwd = build_root / "cwd"
        build_cwd.mkdir(mode=0o700)

        res = run_bounded_command(
            ["/bin/bash", str(private_build_sh), "-", str(build_out_dir)],
            cwd=build_cwd,
            timeout_s=BUILD_TIMEOUT_S,
            job_deadline=job_deadline,
            stdout_cap=BUILD_STDOUT_MAX_BYTES,
            stderr_cap=STDERR_MAX_BYTES,
            context="verifier/build.sh",
        )

        if res.returncode != 0:
            tail = (res.stderr or res.stdout or "").strip()[-1200:]
            fail(f"verifier/build.sh exited with code {res.returncode}: {tail}")

        stdout_lines = res.stdout.splitlines()
        if not any(line.startswith("THE VERIFIER IS BUILT:") for line in stdout_lines):
            fail("verifier/build.sh did not report THE VERIFIER IS BUILT:")

        digest_matches: list[str] = []
        for line in stdout_lines:
            match = BUILD_DIGEST_LINE_RE.fullmatch(line.strip())
            if match is not None:
                digest_matches.append(match.group(1))
        if len(digest_matches) != 1:
            fail(
                f"verifier/build.sh expected exactly one build=<hex> line, "
                f"got {len(digest_matches)}"
            )
        if digest_matches[0] != expected_digest:
            fail(
                f"verifier/build.sh build digest mismatch: "
                f"expected {expected_digest}, got {digest_matches[0]}"
            )

        post_digest = compute_source_digest(repo_root)
        if post_digest != expected_digest:
            fail(
                f"source files mutated during build: "
                f"before={expected_digest}, after={post_digest}"
            )

        staged_binary = stage_built_binary(
            build_out_dir / "cp_verify",
            stage_root / "staged-bin",
            require_elf=require_elf,
        )
        return staged_binary, res.wall_s, expected_digest


def build_verify_cmd(
    binary: Path,
    example_dir: Path,
    commitment_id: str,
    *,
    policy: str | None = None,
    threads: int = 1,
    quiet: bool = False,
) -> list[str]:
    cmd = [
        str(binary),
        str(example_dir / "config"),
        str(example_dir / "ivk"),
        str(example_dir / "example.req"),
        str(example_dir / "example.y"),
        str(example_dir / "example.proof"),
        "-id",
        commitment_id,
    ]
    if policy is not None:
        cmd.extend(["-policy", policy])
    cmd.extend(["-j", str(threads)])
    if quiet:
        cmd.append("-q")
    return cmd


def parse_result_v1_line(line: str, *, context: str) -> dict[str, str]:
    parts = line.split()
    if len(parts) < 2 or parts[0] != "result-v1":
        fail(f"{context}: malformed result-v1 line: {line!r}")
    parsed: dict[str, str] = {}
    for token in parts[1:]:
        key, sep, value = token.partition("=")
        if sep != "=" or not key or not value:
            fail(f"{context}: malformed result-v1 token {token!r}: {line!r}")
        if not RESULT_KEY_RE.fullmatch(key):
            fail(f"{context}: invalid result-v1 key {key!r}: {line!r}")
        if key in parsed:
            fail(f"{context}: duplicate result-v1 key {key!r}: {line!r}")
        parsed[key] = value
    return parsed


def check_result_v1(
    stdout: str,
    *,
    expected_claim: str,
    expected_id: str,
    expected_build_digest: str,
    context: str,
) -> None:
    lines = [line for line in stdout.splitlines() if line.startswith("result-v1 ")]
    if len(lines) != 1:
        fail(f"{context}: expected exactly one result-v1 line, got {len(lines)}")
    fields = parse_result_v1_line(lines[0], context=context)
    required = {
        "status": "0",
        "claim": expected_claim,
        "id": expected_id,
        "build": expected_build_digest,
    }
    for key, expected_val in required.items():
        actual_val = fields.get(key)
        if actual_val != expected_val:
            fail(
                f"{context}: result-v1 {key} mismatch: "
                f"expected {expected_val!r}, got {actual_val!r} ({lines[0]})"
            )


def get_allowed_cpus() -> list[int]:
    try:
        return sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return []


def verify_stored_proofs(
    snapshot: FrozenSnapshot,
    binary: Path,
    *,
    expected_build_digest: str,
    job_deadline: float,
) -> int:
    allowed = get_allowed_cpus()
    full_threads = max(1, min(4, len(allowed) or 1))
    verified = 0
    for case in STORED_PROOFS:
        example_dir = snapshot.root / case.rel_dir
        for rel_file in REQUIRED_EXAMPLE_FILES:
            if not (example_dir / rel_file).is_file():
                fail(f"stored proof {case.rel_dir} missing required file {rel_file}")
        commitment_id = read_commitment_id(example_dir)
        threads = full_threads if case.full_size else 1
        timeout_s = VERIFY_FULL_TIMEOUT_S if case.full_size else VERIFY_SMALL_TIMEOUT_S
        cmd = build_verify_cmd(
            binary,
            example_dir,
            commitment_id,
            policy=case.policy,
            threads=threads,
            quiet=True,
        )
        with private_tempdir("fp-stored-cwd-") as empty_cwd:
            res = run_bounded_command(
                cmd,
                cwd=empty_cwd,
                timeout_s=timeout_s,
                job_deadline=job_deadline,
                stdout_cap=VERIFY_STDOUT_MAX_BYTES,
                stderr_cap=STDERR_MAX_BYTES,
                context=f"stored proof {case.rel_dir}",
            )
        lines = res.stdout.splitlines()
        last = lines[-1] if lines else ""
        if res.returncode != 0:
            detail = (res.stderr or res.stdout or "").strip()[-600:]
            fail(f"stored proof {case.rel_dir} exited {res.returncode}: {detail}")
        if res.stderr != "":
            fail(f"stored proof {case.rel_dir} emitted stderr: {res.stderr[:400]!r}")
        if last != case.expected_last:
            fail(
                f"stored proof {case.rel_dir}: expected verdict {case.expected_last!r}, "
                f"got {last!r}"
            )
        check_result_v1(
            res.stdout,
            expected_claim=case.expected_claim,
            expected_id=commitment_id,
            expected_build_digest=expected_build_digest,
            context=f"stored proof {case.rel_dir}",
        )
        verified += 1
    return verified


def load_differential_stock_rows(ref_dir: Path) -> dict[str, dict[str, object]]:
    results_json_path = ref_dir / "results.json"
    try:
        raw_data = json.loads(results_json_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        fail(f"invalid differential results.json at {results_json_path}: {exc}")
    if not isinstance(raw_data, dict) or not isinstance(raw_data.get("rows"), list):
        fail(f"malformed differential results.json schema at {results_json_path}")

    ref_rows: dict[str, dict[str, object]] = {}
    for row in raw_data["rows"]:
        if not isinstance(row, dict):
            fail("malformed row entry in differential results.json")
        case_name = row.get("case")
        results = row.get("results")
        if not isinstance(case_name, str) or not isinstance(results, list):
            fail(f"malformed case row in differential results.json: {case_name!r}")
        if case_name in ref_rows:
            fail(f"duplicate case {case_name!r} in differential results.json")
        stock_entries = [
            entry
            for entry in results
            if isinstance(entry, dict) and entry.get("arm") == "stock"
        ]
        if len(stock_entries) != 1:
            fail(
                f"differential results.json case {case_name!r}: expected exactly one "
                f"arm=='stock' entry, got {len(stock_entries)}"
            )
        stock = stock_entries[0]
        if (
            not isinstance(stock.get("exit"), int)
            or isinstance(stock.get("exit"), bool)
            or not isinstance(stock.get("last"), str)
            or not isinstance(stock.get("public"), list)
            or not all(isinstance(x, str) for x in stock["public"])
        ):
            fail(f"differential results.json case {case_name!r}: malformed stock fields")
        ref_rows[case_name] = stock
    return ref_rows


def run_differential_checks(
    snapshot: FrozenSnapshot,
    binary: Path,
    *,
    expected_build_digest: str,
    job_deadline: float,
) -> int:
    ref_rows = load_differential_stock_rows(snapshot.ref_dir)
    source_dir = snapshot.examples_dir / "accepted-proof"
    identical = 0

    for name, rel_path, action in DIFFERENTIAL_CASES:
        ref_entry = ref_rows.get(name)
        ref_stdout_path = snapshot.ref_dir / f"{name}-stock.stdout"
        if ref_entry is None or not ref_stdout_path.is_file():
            fail(f"differential reference missing case {name!r} in {snapshot.ref_dir}")
        try:
            ref_stdout = ref_stdout_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            fail(f"cannot read differential reference stdout {ref_stdout_path}: {exc}")

        with private_tempdir("fp-work-") as td:
            case_dir = td / secrets.token_hex(12)
            shutil.copytree(source_dir, case_dir)
            _chmod_tree_writable(case_dir)
            if rel_path is not None:
                target = case_dir / rel_path
                data = bytearray(target.read_bytes())
                if action == "flip":
                    data[len(data) // 2] ^= 1
                elif action == "truncate":
                    data = data[:-1]
                elif action == "policy":
                    data += b"\nunknown_research_test 1\n"
                else:
                    fail(f"unknown differential action: {action!r}")
                target.write_bytes(bytes(data))
            ident = read_commitment_id(case_dir)
            if name == "wrong-id":
                ident = ("0" if ident[0] != "0" else "1") + ident[1:]

            empty_cwd = td / "cwd"
            empty_cwd.mkdir(mode=0o700)
            cmd = build_verify_cmd(binary, case_dir, ident, threads=1, quiet=False)
            res = run_bounded_command(
                cmd,
                cwd=empty_cwd,
                timeout_s=VERIFY_SMALL_TIMEOUT_S,
                job_deadline=job_deadline,
                stdout_cap=VERIFY_STDOUT_MAX_BYTES,
                stderr_cap=STDERR_MAX_BYTES,
                context=f"differential case {name!r}",
            )

        lines = res.stdout.splitlines()
        last = lines[-1] if lines else ""
        expected_exit = ref_entry["exit"]
        if res.returncode != expected_exit:
            fail(
                f"differential case {name!r}: expected exit {expected_exit}, "
                f"got {res.returncode} (last={last!r})"
            )
        if res.stderr != "":
            fail(f"differential case {name!r}: unexpected stderr {res.stderr[:400]!r}")
        if name == "honest":
            if last != "YES":
                fail(f"differential case {name!r}: expected YES, got {last!r}")
            check_result_v1(
                res.stdout,
                expected_claim="exact-match",
                expected_id=ident,
                expected_build_digest=expected_build_digest,
                context=f"differential case {name!r}",
            )
        else:
            if not last.startswith("NO:"):
                fail(f"differential case {name!r}: expected NO: verdict, got {last!r}")
        if last != ref_entry["last"]:
            fail(
                f"differential case {name!r}: expected last line {ref_entry['last']!r}, "
                f"got {last!r}"
            )
        public_lines = extract_public_lines(res.stdout)
        if public_lines != ref_entry["public"]:
            fail(f"differential case {name!r}: public output lines differ from frozen reference")
        got_norm = normalize_timing_free(res.stdout)
        ref_norm = normalize_timing_free(ref_stdout)
        if got_norm != ref_norm:
            fail(
                f"differential case {name!r}: timing-free normalized stdout differs "
                f"from frozen reference"
            )
        identical += 1

    if identical != EXPECTED_DIFFERENTIAL_CASES:
        fail(
            f"expected {EXPECTED_DIFFERENTIAL_CASES} identical differential cases, "
            f"got {identical}"
        )
    return identical


def run_altered_proofs_check(
    snapshot: FrozenSnapshot,
    binary: Path,
    *,
    job_deadline: float,
) -> int:
    with private_tempdir("fp-altered-") as td:
        work_dir = td / "exact"
        empty_cwd = td / "cwd"
        empty_cwd.mkdir(mode=0o700)
        cmd = [
            sys.executable,
            "-I",
            "-B",
            str(snapshot.try_altered_py),
            str(binary),
            str(work_dir),
            str(snapshot.altered_tsv),
            "--example",
            "accepted-proof",
        ]
        res = run_bounded_command(
            cmd,
            cwd=empty_cwd,
            timeout_s=ALTERED_TIMEOUT_S,
            job_deadline=job_deadline,
            stdout_cap=ALTERED_STDOUT_MAX_BYTES,
            stderr_cap=STDERR_MAX_BYTES,
            context="try_altered_copies.py",
        )

    lines = [line.strip() for line in res.stdout.splitlines() if line.strip()]
    last = lines[-1] if lines else ""
    if res.returncode != 0:
        detail = (res.stderr or res.stdout or "").strip()[-800:]
        fail(f"try_altered_copies.py exited {res.returncode}: {detail}")
    if res.stderr != "":
        fail(f"try_altered_copies.py emitted stderr: {res.stderr[:400]!r}")
    match = ALTERED_SUMMARY_RE.fullmatch(last)
    if match is None:
        fail(f"try_altered_copies.py unexpected summary line: {last!r}")
    rejected = int(match.group(1))
    if rejected != EXPECTED_ALTERED_REJECTED:
        fail(f"expected {EXPECTED_ALTERED_REJECTED} altered proofs rejected, got {rejected}")
    return rejected


def select_pinned_prefix(*, job_deadline: float) -> tuple[list[str], int]:
    allow_unpinned = parse_env_flag("FLASHPROVE_ALLOW_UNPINNED")
    cpus = get_allowed_cpus()
    taskset = shutil.which("taskset", path=SANDBOX_PATH)

    if not cpus:
        if allow_unpinned:
            return [], 0
        fail(
            "CPU affinity discovery (os.sched_getaffinity) returned no allowed CPUs; "
            "set FLASHPROVE_ALLOW_UNPINNED=1 to opt out of single-CPU pinning"
        )
    if not taskset:
        if allow_unpinned:
            return [], 0
        fail(
            f"taskset not found in {SANDBOX_PATH} (allowed CPUs: {cpus}); "
            "set FLASHPROVE_ALLOW_UNPINNED=1 to opt out of single-CPU pinning"
        )

    target_cpu = cpus[-1]
    true_bin = shutil.which("true", path=SANDBOX_PATH) or "/bin/true"
    with private_tempdir("fp-pinprobe-") as probe_cwd:
        try:
            probe = run_bounded_command(
                [taskset, "-c", str(target_cpu), true_bin],
                cwd=probe_cwd,
                timeout_s=TASKSET_PROBE_TIMEOUT_S,
                job_deadline=job_deadline,
                stdout_cap=4096,
                stderr_cap=4096,
                context=f"taskset probe CPU {target_cpu}",
            )
            usable = probe.returncode == 0
            detail = (probe.stderr or probe.stdout or "").strip()[:300]
        except VerifierCheckError as exc:
            usable = False
            detail = str(exc)

    if not usable:
        if allow_unpinned:
            return [], 0
        fail(
            f"taskset pinning to CPU {target_cpu} (allowed CPUs: {cpus}) is unusable: "
            f"{detail}; set FLASHPROVE_ALLOW_UNPINNED=1 to opt out"
        )
    return [taskset, "-c", str(target_cpu)], 1


def _make_tree_readonly(root: Path) -> None:
    """Set files to 0444 and directories to 0500 (bottom-up)."""
    for dirpath, _, filenames in os.walk(root, topdown=False, followlinks=False):
        dp = Path(dirpath)
        for name in filenames:
            os.chmod(dp / name, 0o444)
        os.chmod(dp, 0o500)


def measure_single_thread(
    snapshot: FrozenSnapshot,
    binary: Path,
    *,
    reps: int,
    warmup: int,
    expected_build_digest: str,
    job_deadline: float,
) -> tuple[list[float], list[float], int, int]:
    prefix, pinned_flag = select_pinned_prefix(job_deadline=job_deadline)

    if snapshot.heldout_dir is not None:
        heldout_used = 1
        source_dir = snapshot.heldout_dir
        assert snapshot.heldout_id is not None
        commitment_id = snapshot.heldout_id
        ref_stdout = snapshot.heldout_ref_stdout
    else:
        heldout_used = 0
        source_dir = snapshot.examples_dir / "accepted-proof"
        commitment_id = read_commitment_id(source_dir)
        honest_ref_path = snapshot.ref_dir / "honest-stock.stdout"
        try:
            ref_stdout = honest_ref_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            fail(f"cannot read honest-stock.stdout reference: {exc}")

    ref_norm = normalize_timing_free(ref_stdout) if ref_stdout is not None else None

    def run_once(label: str) -> tuple[float, float]:
        with private_tempdir("fp-work-") as td:
            rep_proof_dir = td / secrets.token_hex(12)
            shutil.copytree(source_dir, rep_proof_dir)
            _make_tree_readonly(rep_proof_dir)

            empty_cwd = td / "cwd"
            empty_cwd.mkdir(mode=0o700)
            os.chmod(empty_cwd, 0o500)

            cmd = prefix + build_verify_cmd(
                binary,
                rep_proof_dir,
                commitment_id,
                threads=1,
                quiet=False,
            )
            res = run_bounded_command(
                cmd,
                cwd=empty_cwd,
                timeout_s=VERIFY_SMALL_TIMEOUT_S,
                job_deadline=job_deadline,
                stdout_cap=VERIFY_STDOUT_MAX_BYTES,
                stderr_cap=STDERR_MAX_BYTES,
                context=f"benchmark {label}",
                measure_cpu=True,
            )

        lines = res.stdout.splitlines()
        last = lines[-1] if lines else ""
        if res.returncode != 0 or last != "YES" or res.stderr != "":
            fail(
                f"benchmark {label} invalid result: rc={res.returncode}, "
                f"last={last!r}, stderr={res.stderr[:300]!r}"
            )
        check_result_v1(
            res.stdout,
            expected_claim="exact-match",
            expected_id=commitment_id,
            expected_build_digest=expected_build_digest,
            context=f"benchmark {label}",
        )
        if ref_norm is not None:
            got_norm = normalize_timing_free(res.stdout)
            if got_norm != ref_norm:
                fail(
                    f"benchmark {label}: timing-free normalized stdout differs "
                    f"from reference transcript"
                )
        if not math.isfinite(res.wall_s) or res.wall_s <= 0.0:
            fail(f"benchmark {label} produced non-positive wall time: {res.wall_s!r}")
        if not math.isfinite(res.cpu_s) or res.cpu_s < 0.0:
            fail(f"benchmark {label} produced invalid CPU time: {res.cpu_s!r}")
        if res.wall_s >= CPU_RATIO_MIN_WALL_S:
            ratio = res.cpu_s / res.wall_s
            if ratio > MAX_CPU_WALL_RATIO:
                fail(
                    f"benchmark {label} exceeded single-thread CPU/wall ratio: "
                    f"cpu={res.cpu_s:.4f}s wall={res.wall_s:.4f}s ratio={ratio:.2f} "
                    f"(max {MAX_CPU_WALL_RATIO:.2f})"
                )
        return res.wall_s, res.cpu_s

    for idx in range(warmup):
        run_once(f"warmup-{idx}")

    wall_samples: list[float] = []
    cpu_samples: list[float] = []
    for idx in range(reps):
        w_s, c_s = run_once(f"rep-{idx}")
        wall_samples.append(w_s)
        cpu_samples.append(c_s)

    return wall_samples, cpu_samples, pinned_flag, heldout_used


def run_all(
    repo_root: Path = REPO_ROOT,
    ref_dir: Path | None = None,
    *,
    _pinned_hashes: dict[str, str] | None = None,
    _require_elf: bool = True,
) -> dict[str, int | float]:
    reps = parse_env_int(
        "FLASHPROVE_BENCH_REPS", DEFAULT_BENCH_REPS, MIN_BENCH_REPS, MAX_BENCH_REPS
    )
    warmup = parse_env_int(
        "FLASHPROVE_BENCH_WARMUP", DEFAULT_BENCH_WARMUP, MIN_BENCH_WARMUP, MAX_BENCH_WARMUP
    )
    total_timeout_s = parse_env_int(
        "FLASHPROVE_TOTAL_TIMEOUT_S",
        DEFAULT_TOTAL_TIMEOUT_S,
        MIN_TOTAL_TIMEOUT_S,
        MAX_TOTAL_TIMEOUT_S,
    )
    job_deadline = time.monotonic() + float(total_timeout_s)

    resolved_ref = (
        ref_dir
        if ref_dir is not None
        else (DIFFERENTIAL_REF_DIR if repo_root == REPO_ROOT else repo_root / DIFFERENTIAL_REF_REL)
    )
    active_pins = PINNED_FROZEN_SHA256 if _pinned_hashes is None else _pinned_hashes

    with private_tempdir("fp-oracle-") as oracle_root:
        snapshot_dir = oracle_root / "snapshot"
        snapshot_dir.mkdir(mode=0o700)
        stage_dir = oracle_root / "stage"
        stage_dir.mkdir(mode=0o700)

        snapshot = snapshot_frozen_inputs(
            repo_root,
            resolved_ref,
            snapshot_dir,
            pinned_hashes=active_pins,
        )

        staged_binary, build_wall_s, build_digest = build_cp_verify(
            repo_root,
            snapshot,
            stage_dir,
            job_deadline=job_deadline,
            require_elf=_require_elf,
        )
        stored_proofs_verified = verify_stored_proofs(
            snapshot,
            staged_binary,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )
        differential_identical = run_differential_checks(
            snapshot,
            staged_binary,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )
        altered_rejected = run_altered_proofs_check(
            snapshot,
            staged_binary,
            job_deadline=job_deadline,
        )
        wall_samples, cpu_samples, pinned_flag, heldout_used = measure_single_thread(
            snapshot,
            staged_binary,
            reps=reps,
            warmup=warmup,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )

        verify_tripwire(snapshot)

    median_wall_s = statistics.median(wall_samples)
    median_cpu_s = statistics.median(cpu_samples)
    return {
        "verify_wall_s": round(median_wall_s, 6),
        "verify_cpu_s": round(median_cpu_s, 6),
        "altered_rejected": altered_rejected,
        "differential_identical": differential_identical,
        "stored_proofs_verified": stored_proofs_verified,
        "bench_reps": reps,
        "verify_wall_min_s": round(min(wall_samples), 6),
        "verify_wall_max_s": round(max(wall_samples), 6),
        "build_wall_s": round(build_wall_s, 3),
        "pinned": pinned_flag,
        "heldout_used": heldout_used,
    }


def main() -> int:
    try:
        payload = run_all()
    except VerifierCheckError as exc:
        sys.stderr.write(f"verify_cpu_hotpath: FAIL: {exc}\n")
        return 1
    except Exception as exc:
        sys.stderr.write(f"verify_cpu_hotpath: FAIL: unexpected {type(exc).__name__}: {exc}\n")
        return 1
    sys.stdout.write(json.dumps(payload, separators=(", ", ": ")) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
