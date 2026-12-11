#!/usr/bin/env python3
# Copyright 2026 FlashProve contributors
# SPDX-License-Identifier: Apache-2.0
"""Frozen CPU verifier hot-path benchmark and correctness gate.

Builds cp_verify via the pinned verifier/build.sh into a private output
directory (without modifying the repository checkout), verifies every stored
proof in examples/, checks timing-free normalized output identical on the 9
differential cases against the frozen reference outputs in
research/performance/real/results/differential-final/, executes the pinned
altered-proof suite (examples/rejected-proofs/altered_copies.tsv) directly
through the oracle's own bounded streaming runner and strict result-v1
validator (requiring all 10 altered proofs to be rejected), and measures median
single-thread verification wall and CPU time (-j 1).

Prints exactly one flat numeric JSON line to stdout on success. Any failed
check writes a strictly single-line FAIL diagnostic to stderr and exits nonzero
immediately with empty stdout.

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
                                 directory (single proof) or multi-proof pool
                                 directory (case subdirectories, at least
                                 warmup + reps distinct cases) to time instead
                                 of examples/accepted-proof (emits
                                 "heldout_used": 1 and "heldout_pool_size").
                                 Held-out mode always requires trusted
                                 reference stdout and fails closed before
                                 candidate execution if missing or invalid.
  FLASHPROVE_HELDOUT_REF_STDOUT  Trusted reference stdout file (required in
                                 single held-out proof mode) or directory of
                                 <case>.stdout / <case>/ref.stdout files
                                 (optional in pool mode when each case dir
                                 contains ref.stdout).
  FLASHPROVE_HELDOUT_PROOF_ID    Optional 64-hex expected commitment ID for
                                 single held-out proof mode.

Threat model and isolation boundaries:
  Enforced in-script:
    - Pre-execution regular-file (O_NOFOLLOW | O_NONBLOCK) and SHA-256
      verification against embedded pinned digests for verifier/build.sh,
      results.json, all 9 *-stock.stdout references, try_altered_copies.py,
      altered_copies.tsv, all 4 examples/*/SHA256SUMS manifests, and every
      file listed in them.
    - All trusted reference data (results.json stock rows, all 9 reference
      stdouts, altered_copies.tsv, held-out reference stdouts, and expected
      digests) are loaded into memory before any candidate code runs and never
      re-read from disk. Snapshot files and the staged binary are re-hashed
      immediately before use and in the final post-run tripwire (covering both
      in-tree frozen files, snapshot files, and the staged binary).
    - Build provenance: the checkout tree is left untouched (stale in-repo
      bin/cp_verify is never removed or executed so read-only checkouts work);
      pinned build.sh runs into a private output dir; the output is verified
      as a regular executable ELF binary and staged read-only; the
      Python-recomputed build.sh recipe source digest is matched against both
      build.sh build=<hex> and every accepting cp_verify result-v1 build=<hex>;
      all regular files under verifier/, prover/, and blocks/ are hashed before
      and after the build to catch untracked header/include mutations.
    - Process containment and accounting: on Linux, both the caller process
      and each dedicated per-run supervisor child process (python3 -I -B)
      enable PR_SET_DUMPABLE(0) to block same-UID ptrace and
      /proc/<pid>/fd|mem access, and each supervisor executes from a fresh
      per-run kernel-sealed memfd (/proc/self/fd/<n>) populated from this
      script's own bytes snapshotted once at module load time (preventing
      same-UID on-disk script tampering between runs). Each supervisor run
      also authenticates its result frame with a per-run 256-bit secret nonce
      verified via constant-time comparison. Inside the supervisor,
      PR_SET_CHILD_SUBREAPER is enabled on the supervisor itself (never on
      the caller process), /proc PID namespace binding (readlink /proc/self
      == pid) and /proc/self/mountinfo (failing closed on restricted hidepid
      mounts) are verified, only the single candidate is launched with
      start_new_session, exact candidate exit time is timestamped via
      non-blocking Linux pidfd readiness before post-exit /proc verification
      (so post-exit procfs scans are never charged to verify_wall_s), the
      candidate PID is verified visible under the supervisor in /proc while
      still an unreaped zombie, non-blocking supervisor request delivery and
      result reads are bounded under the caller's absolute monotonic command
      and whole-job deadlines (with exec_deadline enforced before candidate
      launch and throughout execution, and shutdown grace reserved strictly
      for cleanup/reaping and result delivery), bounded per-stream
      stdout/stderr capture and timeouts are enforced, -pgid and all /proc
      descendants are killed, and BOTH a clean /proc descendant scan AND
      kernel ECHILD from waitpid(-1, WNOHANG) inside the dedicated supervisor
      are required before declaring containment clean.
      The caller waits only on the single supervisor PID and never signals
      or reaps unrelated caller children. RUSAGE_CHILDREN is sampled inside
      the dedicated supervisor after reaping all descendants, and any
      lingering, unwaitable, or escaped descendant fails closed.
    - Altered-proof suite runs directly inside this script via the same bounded
      per-stream runner, strict result-v1 validator (enforcing expected build=
      digest and rejecting duplicate keys on accepting calls), and subreaper
      cleanup.
    - Whole-job deadline is checked across snapshotting, source hashing,
      pre/post checks, cleanup, and subprocess execution, with non-blocking
      regular-file opens (O_NONBLOCK) so hostile FIFOs cannot stall open().
    - Single-thread checks: taskset pinning to the last allowed CPU (fail
      closed unless FLASHPROVE_ALLOW_UNPINNED=1), child CPU time via
      resource.getrusage(RUSAGE_CHILDREN), and cpu/wall <= 1.15 check
      (exempting sub-50ms synthetic runs via CPU_RATIO_MIN_WALL_S = 0.05; the
      real FlashProve workload takes ~2.3-2.6s). Affinity and CPU/wall ratio
      are not proof of thread count.
    - Timing hygiene: each warmup/timed rep runs on a fresh randomized
      read-only copy with fresh empty cwd/HOME/TMPDIR, strict result-v1
      parsing, and timing-free normalized stdout comparison. Multi-proof
      held-out pools use a distinct proof and distinct reference per warmup
      and timed rep; single-proof runs also apply a conservative cold-vs-median
      wall-time canary (> 3.0x when cold >= 0.25s).

  Requires outer Firecracker / Witness harness isolation:
    - Separate unprivileged UID (plus read-only mounts for the repository,
      snapshot, and staged binary) for candidate processes: 0700/0500 modes do
      not prevent a same-UID candidate from chmod-ing or reading private
      snapshot files, opening /proc/<ppid>/fd/1, or inspecting parent memory.
    - No writable state persisting across candidate invocations (fresh mount
      namespace with ephemeral /tmp, /var/tmp, and /dev/shm torn down between
      calls, and a read-only repo) when timing a single proof, OR a private
      multi-proof held-out pool with distinct proofs per rep injected via
      FLASHPROVE_HELDOUT_PROOF_DIR. Without this, cross-rep content-keyed
      memoization cannot be ruled out solely in-script.
    - Kernel cgroup cpuset or 1-vCPU VM quota for hard thread/CPU enforcement
      (taskset affinity and CPU/wall ratio are not proof of thread count).
    - Outer supervisor (Witness / Firecracker) hard wall-clock kill deadline
      and full PID-namespace / VM detached process-tree teardown. Note on
      failure boundary: because each per-run supervisor and its candidate run
      in separate sessions (start_new_session=True), an unexpected supervisor
      crash or caller watchdog kill of the supervisor process group cannot
      guarantee termination of the candidate's session/process group. Any
      unexpected supervisor crash or watchdog kill fails closed and requires
      outer VM/namespace teardown before reusing the environment.
"""

from __future__ import annotations

from contextlib import contextmanager
import ctypes
import errno
import fcntl
import hashlib
import hmac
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
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterator, NamedTuple, NoReturn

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

BUILD_TIMEOUT_S = 600
VERIFY_SMALL_TIMEOUT_S = 180
VERIFY_FULL_TIMEOUT_S = 300
ALTERED_CASE_TIMEOUT_S = 180
TASKSET_PROBE_TIMEOUT_S = 10
KILL_REAP_TIMEOUT_S = 5.0
SUPERVISOR_SHUTDOWN_GRACE_S = KILL_REAP_TIMEOUT_S + 2.0

BUILD_STDOUT_MAX_BYTES = 16 * 1024 * 1024
VERIFY_STDOUT_MAX_BYTES = 8 * 1024 * 1024
STDERR_MAX_BYTES = 2 * 1024 * 1024
MAX_ENV_INT_LEN = 10
MAX_REGULAR_FILE_BYTES = 256 * 1024 * 1024
MAX_SOURCE_TREE_FILES = 20000
MAX_SOURCE_TREE_ENTRIES = 40000
MAX_SOURCE_TREE_DEPTH = 64
MAX_SOURCE_TREE_TOTAL_BYTES = 512 * 1024 * 1024
MAX_HELDOUT_POOL_CASES = MAX_BENCH_REPS + MAX_BENCH_WARMUP + 200
MAX_HELDOUT_POOL_ENTRIES = MAX_HELDOUT_POOL_CASES
MAX_CLEANUP_ENTRIES = 200000
MAX_CLEANUP_DEPTH = 256
PROC_MOUNTINFO_MAX_BYTES = 4 * 1024 * 1024
SUPERVISOR_REQ_MAX_BYTES = 1024 * 1024
SUPERVISOR_META_MAX_BYTES = 64 * 1024
SUPERVISOR_STDERR_MAX_BYTES = 64 * 1024

# Single-thread CPU/wall check. Sub-50ms runs are exempt because synthetic
# unit-test stubs finish in ~20-40ms where startup jitter dominates, whereas
# the real FlashProve accepted-proof workload takes ~2.3-2.6s. Note: affinity
# and CPU/wall ratio are not proof of thread count; a hard cpuset / 1-vCPU VM
# belongs in the outer Witness harness.
MAX_CPU_WALL_RATIO = 1.15
CPU_RATIO_MIN_WALL_S = 0.05

# Cold-vs-median memoization canary for single-proof repeated timing runs.
# Conservative 3.0x bound above a 0.25s floor catches cross-rep cache cheats
# (e.g. 1.0s cold miss vs 0.04s cached hit = 25x) without false-positiving on
# honest runs (~1.0x) or fast synthetic stubs (< 0.25s).
COLD_MEDIAN_MIN_WALL_S = 0.25
MAX_COLD_MEDIAN_RATIO = 3.0

PR_SET_DUMPABLE = 4
PR_SET_CHILD_SUBREAPER = 36
PR_GET_CHILD_SUBREAPER = 37
_SUBREAPER_ENABLED = False
_DUMPABLE_DISABLED_PID: int | None = None

SANDBOX_PATH = "/usr/bin:/bin"
ELF_MAGIC = b"\x7fELF"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
BUILD_DIGEST_LINE_RE = re.compile(r"^build=([0-9a-f]{64})(?:\s+dw=[0-9]+)?$")
RESULT_KEY_RE = re.compile(r"^[A-Za-z0-9_-]+$")
SHA256SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")
FIELD_PLAN_LINE_RE = re.compile(r"^field: proof at ([0-9]+) [0-9]+ [a-z]+: (.*)$")
FIELD_SPEC_RE = re.compile(r"^(.*?)(?: #([0-9]+))?$")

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


class HeldoutCase(NamedTuple):
    name: str
    snap_dir: Path
    commitment_id: str
    ref_stdout: str
    rel_hashes: dict[str, str]
    content_key: str


class FrozenSnapshot(NamedTuple):
    root: Path
    build_sh: Path
    build_sh_sha256: str
    ref_dir: Path
    try_altered_py: Path
    altered_tsv: Path
    altered_tsv_text: str
    examples_dir: Path
    differential_stock_rows: dict[str, dict[str, object]]
    differential_ref_stdouts: dict[str, str]
    stored_proof_ids: dict[str, str]
    stored_proof_file_hashes: dict[str, dict[str, str]]
    heldout_cases: tuple[HeldoutCase, ...]
    heldout_is_pool: bool
    in_tree_tripwire_files: dict[Path, str]
    snapshot_tripwire_files: dict[Path, str]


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

ALTERED_EXAMPLE_FILES: tuple[str, ...] = (
    "example.proof",
    "example.req",
    "example.y",
    "ivk/key.bin",
    "ivk/leaf/0.bin",
    "config/policy.txt",
    "config/KL.bin",
    "config/layout.txt",
)


class VerifierCheckError(RuntimeError):
    """Raised when any build, correctness, differential, or timing check fails."""


def fail(message: str) -> NoReturn:
    raise VerifierCheckError(message)


def _format_single_line(text: str) -> str:
    """Collapse or escape line breaks so FAIL output is always strictly one line."""
    return (
        text.replace("\r\n", "\\n")
        .replace("\r", "\\r")
        .replace("\n", "\\n")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def _check_job_deadline(job_deadline: float | None, context: str) -> float:
    if job_deadline is None:
        return float("inf")
    remaining = job_deadline - time.monotonic()
    if remaining <= 0.0:
        fail(f"{context}: whole-job deadline exceeded")
    return remaining


def probe_child_subreaper_support() -> bool:
    """Verify Linux libc prctl supports PR_GET_CHILD_SUBREAPER without mutating caller."""
    if not sys.platform.startswith("linux"):
        return False
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        prctl = libc.prctl
        prctl.argtypes = [
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
        ]
        prctl.restype = ctypes.c_int
        flag = ctypes.c_int(0)
        rc = prctl(PR_GET_CHILD_SUBREAPER, ctypes.byref(flag), 0, 0, 0)
    except OSError as exc:
        fail(f"failed to load libc prctl for PR_GET_CHILD_SUBREAPER: {exc}")
    if rc != 0:
        err = ctypes.get_errno()
        fail(f"prctl(PR_GET_CHILD_SUBREAPER) failed: errno={err}")
    return True


def ensure_child_subreaper() -> bool:
    """Enable Linux PR_SET_CHILD_SUBREAPER so orphaned/setsid descendants reparent here."""
    global _SUBREAPER_ENABLED
    if _SUBREAPER_ENABLED:
        return True
    if not sys.platform.startswith("linux"):
        return False
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        prctl = libc.prctl
        prctl.argtypes = [
            ctypes.c_int,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
        ]
        prctl.restype = ctypes.c_int
        rc = prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0)
    except OSError as exc:
        fail(f"failed to load libc prctl for PR_SET_CHILD_SUBREAPER: {exc}")
    if rc != 0:
        err = ctypes.get_errno()
        fail(f"prctl(PR_SET_CHILD_SUBREAPER, 1) failed: errno={err}")
    _SUBREAPER_ENABLED = True
    return True


def _disable_process_dumpable() -> None:
    """Disable ptrace and same-UID /proc/<pid>/fd|mem access on Linux."""
    global _DUMPABLE_DISABLED_PID
    if not sys.platform.startswith("linux"):
        return
    my_pid = os.getpid()
    if _DUMPABLE_DISABLED_PID == my_pid:
        return
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        prctl = libc.prctl
        prctl.argtypes = [
            ctypes.c_int,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
        ]
        prctl.restype = ctypes.c_int
        rc = prctl(PR_SET_DUMPABLE, 0, 0, 0, 0)
    except OSError as exc:
        fail(f"failed to load libc prctl for PR_SET_DUMPABLE: {exc}")
    if rc != 0:
        err = ctypes.get_errno()
        fail(f"prctl(PR_SET_DUMPABLE, 0) failed: errno={err}")
    _DUMPABLE_DISABLED_PID = my_pid


def _reject_json_constant(token: str) -> NoReturn:
    raise ValueError(f"non-finite JSON constant: {token!r}")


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


def _open_owned_dir_nofollow(
    name: str | Path,
    *,
    dir_fd: int | None = None,
    my_uid: int,
) -> int | None:
    """Open an owned directory without following symlinks and chmod 0o700 via fd."""
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    open_flags = os.O_RDONLY | os.O_DIRECTORY | nofollow
    try:
        fd = os.open(name, open_flags, dir_fd=dir_fd)
    except PermissionError:
        o_path = getattr(os, "O_PATH", 0)
        if not o_path:
            return None
        try:
            pfd = os.open(name, o_path | os.O_DIRECTORY | nofollow, dir_fd=dir_fd)
        except OSError:
            return None
        try:
            pst = os.fstat(pfd)
            if not stat.S_ISDIR(pst.st_mode) or pst.st_uid != my_uid:
                return None
            os.chmod(f"/proc/self/fd/{pfd}", 0o700)
        except OSError:
            return None
        finally:
            try:
                os.close(pfd)
            except OSError:
                pass
        try:
            fd = os.open(name, open_flags, dir_fd=dir_fd)
        except OSError:
            return None
    except OSError:
        return None

    try:
        st = os.fstat(fd)
        if not stat.S_ISDIR(st.st_mode) or st.st_uid != my_uid:
            os.close(fd)
            return None
        if (stat.S_IMODE(st.st_mode) & 0o700) != 0o700:
            try:
                os.fchmod(fd, 0o700)
            except OSError:
                pass
        return fd
    except OSError:
        try:
            os.close(fd)
        except OSError:
            pass
        return None


def _remove_tree_bounded(
    root: Path,
    *,
    deadline: float | None = None,
    max_entries: int | None = None,
) -> bool:
    """Remove a private temp tree without chmodding non-dirs or following symlinks."""
    entry_limit = MAX_CLEANUP_ENTRIES if max_entries is None else max_entries
    try:
        root_st = os.lstat(root)
    except FileNotFoundError:
        return True
    except OSError:
        return False

    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        return False
    if deadline is not None and time.monotonic() >= deadline:
        return False

    my_uid = os.getuid()
    if root_st.st_uid != my_uid:
        return False

    root_fd = _open_owned_dir_nofollow(root, my_uid=my_uid)
    if root_fd is None:
        return False

    try:
        root_iter = os.scandir(root_fd)
    except OSError:
        try:
            os.close(root_fd)
        except OSError:
            pass
        return False

    stack: list[tuple[int, str | None, Any]] = [(root_fd, None, root_iter)]
    seen = 0
    completed = True
    try:
        while stack:
            if deadline is not None and time.monotonic() >= deadline:
                completed = False
                break
            dir_fd, name_in_parent, it = stack[-1]
            try:
                entry = next(it)
            except StopIteration:
                it.close()
                os.close(dir_fd)
                stack.pop()
                if name_in_parent is not None:
                    parent_fd = stack[-1][0]
                    try:
                        os.rmdir(name_in_parent, dir_fd=parent_fd)
                    except FileNotFoundError:
                        pass
                    except OSError:
                        completed = False
                else:
                    try:
                        os.rmdir(root)
                    except FileNotFoundError:
                        pass
                    except OSError:
                        completed = False
                continue
            except OSError:
                completed = False
                it.close()
                os.close(dir_fd)
                stack.pop()
                continue

            seen += 1
            if seen > entry_limit:
                completed = False
                break
            if deadline is not None and time.monotonic() >= deadline:
                completed = False
                break

            try:
                est = os.lstat(entry.name, dir_fd=dir_fd)
            except FileNotFoundError:
                continue
            except OSError:
                completed = False
                continue

            if stat.S_ISDIR(est.st_mode):
                if len(stack) >= MAX_CLEANUP_DEPTH:
                    completed = False
                    break
                child_fd = _open_owned_dir_nofollow(
                    entry.name, dir_fd=dir_fd, my_uid=my_uid
                )
                if child_fd is None:
                    completed = False
                    continue
                try:
                    child_iter = os.scandir(child_fd)
                except OSError:
                    try:
                        os.close(child_fd)
                    except OSError:
                        pass
                    completed = False
                    continue
                stack.append((child_fd, entry.name, child_iter))
            else:
                try:
                    os.unlink(entry.name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError:
                    completed = False
    finally:
        while stack:
            dir_fd, _, it = stack.pop()
            try:
                it.close()
            except OSError:
                pass
            try:
                os.close(dir_fd)
            except OSError:
                pass
    return completed


@contextmanager
def private_tempdir(prefix: str, *, job_deadline: float | None = None) -> Iterator[Path]:
    _check_job_deadline(job_deadline, f"create tempdir {prefix}")
    raw_dir = tempfile.mkdtemp(prefix=prefix)
    path = Path(raw_dir)
    exc_active = False
    try:
        os.chmod(path, 0o700)
        yield path
    except BaseException:
        exc_active = True
        raise
    finally:
        now = time.monotonic()
        if job_deadline is not None:
            if exc_active:
                cleanup_deadline = min(now + 1.0, max(now + 0.5, job_deadline))
            else:
                cleanup_deadline = min(now + 5.0, job_deadline)
        else:
            cleanup_deadline = now + 5.0
        cleaned = _remove_tree_bounded(path, deadline=cleanup_deadline)
        if not exc_active:
            _check_job_deadline(job_deadline, f"cleanup tempdir {prefix}")
            if not cleaned:
                fail(
                    f"cleanup tempdir {prefix}: incomplete cleanup of {path} "
                    f"(cleanup limit reached or unowned directory)"
                )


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
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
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


def _read_regular_file_bytes(
    path: Path,
    context: str,
    *,
    max_bytes: int = MAX_REGULAR_FILE_BYTES,
    expected_sha256: str | None = None,
    job_deadline: float | None = None,
) -> tuple[bytes, str]:
    _check_job_deadline(job_deadline, context)
    fd = _open_regular_nofollow(path, context)
    h = hashlib.sha256()
    buf = bytearray()
    try:
        with os.fdopen(fd, "rb", closefd=True) as fh:
            while True:
                _check_job_deadline(job_deadline, context)
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                if len(buf) + len(chunk) > max_bytes:
                    fail(f"{context}: file exceeds {max_bytes} byte cap: {path}")
                h.update(chunk)
                buf.extend(chunk)
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"{context}: error reading {path}: {exc}")
    digest = h.hexdigest()
    if expected_sha256 is not None and digest != expected_sha256:
        fail(
            f"{context}: SHA-256 mismatch for {path}: "
            f"expected {expected_sha256}, got {digest}"
        )
    return bytes(buf), digest


def _capture_self_script_bytes() -> tuple[bytes, str]:
    """Snapshot this script's bytes once at load time before any candidate runs.

    Skipped inside spawned --internal-supervisor subprocesses because they run
    from a kernel-sealed memfd (/proc/self/fd/<n>) and never spawn nested
    supervisors.
    """
    if (
        (len(sys.argv) >= 2 and sys.argv[1] == "--internal-supervisor")
        or str(__file__).startswith("/proc/self/fd/")
    ):
        return b"", ""
    script_path = Path(__file__).resolve()
    raw, digest = _read_regular_file_bytes(
        script_path,
        "snapshot verify_cpu_hotpath.py",
        max_bytes=MAX_REGULAR_FILE_BYTES,
    )
    if not raw:
        fail(f"snapshot verify_cpu_hotpath.py: empty script at {script_path}")
    return raw, digest


_SELF_SCRIPT_BYTES, _SELF_SCRIPT_SHA256 = _capture_self_script_bytes()


def hash_regular_file(
    path: Path,
    context: str,
    *,
    job_deadline: float | None = None,
) -> str:
    _check_job_deadline(job_deadline, context)
    fd = _open_regular_nofollow(path, context)
    h = hashlib.sha256()
    total = 0
    try:
        with os.fdopen(fd, "rb", closefd=True) as fh:
            while True:
                _check_job_deadline(job_deadline, context)
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                total += len(chunk)
                if total > MAX_REGULAR_FILE_BYTES:
                    fail(f"{context}: file exceeds {MAX_REGULAR_FILE_BYTES} byte cap: {path}")
                h.update(chunk)
    except VerifierCheckError:
        raise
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
    job_deadline: float | None = None,
    return_bytes: bool = False,
    max_bytes: int = MAX_REGULAR_FILE_BYTES,
) -> tuple[Path, str, bytes | None]:
    _check_job_deadline(job_deadline, context)
    src = _check_no_symlinks_under(src_base, Path(rel_path), context)
    fd = _open_regular_nofollow(src, context)
    dest_path.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    captured = bytearray() if return_bytes else None
    total = 0
    try:
        with os.fdopen(fd, "rb", closefd=True) as rfh, dest_path.open("wb") as wfh:
            while True:
                _check_job_deadline(job_deadline, context)
                chunk = rfh.read(1 << 20)
                if not chunk:
                    break
                total += len(chunk)
                if total > max_bytes:
                    fail(f"{context}: file exceeds {max_bytes} byte cap: {src}")
                h.update(chunk)
                if captured is not None:
                    captured.extend(chunk)
                wfh.write(chunk)
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"{context}: error snapshotting {src} -> {dest_path}: {exc}")
    digest = h.hexdigest()
    if expected_sha256 is not None and digest != expected_sha256:
        fail(
            f"{context}: SHA-256 mismatch for {src}: "
            f"expected {expected_sha256}, got {digest}"
        )
    os.chmod(dest_path, mode)
    return src, digest, (bytes(captured) if captured is not None else None)


def parse_sha256sums_manifest_text(text: str, manifest_label: str, context: str) -> dict[str, str]:
    entries: dict[str, str] = {}
    for line_no, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        match = SHA256SUMS_LINE_RE.fullmatch(line)
        if match is None:
            fail(f"{context}: malformed SHA256SUMS line {line_no} in {manifest_label}: {raw_line!r}")
        digest, rel = match.group(1), match.group(2)
        rel_p = Path(rel)
        if rel_p.is_absolute() or ".." in rel_p.parts or "\\" in rel:
            fail(f"{context}: unsafe entry path {rel!r} in {manifest_label}")
        if rel in entries:
            fail(f"{context}: duplicate entry {rel!r} in {manifest_label}")
        entries[rel] = digest
    missing_req = [req for req in REQUIRED_EXAMPLE_FILES if req not in entries]
    if missing_req:
        fail(f"{context}: SHA256SUMS missing required files {missing_req} in {manifest_label}")
    return entries


def parse_differential_stock_rows_bytes(
    raw_bytes: bytes,
    source_label: str,
) -> dict[str, dict[str, object]]:
    try:
        raw_data = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        fail(f"invalid differential results.json at {source_label}: {exc}")
    if not isinstance(raw_data, dict) or not isinstance(raw_data.get("rows"), list):
        fail(f"malformed differential results.json schema at {source_label}")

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
            or not all(isinstance(line, str) for line in stock["public"])
        ):
            fail(f"malformed stock entry in differential results.json for {case_name!r}")
        ref_rows[case_name] = stock
    return ref_rows


def _parse_commitment_id_bytes(raw: bytes, label: str) -> str:
    try:
        ident = raw.decode("utf-8").strip()
    except UnicodeDecodeError as exc:
        fail(f"non-UTF-8 commitment ID in {label}: {exc}")
    if not HEX64_RE.fullmatch(ident):
        fail(f"malformed commitment ID in {label}: {ident!r}")
    return ident


def _validate_heldout_ref_stdout(
    text: str,
    *,
    expected_id: str,
    context: str,
) -> None:
    """Validate accepting held-out reference transcript shape before candidate execution."""
    lines = text.splitlines()
    if not lines or lines[-1] != "YES":
        last = lines[-1] if lines else ""
        fail(
            f"{context}: held-out reference stdout must end with accepting 'YES' verdict, "
            f"got {last!r}"
        )
    result_lines = [line for line in lines if line.startswith("result-v1 ")]
    if len(result_lines) != 1:
        fail(
            f"{context}: held-out reference stdout must contain exactly one result-v1 line, "
            f"got {len(result_lines)}"
        )
    fields = parse_result_v1_line(result_lines[0], context=context)
    if fields.get("status") != "0":
        fail(
            f"{context}: held-out reference result-v1 status must be '0', "
            f"got {fields.get('status')!r}"
        )
    if fields.get("claim") != "exact-match":
        fail(
            f"{context}: held-out reference result-v1 claim must be 'exact-match', "
            f"got {fields.get('claim')!r}"
        )
    if fields.get("id") != expected_id:
        fail(
            f"{context}: held-out reference result-v1 id mismatch: "
            f"expected {expected_id!r}, got {fields.get('id')!r}"
        )
    build_val = fields.get("build")
    if not isinstance(build_val, str) or not HEX64_RE.fullmatch(build_val):
        fail(
            f"{context}: held-out reference result-v1 build must be a 64-hex digest, "
            f"got {build_val!r}"
        )


def _read_heldout_ref_file(
    ref_path: Path,
    context: str,
    *,
    expected_id: str,
    job_deadline: float | None = None,
) -> str:
    if ref_path.is_symlink() or not ref_path.is_file():
        fail(f"{context}: held-out reference stdout is not a regular file: {ref_path}")
    raw_bytes, _ = _read_regular_file_bytes(
        ref_path,
        context,
        max_bytes=VERIFY_STDOUT_MAX_BYTES,
        job_deadline=job_deadline,
    )
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        fail(f"{context}: held-out reference stdout is not valid UTF-8: {exc}")
    if not text.strip():
        fail(f"{context}: held-out reference stdout is empty: {ref_path}")
    _validate_heldout_ref_stdout(text, expected_id=expected_id, context=context)
    return text


def _snapshot_heldout_case(
    src_dir: Path,
    snap_dir: Path,
    *,
    case_name: str,
    ref_path: Path,
    expected_id: str | None,
    snapshot_tripwire_files: dict[Path, str],
    job_deadline: float | None = None,
) -> HeldoutCase:
    snap_dir.mkdir(parents=True, exist_ok=True)
    rel_hashes: dict[str, str] = {}
    id_bytes: bytes | None = None
    for rel_file in REQUIRED_EXAMPLE_FILES:
        dest = snap_dir / rel_file
        _, digest, raw = verify_and_copy_file(
            src_dir,
            rel_file,
            dest,
            None,
            mode=0o400,
            context=f"snapshot heldout {case_name}/{rel_file}",
            job_deadline=job_deadline,
            return_bytes=(rel_file == "ID.txt"),
        )
        rel_hashes[rel_file] = digest
        snapshot_tripwire_files[dest] = digest
        if rel_file == "ID.txt":
            id_bytes = raw
    assert id_bytes is not None
    file_id = _parse_commitment_id_bytes(id_bytes, f"heldout {case_name}/ID.txt")
    if expected_id is not None:
        if not HEX64_RE.fullmatch(expected_id):
            fail(f"FLASHPROVE_HELDOUT_PROOF_ID is not a 64-hex digest: {expected_id!r}")
        if expected_id != file_id:
            fail(
                f"FLASHPROVE_HELDOUT_PROOF_ID ({expected_id}) does not match "
                f"held-out ID.txt ({file_id})"
            )
        commitment_id = expected_id
    else:
        commitment_id = file_id

    ref_stdout = _read_heldout_ref_file(
        ref_path,
        f"snapshot heldout ref {case_name}",
        expected_id=commitment_id,
        job_deadline=job_deadline,
    )
    content_key = hashlib.sha256(
        (
            f"{rel_hashes['example.proof']}:{rel_hashes['example.req']}:"
            f"{rel_hashes['example.y']}:{commitment_id}"
        ).encode("utf-8")
    ).hexdigest()
    return HeldoutCase(
        name=case_name,
        snap_dir=snap_dir,
        commitment_id=commitment_id,
        ref_stdout=ref_stdout,
        rel_hashes=rel_hashes,
        content_key=content_key,
    )


def snapshot_frozen_inputs(
    repo_root: Path,
    ref_dir: Path,
    snapshot_root: Path,
    *,
    pinned_hashes: dict[str, str],
    reps: int = DEFAULT_BENCH_REPS,
    warmup: int = DEFAULT_BENCH_WARMUP,
    job_deadline: float | None = None,
) -> FrozenSnapshot:
    in_tree_tripwire_files: dict[Path, str] = {}
    snapshot_tripwire_files: dict[Path, str] = {}

    def pin(rel_key: str) -> str:
        if rel_key not in pinned_hashes:
            fail(f"missing pinned SHA-256 entry for {rel_key!r}")
        digest = pinned_hashes[rel_key]
        if not HEX64_RE.fullmatch(digest):
            fail(f"malformed pinned SHA-256 for {rel_key!r}: {digest!r}")
        return digest

    # 1. verifier/build.sh
    build_sh_dest = snapshot_root / "verifier" / "build.sh"
    src_build, d_build, _ = verify_and_copy_file(
        repo_root,
        "verifier/build.sh",
        build_sh_dest,
        pin("verifier/build.sh"),
        mode=0o500,
        context="pin verifier/build.sh",
        job_deadline=job_deadline,
    )
    in_tree_tripwire_files[src_build] = d_build
    snapshot_tripwire_files[build_sh_dest] = d_build

    # 2. Differential references: results.json + all 9 *-stock.stdout (kept in memory)
    snap_ref_dir = snapshot_root / "refs"
    snap_ref_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(snap_ref_dir, 0o700)

    results_dest = snap_ref_dir / "results.json"
    src_results, d_results, results_raw = verify_and_copy_file(
        ref_dir,
        "results.json",
        results_dest,
        pin(f"{DIFFERENTIAL_REF_REL}/results.json"),
        mode=0o400,
        context="pin results.json",
        job_deadline=job_deadline,
        return_bytes=True,
        max_bytes=VERIFY_STDOUT_MAX_BYTES,
    )
    assert results_raw is not None
    in_tree_tripwire_files[src_results] = d_results
    snapshot_tripwire_files[results_dest] = d_results
    differential_stock_rows = parse_differential_stock_rows_bytes(
        results_raw, str(src_results)
    )

    differential_ref_stdouts: dict[str, str] = {}
    for name, _, _ in DIFFERENTIAL_CASES:
        fname = f"{name}-stock.stdout"
        dest_ref = snap_ref_dir / fname
        src_ref, d_ref, ref_raw = verify_and_copy_file(
            ref_dir,
            fname,
            dest_ref,
            pin(f"{DIFFERENTIAL_REF_REL}/{fname}"),
            mode=0o400,
            context=f"pin {fname}",
            job_deadline=job_deadline,
            return_bytes=True,
            max_bytes=VERIFY_STDOUT_MAX_BYTES,
        )
        assert ref_raw is not None
        in_tree_tripwire_files[src_ref] = d_ref
        snapshot_tripwire_files[dest_ref] = d_ref
        try:
            differential_ref_stdouts[name] = ref_raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            fail(f"differential reference {fname} is not valid UTF-8: {exc}")

    # 3. Altered-proof checker script and table (table kept in memory)
    snap_examples_dir = snapshot_root / "examples"
    snap_rejected_dir = snap_examples_dir / "rejected-proofs"
    snap_rejected_dir.mkdir(parents=True, exist_ok=True)

    try_altered_dest = snap_rejected_dir / "try_altered_copies.py"
    src_try, d_try, _ = verify_and_copy_file(
        repo_root,
        "examples/rejected-proofs/try_altered_copies.py",
        try_altered_dest,
        pin("examples/rejected-proofs/try_altered_copies.py"),
        mode=0o500,
        context="pin try_altered_copies.py",
        job_deadline=job_deadline,
    )
    in_tree_tripwire_files[src_try] = d_try
    snapshot_tripwire_files[try_altered_dest] = d_try

    altered_tsv_dest = snap_rejected_dir / "altered_copies.tsv"
    src_tsv, d_tsv, tsv_raw = verify_and_copy_file(
        repo_root,
        "examples/rejected-proofs/altered_copies.tsv",
        altered_tsv_dest,
        pin("examples/rejected-proofs/altered_copies.tsv"),
        mode=0o400,
        context="pin altered_copies.tsv",
        job_deadline=job_deadline,
        return_bytes=True,
        max_bytes=VERIFY_STDOUT_MAX_BYTES,
    )
    assert tsv_raw is not None
    in_tree_tripwire_files[src_tsv] = d_tsv
    snapshot_tripwire_files[altered_tsv_dest] = d_tsv
    try:
        altered_tsv_text = tsv_raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        fail(f"altered_copies.tsv is not valid UTF-8: {exc}")

    # 4. All 4 stored proof directories via pinned SHA256SUMS manifests
    stored_proof_ids: dict[str, str] = {}
    stored_proof_file_hashes: dict[str, dict[str, str]] = {}
    for case in STORED_PROOFS:
        manifest_rel = f"{case.rel_dir}/SHA256SUMS"
        manifest_dest = snapshot_root / manifest_rel
        src_manifest, d_manifest, manifest_raw = verify_and_copy_file(
            repo_root,
            manifest_rel,
            manifest_dest,
            pin(manifest_rel),
            mode=0o400,
            context=f"pin {manifest_rel}",
            job_deadline=job_deadline,
            return_bytes=True,
            max_bytes=VERIFY_STDOUT_MAX_BYTES,
        )
        assert manifest_raw is not None
        in_tree_tripwire_files[src_manifest] = d_manifest
        snapshot_tripwire_files[manifest_dest] = d_manifest
        try:
            manifest_text = manifest_raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            fail(f"manifest {manifest_rel} is not valid UTF-8: {exc}")

        entries = parse_sha256sums_manifest_text(
            manifest_text, str(src_manifest), context=f"manifest {manifest_rel}"
        )
        case_hashes: dict[str, str] = {}
        id_raw: bytes | None = None
        for rel_file, expected_file_sha in sorted(entries.items()):
            full_rel = f"{case.rel_dir}/{rel_file}"
            dest_ex = snapshot_root / full_rel
            src_ex, d_ex, raw_bytes = verify_and_copy_file(
                repo_root,
                full_rel,
                dest_ex,
                expected_file_sha,
                mode=0o400,
                context=f"pin {full_rel}",
                job_deadline=job_deadline,
                return_bytes=(rel_file == "ID.txt"),
            )
            in_tree_tripwire_files[src_ex] = d_ex
            snapshot_tripwire_files[dest_ex] = d_ex
            case_hashes[rel_file] = d_ex
            if rel_file == "ID.txt":
                id_raw = raw_bytes
        assert id_raw is not None
        stored_proof_ids[case.rel_dir] = _parse_commitment_id_bytes(
            id_raw, f"{case.rel_dir}/ID.txt"
        )
        stored_proof_file_hashes[case.rel_dir] = case_hashes

    # 5. Optional outer held-out proof or multi-proof pool (before candidate code executes)
    heldout_dir_raw = os.environ.get("FLASHPROVE_HELDOUT_PROOF_DIR", "").strip()
    heldout_ref_raw = os.environ.get("FLASHPROVE_HELDOUT_REF_STDOUT", "").strip()
    heldout_id_raw = os.environ.get("FLASHPROVE_HELDOUT_PROOF_ID", "").strip()

    if not heldout_dir_raw and (heldout_ref_raw or heldout_id_raw):
        fail(
            "FLASHPROVE_HELDOUT_REF_STDOUT / FLASHPROVE_HELDOUT_PROOF_ID require "
            "FLASHPROVE_HELDOUT_PROOF_DIR"
        )

    heldout_cases: list[HeldoutCase] = []
    heldout_is_pool = False

    if heldout_dir_raw:
        heldout_src = Path(heldout_dir_raw)
        if not heldout_src.exists() or heldout_src.is_symlink() or not heldout_src.is_dir():
            fail(f"FLASHPROVE_HELDOUT_PROOF_DIR is not a real directory: {heldout_src}")

        single_markers = ("config", "ivk", "example.proof", "ID.txt")
        is_single_proof = any(
            (heldout_src / marker).exists() or (heldout_src / marker).is_symlink()
            for marker in single_markers
        )

        if is_single_proof:
            if not heldout_ref_raw:
                fail(
                    "FLASHPROVE_HELDOUT_REF_STDOUT is required whenever "
                    "FLASHPROVE_HELDOUT_PROOF_DIR is enabled in single-proof mode"
                )
            ref_path = Path(heldout_ref_raw)
            case = _snapshot_heldout_case(
                heldout_src,
                snapshot_root / "heldout-proof",
                case_name="heldout",
                ref_path=ref_path,
                expected_id=(heldout_id_raw or None),
                snapshot_tripwire_files=snapshot_tripwire_files,
                job_deadline=job_deadline,
            )
            heldout_cases.append(case)
            heldout_is_pool = False
        else:
            if heldout_id_raw:
                fail(
                    "FLASHPROVE_HELDOUT_PROOF_ID cannot be used with a multi-proof "
                    "held-out pool directory"
                )
            ref_dir_override: Path | None = None
            if heldout_ref_raw:
                ref_cand = Path(heldout_ref_raw)
                if ref_cand.is_symlink() or not ref_cand.is_dir():
                    fail(
                        "FLASHPROVE_HELDOUT_REF_STDOUT must be a directory (or unset to "
                        f"use per-case ref.stdout) in held-out pool mode: {ref_cand}"
                    )
                ref_dir_override = ref_cand

            case_dirs: list[Path] = []
            visited_entries = 0
            try:
                with os.scandir(heldout_src) as it:
                    for entry in it:
                        _check_job_deadline(job_deadline, "held-out pool enumeration")
                        visited_entries += 1
                        if visited_entries > MAX_HELDOUT_POOL_ENTRIES:
                            fail(
                                f"held-out proof pool directory exceeds maximum supported "
                                f"entry count ({MAX_HELDOUT_POOL_ENTRIES}): {heldout_src}"
                            )
                        if entry.name.startswith("."):
                            continue
                        try:
                            is_link = entry.is_symlink()
                            is_dir = False if is_link else entry.is_dir(follow_symlinks=False)
                        except OSError as exc:
                            fail(f"cannot stat held-out pool entry {entry.path}: {exc}")
                        if is_link:
                            fail(
                                f"symlink not permitted in held-out pool directory: {entry.path}"
                            )
                        if is_dir:
                            case_dirs.append(Path(entry.path))
                            if len(case_dirs) > MAX_HELDOUT_POOL_CASES:
                                fail(
                                    f"held-out proof pool exceeds maximum supported case count: "
                                    f"{len(case_dirs)}"
                                )
            except VerifierCheckError:
                raise
            except OSError as exc:
                fail(f"cannot list held-out pool directory {heldout_src}: {exc}")

            case_dirs.sort(key=lambda p: p.name.encode("utf-8"))

            needed_cases = warmup + reps
            if not case_dirs:
                fail(
                    f"FLASHPROVE_HELDOUT_PROOF_DIR contains neither proof files nor "
                    f"pool subdirectories: {heldout_src}"
                )
            if len(case_dirs) < needed_cases:
                fail(
                    f"held-out proof pool has {len(case_dirs)} case(s), but "
                    f"warmup ({warmup}) + reps ({reps}) requires at least {needed_cases} "
                    f"distinct cases"
                )

            seen_content_keys: set[str] = set()
            for case_dir in case_dirs[:needed_cases]:
                _check_job_deadline(job_deadline, f"snapshot heldout pool {case_dir.name}")
                if ref_dir_override is not None:
                    cand_a = ref_dir_override / f"{case_dir.name}.stdout"
                    cand_b = ref_dir_override / case_dir.name / "ref.stdout"
                    if cand_a.exists() or cand_a.is_symlink():
                        ref_path = cand_a
                    elif cand_b.exists() or cand_b.is_symlink():
                        ref_path = cand_b
                    else:
                        fail(
                            f"held-out pool case {case_dir.name!r} missing trusted "
                            f"reference stdout in {ref_dir_override}"
                        )
                else:
                    ref_path = case_dir / "ref.stdout"
                    if not ref_path.exists() and not ref_path.is_symlink():
                        fail(
                            f"held-out pool case {case_dir.name!r} missing trusted "
                            f"reference stdout {ref_path}"
                        )

                case = _snapshot_heldout_case(
                    case_dir,
                    snapshot_root / "heldout-pool" / case_dir.name,
                    case_name=case_dir.name,
                    ref_path=ref_path,
                    expected_id=None,
                    snapshot_tripwire_files=snapshot_tripwire_files,
                    job_deadline=job_deadline,
                )
                if case.content_key in seen_content_keys:
                    fail(
                        f"held-out proof pool contains duplicate proof content at "
                        f"case {case_dir.name!r}"
                    )
                seen_content_keys.add(case.content_key)
                heldout_cases.append(case)
            heldout_is_pool = True

    return FrozenSnapshot(
        root=snapshot_root,
        build_sh=build_sh_dest,
        build_sh_sha256=d_build,
        ref_dir=snap_ref_dir,
        try_altered_py=try_altered_dest,
        altered_tsv=altered_tsv_dest,
        altered_tsv_text=altered_tsv_text,
        examples_dir=snap_examples_dir,
        differential_stock_rows=differential_stock_rows,
        differential_ref_stdouts=differential_ref_stdouts,
        stored_proof_ids=stored_proof_ids,
        stored_proof_file_hashes=stored_proof_file_hashes,
        heldout_cases=tuple(heldout_cases),
        heldout_is_pool=heldout_is_pool,
        in_tree_tripwire_files=in_tree_tripwire_files,
        snapshot_tripwire_files=snapshot_tripwire_files,
    )


def verify_file_digests(
    expected_files: dict[Path, str],
    *,
    context: str,
    job_deadline: float | None = None,
) -> None:
    """Re-hash every tracked path (no symlinks, regular files only)."""
    for file_path, expected_sha in sorted(expected_files.items()):
        _check_job_deadline(job_deadline, context)
        try:
            st = os.lstat(file_path)
        except OSError as exc:
            fail(f"{context}: tracked file missing or unreadable {file_path}: {exc}")
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
            fail(f"{context}: tracked file replaced with non-regular file: {file_path}")
        actual_sha = hash_regular_file(file_path, context, job_deadline=job_deadline)
        if actual_sha != expected_sha:
            fail(
                f"{context}: tracked file tampered: {file_path} "
                f"(expected {expected_sha}, got {actual_sha})"
            )


def verify_staged_binary(
    staged_binary: Path,
    expected_sha256: str,
    *,
    context: str,
    job_deadline: float | None = None,
) -> None:
    _check_job_deadline(job_deadline, context)
    try:
        st = os.lstat(staged_binary)
    except OSError as exc:
        fail(f"{context}: staged binary missing or unreadable {staged_binary}: {exc}")
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        fail(f"{context}: staged binary replaced with non-regular file: {staged_binary}")
    if not os.access(staged_binary, os.X_OK):
        fail(f"{context}: staged binary is not executable: {staged_binary}")
    actual_sha = hash_regular_file(staged_binary, context, job_deadline=job_deadline)
    if actual_sha != expected_sha256:
        fail(
            f"{context}: staged binary tampered: {staged_binary} "
            f"(expected {expected_sha256}, got {actual_sha})"
        )


def verify_tripwire(
    snapshot: FrozenSnapshot,
    staged_binary: Path | None = None,
    staged_binary_sha256: str | None = None,
    *,
    job_deadline: float | None = None,
) -> None:
    """Re-hash all in-tree frozen files, all snapshot files, and the staged binary."""
    verify_file_digests(
        snapshot.in_tree_tripwire_files,
        context="post-run tripwire (in-tree)",
        job_deadline=job_deadline,
    )
    verify_file_digests(
        snapshot.snapshot_tripwire_files,
        context="post-run tripwire (snapshot)",
        job_deadline=job_deadline,
    )
    if staged_binary is not None and staged_binary_sha256 is not None:
        verify_staged_binary(
            staged_binary,
            staged_binary_sha256,
            context="post-run tripwire (staged binary)",
            job_deadline=job_deadline,
        )


def compute_source_digest(
    repo_root: Path,
    *,
    job_deadline: float | None = None,
) -> str:
    """Recompute VF_SOURCE_DIGEST matching verifier/build.sh's recipe source set.

    This covers the exact source set listed by verifier/build.sh line 311
    (verifier/src/*, prover/*/plan_rounds.h, prover/hiding/token_plan.h, and
    non-test blocks/**/*.h) rather than every arbitrary compiler include.
    Full pre/post build tree mutation detection is enforced separately by
    hash_build_input_trees().
    """
    _check_job_deadline(job_deadline, "source digest")
    src_dir = _check_no_symlinks_under(repo_root, Path("verifier/src"), "source digest")
    if not src_dir.is_dir():
        fail(f"source digest: missing directory {src_dir}")

    lines: list[str] = []

    # 1. verifier/src/* in LC_ALL=C byte order (non-dot entries)
    src_files: list[Path] = []
    src_visited = 0
    try:
        with os.scandir(src_dir) as it:
            for entry in it:
                _check_job_deadline(job_deadline, "source digest verifier/src")
                src_visited += 1
                if src_visited > MAX_SOURCE_TREE_ENTRIES:
                    fail(
                        f"source digest: verifier/src entry count exceeds "
                        f"{MAX_SOURCE_TREE_ENTRIES}"
                    )
                if entry.name.startswith("."):
                    continue
                src_files.append(Path(entry.path))
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"source digest: cannot list {src_dir}: {exc}")
    src_files.sort(key=lambda p: p.name.encode("utf-8"))
    if not src_files:
        fail(f"source digest: no files in {src_dir}")
    for entry in src_files:
        if entry.is_symlink() or not entry.is_file():
            fail(f"source digest: non-regular entry in verifier/src: {entry}")
        digest = hash_regular_file(
            entry, f"source digest {entry.name}", job_deadline=job_deadline
        )
        lines.append(f"{digest}  {entry.name}\n")

    # 2. ../../prover/*/plan_rounds.h in LC_ALL=C byte order
    prover_dir = _check_no_symlinks_under(repo_root, Path("prover"), "source digest")
    if not prover_dir.is_dir():
        fail(f"source digest: missing directory {prover_dir}")
    prover_children: list[Path] = []
    prover_visited = 0
    try:
        with os.scandir(prover_dir) as it:
            for entry in it:
                _check_job_deadline(job_deadline, "source digest prover")
                prover_visited += 1
                if prover_visited > MAX_SOURCE_TREE_ENTRIES:
                    fail(
                        f"source digest: prover entry count exceeds "
                        f"{MAX_SOURCE_TREE_ENTRIES}"
                    )
                if entry.name.startswith("."):
                    continue
                prover_children.append(Path(entry.path))
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"source digest: cannot list {prover_dir}: {exc}")
    prover_children.sort(key=lambda p: p.name.encode("utf-8"))
    plan_matches: list[tuple[str, Path]] = []
    for child in prover_children:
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
        digest = hash_regular_file(path, f"source digest {rel}", job_deadline=job_deadline)
        lines.append(f"{digest}  {rel}\n")

    # 3. ../../prover/hiding/token_plan.h
    token_plan = _check_no_symlinks_under(
        repo_root, Path("prover/hiding/token_plan.h"), "source digest"
    )
    digest = hash_regular_file(
        token_plan, "source digest prover/hiding/token_plan.h", job_deadline=job_deadline
    )
    lines.append(f"{digest}  ../../prover/hiding/token_plan.h\n")

    # 4. blocks: find . -type f -name '*.h' ! -path '*/tests/*' | sort | xargs sha256sum
    blocks_dir = _check_no_symlinks_under(repo_root, Path("blocks"), "source digest")
    if not blocks_dir.is_dir():
        fail(f"source digest: missing directory {blocks_dir}")

    block_files: list[tuple[str, Path]] = []
    blocks_counter = [0]
    for full, entry, is_dir, is_symlink in _iter_tree_streaming(
        blocks_dir,
        context="source digest blocks walk",
        max_entries=MAX_SOURCE_TREE_ENTRIES,
        max_depth=MAX_SOURCE_TREE_DEPTH,
        job_deadline=job_deadline,
        entry_counter=blocks_counter,
    ):
        if is_symlink:
            if full.is_dir():
                fail(f"source digest: symlink directory in blocks: {full}")
        if is_dir:
            continue
        if not entry.name.endswith(".h"):
            continue
        rel_posix = "./" + full.relative_to(blocks_dir).as_posix()
        if "/tests/" in rel_posix:
            continue
        if is_symlink or not entry.is_file(follow_symlinks=False):
            fail(f"source digest: non-regular header in blocks: {full}")
        if any(ch.isspace() for ch in rel_posix):
            fail(f"source digest: whitespace not permitted in blocks path: {rel_posix!r}")
        block_files.append((rel_posix, full))
        if len(block_files) > MAX_SOURCE_TREE_FILES:
            fail(f"source digest: blocks header count exceeds {MAX_SOURCE_TREE_FILES}")
    if not block_files:
        fail("source digest: no blocks/**/*.h files matched")
    block_files.sort(key=lambda item: item[0].encode("utf-8"))
    for rel_posix, full in block_files:
        digest = hash_regular_file(
            full, f"source digest {rel_posix}", job_deadline=job_deadline
        )
        lines.append(f"{digest}  {rel_posix}\n")

    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


def _iter_tree_streaming(
    root: Path,
    *,
    context: str,
    max_entries: int,
    max_depth: int = MAX_SOURCE_TREE_DEPTH,
    job_deadline: float | None = None,
    entry_counter: list[int] | None = None,
) -> Iterator[tuple[Path, os.DirEntry[str], bool, bool]]:
    """Iteratively stream directory entries via os.scandir without per-dir list materialization.

    Enforces entry count, nesting depth, and whole-job deadline on every entry,
    propagates directory open/read errors fail-closed, and always closes open
    scandir iterators on exit.
    """
    _check_job_deadline(job_deadline, context)
    counter = entry_counter if entry_counter is not None else [0]
    try:
        root_it = os.scandir(root)
    except OSError as exc:
        fail(f"{context}: directory traversal error under {root}: {exc}")

    stack: list[tuple[Path, Any]] = [(root, root_it)]
    try:
        while stack:
            _check_job_deadline(job_deadline, context)
            cur_dir, it = stack[-1]
            try:
                entry = next(it)
            except StopIteration:
                it.close()
                stack.pop()
                continue
            except OSError as exc:
                fail(f"{context}: directory traversal error under {cur_dir}: {exc}")

            _check_job_deadline(job_deadline, context)
            counter[0] += 1
            if counter[0] > max_entries:
                fail(f"{context}: entry count exceeds {max_entries}")

            full = cur_dir / entry.name
            try:
                is_symlink = entry.is_symlink()
                is_dir = False if is_symlink else entry.is_dir(follow_symlinks=False)
            except OSError as exc:
                fail(f"{context}: cannot stat {full}: {exc}")

            yield full, entry, is_dir, is_symlink

            if is_dir:
                if len(stack) >= max_depth:
                    fail(
                        f"{context}: directory nesting depth exceeds "
                        f"{max_depth} at {full}"
                    )
                try:
                    child_it = os.scandir(full)
                except OSError as exc:
                    fail(f"{context}: directory traversal error under {full}: {exc}")
                stack.append((full, child_it))
    finally:
        while stack:
            _, it = stack.pop()
            try:
                it.close()
            except OSError:
                pass


def hash_build_input_trees(
    repo_root: Path,
    *,
    job_deadline: float | None = None,
) -> dict[str, str]:
    """Hash all regular files under verifier/, prover/, and blocks/ (pre/post build check)."""
    digests: dict[str, str] = {}
    file_count = 0
    entry_counter = [0]
    total_bytes = 0
    for tree_name in ("verifier", "prover", "blocks"):
        _check_job_deadline(job_deadline, f"build tree hash {tree_name}")
        tree_root = _check_no_symlinks_under(
            repo_root, Path(tree_name), f"build tree hash {tree_name}"
        )
        if not tree_root.is_dir():
            fail(f"build tree hash: missing directory {tree_root}")

        for full, _entry, is_dir, is_symlink in _iter_tree_streaming(
            tree_root,
            context=f"build tree hash {tree_name}",
            max_entries=MAX_SOURCE_TREE_ENTRIES,
            max_depth=MAX_SOURCE_TREE_DEPTH,
            job_deadline=job_deadline,
            entry_counter=entry_counter,
        ):
            if is_symlink:
                if full.is_dir():
                    fail(f"build tree hash: symlink directory not permitted: {full}")
                fail(f"build tree hash: non-regular entry not permitted: {full}")
            if is_dir:
                continue
            file_count += 1
            if file_count > MAX_SOURCE_TREE_FILES:
                fail(
                    f"build tree hash: file count under verifier/prover/blocks "
                    f"exceeds {MAX_SOURCE_TREE_FILES}"
                )
            try:
                st = os.lstat(full)
            except OSError as exc:
                fail(f"build tree hash: cannot stat {full}: {exc}")
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                fail(f"build tree hash: non-regular entry not permitted: {full}")
            total_bytes += st.st_size
            if total_bytes > MAX_SOURCE_TREE_TOTAL_BYTES:
                fail(
                    f"build tree hash: total bytes under verifier/prover/blocks "
                    f"exceeds {MAX_SOURCE_TREE_TOTAL_BYTES}"
                )
            rel_key = full.relative_to(repo_root).as_posix()
            digests[rel_key] = hash_regular_file(
                full, f"build tree hash {rel_key}", job_deadline=job_deadline
            )
    return digests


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


def _ensure_process_group_empty(
    pgid: int,
    *,
    wait_s: float = 0.5,
) -> tuple[bool, bool]:
    """Return (was_clean, permission_error_seen).

    On PermissionError from killpg(pgid, 0), fail closed rather than silently
    treating an un-signallable live process group as empty.
    """
    for _ in range(4):
        try:
            os.killpg(pgid, 0)
        except ProcessLookupError:
            return True, False
        except PermissionError:
            return False, True
        time.sleep(0.005)

    perm_err = False
    deadline = time.monotonic() + wait_s
    while True:
        _kill_process_group(pgid)
        try:
            os.killpg(pgid, 0)
        except ProcessLookupError:
            break
        except PermissionError:
            perm_err = True
            break
        if time.monotonic() >= deadline:
            break
        time.sleep(0.01)
    return False, perm_err


def _read_proc_stat_bytes(stat_path: str, flags: int) -> bytes:
    fd = os.open(stat_path, flags)
    try:
        return os.read(fd, 4096)
    finally:
        try:
            os.close(fd)
        except OSError:
            pass


def _read_proc_mountinfo_bytes() -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    fd = os.open("/proc/self/mountinfo", flags)
    chunks = bytearray()
    try:
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.extend(chunk)
            if len(chunks) > PROC_MOUNTINFO_MAX_BYTES:
                fail(
                    f"procfs mountinfo exceeded {PROC_MOUNTINFO_MAX_BYTES} byte limit"
                )
    finally:
        try:
            os.close(fd)
        except OSError:
            pass
    return bytes(chunks)


def _verify_proc_mountinfo(*, context: str = "procfs mountinfo") -> None:
    """Verify /proc mount in /proc/self/mountinfo has no restricted hidepid option."""
    try:
        raw = _read_proc_mountinfo_bytes()
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"{context}: cannot read /proc/self/mountinfo: {exc}")
    if not raw:
        fail(f"{context}: empty /proc/self/mountinfo")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        fail(f"{context}: invalid UTF-8 in /proc/self/mountinfo: {exc}")

    proc_entry: tuple[str, str, str, str] | None = None
    for line in text.splitlines():
        if " - " not in line:
            continue
        left, right = line.split(" - ", 1)
        left_fields = left.split()
        right_fields = right.split()
        if len(left_fields) < 6 or len(right_fields) < 1:
            continue
        mount_root = left_fields[3]
        mount_point = left_fields[4]
        if mount_point == "/proc":
            mount_opts = left_fields[5]
            fstype = right_fields[0]
            super_opts = right_fields[2] if len(right_fields) >= 3 else ""
            proc_entry = (mount_root, fstype, mount_opts, super_opts)

    if proc_entry is None:
        fail(f"{context}: /proc mount entry not found in /proc/self/mountinfo")
    mount_root, fstype, mount_opts, super_opts = proc_entry
    if mount_root != "/":
        fail(f"{context}: /proc mount has unexpected root {mount_root!r}")
    if fstype != "proc":
        fail(f"{context}: /proc mount has unexpected fstype {fstype!r}")

    for opt_str in (mount_opts, super_opts):
        for opt in opt_str.split(","):
            opt = opt.strip()
            if not opt:
                continue
            if opt == "hidepid" or opt.startswith("hidepid="):
                val = opt.split("=", 1)[1].strip().lower() if "=" in opt else ""
                if val not in ("0", "off"):
                    fail(
                        f"{context}: /proc mounted with restricted hidepid option "
                        f"{opt!r} (filtered procfs visibility)"
                    )


def _is_vanished_proc_error(exc: OSError) -> bool:
    return isinstance(exc, (FileNotFoundError, ProcessLookupError)) or exc.errno in (
        errno.ENOENT,
        errno.ESRCH,
    )


def _read_proc_children_map(*, context: str = "procfs scan") -> dict[int, list[int]]:
    """Return {ppid: [child_pids]} by scanning Linux /proc/<pid>/stat.

    Fails closed if /proc is unavailable, /proc/self does not match os.getpid()
    (PID namespace mismatch), /proc/self/mountinfo shows a restricted hidepid
    mount, /proc is unreadable, self PID is missing, or any entry encounters a
    persistent permission/IO error. Only transient ENOENT/ESRCH for vanished
    non-self PIDs are ignored.
    """
    proc_root = Path("/proc")
    if not proc_root.is_dir():
        fail(f"{context}: procfs unavailable at /proc")

    my_pid = os.getpid()
    try:
        self_link = os.readlink("/proc/self")
    except OSError as exc:
        fail(f"{context}: cannot readlink /proc/self: {exc}")
    if self_link != str(my_pid):
        fail(
            f"{context}: /proc/self resolves to {self_link!r}, expected "
            f"{str(my_pid)!r} (PID namespace mismatch)"
        )

    _verify_proc_mountinfo(context=context)

    try:
        entries = os.listdir("/proc")
    except OSError as exc:
        fail(f"{context}: cannot list /proc: {exc}")

    saw_self = False
    children_by_ppid: dict[int, list[int]] = {}
    flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)

    for name in entries:
        if not name.isdigit():
            continue
        pid = int(name)
        stat_path = f"/proc/{pid}/stat"
        raw: bytes | None = None
        for attempt in range(2):
            try:
                raw = _read_proc_stat_bytes(stat_path, flags)
            except OSError as exc:
                if _is_vanished_proc_error(exc):
                    if pid == my_pid:
                        fail(f"{context}: cannot read self procfs entry {stat_path}: {exc}")
                    raw = None
                    break
                if attempt == 0:
                    continue
                fail(f"{context}: persistent procfs read failure on {stat_path}: {exc}")
            if raw:
                break
            if pid == my_pid:
                fail(f"{context}: empty self procfs entry {stat_path}")
            if attempt == 1:
                fail(f"{context}: persistent empty procfs entry {stat_path}")
        if raw is None:
            continue

        rparen = raw.rfind(b")")
        if rparen < 0:
            fail(f"{context}: malformed procfs stat entry {stat_path}")
        fields = raw[rparen + 2 :].split()
        if len(fields) < 2:
            fail(f"{context}: truncated procfs stat entry {stat_path}")
        try:
            ppid = int(fields[1])
        except ValueError:
            fail(f"{context}: invalid ppid in procfs stat entry {stat_path}")
        if pid == my_pid:
            saw_self = True
        children_by_ppid.setdefault(ppid, []).append(pid)

    if not saw_self:
        fail(f"{context}: self process /proc/{my_pid}/stat not visible in /proc")
    return children_by_ppid


def verify_procfs_visibility(context: str = "procfs preflight") -> None:
    """Verify Linux procfs namespace binding, mountinfo, and self stat readability."""
    if not sys.platform.startswith("linux"):
        return
    _read_proc_children_map(context=context)


def _verify_candidate_visible_in_proc(
    supervisor_pid: int,
    candidate_pid: int,
    *,
    context: str = "candidate procfs visibility",
) -> None:
    """Verify candidate_pid is visible under supervisor_pid in /proc before reaping."""
    if not sys.platform.startswith("linux"):
        return
    children_by_ppid = _read_proc_children_map(context=context)
    direct_children = children_by_ppid.get(supervisor_pid, ())
    if candidate_pid not in direct_children:
        fail(
            f"{context}: candidate pid {candidate_pid} not visible under "
            f"supervisor pid {supervisor_pid} in /proc "
            f"(filtered or partial procfs visibility)"
        )


def _list_proc_descendants(
    root_pid: int,
    exclude_roots: set[int],
    *,
    context: str = "procfs descendant scan",
) -> list[int]:
    if not sys.platform.startswith("linux"):
        return []
    children_by_ppid = _read_proc_children_map(context=context)
    found: list[int] = []
    seen: set[int] = {root_pid, *exclude_roots}
    queue = [pid for pid in children_by_ppid.get(root_pid, ()) if pid not in seen]
    while queue:
        cur = queue.pop(0)
        if cur in seen:
            continue
        seen.add(cur)
        found.append(cur)
        for nxt in children_by_ppid.get(cur, ()):
            if nxt not in seen:
                queue.append(nxt)
    found.reverse()
    return found


def _drain_supervisor_children_wnohang(reaped_pids: set[int]) -> bool:
    """Reap all exited children of this dedicated supervisor via waitpid(-1, WNOHANG).

    Only called inside a dedicated per-run supervisor process that owns no
    unrelated children. Returns True iff the kernel reports ECHILD (zero
    children remaining).
    """
    while True:
        try:
            wpid, _ = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return True
        if wpid == 0:
            return False
        reaped_pids.add(wpid)


def _reap_supervisor_descendants(
    *,
    pgid: int,
    context: str = "subreaper reap",
    wait_s: float = KILL_REAP_TIMEOUT_S,
    job_deadline: float | None = None,
) -> tuple[int, int, int, bool]:
    """Kill and reap any orphaned/setsid descendants inside the dedicated supervisor.

    Requires BOTH a clean /proc descendant scan AND kernel ECHILD from
    waitpid(-1, WNOHANG) before declaring containment clean. Because this runs
    inside a dedicated per-run PR_SET_CHILD_SUBREAPER supervisor that owns no
    unrelated children, even a descendant hidden from /proc prevents ECHILD
    and fails closed.

    Returns (reaped_count, killed_count, remaining_alive_count, echild_clean).
    """
    my_pid = os.getpid()
    reaped_pids: set[int] = set()
    killed_pids: set[int] = set()
    perm_error_pids: set[int] = set()

    deadline = time.monotonic() + wait_s
    if job_deadline is not None:
        deadline = min(deadline, max(time.monotonic() + 0.5, job_deadline))

    echild_clean = False
    clean_exit = False
    while True:
        echild_clean = _drain_supervisor_children_wnohang(reaped_pids)
        descendants = _list_proc_descendants(my_pid, set(), context=context)

        if not descendants and echild_clean:
            clean_exit = True
            break

        _kill_process_group(pgid)
        for pid in descendants:
            if pid in reaped_pids:
                continue
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                continue
            except PermissionError:
                perm_error_pids.add(pid)
                killed_pids.add(pid)
                continue
            killed_pids.add(pid)

        echild_clean = _drain_supervisor_children_wnohang(reaped_pids)
        if not descendants and echild_clean:
            clean_exit = True
            break

        if time.monotonic() >= deadline:
            break
        time.sleep(0.01)

    if not clean_exit:
        echild_clean = _drain_supervisor_children_wnohang(reaped_pids)
        remaining_proc = set(_list_proc_descendants(my_pid, set(), context=context))
    else:
        remaining_proc = set()

    remaining_alive_pids = remaining_proc | perm_error_pids
    remaining_alive_count = len(remaining_alive_pids)
    if not echild_clean and remaining_alive_count == 0:
        remaining_alive_count = 1
    return len(reaped_pids), len(killed_pids), remaining_alive_count, echild_clean


def _open_candidate_pidfd(pid: int, context: str) -> int | None:
    """Open a non-blocking Linux pidfd for candidate exit notification."""
    if not sys.platform.startswith("linux"):
        return None
    if not hasattr(os, "pidfd_open"):
        fail(f"{context}: os.pidfd_open is required on Linux")
    nonblock_flag = getattr(os, "PIDFD_NONBLOCK", os.O_NONBLOCK)
    try:
        return os.pidfd_open(pid, nonblock_flag)
    except OSError as exc:
        if exc.errno == errno.EINVAL:
            try:
                pidfd = os.pidfd_open(pid, 0)
            except OSError as exc2:
                fail(f"{context}: os.pidfd_open({pid}) failed: {exc2}")
            try:
                os.set_blocking(pidfd, False)
            except OSError as exc2:
                try:
                    os.close(pidfd)
                except OSError:
                    pass
                fail(f"{context}: failed to set pidfd non-blocking: {exc2}")
            return pidfd
        fail(f"{context}: os.pidfd_open({pid}) failed: {exc}")


def _run_supervised_candidate(
    cmd: list[str],
    *,
    cwd: Path | str,
    child_env: dict[str, str],
    timeout_s: float,
    job_deadline: float,
    stdout_cap: int,
    stderr_cap: int,
    context: str,
    measure_cpu: bool = False,
    kill_reap_timeout_s: float = KILL_REAP_TIMEOUT_S,
    exec_deadline: float | None = None,
) -> CommandResult:
    """Execute a single candidate inside a dedicated per-run subreaper supervisor.

    Sets PR_SET_CHILD_SUBREAPER on the supervisor itself, verifies /proc
    namespace binding and mountinfo, enforces absolute exec_deadline and
    job_deadline before launch and during execution, timestamps exact candidate
    exit via a non-blocking Linux pidfd before post-exit /proc verification,
    verifies the candidate PID is visible under this supervisor in /proc BEFORE
    reaping it, and requires BOTH a clean /proc scan and kernel ECHILD from
    waitpid(-1, WNOHANG) before reporting clean containment.
    """
    ensure_child_subreaper()
    verify_procfs_visibility(f"{context} supervisor preflight")
    _check_job_deadline(job_deadline, context)
    if exec_deadline is not None:
        if not math.isfinite(exec_deadline):
            fail(f"{context}: non-finite exec_deadline: {exec_deadline!r}")
        call_deadline = min(float(exec_deadline), float(job_deadline))
    else:
        call_deadline = min(time.monotonic() + float(timeout_s), float(job_deadline))

    ru_before = resource.getrusage(resource.RUSAGE_CHILDREN) if measure_cpu else None
    now_before_spawn = time.monotonic()
    if now_before_spawn >= job_deadline:
        fail(f"{context}: whole-job deadline exceeded")
    if now_before_spawn >= call_deadline:
        fail(f"{context}: exceeded timeout ({timeout_s}s)")
    t0 = time.perf_counter()
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=os.fspath(cwd),
            env=child_env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
            close_fds=True,
        )
    except OSError as exc:
        fail(f"{context}: failed to spawn {cmd[0]!r}: {exc}")

    assert proc.stdout is not None and proc.stderr is not None
    supervisor_pid = os.getpid()
    cand_pid = proc.pid
    pgid = proc.pid
    os.set_blocking(proc.stdout.fileno(), False)
    os.set_blocking(proc.stderr.fileno(), False)

    stdout_buf = bytearray()
    stderr_buf = bytearray()
    cap_error: str | None = None
    timed_out = False
    lingering_detail: str | None = None
    rc: int | None = None
    cleaned_up = False
    reap_attempted = False
    exit_perf: float | None = None
    exit_monotonic: float | None = None
    post_exit_drain_deadline: float | None = None
    wall_s = 0.0
    cpu_s = 0.0
    pidfd: int | None = None

    sel = selectors.DefaultSelector()
    try:
        pidfd = _open_candidate_pidfd(cand_pid, context)
        if pidfd is not None:
            sel.register(pidfd, selectors.EVENT_READ, ("pidfd", None, 0))
        sel.register(proc.stdout, selectors.EVENT_READ, ("stdout", stdout_buf, stdout_cap))
        sel.register(proc.stderr, selectors.EVENT_READ, ("stderr", stderr_buf, stderr_cap))

        while sel.get_map():
            active_deadline = (
                post_exit_drain_deadline
                if post_exit_drain_deadline is not None
                else call_deadline
            )
            wait_left = active_deadline - time.monotonic()
            if wait_left <= 0.0:
                timed_out = True
                break
            events = sel.select(timeout=min(wait_left, 0.2))
            observed_at = time.monotonic()
            if observed_at > active_deadline:
                timed_out = True
                break
            for key, _ in events:
                if key.data[0] == "pidfd":
                    if exit_perf is None or exit_monotonic is None:
                        exit_perf = time.perf_counter()
                        exit_monotonic = observed_at
                    sel.unregister(key.fileobj)
                    if exit_monotonic > call_deadline:
                        timed_out = True
                        break
                    if post_exit_drain_deadline is None:
                        post_exit_drain_deadline = max(
                            call_deadline,
                            exit_monotonic + 0.05,
                        )
            if timed_out:
                break
            for key, _ in events:
                stream_name, buf, cap = key.data
                if stream_name == "pidfd":
                    continue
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

        if not timed_out and cap_error is None and pidfd is not None:
            if exit_perf is None or exit_monotonic is None:
                fail(f"{context}: candidate streams closed without pidfd exit notification")
            if exit_monotonic > call_deadline:
                timed_out = True

        if not timed_out and cap_error is None:
            # Verify candidate PID visibility BEFORE reaping it (still an unreaped zombie
            # on Linux because pidfd readiness does not reap).
            _verify_candidate_visible_in_proc(
                supervisor_pid,
                cand_pid,
                context=f"{context} candidate procfs visibility",
            )
            wait_left = (
                max(0.05, call_deadline - time.monotonic())
                if (
                    pidfd is not None
                    and exit_monotonic is not None
                    and exit_monotonic <= call_deadline
                )
                else (call_deadline - time.monotonic())
            )
            if wait_left <= 0.0:
                timed_out = True
            else:
                try:
                    rc = proc.wait(timeout=wait_left)
                except subprocess.TimeoutExpired:
                    timed_out = True
                else:
                    if exit_perf is None:
                        exit_perf = time.perf_counter()
                    wall_s = max(0.0, exit_perf - t0)
                    pgid_clean, pgid_perm_err = _ensure_process_group_empty(pgid)
                    reap_attempted = True
                    reaped_orphans, killed_orphans, alive_orphans, echild_clean = (
                        _reap_supervisor_descendants(
                            pgid=pgid,
                            context=f"{context} subreaper reap",
                            wait_s=kill_reap_timeout_s,
                            job_deadline=job_deadline,
                        )
                    )
                    cleaned_up = True
                    if measure_cpu and ru_before is not None:
                        ru_after = resource.getrusage(resource.RUSAGE_CHILDREN)
                        raw_cpu = (
                            (ru_after.ru_utime - ru_before.ru_utime)
                            + (ru_after.ru_stime - ru_before.ru_stime)
                        )
                        cpu_s = max(0.0, raw_cpu)
                    if (
                        not pgid_clean
                        or pgid_perm_err
                        or not echild_clean
                        or reaped_orphans > 0
                        or killed_orphans > 0
                        or alive_orphans > 0
                    ):
                        extra_cpu = f", recovered_cpu_s={cpu_s:.4f}" if measure_cpu else ""
                        lingering_detail = (
                            f"pgid_clean={int(pgid_clean)}, "
                            f"pgid_perm_err={int(pgid_perm_err)}, "
                            f"echild_clean={int(echild_clean)}, "
                            f"subreaper_reaped={reaped_orphans}, "
                            f"subreaper_killed={killed_orphans}, "
                            f"remaining_alive={alive_orphans}{extra_cpu}"
                        )
    finally:
        exc_active = sys.exc_info()[0] is not None
        sel.close()
        if pidfd is not None:
            try:
                os.close(pidfd)
            except OSError:
                pass
            pidfd = None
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
                proc.wait(timeout=kill_reap_timeout_s)
            except subprocess.TimeoutExpired:
                _kill_process_group(pgid)
        if not cleaned_up:
            _ensure_process_group_empty(pgid)
            if not reap_attempted:
                try:
                    _reap_supervisor_descendants(
                        pgid=pgid,
                        context=f"{context} subreaper cleanup",
                        wait_s=kill_reap_timeout_s,
                        job_deadline=job_deadline,
                    )
                except VerifierCheckError:
                    if not timed_out and cap_error is None and not exc_active:
                        raise

    if cap_error is not None:
        fail(f"{context}: {cap_error}")
    if timed_out:
        kind = (
            "whole-job deadline"
            if time.monotonic() >= job_deadline
            else f"timeout ({timeout_s}s)"
        )
        fail(f"{context}: exceeded {kind}")
    if lingering_detail is not None:
        fail(f"{context}: lingering or escaped descendant process detected ({lingering_detail})")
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


def _write_all_fd(fd: int, data: bytes) -> None:
    view = memoryview(data)
    written = 0
    total = len(data)
    while written < total:
        n = os.write(fd, view[written:])
        if n <= 0:
            raise OSError(errno.EPIPE, "short write to supervisor result pipe")
        written += n


def _create_sealed_supervisor_memfd(context: str) -> int:
    """Create a fresh per-run kernel-sealed memfd holding the load-time script bytes."""
    if not _SELF_SCRIPT_BYTES or not _SELF_SCRIPT_SHA256:
        fail(f"{context}: in-memory supervisor script snapshot unavailable")
    if hashlib.sha256(_SELF_SCRIPT_BYTES).hexdigest() != _SELF_SCRIPT_SHA256:
        fail(f"{context}: in-memory supervisor script digest mismatch")
    if not hasattr(os, "memfd_create") or not hasattr(os, "MFD_ALLOW_SEALING"):
        fail(f"{context}: os.memfd_create with MFD_ALLOW_SEALING is required on Linux")
    if not hasattr(fcntl, "F_ADD_SEALS"):
        fail(f"{context}: fcntl.F_ADD_SEALS is required on Linux")
    seals = (
        fcntl.F_SEAL_WRITE
        | fcntl.F_SEAL_SHRINK
        | fcntl.F_SEAL_GROW
        | fcntl.F_SEAL_SEAL
    )
    flags = getattr(os, "MFD_CLOEXEC", 0) | os.MFD_ALLOW_SEALING
    try:
        fd = os.memfd_create("fp-supervisor", flags)
    except OSError as exc:
        fail(f"{context}: os.memfd_create failed: {exc}")
    try:
        _write_all_fd(fd, _SELF_SCRIPT_BYTES)
        os.lseek(fd, 0, os.SEEK_SET)
        fcntl.fcntl(fd, fcntl.F_ADD_SEALS, seals)
    except OSError as exc:
        try:
            os.close(fd)
        except OSError:
            pass
        fail(f"{context}: failed to populate or seal supervisor memfd: {exc}")
    return fd


def _supervisor_main(result_fd: int) -> int:
    """Entrypoint for the dedicated per-run subreaper supervisor subprocess."""
    try:
        os.set_inheritable(result_fd, False)
    except OSError:
        return 2

    script_file = str(__file__)
    if script_file.startswith("/proc/self/fd/"):
        fd_suffix = script_file[len("/proc/self/fd/") :]
        if fd_suffix.isdigit():
            inherited_script_fd = int(fd_suffix)
            if inherited_script_fd > 2 and inherited_script_fd != result_fd:
                try:
                    os.close(inherited_script_fd)
                except OSError:
                    pass

    def _send_frame(meta: dict[str, Any], out_b: bytes = b"", err_b: bytes = b"") -> None:
        meta_b = json.dumps(meta, separators=(",", ":"), allow_nan=False).encode("utf-8")
        header = struct.pack(">III", len(meta_b), len(out_b), len(err_b))
        _write_all_fd(result_fd, header)
        _write_all_fd(result_fd, meta_b)
        if out_b:
            _write_all_fd(result_fd, out_b)
        if err_b:
            _write_all_fd(result_fd, err_b)

    context = "supervisor"
    req_nonce: str | None = None
    try:
        _disable_process_dumpable()
        raw_req = sys.stdin.buffer.read(SUPERVISOR_REQ_MAX_BYTES + 1)
        if len(raw_req) > SUPERVISOR_REQ_MAX_BYTES:
            fail("supervisor: request exceeded size limit")
        try:
            req = json.loads(
                raw_req.decode("utf-8"),
                parse_constant=_reject_json_constant,
            )
        except (UnicodeDecodeError, ValueError) as exc:
            fail(f"supervisor: corrupt request JSON: {exc}")
        if not isinstance(req, dict):
            fail("supervisor: request must be a JSON object")
        context = str(req["context"])
        raw_nonce = req.get("nonce")
        if not isinstance(raw_nonce, str) or not HEX64_RE.fullmatch(raw_nonce):
            fail(f"{context}: missing or invalid nonce in supervisor request")
        req_nonce = raw_nonce
        cmd = [str(x) for x in req["cmd"]]
        raw_cwd = req.get("cwd")
        if not isinstance(raw_cwd, str) or not raw_cwd or "\x00" in raw_cwd:
            fail(f"{context}: invalid cwd in supervisor request")
        child_env = {str(k): str(v) for k, v in req["child_env"].items()}
        raw_timeout = req.get("timeout_s")
        if isinstance(raw_timeout, bool) or not isinstance(raw_timeout, (int, float)):
            fail(f"{context}: invalid timeout_s in supervisor request")
        timeout_s = float(raw_timeout)
        if not math.isfinite(timeout_s) or timeout_s <= 0.0:
            fail(f"{context}: invalid timeout_s in supervisor request")
        raw_job_deadline = req.get("job_deadline")
        if isinstance(raw_job_deadline, bool) or not isinstance(raw_job_deadline, (int, float)):
            fail(f"{context}: missing or invalid job_deadline in supervisor request")
        sup_job_deadline = float(raw_job_deadline)
        if not math.isfinite(sup_job_deadline):
            fail(f"{context}: non-finite job_deadline in supervisor request")
        raw_exec_deadline = req.get("exec_deadline")
        if isinstance(raw_exec_deadline, bool) or not isinstance(raw_exec_deadline, (int, float)):
            fail(f"{context}: missing or invalid exec_deadline in supervisor request")
        sup_exec_deadline = float(raw_exec_deadline)
        if not math.isfinite(sup_exec_deadline):
            fail(f"{context}: non-finite exec_deadline in supervisor request")
        _check_job_deadline(sup_job_deadline, context)
        if time.monotonic() >= sup_exec_deadline:
            fail(f"{context}: exceeded timeout ({timeout_s}s)")
        stdout_cap = int(req["stdout_cap"])
        stderr_cap = int(req["stderr_cap"])
        measure_cpu = bool(req["measure_cpu"])
        kill_reap_timeout_s = float(req.get("kill_reap_timeout_s", KILL_REAP_TIMEOUT_S))

        res = _run_supervised_candidate(
            cmd,
            cwd=raw_cwd,
            child_env=child_env,
            timeout_s=timeout_s,
            job_deadline=sup_job_deadline,
            exec_deadline=sup_exec_deadline,
            stdout_cap=stdout_cap,
            stderr_cap=stderr_cap,
            context=context,
            measure_cpu=measure_cpu,
            kill_reap_timeout_s=kill_reap_timeout_s,
        )
        out_b = res.stdout.encode("utf-8")
        err_b = res.stderr.encode("utf-8")
        _send_frame(
            {
                "ok": True,
                "nonce": req_nonce,
                "returncode": res.returncode,
                "wall_s": res.wall_s,
                "cpu_s": res.cpu_s,
            },
            out_b,
            err_b,
        )
        return 0
    except VerifierCheckError as exc:
        try:
            err_meta: dict[str, Any] = {"ok": False, "error": str(exc)}
            if req_nonce is not None:
                err_meta["nonce"] = req_nonce
            _send_frame(err_meta)
        except OSError:
            pass
        return 0
    except Exception as exc:
        try:
            err_meta = {
                "ok": False,
                "error": f"{context}: unexpected supervisor error: {type(exc).__name__}: {exc}",
            }
            if req_nonce is not None:
                err_meta["nonce"] = req_nonce
            _send_frame(err_meta)
        except OSError:
            pass
        return 1
    finally:
        try:
            os.close(result_fd)
        except OSError:
            pass


def run_bounded_command(
    cmd: list[str],
    *,
    cwd: Path | str,
    timeout_s: float,
    job_deadline: float,
    stdout_cap: int,
    stderr_cap: int,
    context: str,
    measure_cpu: bool = False,
) -> CommandResult:
    """Execute cmd inside a dedicated per-run subreaper supervisor child process.

    The caller disables PR_SET_DUMPABLE(0) on itself on Linux (blocking same-UID
    /proc/<caller>/fd result-pipe forging), never enables PR_SET_CHILD_SUBREAPER
    on itself, never calls waitpid(-1), and never signals or reaps any child
    other than the single per-run supervisor process. On Linux, each supervisor
    runs from a fresh per-run kernel-sealed memfd populated from script bytes
    snapshotted at module load time, and authenticates its result frame with a
    per-run 256-bit nonce.
    """
    _disable_process_dumpable()
    _check_job_deadline(job_deadline, context)
    if not math.isfinite(job_deadline):
        fail(f"{context}: non-finite job_deadline: {job_deadline!r}")
    if not math.isfinite(timeout_s) or float(timeout_s) <= 0.0:
        fail(f"{context}: invalid timeout_s: {timeout_s!r}")
    call_start = time.monotonic()
    outer_timeout_deadline = call_start + float(timeout_s)
    exec_deadline = min(outer_timeout_deadline, float(job_deadline))
    if not math.isfinite(exec_deadline):
        fail(f"{context}: non-finite exec_deadline: {exec_deadline!r}")
    raw_cwd = os.fspath(cwd)
    if not isinstance(raw_cwd, str) or not raw_cwd:
        fail(f"{context}: empty working directory")
    if "\x00" in raw_cwd:
        fail(f"{context}: invalid NUL byte in working directory")
    if os.path.isabs(raw_cwd):
        anchored_cwd = raw_cwd
    else:
        try:
            caller_cwd = os.getcwd()
        except OSError as exc:
            fail(f"{context}: failed to determine current working directory: {exc}")
        anchored_cwd = os.path.join(caller_cwd, raw_cwd)
    verify_procfs_visibility(f"{context} preflight")
    _check_job_deadline(job_deadline, context)
    if time.monotonic() >= exec_deadline:
        fail(f"{context}: exceeded timeout ({float(timeout_s):.1f}s)")

    with private_tempdir("fp-env-", job_deadline=job_deadline) as env_root:
        home_dir = env_root / "home"
        tmp_dir = env_root / "tmp"
        sup_home = env_root / "sup_home"
        sup_tmp = env_root / "sup_tmp"
        home_dir.mkdir(mode=0o700)
        tmp_dir.mkdir(mode=0o700)
        sup_home.mkdir(mode=0o700)
        sup_tmp.mkdir(mode=0o700)
        child_env = make_minimal_env(home_dir, tmp_dir)
        supervisor_env = make_minimal_env(sup_home, sup_tmp)
        run_nonce = secrets.token_hex(32)

        req_payload = {
            "cmd": list(cmd),
            "cwd": anchored_cwd,
            "child_env": child_env,
            "timeout_s": float(timeout_s),
            "exec_deadline": float(exec_deadline),
            "job_deadline": float(job_deadline),
            "nonce": run_nonce,
            "stdout_cap": int(stdout_cap),
            "stderr_cap": int(stderr_cap),
            "context": context,
            "measure_cpu": bool(measure_cpu),
            "kill_reap_timeout_s": float(KILL_REAP_TIMEOUT_S),
        }
        req_bytes = json.dumps(req_payload, separators=(",", ":"), allow_nan=False).encode(
            "utf-8"
        )
        if len(req_bytes) > SUPERVISOR_REQ_MAX_BYTES:
            fail(f"{context}: supervisor request exceeded size limit")

        _check_job_deadline(job_deadline, context)
        if time.monotonic() >= exec_deadline:
            fail(f"{context}: exceeded timeout ({float(timeout_s):.1f}s)")

        script_fd: int | None = None
        if sys.platform.startswith("linux"):
            script_fd = _create_sealed_supervisor_memfd(context)

        try:
            res_r_fd, res_w_fd = os.pipe()
        except OSError as exc:
            if script_fd is not None:
                try:
                    os.close(script_fd)
                except OSError:
                    pass
            fail(f"{context}: failed to create supervisor result pipe: {exc}")

        if script_fd is not None:
            supervisor_script_arg = f"/proc/self/fd/{script_fd}"
            pass_fds: tuple[int, ...] = (res_w_fd, script_fd)
        else:
            supervisor_script_arg = str(Path(__file__).resolve())
            pass_fds = (res_w_fd,)

        supervisor_cmd = [
            sys.executable,
            "-I",
            "-B",
            supervisor_script_arg,
            "--internal-supervisor",
            str(res_w_fd),
        ]
        try:
            sup_proc = subprocess.Popen(
                supervisor_cmd,
                cwd=str(env_root),
                env=supervisor_env,
                stdin=subprocess.PIPE,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                start_new_session=True,
                close_fds=True,
                pass_fds=pass_fds,
            )
        except OSError as exc:
            os.close(res_r_fd)
            fail(f"{context}: failed to spawn per-run supervisor: {exc}")
        finally:
            try:
                os.close(res_w_fd)
            except OSError:
                pass
            if script_fd is not None:
                try:
                    os.close(script_fd)
                except OSError:
                    pass

        assert sup_proc.stdin is not None and sup_proc.stderr is not None
        res_buf = bytearray()
        sup_err_buf = bytearray()
        res_cap = 12 + SUPERVISOR_META_MAX_BYTES + stdout_cap + stderr_cap
        sup_timed_out = False
        sup_cap_error: str | None = None
        sup_rc: int | None = None
        sup_shutdown_deadline = exec_deadline + SUPERVISOR_SHUTDOWN_GRACE_S
        res_fd_open = True
        stdin_open = True
        req_view = memoryview(req_bytes)
        req_offset = 0
        req_total = len(req_bytes)

        sel = selectors.DefaultSelector()
        try:
            os.set_blocking(sup_proc.stdin.fileno(), False)
            os.set_blocking(res_r_fd, False)
            os.set_blocking(sup_proc.stderr.fileno(), False)

            sel.register(sup_proc.stdin, selectors.EVENT_WRITE, ("stdin", None, 0))
            sel.register(res_r_fd, selectors.EVENT_READ, ("result", res_buf, res_cap))
            sel.register(
                sup_proc.stderr,
                selectors.EVENT_READ,
                ("supervisor stderr", sup_err_buf, SUPERVISOR_STDERR_MAX_BYTES),
            )

            while sel.get_map():
                active_deadline = exec_deadline if stdin_open else sup_shutdown_deadline
                wait_left = active_deadline - time.monotonic()
                if wait_left <= 0.0:
                    sup_timed_out = True
                    break
                events = sel.select(timeout=min(wait_left, 0.2))
                for key, _ in events:
                    stream_name, buf, cap = key.data
                    if stream_name == "stdin":
                        try:
                            n = os.write(key.fd, req_view[req_offset:])
                        except BlockingIOError:
                            continue
                        except (BrokenPipeError, OSError):
                            sel.unregister(key.fileobj)
                            try:
                                sup_proc.stdin.close()
                            except OSError:
                                pass
                            stdin_open = False
                            continue
                        if n <= 0:
                            sel.unregister(key.fileobj)
                            try:
                                sup_proc.stdin.close()
                            except OSError:
                                pass
                            stdin_open = False
                            continue
                        req_offset += n
                        if req_offset >= req_total:
                            sel.unregister(key.fileobj)
                            try:
                                sup_proc.stdin.close()
                            except OSError:
                                pass
                            stdin_open = False
                        continue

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
                        sup_cap_error = f"{stream_name} exceeded {cap} byte cap"
                        break
                if sup_cap_error is not None:
                    break

            if not sup_timed_out and sup_cap_error is None:
                wait_left = max(0.05, sup_shutdown_deadline - time.monotonic())
                try:
                    sup_rc = sup_proc.wait(timeout=wait_left)
                except subprocess.TimeoutExpired:
                    sup_timed_out = True
        finally:
            sel.close()
            if stdin_open:
                try:
                    sup_proc.stdin.close()
                except OSError:
                    pass
                stdin_open = False
            if res_fd_open:
                try:
                    os.close(res_r_fd)
                except OSError:
                    pass
                res_fd_open = False
            try:
                sup_proc.stderr.close()
            except OSError:
                pass
            if sup_rc is None:
                _kill_process_group(sup_proc.pid)
                try:
                    sup_proc.wait(timeout=KILL_REAP_TIMEOUT_S)
                except subprocess.TimeoutExpired:
                    _kill_process_group(sup_proc.pid)

        if sup_cap_error is not None:
            fail(f"{context}: supervisor IPC error: {sup_cap_error}")
        if sup_timed_out:
            if time.monotonic() >= job_deadline:
                fail(f"{context}: per-run supervisor exceeded whole-job deadline")
            fail(f"{context}: per-run supervisor exceeded timeout ({float(timeout_s):.1f}s)")

        if len(res_buf) < 12:
            err_text = sup_err_buf.decode("utf-8", errors="replace").strip()[:400]
            fail(
                f"{context}: per-run supervisor exited {sup_rc} without result frame"
                + (f" ({err_text})" if err_text else "")
            )

        meta_len, out_len, err_len = struct.unpack(">III", bytes(res_buf[:12]))
        if (
            meta_len > SUPERVISOR_META_MAX_BYTES
            or out_len > stdout_cap
            or err_len > stderr_cap
            or len(res_buf) != 12 + meta_len + out_len + err_len
        ):
            fail(f"{context}: malformed supervisor result frame")

        meta_start = 12
        out_start = meta_start + meta_len
        err_start = out_start + out_len
        try:
            meta = json.loads(
                bytes(res_buf[meta_start:out_start]).decode("utf-8"),
                parse_constant=_reject_json_constant,
            )
        except (UnicodeDecodeError, ValueError) as exc:
            fail(f"{context}: corrupt supervisor metadata: {exc}")

        if not isinstance(meta, dict):
            fail(f"{context}: corrupt supervisor metadata")

        meta_nonce = meta.get("nonce")
        nonce_valid = isinstance(meta_nonce, str) and hmac.compare_digest(
            meta_nonce, run_nonce
        )
        if meta.get("ok") is True:
            if not nonce_valid:
                fail(f"{context}: supervisor result frame missing or mismatched nonce")
        else:
            if meta_nonce is not None and not nonce_valid:
                fail(f"{context}: supervisor result frame mismatched nonce")
            err_msg = (
                str(meta.get("error"))
                if meta.get("error")
                else f"{context}: per-run supervisor failed (rc={sup_rc})"
            )
            fail(err_msg)

        if sup_rc != 0:
            fail(f"{context}: per-run supervisor exited nonzero ({sup_rc})")

        raw_rc = meta.get("returncode")
        raw_wall = meta.get("wall_s")
        raw_cpu = meta.get("cpu_s")
        if (
            isinstance(raw_rc, bool)
            or not isinstance(raw_rc, int)
            or isinstance(raw_wall, bool)
            or not isinstance(raw_wall, (int, float))
            or isinstance(raw_cpu, bool)
            or not isinstance(raw_cpu, (int, float))
            or not math.isfinite(float(raw_wall))
            or not math.isfinite(float(raw_cpu))
        ):
            fail(f"{context}: invalid supervisor result metrics")

        try:
            stdout_text = bytes(res_buf[out_start:err_start]).decode("utf-8")
            stderr_text = bytes(res_buf[err_start:]).decode("utf-8")
        except UnicodeDecodeError as exc:
            fail(f"{context}: supervisor returned non-UTF-8 output: {exc}")

        result = CommandResult(
            returncode=raw_rc,
            stdout=stdout_text,
            stderr=stderr_text,
            wall_s=float(raw_wall),
            cpu_s=float(raw_cpu),
        )

    return result


def read_commitment_id(example_dir: Path, *, job_deadline: float | None = None) -> str:
    id_path = _check_no_symlinks_under(example_dir, Path("ID.txt"), "read commitment ID")
    raw, _ = _read_regular_file_bytes(
        id_path,
        "read commitment ID",
        max_bytes=256,
        job_deadline=job_deadline,
    )
    return _parse_commitment_id_bytes(raw, str(id_path))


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


def stage_built_binary(
    built_binary: Path,
    stage_dir: Path,
    *,
    require_elf: bool,
    job_deadline: float | None = None,
) -> tuple[Path, str]:
    """Verify built binary is a regular executable ELF and stage it read-only."""
    _check_job_deadline(job_deadline, "stage built binary")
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
    h = hashlib.sha256()
    total = 0
    try:
        with os.fdopen(fd, "rb", closefd=True) as rfh, staged.open("wb") as wfh:
            while True:
                _check_job_deadline(job_deadline, "stage built binary")
                chunk = rfh.read(1 << 20)
                if not chunk:
                    break
                total += len(chunk)
                if total > MAX_REGULAR_FILE_BYTES:
                    fail(
                        f"built verifier binary exceeds {MAX_REGULAR_FILE_BYTES} byte cap: "
                        f"{built_binary}"
                    )
                if len(first_bytes) < len(ELF_MAGIC):
                    need = len(ELF_MAGIC) - len(first_bytes)
                    first_bytes += chunk[:need]
                h.update(chunk)
                wfh.write(chunk)
    except VerifierCheckError:
        raise
    except OSError as exc:
        fail(f"failed to stage built verifier binary: {exc}")

    if require_elf and first_bytes != ELF_MAGIC:
        fail(
            f"built verifier binary is not an ELF executable "
            f"(magic={first_bytes!r}): {built_binary}"
        )

    os.chmod(staged, 0o500)
    os.chmod(stage_dir, 0o500)
    return staged, h.hexdigest()


def build_cp_verify(
    repo_root: Path,
    snapshot: FrozenSnapshot,
    stage_root: Path,
    *,
    job_deadline: float,
    require_elf: bool,
) -> tuple[Path, str, float, str]:
    expected_digest = compute_source_digest(repo_root, job_deadline=job_deadline)
    pre_tree_hashes = hash_build_input_trees(repo_root, job_deadline=job_deadline)

    with private_tempdir("fp-build-", job_deadline=job_deadline) as build_root:
        build_verifier_dir = build_root / "verifier"
        build_verifier_dir.mkdir(mode=0o700)
        private_build_sh = build_verifier_dir / "build.sh"
        verify_and_copy_file(
            snapshot.build_sh.parent,
            snapshot.build_sh.name,
            private_build_sh,
            snapshot.build_sh_sha256,
            mode=0o500,
            context="re-verify snapshot build.sh",
            job_deadline=job_deadline,
        )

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

        post_digest = compute_source_digest(repo_root, job_deadline=job_deadline)
        if post_digest != expected_digest:
            fail(
                f"source files mutated during build: "
                f"before={expected_digest}, after={post_digest}"
            )

        post_tree_hashes = hash_build_input_trees(repo_root, job_deadline=job_deadline)
        if post_tree_hashes != pre_tree_hashes:
            fail("build input trees (verifier/prover/blocks) mutated during build")

        staged_binary, staged_sha256 = stage_built_binary(
            build_out_dir / "cp_verify",
            stage_root / "staged-bin",
            require_elf=require_elf,
            job_deadline=job_deadline,
        )
        return staged_binary, staged_sha256, res.wall_s, expected_digest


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


def _make_tree_readonly(
    root: Path,
    *,
    job_deadline: float | None = None,
    max_entries: int | None = None,
    max_depth: int | None = None,
) -> None:
    """Set files to 0444 and directories to 0500 (bottom-up via streaming os.scandir)."""
    entry_limit = MAX_SOURCE_TREE_ENTRIES if max_entries is None else max_entries
    depth_limit = MAX_SOURCE_TREE_DEPTH if max_depth is None else max_depth
    _check_job_deadline(job_deadline, f"set readonly {root}")
    try:
        root_st = os.lstat(root)
    except OSError as exc:
        fail(f"cannot stat tree root to set readonly at {root}: {exc}")
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        fail(f"cannot set readonly on non-directory root at {root}")

    try:
        root_it = os.scandir(root)
    except OSError as exc:
        fail(f"cannot traverse tree to set readonly at {root}: {exc}")

    stack: list[tuple[Path, Any]] = [(root, root_it)]
    seen = 0
    try:
        while stack:
            _check_job_deadline(job_deadline, f"set readonly {root}")
            cur_dir, it = stack[-1]
            try:
                entry = next(it)
            except StopIteration:
                it.close()
                stack.pop()
                try:
                    os.chmod(cur_dir, 0o500)
                except OSError as exc:
                    fail(f"cannot chmod readonly directory {cur_dir}: {exc}")
                continue
            except OSError as exc:
                fail(f"cannot traverse tree to set readonly at {cur_dir}: {exc}")

            seen += 1
            if seen > entry_limit:
                fail(f"set readonly at {root}: entry count exceeds {entry_limit}")

            full = cur_dir / entry.name
            try:
                if entry.is_symlink():
                    fail(f"set readonly at {root}: symlink not permitted at {full}")
                is_dir = entry.is_dir(follow_symlinks=False)
            except OSError as exc:
                fail(f"cannot stat entry to set readonly at {full}: {exc}")

            if is_dir:
                if len(stack) >= depth_limit:
                    fail(f"set readonly at {root}: depth exceeds {depth_limit} at {full}")
                try:
                    child_it = os.scandir(full)
                except OSError as exc:
                    fail(f"cannot traverse tree to set readonly at {full}: {exc}")
                stack.append((full, child_it))
            else:
                try:
                    os.chmod(full, 0o444)
                except OSError as exc:
                    fail(f"cannot chmod readonly file {full}: {exc}")
    finally:
        while stack:
            _, it = stack.pop()
            try:
                it.close()
            except OSError:
                pass


def _copy_verified_proof_dir(
    src_dir: Path,
    dest_dir: Path,
    expected_rel_hashes: dict[str, str],
    *,
    readonly: bool,
    context: str,
    job_deadline: float | None = None,
) -> None:
    dest_dir.mkdir(parents=True, exist_ok=True)
    for rel_file, expected_sha in sorted(expected_rel_hashes.items()):
        verify_and_copy_file(
            src_dir,
            rel_file,
            dest_dir / rel_file,
            expected_sha,
            mode=(0o444 if readonly else 0o600),
            context=f"{context} ({rel_file})",
            job_deadline=job_deadline,
        )
    if readonly:
        _make_tree_readonly(dest_dir, job_deadline=job_deadline)


def verify_stored_proofs(
    snapshot: FrozenSnapshot,
    binary: Path,
    binary_sha256: str,
    *,
    expected_build_digest: str,
    job_deadline: float,
) -> int:
    allowed = get_allowed_cpus()
    full_threads = max(1, min(4, len(allowed) or 1))
    verified = 0
    for case in STORED_PROOFS:
        _check_job_deadline(job_deadline, f"stored proof {case.rel_dir}")
        verify_staged_binary(
            binary,
            binary_sha256,
            context=f"pre-exec stored proof {case.rel_dir}",
            job_deadline=job_deadline,
        )
        src_example_dir = snapshot.root / case.rel_dir
        rel_hashes = snapshot.stored_proof_file_hashes[case.rel_dir]
        commitment_id = snapshot.stored_proof_ids[case.rel_dir]
        threads = full_threads if case.full_size else 1
        timeout_s = VERIFY_FULL_TIMEOUT_S if case.full_size else VERIFY_SMALL_TIMEOUT_S

        with private_tempdir("fp-stored-", job_deadline=job_deadline) as td:
            work_example_dir = td / "proof"
            _copy_verified_proof_dir(
                src_example_dir,
                work_example_dir,
                rel_hashes,
                readonly=False,
                context=f"re-verify snapshot {case.rel_dir}",
                job_deadline=job_deadline,
            )
            empty_cwd = td / "cwd"
            empty_cwd.mkdir(mode=0o700)
            os.chmod(empty_cwd, 0o500)
            cmd = build_verify_cmd(
                binary,
                work_example_dir,
                commitment_id,
                policy=case.policy,
                threads=threads,
                quiet=True,
            )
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


def run_differential_checks(
    snapshot: FrozenSnapshot,
    binary: Path,
    binary_sha256: str,
    *,
    expected_build_digest: str,
    job_deadline: float,
) -> int:
    ref_rows = snapshot.differential_stock_rows
    source_dir = snapshot.examples_dir / "accepted-proof"
    rel_hashes = snapshot.stored_proof_file_hashes["examples/accepted-proof"]
    base_ident = snapshot.stored_proof_ids["examples/accepted-proof"]
    identical = 0

    for name, rel_path, action in DIFFERENTIAL_CASES:
        _check_job_deadline(job_deadline, f"differential case {name!r}")
        verify_staged_binary(
            binary,
            binary_sha256,
            context=f"pre-exec differential {name!r}",
            job_deadline=job_deadline,
        )
        ref_entry = ref_rows.get(name)
        ref_stdout = snapshot.differential_ref_stdouts.get(name)
        if ref_entry is None or ref_stdout is None:
            fail(f"differential reference missing in-memory case {name!r}")

        with private_tempdir("fp-work-", job_deadline=job_deadline) as td:
            case_dir = td / secrets.token_hex(12)
            _copy_verified_proof_dir(
                source_dir,
                case_dir,
                rel_hashes,
                readonly=False,
                context=f"re-verify snapshot differential {name!r}",
                job_deadline=job_deadline,
            )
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

            ident = base_ident
            if name == "wrong-id":
                ident = ("0" if ident[0] != "0" else "1") + ident[1:]

            empty_cwd = td / "cwd"
            empty_cwd.mkdir(mode=0o700)
            os.chmod(empty_cwd, 0o500)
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


def _query_exact_field_places(
    binary: Path,
    binary_sha256: str,
    base_dir: Path,
    *,
    job_deadline: float,
) -> dict[str, list[int]]:
    verify_staged_binary(
        binary,
        binary_sha256,
        context="pre-exec altered-proof -fields",
        job_deadline=job_deadline,
    )
    with private_tempdir("fp-fields-", job_deadline=job_deadline) as td:
        empty_cwd = td / "cwd"
        empty_cwd.mkdir(mode=0o700)
        os.chmod(empty_cwd, 0o500)
        cmd = [
            str(binary),
            "-plan",
            "request",
            str(base_dir / "config" / "policy.txt"),
            str(base_dir / "config" / "KL.bin"),
            "128",
            "-layout",
            str(base_dir / "config" / "layout.txt"),
            "-prompt",
            str(base_dir / "example.req"),
            "-reply",
            str(base_dir / "example.y"),
            "-fields",
            "-q",
        ]
        res = run_bounded_command(
            cmd,
            cwd=empty_cwd,
            timeout_s=ALTERED_CASE_TIMEOUT_S,
            job_deadline=job_deadline,
            stdout_cap=VERIFY_STDOUT_MAX_BYTES,
            stderr_cap=STDERR_MAX_BYTES,
            context="altered-proof -fields query",
        )
    if res.returncode != 4:
        fail(f"altered-proof -fields query exited {res.returncode}, expected 4")
    if res.stderr != "":
        fail(f"altered-proof -fields query emitted stderr: {res.stderr[:400]!r}")
    places: dict[str, list[int]] = {}
    for line in res.stdout.splitlines():
        found = FIELD_PLAN_LINE_RE.fullmatch(line.strip())
        if found:
            places.setdefault(found.group(2), []).append(int(found.group(1)))
    return places


def _altered_offset(
    file_name: str,
    place: str,
    length: int,
    *,
    req_bytes: bytes,
    get_field_places,
) -> int:
    kind, _, what = place.partition(" ")
    if place in ("first", "middle", "last", "end"):
        return {"first": 0, "middle": length // 2, "last": length - 1, "end": length}[place]
    if kind in ("byte", "token") and re.fullmatch(r"[0-9]+", what):
        return int(what) * (4 if kind == "token" else 1)
    if place == "token first-checked" and file_name == "example.req":
        if length < 12 or length % 4 != 0:
            fail(f"altered-proof table: malformed example.req length {length}")
        tokens = length // 4 - 2
        first_checked = struct.unpack("<I", req_bytes[4 * tokens : 4 * tokens + 4])[0] + 1
        if first_checked >= tokens:
            fail("altered-proof table: example.req has no checked token")
        return 4 * first_checked
    if kind == "field" and file_name == "example.proof":
        match = FIELD_SPEC_RE.fullmatch(what)
        if match is None:
            fail(f"altered-proof table: malformed field spec {place!r}")
        name, which = match.groups()
        places = get_field_places().get(name, [])
        if not places:
            fail(f"altered-proof table: verifier lists no exact field {name!r}")
        if which is None and len(places) > 1:
            fail(f"altered-proof table: ambiguous field {name!r} ({len(places)} occurrences)")
        idx = int(which or 1)
        if not 1 <= idx <= len(places):
            fail(f"altered-proof table: no #{idx} among {len(places)} fields named {name!r}")
        return places[idx - 1]
    fail(f"altered-proof table: {place!r} is not a valid place in {file_name}")


def _apply_altered_change(data: bytes, at: int, change: str) -> bytes:
    words = change.split(" ")
    if change == "other-digit":
        fail("altered-proof table: other-digit is for ID.txt only")
    try:
        if change == "flip" and 0 <= at < len(data):
            return data[:at] + bytes([data[at] ^ 1]) + data[at + 1 :]
        if change == "cut" and 0 <= at < len(data):
            return data[:at]
        if words[0] == "append" and len(words) == 2 and at == len(data) and words[1]:
            return data + bytes.fromhex(words[1])
        if words[0] == "put" and (len(words) == 2 or (len(words) == 4 and words[2] == "over")):
            new = bytes.fromhex(words[1])
            there = data[at : at + len(new)]
            if len(words) == 4:
                over = bytes.fromhex(words[3])
                if len(over) != len(new):
                    fail("altered-proof table: put and over byte lengths differ")
                if there != over:
                    fail(f"altered-proof table: bytes at {at} do not match over {words[3]!r}")
            if new and new == there:
                fail(f"altered-proof table: {change!r} makes no change at byte {at}")
            if new and len(there) == len(new):
                return data[:at] + new + data[at + len(new) :]
    except ValueError:
        pass
    fail(f"altered-proof table: {change!r} cannot be applied at byte {at} of {len(data)}")


def _parse_altered_cases(
    tsv_text: str,
    base_files: dict[str, bytes],
    true_id: str,
    *,
    get_field_places,
) -> list[tuple[str, dict[str, bytes], str, str]]:
    cases: list[tuple[str, dict[str, bytes], str, str]] = []
    for line_no, row in enumerate(tsv_text.splitlines(), 1):
        if not row.strip() or row.startswith("#"):
            continue
        columns = row.split("\t")
        if len(columns) != 5:
            fail(f"altered_copies.tsv line {line_no}: expected 5 columns, got {len(columns)}")
        description, file_name, place, change, expected = columns
        if not description:
            fail(f"altered_copies.tsv line {line_no}: empty description")
        if not expected.startswith("NO: "):
            fail(f"altered_copies.tsv line {line_no}: expected verdict must start with 'NO: '")
        if file_name == "ID.txt":
            if change != "other-digit":
                fail(f"altered_copies.tsv line {line_no}: only other-digit is allowed for ID.txt")
            at = _altered_offset(
                "ID.txt",
                place,
                len(true_id),
                req_bytes=base_files["example.req"],
                get_field_places=get_field_places,
            )
            if not 0 <= at < len(true_id):
                fail(f"altered_copies.tsv line {line_no}: commitment ID has no digit {at}")
            digit = "0" if true_id[at] != "0" else "1"
            mutated_id = true_id[:at] + digit + true_id[at + 1 :]
            cases.append((description, {}, mutated_id, expected))
        elif file_name in ALTERED_EXAMPLE_FILES:
            data = base_files[file_name]
            at = _altered_offset(
                file_name,
                place,
                len(data),
                req_bytes=base_files["example.req"],
                get_field_places=get_field_places,
            )
            mutated = _apply_altered_change(data, at, change)
            cases.append((description, {file_name: mutated}, true_id, expected))
        else:
            fail(f"altered_copies.tsv line {line_no}: unknown example file {file_name!r}")
    return cases


def _write_proof_bytes_dir(
    dest_dir: Path,
    base_files: dict[str, bytes],
    overrides: dict[str, bytes],
    *,
    job_deadline: float | None = None,
) -> None:
    dest_dir.mkdir(parents=True, exist_ok=True)
    for rel_file, data in sorted(base_files.items()):
        _check_job_deadline(job_deadline, f"materialize altered proof {rel_file}")
        out_path = dest_dir / rel_file
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(overrides.get(rel_file, data))


def run_altered_proofs_check(
    snapshot: FrozenSnapshot,
    binary: Path,
    binary_sha256: str,
    *,
    expected_build_digest: str,
    job_deadline: float,
) -> int:
    """Execute altered-proof checks directly using bounded per-stream capture and strict parsing."""
    _check_job_deadline(job_deadline, "altered-proof suite")
    verify_file_digests(
        snapshot.snapshot_tripwire_files,
        context="pre-exec altered-proof snapshot check",
        job_deadline=job_deadline,
    )
    verify_staged_binary(
        binary,
        binary_sha256,
        context="pre-exec altered-proof binary check",
        job_deadline=job_deadline,
    )

    source_dir = snapshot.examples_dir / "accepted-proof"
    rel_hashes = snapshot.stored_proof_file_hashes["examples/accepted-proof"]
    true_id = snapshot.stored_proof_ids["examples/accepted-proof"]

    # Read accepted-proof bytes into memory while verifying every file against its pinned digest.
    base_files: dict[str, bytes] = {}
    for rel_file in REQUIRED_EXAMPLE_FILES:
        file_bytes, _ = _read_regular_file_bytes(
            source_dir / rel_file,
            f"altered-proof load {rel_file}",
            expected_sha256=rel_hashes[rel_file],
            job_deadline=job_deadline,
        )
        base_files[rel_file] = file_bytes

    with private_tempdir("fp-altered-", job_deadline=job_deadline) as td:
        base_work = td / "base"
        _write_proof_bytes_dir(base_work, base_files, {}, job_deadline=job_deadline)

        field_cache: dict[str, list[int]] | None = None

        def get_field_places() -> dict[str, list[int]]:
            nonlocal field_cache
            if field_cache is None:
                field_cache = _query_exact_field_places(
                    binary,
                    binary_sha256,
                    base_work,
                    job_deadline=job_deadline,
                )
            return field_cache

        cases = _parse_altered_cases(
            snapshot.altered_tsv_text,
            base_files,
            true_id,
            get_field_places=get_field_places,
        )
        if len(cases) != EXPECTED_ALTERED_REJECTED:
            fail(
                f"altered_copies.tsv expected {EXPECTED_ALTERED_REJECTED} rows, "
                f"got {len(cases)}"
            )

        # 1. Verify unaltered baseline files pass with strict result-v1 + build digest checks.
        verify_staged_binary(
            binary,
            binary_sha256,
            context="pre-exec altered-proof unaltered baseline",
            job_deadline=job_deadline,
        )
        base_cwd = td / "base-cwd"
        base_cwd.mkdir(mode=0o700)
        os.chmod(base_cwd, 0o500)
        base_res = run_bounded_command(
            build_verify_cmd(binary, base_work, true_id, threads=1, quiet=True),
            cwd=base_cwd,
            timeout_s=ALTERED_CASE_TIMEOUT_S,
            job_deadline=job_deadline,
            stdout_cap=VERIFY_STDOUT_MAX_BYTES,
            stderr_cap=STDERR_MAX_BYTES,
            context="altered-proof unaltered baseline",
        )
        base_lines = base_res.stdout.splitlines()
        base_last = base_lines[-1] if base_lines else ""
        if base_res.returncode != 0 or base_last != "YES" or base_res.stderr != "":
            fail(
                f"altered-proof unaltered baseline failed: rc={base_res.returncode}, "
                f"last={base_last!r}, stderr={base_res.stderr[:300]!r}"
            )
        check_result_v1(
            base_res.stdout,
            expected_claim="exact-match",
            expected_id=true_id,
            expected_build_digest=expected_build_digest,
            context="altered-proof unaltered baseline",
        )

        # 2. Verify each altered copy is rejected with the exact expected NO: check.
        rejected = 0
        for idx, (description, overrides, commitment_id, expected_last) in enumerate(cases, 1):
            _check_job_deadline(job_deadline, f"altered-proof case {idx}")
            verify_staged_binary(
                binary,
                binary_sha256,
                context=f"pre-exec altered-proof case {idx} ({description})",
                job_deadline=job_deadline,
            )
            case_dir = td / f"case-{idx:02d}"
            _write_proof_bytes_dir(case_dir, base_files, overrides, job_deadline=job_deadline)
            case_cwd = td / f"cwd-{idx:02d}"
            case_cwd.mkdir(mode=0o700)
            os.chmod(case_cwd, 0o500)
            res = run_bounded_command(
                build_verify_cmd(binary, case_dir, commitment_id, threads=1, quiet=True),
                cwd=case_cwd,
                timeout_s=ALTERED_CASE_TIMEOUT_S,
                job_deadline=job_deadline,
                stdout_cap=VERIFY_STDOUT_MAX_BYTES,
                stderr_cap=STDERR_MAX_BYTES,
                context=f"altered-proof case {idx} ({description})",
            )
            lines = res.stdout.splitlines()
            last = lines[-1] if lines else ""
            if res.returncode == 0:
                fail(
                    f"altered-proof case {idx} ({description}) WAS ACCEPTED "
                    f"(rc=0, last={last!r})"
                )
            if res.returncode != 1:
                fail(
                    f"altered-proof case {idx} ({description}) exited {res.returncode}, "
                    f"expected 1 (last={last!r}, stderr={res.stderr[:300]!r})"
                )
            if res.stderr != "":
                fail(
                    f"altered-proof case {idx} ({description}) emitted unexpected stderr: "
                    f"{res.stderr[:300]!r}"
                )
            if not last.startswith("NO: ") or last != expected_last:
                fail(
                    f"altered-proof case {idx} ({description}): expected {expected_last!r}, "
                    f"got {last!r}"
                )
            rejected += 1

    if rejected != EXPECTED_ALTERED_REJECTED:
        fail(f"expected {EXPECTED_ALTERED_REJECTED} altered sets rejected, got {rejected}")
    return rejected


def select_pinned_prefix(*, job_deadline: float) -> tuple[list[str], int]:
    """Return (cmd_prefix, pinned_flag). Fails closed unless FLASHPROVE_ALLOW_UNPINNED=1."""
    allow_unpinned = parse_env_flag("FLASHPROVE_ALLOW_UNPINNED")
    taskset = shutil.which("taskset", path=SANDBOX_PATH)
    if taskset is None:
        if allow_unpinned:
            return [], 0
        fail(
            "taskset not found in /usr/bin:/bin and CPU pinning is required; "
            "set FLASHPROVE_ALLOW_UNPINNED=1 to opt out"
        )

    cpus = get_allowed_cpus()
    if not cpus:
        if allow_unpinned:
            return [], 0
        fail(
            "could not determine allowed CPUs via sched_getaffinity; "
            "set FLASHPROVE_ALLOW_UNPINNED=1 to opt out"
        )

    target_cpu = cpus[-1]
    true_bin = "/bin/true" if Path("/bin/true").exists() else "/usr/bin/true"
    with private_tempdir("fp-taskset-", job_deadline=job_deadline) as td:
        try:
            probe = run_bounded_command(
                [taskset, "-c", str(target_cpu), true_bin],
                cwd=td,
                timeout_s=TASKSET_PROBE_TIMEOUT_S,
                job_deadline=job_deadline,
                stdout_cap=4096,
                stderr_cap=4096,
                context="taskset probe",
            )
            usable = probe.returncode == 0
            detail = probe.stderr.strip() or f"exit {probe.returncode}"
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


def measure_single_thread(
    snapshot: FrozenSnapshot,
    binary: Path,
    binary_sha256: str,
    *,
    reps: int,
    warmup: int,
    expected_build_digest: str,
    job_deadline: float,
) -> tuple[list[float], list[float], int, int, int]:
    prefix, pinned_flag = select_pinned_prefix(job_deadline=job_deadline)

    if snapshot.heldout_cases:
        heldout_used = 1
        heldout_pool_size = len(snapshot.heldout_cases)
    else:
        heldout_used = 0
        heldout_pool_size = 0

    public_source_dir = snapshot.examples_dir / "accepted-proof"
    public_rel_hashes = snapshot.stored_proof_file_hashes["examples/accepted-proof"]
    public_id = snapshot.stored_proof_ids["examples/accepted-proof"]
    public_ref_norm = normalize_timing_free(snapshot.differential_ref_stdouts["honest"])

    def select_case(call_idx: int) -> tuple[Path, dict[str, str], str, list[str]]:
        if snapshot.heldout_cases:
            case = (
                snapshot.heldout_cases[call_idx]
                if snapshot.heldout_is_pool
                else snapshot.heldout_cases[0]
            )
            return (
                case.snap_dir,
                case.rel_hashes,
                case.commitment_id,
                normalize_timing_free(case.ref_stdout),
            )
        return public_source_dir, public_rel_hashes, public_id, public_ref_norm

    def run_once(label: str, call_idx: int) -> tuple[float, float]:
        _check_job_deadline(job_deadline, f"benchmark {label}")
        verify_staged_binary(
            binary,
            binary_sha256,
            context=f"pre-exec benchmark {label}",
            job_deadline=job_deadline,
        )
        source_dir, rel_hashes, commitment_id, ref_norm = select_case(call_idx)
        with private_tempdir("fp-work-", job_deadline=job_deadline) as td:
            rep_proof_dir = td / secrets.token_hex(12)
            _copy_verified_proof_dir(
                source_dir,
                rep_proof_dir,
                rel_hashes,
                readonly=True,
                context=f"re-verify snapshot benchmark {label}",
                job_deadline=job_deadline,
            )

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

    warmup_walls: list[float] = []
    for idx in range(warmup):
        w_s, _ = run_once(f"warmup-{idx}", idx)
        warmup_walls.append(w_s)

    wall_samples: list[float] = []
    cpu_samples: list[float] = []
    for idx in range(reps):
        w_s, c_s = run_once(f"rep-{idx}", warmup + idx)
        wall_samples.append(w_s)
        cpu_samples.append(c_s)

    # Cold-vs-median memoization canary when the same proof is timed repeatedly.
    if not snapshot.heldout_is_pool and (len(warmup_walls) + len(wall_samples)) >= 2:
        median_wall_s = statistics.median(wall_samples)
        cold_wall_s = max(warmup_walls[0], wall_samples[0]) if warmup_walls else wall_samples[0]
        if cold_wall_s >= COLD_MEDIAN_MIN_WALL_S and median_wall_s > 0.0:
            cold_ratio = cold_wall_s / median_wall_s
            if cold_ratio > MAX_COLD_MEDIAN_RATIO:
                fail(
                    f"benchmark cold-vs-median timing anomaly (possible cross-rep "
                    f"memoization): cold={cold_wall_s:.4f}s median={median_wall_s:.4f}s "
                    f"ratio={cold_ratio:.2f} (max {MAX_COLD_MEDIAN_RATIO:.2f})"
                )

    return wall_samples, cpu_samples, pinned_flag, heldout_used, heldout_pool_size


def run_all(
    repo_root: Path = REPO_ROOT,
    ref_dir: Path | None = None,
    *,
    _pinned_hashes: dict[str, str] | None = None,
    _require_elf: bool = True,
) -> dict[str, int | float]:
    probe_child_subreaper_support()
    verify_procfs_visibility("preflight")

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

    with private_tempdir("fp-oracle-", job_deadline=job_deadline) as oracle_root:
        snapshot_dir = oracle_root / "snapshot"
        snapshot_dir.mkdir(mode=0o700)
        stage_dir = oracle_root / "stage"
        stage_dir.mkdir(mode=0o700)

        snapshot = snapshot_frozen_inputs(
            repo_root,
            resolved_ref,
            snapshot_dir,
            pinned_hashes=active_pins,
            reps=reps,
            warmup=warmup,
            job_deadline=job_deadline,
        )

        staged_binary, staged_sha256, build_wall_s, build_digest = build_cp_verify(
            repo_root,
            snapshot,
            stage_dir,
            job_deadline=job_deadline,
            require_elf=_require_elf,
        )
        stored_proofs_verified = verify_stored_proofs(
            snapshot,
            staged_binary,
            staged_sha256,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )
        differential_identical = run_differential_checks(
            snapshot,
            staged_binary,
            staged_sha256,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )
        altered_rejected = run_altered_proofs_check(
            snapshot,
            staged_binary,
            staged_sha256,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )
        (
            wall_samples,
            cpu_samples,
            pinned_flag,
            heldout_used,
            heldout_pool_size,
        ) = measure_single_thread(
            snapshot,
            staged_binary,
            staged_sha256,
            reps=reps,
            warmup=warmup,
            expected_build_digest=build_digest,
            job_deadline=job_deadline,
        )

        verify_tripwire(
            snapshot,
            staged_binary,
            staged_sha256,
            job_deadline=job_deadline,
        )

    _check_job_deadline(job_deadline, "final post-cleanup check")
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
        "heldout_pool_size": heldout_pool_size,
    }


def main() -> int:
    try:
        _disable_process_dumpable()
        payload = run_all()
    except VerifierCheckError as exc:
        sys.stderr.write(f"verify_cpu_hotpath: FAIL: {_format_single_line(str(exc))}\n")
        return 1
    except Exception as exc:
        detail = _format_single_line(f"{type(exc).__name__}: {exc}")
        sys.stderr.write(f"verify_cpu_hotpath: FAIL: unexpected {detail}\n")
        return 1
    sys.stdout.write(json.dumps(payload, separators=(", ", ": ")) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--internal-supervisor":
        try:
            _result_fd = int(sys.argv[2])
        except ValueError:
            sys.stderr.write("verify_cpu_hotpath: FAIL: invalid supervisor fd\n")
            raise SystemExit(2)
        raise SystemExit(_supervisor_main(_result_fd))
    raise SystemExit(main())
