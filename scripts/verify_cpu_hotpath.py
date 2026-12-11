#!/usr/bin/env python3
# Copyright 2026 FlashProve contributors
# SPDX-License-Identifier: Apache-2.0
"""Frozen CPU verifier hot-path benchmark and correctness gate.

Builds bin/cp_verify via verifier/build.sh, verifies every stored proof in
examples/, checks byte-identical output on the 9 differential cases against
the frozen reference outputs in research/performance/real/results/differential-final/,
runs examples/rejected-proofs/try_altered_copies.py (requiring all 10 altered
proofs to be rejected), and measures median single-thread verification wall
time on examples/accepted-proof (-j 1).

Prints exactly one JSON line to stdout on success. Any failed check writes
diagnostics to stderr and exits nonzero immediately.

Optional environment variables:
  FLASHPROVE_BENCH_REPS    Number of timed single-thread runs (default: 5).
  FLASHPROVE_BENCH_WARMUP  Number of untimed warmup runs (default: 1).
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DIFFERENTIAL_REF_DIR = REPO_ROOT / "research" / "performance" / "real" / "results" / "differential-final"

EXPECTED_ALTERED_REJECTED = 10
EXPECTED_DIFFERENTIAL_CASES = 9
DEFAULT_BENCH_REPS = 5
DEFAULT_BENCH_WARMUP = 1

BUILD_TIMEOUT_S = 300
VERIFY_SMALL_TIMEOUT_S = 120
VERIFY_FULL_TIMEOUT_S = 240
ALTERED_TIMEOUT_S = 180

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ALTERED_SUMMARY_RE = re.compile(r"^(\d+) altered sets: all rejected$")

PUBLIC_PREFIXES = (
    "accounting:",
    "commitment:",
    "proof of work:",
    "covered:",
    "result-v1",
    "YES",
    "NO:",
)


class StoredProofCase(NamedTuple):
    rel_dir: str
    policy: str | None
    expected_last: str
    expected_claim: str
    full_size: bool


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


def fail(message: str) -> None:
    raise VerifierCheckError(message)


def parse_env_int(name: str, default: int, minimum: int) -> int:
    raw = os.environ.get(name)
    if raw is None or raw == "":
        return default
    raw = raw.strip()
    if not re.fullmatch(r"[0-9]+", raw):
        fail(f"{name} must be an integer >= {minimum}, got {raw!r}")
    value = int(raw)
    if value < minimum:
        fail(f"{name} must be >= {minimum}, got {value}")
    return value


def read_commitment_id(example_dir: Path) -> str:
    id_path = example_dir / "ID.txt"
    if not id_path.is_file():
        fail(f"missing commitment ID file: {id_path}")
    ident = id_path.read_text(encoding="utf-8").strip()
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


def build_cp_verify(repo_root: Path) -> tuple[Path, float]:
    build_script = repo_root / "verifier" / "build.sh"
    if not build_script.is_file():
        fail(f"missing verifier build script: {build_script}")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            ["bash", str(build_script)],
            cwd=repo_root,
            capture_output=True,
            text=True,
            timeout=BUILD_TIMEOUT_S,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        fail(f"verifier/build.sh failed to complete: {exc}")
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        tail = (proc.stderr or proc.stdout or "").strip()[-1200:]
        fail(f"verifier/build.sh exited with code {proc.returncode}: {tail}")
    if "THE VERIFIER IS BUILT:" not in proc.stdout:
        fail("verifier/build.sh did not report THE VERIFIER IS BUILT:")
    binary = repo_root / "bin" / "cp_verify"
    if not binary.is_file() or not os.access(binary, os.X_OK):
        fail(f"built verifier binary missing or not executable: {binary}")
    return binary, elapsed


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


def check_result_v1(
    stdout: str,
    *,
    expected_claim: str,
    expected_id: str,
    context: str,
) -> None:
    lines = [line for line in stdout.splitlines() if line.startswith("result-v1 ")]
    if len(lines) != 1:
        fail(f"{context}: expected exactly one result-v1 line, got {len(lines)}")
    tokens = set(lines[0].split()[1:])
    for required in ("status=0", f"claim={expected_claim}", f"id={expected_id}"):
        if required not in tokens:
            fail(f"{context}: result-v1 missing {required!r}: {lines[0]}")


def verify_stored_proofs(repo_root: Path, binary: Path) -> int:
    full_threads = max(1, min(4, os.cpu_count() or 1))
    verified = 0
    for case in STORED_PROOFS:
        example_dir = repo_root / case.rel_dir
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
        try:
            proc = subprocess.run(
                cmd,
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            fail(f"stored proof {case.rel_dir} execution failed: {exc}")
        lines = proc.stdout.splitlines()
        last = lines[-1] if lines else ""
        if proc.returncode != 0:
            fail(
                f"stored proof {case.rel_dir} exited {proc.returncode} "
                f"(last={last!r}, stderr={proc.stderr.strip()[-400:]!r})"
            )
        if proc.stderr != "":
            fail(f"stored proof {case.rel_dir} produced unexpected stderr: {proc.stderr[:400]!r}")
        if last != case.expected_last:
            fail(
                f"stored proof {case.rel_dir} unexpected verdict: "
                f"expected {case.expected_last!r}, got {last!r}"
            )
        check_result_v1(
            proc.stdout,
            expected_claim=case.expected_claim,
            expected_id=commitment_id,
            context=f"stored proof {case.rel_dir}",
        )
        verified += 1
    return verified


def run_differential_checks(repo_root: Path, binary: Path, ref_dir: Path) -> int:
    results_json_path = ref_dir / "results.json"
    if not results_json_path.is_file():
        fail(f"missing frozen differential reference: {results_json_path}")
    ref_doc = json.loads(results_json_path.read_text(encoding="utf-8"))
    ref_by_case = {row["case"]: row["results"][0] for row in ref_doc.get("rows", [])}
    source_dir = repo_root / "examples" / "accepted-proof"
    if not source_dir.is_dir():
        fail(f"missing differential source fixture: {source_dir}")

    identical = 0
    for name, rel_path, action in DIFFERENTIAL_CASES:
        ref_entry = ref_by_case.get(name)
        ref_stdout_path = ref_dir / f"{name}-stock.stdout"
        if ref_entry is None or not ref_stdout_path.is_file():
            fail(f"differential reference missing case {name!r} in {ref_dir}")
        ref_stdout = ref_stdout_path.read_text(encoding="utf-8")

        with tempfile.TemporaryDirectory(prefix=f"fp-diff-{name}-") as td:
            case_dir = Path(td) / name
            shutil.copytree(source_dir, case_dir)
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

            cmd = build_verify_cmd(binary, case_dir, ident, threads=1, quiet=False)
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=repo_root,
                    capture_output=True,
                    text=True,
                    timeout=VERIFY_SMALL_TIMEOUT_S,
                    check=False,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                fail(f"differential case {name!r} execution failed: {exc}")

        lines = proc.stdout.splitlines()
        last = lines[-1] if lines else ""
        expected_exit = ref_entry["exit"]
        if proc.returncode != expected_exit:
            fail(
                f"differential case {name!r}: expected exit {expected_exit}, "
                f"got {proc.returncode} (last={last!r})"
            )
        if proc.stderr != "":
            fail(f"differential case {name!r}: unexpected stderr {proc.stderr[:400]!r}")
        if name == "honest":
            if last != "YES":
                fail(f"differential case {name!r}: expected YES, got {last!r}")
        else:
            if not last.startswith("NO:"):
                fail(f"differential case {name!r}: expected NO: verdict, got {last!r}")
        if last != ref_entry["last"]:
            fail(
                f"differential case {name!r}: expected last line {ref_entry['last']!r}, "
                f"got {last!r}"
            )
        public_lines = extract_public_lines(proc.stdout)
        if public_lines != ref_entry["public"]:
            fail(f"differential case {name!r}: public output lines differ from frozen reference")
        got_norm = normalize_timing_free(proc.stdout)
        ref_norm = normalize_timing_free(ref_stdout)
        if got_norm != ref_norm:
            fail(f"differential case {name!r}: normalized full stdout differs from frozen reference")
        identical += 1

    if identical != EXPECTED_DIFFERENTIAL_CASES:
        fail(
            f"expected {EXPECTED_DIFFERENTIAL_CASES} identical differential cases, got {identical}"
        )
    return identical


def run_altered_proofs_check(repo_root: Path, binary: Path) -> int:
    script = repo_root / "examples" / "rejected-proofs" / "try_altered_copies.py"
    if not script.is_file():
        fail(f"missing altered-proofs checker: {script}")

    with tempfile.TemporaryDirectory(prefix="fp-altered-") as td:
        work_dir = Path(td) / "exact"
        cmd = [
            sys.executable,
            "-B",
            str(script),
            str(binary),
            str(work_dir),
            "--example",
            "accepted-proof",
        ]
        try:
            proc = subprocess.run(
                cmd,
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=ALTERED_TIMEOUT_S,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            fail(f"try_altered_copies.py execution failed: {exc}")

    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    last = lines[-1] if lines else ""
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()[-800:]
        fail(f"try_altered_copies.py exited {proc.returncode}: {detail}")
    match = ALTERED_SUMMARY_RE.fullmatch(last)
    if match is None:
        fail(f"try_altered_copies.py unexpected summary line: {last!r}")
    rejected = int(match.group(1))
    if rejected != EXPECTED_ALTERED_REJECTED:
        fail(f"expected {EXPECTED_ALTERED_REJECTED} altered proofs rejected, got {rejected}")
    return rejected


def select_pinned_prefix() -> list[str]:
    taskset = shutil.which("taskset")
    if not taskset:
        return []
    try:
        cpus = sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return []
    if not cpus:
        return []
    return [taskset, "-c", str(cpus[0])]


def measure_single_thread_wall_s(
    repo_root: Path,
    binary: Path,
    *,
    reps: int,
    warmup: int,
) -> list[float]:
    example_dir = repo_root / "examples" / "accepted-proof"
    commitment_id = read_commitment_id(example_dir)
    base_cmd = build_verify_cmd(binary, example_dir, commitment_id, threads=1, quiet=False)
    prefix = select_pinned_prefix()
    cmd = prefix + base_cmd

    def run_once(label: str) -> float:
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                cmd,
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=VERIFY_SMALL_TIMEOUT_S,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            fail(f"benchmark {label} failed: {exc}")
        elapsed = time.perf_counter() - t0
        lines = proc.stdout.splitlines()
        last = lines[-1] if lines else ""
        if proc.returncode != 0 or last != "YES" or proc.stderr != "":
            fail(
                f"benchmark {label} invalid result: rc={proc.returncode}, "
                f"last={last!r}, stderr={proc.stderr[:300]!r}"
            )
        check_result_v1(
            proc.stdout,
            expected_claim="exact-match",
            expected_id=commitment_id,
            context=f"benchmark {label}",
        )
        if not math.isfinite(elapsed) or elapsed <= 0.0:
            fail(f"benchmark {label} produced non-positive elapsed time: {elapsed!r}")
        return elapsed

    for idx in range(warmup):
        run_once(f"warmup-{idx}")

    samples = [run_once(f"rep-{idx}") for idx in range(reps)]
    return samples


def run_all(repo_root: Path = REPO_ROOT, ref_dir: Path | None = None) -> dict[str, int | float]:
    reps = parse_env_int("FLASHPROVE_BENCH_REPS", DEFAULT_BENCH_REPS, 1)
    warmup = parse_env_int("FLASHPROVE_BENCH_WARMUP", DEFAULT_BENCH_WARMUP, 0)
    resolved_ref = ref_dir if ref_dir is not None else (
        repo_root / "research" / "performance" / "real" / "results" / "differential-final"
    )

    binary, build_wall_s = build_cp_verify(repo_root)
    stored_proofs_verified = verify_stored_proofs(repo_root, binary)
    differential_identical = run_differential_checks(repo_root, binary, resolved_ref)
    altered_rejected = run_altered_proofs_check(repo_root, binary)
    samples = measure_single_thread_wall_s(repo_root, binary, reps=reps, warmup=warmup)

    median_s = statistics.median(samples)
    return {
        "verify_wall_s": round(median_s, 6),
        "altered_rejected": altered_rejected,
        "differential_identical": differential_identical,
        "stored_proofs_verified": stored_proofs_verified,
        "bench_reps": reps,
        "verify_wall_min_s": round(min(samples), 6),
        "verify_wall_max_s": round(max(samples), 6),
        "build_wall_s": round(build_wall_s, 3),
    }


def main() -> int:
    try:
        payload = run_all()
    except VerifierCheckError as exc:
        sys.stderr.write(f"verify_cpu_hotpath: FAIL: {exc}\n")
        return 1
    sys.stdout.write(json.dumps(payload, separators=(", ", ": ")) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
