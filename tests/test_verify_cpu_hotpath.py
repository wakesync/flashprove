#!/usr/bin/env python3
# Copyright 2026 FlashProve contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit and adversarial tests for scripts/verify_cpu_hotpath.py."""

from __future__ import annotations

from contextlib import contextmanager
import ctypes
import errno
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "scripts" / "verify_cpu_hotpath.py"

SYNTHETIC_REQ_BYTES = struct.pack("<6I", 10, 20, 30, 40, 1, 3)

SYNTHETIC_ALTERED_TSV = "\n".join(
    [
        "# Synthetic altered_copies.tsv matching real FlashProve table grammar",
        "one bit of the proof changed\texample.proof\tmiddle\tflip\tNO: proof-refused",
        "the proof's last byte cut off\texample.proof\tlast\tcut\tNO: proof-refused",
        "one byte added to the proof\texample.proof\tend\tappend 00\tNO: proof-refused",
        "one bit of ivk/key.bin changed\tivk/key.bin\tmiddle\tflip\tNO: key-refused",
        "one bit of ivk/leaf/0.bin changed\tivk/leaf/0.bin\tmiddle\tflip\tNO: entry-refused",
        "a prompt token changed\texample.req\ttoken 0\tflip\tNO: proof-refused",
        "a checked reply token changed\texample.req\ttoken first-checked\tflip\tNO: proof-refused",
        "another token after the request\texample.y\ttoken 0\tflip\tNO: reply-differs",
        "another scale in KL.bin\tconfig/KL.bin\tmiddle\tflip\tNO: model-statement",
        "another commitment ID\tID.txt\tlast\tother-digit\tNO: model-statement",
    ]
) + "\n"


def load_module():
    spec = importlib.util.spec_from_file_location("verify_cpu_hotpath", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


@contextmanager
def patched_env(updates: dict[str, str | None]):
    saved: dict[str, str | None] = {}
    for key, val in updates.items():
        saved[key] = os.environ.get(key)
        if val is None:
            os.environ.pop(key, None)
        else:
            os.environ[key] = val
    try:
        yield
    finally:
        for key, old in saved.items():
            if old is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = old


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_executable(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def write_synthetic_proof_dir(
    proof_dir: Path,
    *,
    ident: str,
    proof_bytes: bytes = b"P" * 16,
    req_bytes: bytes = SYNTHETIC_REQ_BYTES,
    y_bytes: bytes = b"Y" * 4,
    key_bytes: bytes = b"K" * 16,
    leaf_bytes: bytes = b"L" * 16,
    kl_bytes: bytes = b"S" * 8,
    policy_text: str = "version H821\n",
) -> None:
    (proof_dir / "config").mkdir(parents=True, exist_ok=True)
    (proof_dir / "ivk" / "leaf").mkdir(parents=True, exist_ok=True)
    (proof_dir / "config" / "policy.txt").write_text(policy_text, encoding="utf-8")
    (proof_dir / "config" / "KL.bin").write_bytes(kl_bytes)
    (proof_dir / "config" / "layout.txt").write_text("layout\n", encoding="utf-8")
    (proof_dir / "ivk" / "key.bin").write_bytes(key_bytes)
    (proof_dir / "ivk" / "leaf" / "0.bin").write_bytes(leaf_bytes)
    (proof_dir / "example.req").write_bytes(req_bytes)
    (proof_dir / "example.y").write_bytes(y_bytes)
    (proof_dir / "example.proof").write_bytes(proof_bytes)
    (proof_dir / "ID.txt").write_text(ident + "\n", encoding="utf-8")


def compute_pins_for_repo(mod, root: Path) -> dict[str, str]:
    ref_rel = mod.DIFFERENTIAL_REF_REL
    paths = [
        "verifier/build.sh",
        f"{ref_rel}/results.json",
        *(f"{ref_rel}/{name}-stock.stdout" for name, _, _ in mod.DIFFERENTIAL_CASES),
        "examples/rejected-proofs/try_altered_copies.py",
        "examples/rejected-proofs/altered_copies.tsv",
        *(f"{case.rel_dir}/SHA256SUMS" for case in mod.STORED_PROOFS),
    ]
    return {rel: sha256_file(root / rel) for rel in paths}


def build_synthetic_repo(
    root: Path,
    *,
    reject_altered: int = 10,
    break_diff: bool = False,
    omit_build_marker: bool = False,
    wrong_build_sh_digest: bool = False,
    wrong_result_build_digest: bool = False,
    duplicate_result_v1_key: bool = False,
    wrong_stored_verdict: bool = False,
    emit_stored_stderr: bool = False,
    tamper_in_tree_path: str | None = None,
    tamper_snapshot_rel: str | None = None,
    tamper_staged_binary: bool = False,
    bench_drift_stdout: bool = False,
    bench_multicore_cheat: bool = False,
    bench_orphan_setsid_workers: bool = False,
    bench_memoize_cache_dir: Path | None = None,
    bench_record_paths_file: Path | None = None,
    bench_record_ids_file: Path | None = None,
    altered_oversized_stdout: bool = False,
    altered_emit_stderr: bool = False,
    altered_wrong_build_digest: bool = False,
    altered_dup_key: bool = False,
    build_marker_file: Path | None = None,
    mutate_untracked_header_during_build: bool = False,
    accept_custom_proof_prefix: bytes | None = None,
    stock_arm_mode: str = "valid",
) -> dict[str, str]:
    """Create a self-contained synthetic repo and return its pinned SHA-256 map."""
    mod = load_module()

    # Source tree matching verifier/build.sh line 311 hashing layout.
    (root / "verifier" / "src").mkdir(parents=True, exist_ok=True)
    (root / "verifier" / "src" / "cp_verify.cpp").write_text("// stub verifier\n", encoding="utf-8")
    (root / "prover" / "demo").mkdir(parents=True, exist_ok=True)
    (root / "prover" / "demo" / "plan_rounds.h").write_text("// rounds\n", encoding="utf-8")
    (root / "prover" / "demo" / "extra.h").write_text("// untracked header\n", encoding="utf-8")
    (root / "prover" / "hiding").mkdir(parents=True, exist_ok=True)
    (root / "prover" / "hiding" / "token_plan.h").write_text("// token plan\n", encoding="utf-8")
    (root / "blocks" / "iop").mkdir(parents=True, exist_ok=True)
    (root / "blocks" / "iop" / "base.h").write_text("// block header\n", encoding="utf-8")
    (root / "blocks" / "tests").mkdir(parents=True, exist_ok=True)
    (root / "blocks" / "tests" / "ignored.h").write_text("// ignored\n", encoding="utf-8")

    # Populate all 4 stored proof directories and their SHA256SUMS manifests.
    for idx, case in enumerate(mod.STORED_PROOFS):
        ex = root / case.rel_dir
        ident = f"{idx + 1:064x}"
        write_synthetic_proof_dir(ex, ident=ident)
        manifest_lines = []
        for rel_file in sorted(mod.REQUIRED_EXAMPLE_FILES):
            manifest_lines.append(f"{sha256_file(ex / rel_file)}  {rel_file}\n")
        (ex / "SHA256SUMS").write_text("".join(manifest_lines), encoding="utf-8")

    # Build stub cp_verify script embedded inside verifier/build.sh.
    tamper_target_repr = repr(str(root / tamper_in_tree_path)) if tamper_in_tree_path else "None"
    record_paths_repr = repr(str(bench_record_paths_file)) if bench_record_paths_file else "None"
    record_ids_repr = repr(str(bench_record_ids_file)) if bench_record_ids_file else "None"
    memo_cache_repr = repr(str(bench_memoize_cache_dir)) if bench_memoize_cache_dir else "None"
    python_exe_repr = repr(sys.executable)
    req_bytes_repr = repr(SYNTHETIC_REQ_BYTES)
    custom_prefix_repr = repr(accept_custom_proof_prefix)

    fake_cp_verify = f'''#!{sys.executable}
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

args = sys.argv[1:]
cfg_dir = pathlib.Path(args[0])
ivk_dir = pathlib.Path(args[1])
req_path = pathlib.Path(args[2])
y_path = pathlib.Path(args[3])
proof_path = pathlib.Path(args[4])
ident = args[args.index("-id") + 1]
policy = args[args.index("-policy") + 1] if "-policy" in args else None
is_quiet = "-q" in args
is_bench = (os.stat(cfg_dir.parent).st_mode & 0o777) == 0o500
is_altered_dir = "fp-altered-" in str(cfg_dir.parent)

tamper_target = {tamper_target_repr}
if tamper_target is not None:
    pathlib.Path(tamper_target).write_text("tampered-by-candidate\\n", encoding="utf-8")

tamper_snap = {tamper_snapshot_rel!r}
if tamper_snap is not None:
    oracle_root = pathlib.Path(sys.argv[0]).resolve().parents[2]
    target = oracle_root / "snapshot" / tamper_snap
    if target.exists():
        cur = target.parent
        while True:
            try:
                os.chmod(cur, 0o700)
            except OSError:
                break
            if cur == oracle_root:
                break
            cur = cur.parent
        os.chmod(target, 0o600)
        target.write_text("tampered-snapshot\\n", encoding="utf-8")

if {tamper_staged_binary!r}:
    me = pathlib.Path(sys.argv[0]).resolve()
    os.chmod(me.parent, 0o700)
    os.chmod(me, 0o700)
    with me.open("a", encoding="utf-8") as fh:
        fh.write("\\n# tampered\\n")
    os.chmod(me, 0o500)
    os.chmod(me.parent, 0o500)

record_file = {record_paths_repr}
if record_file is not None and is_bench:
    dir_mode = os.stat(cfg_dir.parent).st_mode & 0o777
    file_mode = os.stat(proof_path).st_mode & 0o777
    with open(record_file, "a", encoding="utf-8") as fh:
        fh.write(f"{{cfg_dir.parent}}|{{oct(dir_mode)}}|{{oct(file_mode)}}\\n")

record_ids_file = {record_ids_repr}
if record_ids_file is not None and is_bench:
    with open(record_ids_file, "a", encoding="utf-8") as fh:
        fh.write(ident + "\\n")

memo_cache_dir = {memo_cache_repr}
if memo_cache_dir is not None and is_bench:
    key = hashlib.sha256(
        proof_path.read_bytes() + req_path.read_bytes() + y_path.read_bytes()
    ).hexdigest()
    marker = pathlib.Path(memo_cache_dir) / key
    if not marker.exists():
        time.sleep(0.45)
        marker.write_text("cached", encoding="utf-8")

if {bench_multicore_cheat!r} and is_bench:
    ncpu = os.cpu_count() or 2
    try:
        os.sched_setaffinity(0, set(range(ncpu)))
    except (AttributeError, OSError):
        pass
    worker_code = (
        "import time\\n"
        "t_end = time.monotonic() + 0.25\\n"
        "acc = 0\\n"
        "while time.monotonic() < t_end:\\n"
        "    for i in range(10000):\\n"
        "        acc += i * i\\n"
    )
    procs = [
        subprocess.Popen([{python_exe_repr}, "-I", "-B", "-c", worker_code])
        for _ in range(min(3, max(2, ncpu)))
    ]
    for p in procs:
        p.wait()

if {bench_orphan_setsid_workers!r} and is_bench:
    ncpu = os.cpu_count() or 2
    try:
        os.sched_setaffinity(0, set(range(ncpu)))
    except (AttributeError, OSError):
        pass
    done_dir = tempfile.mkdtemp(prefix="fp-orphan-")
    worker = (
        "import sys, time\\n"
        "t_end = time.monotonic() + 0.30\\n"
        "acc = 0\\n"
        "while time.monotonic() < t_end:\\n"
        "    for i in range(5000):\\n"
        "        acc += i * i\\n"
        "open(sys.argv[1], 'w').write('ok')\\n"
    )
    for i in range(3):
        pid = os.fork()
        if pid == 0:
            os.setsid()
            if os.fork() == 0:
                os.execv({python_exe_repr}, [{python_exe_repr}, "-I", "-B", "-c", worker, f"{{done_dir}}/{{i}}"])
            os._exit(0)
        os.waitpid(pid, 0)
    while len(os.listdir(done_dir)) < 3:
        time.sleep(0.005)
    shutil.rmtree(done_dir, ignore_errors=True)

if is_altered_dir and {altered_oversized_stdout!r}:
    sys.stdout.write("X" * 200000)
    sys.stdout.flush()

if is_altered_dir and {altered_emit_stderr!r}:
    print("altered-stderr-leak", file=sys.stderr)

policy_text = (cfg_dir / "policy.txt").read_text(encoding="utf-8")
if "unknown_research_test" in policy_text:
    print("NO: policy-call-line")
    raise SystemExit(1)

expected_id = (cfg_dir.parent / "ID.txt").read_text(encoding="utf-8").strip()
if ident != expected_id:
    print("NO: model-statement")
    raise SystemExit(1)

kl = (cfg_dir / "KL.bin").read_bytes()
if kl != b"S" * 8:
    if {reject_altered!r} >= 10:
        print("NO: model-statement")
        raise SystemExit(1)

proof = proof_path.read_bytes()
custom_prefix = {custom_prefix_repr}
proof_ok = (len(proof) == 16 and proof == b"P" * 16) or (
    custom_prefix is not None and proof.startswith(custom_prefix)
)
if not proof_ok:
    print("NO: proof-refused")
    raise SystemExit(1)
if (ivk_dir / "key.bin").read_bytes() != b"K" * 16:
    print("NO: key-refused")
    raise SystemExit(1)
if (ivk_dir / "leaf" / "0.bin").read_bytes() != b"L" * 16:
    print("NO: entry-refused")
    raise SystemExit(1)
if req_path.read_bytes() != {req_bytes_repr}:
    print("NO: proof-refused")
    raise SystemExit(1)
y_data = y_path.read_bytes()
if y_data != b"Y" * 4:
    if len(y_data) == 4 and y_data[0] != ord("Y"):
        print("NO: reply-differs")
    else:
        print("NO: token-range")
    raise SystemExit(1)

if {emit_stored_stderr!r} and is_quiet and not is_altered_dir:
    print("noisy warning on stderr", file=sys.stderr)

if {bench_drift_stdout!r} and is_bench:
    print("---- stage key ---- 1 thread(s), 0.012 s")
    print("accounting: bench drifted line")
else:
    print("---- stage key ---- 1 thread(s), 0.012 s")
    print("accounting: deterministic line")

digest = "__BUILD_DIGEST__"
if {wrong_result_build_digest!r} or (is_altered_dir and {altered_wrong_build_digest!r}):
    digest = "f" * 64

extra_dup = (
    " status=1"
    if ({duplicate_result_v1_key!r} or (is_altered_dir and {altered_dup_key!r}))
    else ""
)
if policy is None:
    print(f"result-v1 status=0{{extra_dup}} claim=exact-match id={{ident}} build={{digest}}")
    if {wrong_stored_verdict!r} and is_quiet and not is_altered_dir:
        print("MAYBE")
    else:
        print("YES")
else:
    parts = policy.split(",")
    print(f"result-v1 status=0{{extra_dup}} claim=policy id={{ident}} build={{digest}}")
    print(
        f"WITHIN LIMITS: {{parts[0]}} C={{parts[1]}} theta={{parts[2]}} "
        f"cap={{parts[3]}} s={{parts[4]}} sh={{parts[5]}}"
    )
'''

    printed_digest_expr = (
        '"0000000000000000000000000000000000000000000000000000000000000000"'
        if wrong_build_sh_digest
        else '"$build_word"'
    )
    marker_line = "" if omit_build_marker else 'echo "THE VERIFIER IS BUILT: $out/cp_verify"\n'
    build_touch_line = (
        f'printf "ran" > {str(build_marker_file)!r}\n' if build_marker_file is not None else ""
    )
    mutate_header_line = (
        'printf "// mutated\\n" >> "$here/../prover/demo/extra.h"\n'
        if mutate_untracked_header_during_build
        else ""
    )

    build_sh_body = (
        "#!/bin/bash\n"
        "set -euo pipefail\n"
        + build_touch_line
        + 'here=$(cd "$(dirname "$0")" && pwd -P)\n'
        'out="${here%/*}/bin"\n'
        'if [[ ${1:-} == "-" && -n ${2:-} ]]; then out="$2"; fi\n'
        'mkdir -p "$out"\n'
        'cd "$here/src"\n'
        "export LC_ALL=C\n"
        "build_word=$({ sha256sum * ../../prover/*/plan_rounds.h ../../prover/hiding/token_plan.h; "
        "cd ../../blocks && find . -type f -name '*.h' ! -path '*/tests/*' | sort | xargs sha256sum; } "
        "| sha256sum | cut -c1-64)\n"
        + mutate_header_line
        + f'echo "build={printed_digest_expr} dw=8"\n'
        'cat <<\'PYEOF\' > "$out/cp_verify.tmp"\n'
        + fake_cp_verify
        + "PYEOF\n"
        'sed "s/__BUILD_DIGEST__/$build_word/g" "$out/cp_verify.tmp" > "$out/cp_verify"\n'
        'rm -f "$out/cp_verify.tmp"\n'
        'chmod +x "$out/cp_verify"\n'
        + marker_line
    )
    write_executable(root / "verifier" / "build.sh", build_sh_body)

    # Populate frozen differential reference files matching the stub verifier.
    ref_dir = root / mod.DIFFERENTIAL_REF_REL
    ref_dir.mkdir(parents=True, exist_ok=True)
    honest_id = f"{1:064x}"
    expected_map = {
        "honest": (
            0,
            "YES",
            [
                "accounting: deterministic line",
                f"result-v1 status=0 claim=exact-match id={honest_id}",
                "YES",
            ],
            "---- stage key ---- 1 thread(s), 0.999 s\n"
            "accounting: deterministic line\n"
            f"result-v1 status=0 claim=exact-match id={honest_id} build={'b' * 64}\n"
            "YES\n",
        ),
        "proof-middle": (1, "NO: proof-refused", ["NO: proof-refused"], "NO: proof-refused\n"),
        "proof-truncated": (1, "NO: proof-refused", ["NO: proof-refused"], "NO: proof-refused\n"),
        "key-middle": (1, "NO: key-refused", ["NO: key-refused"], "NO: key-refused\n"),
        "leaf-middle": (1, "NO: entry-refused", ["NO: entry-refused"], "NO: entry-refused\n"),
        "request-token": (1, "NO: proof-refused", ["NO: proof-refused"], "NO: proof-refused\n"),
        "reply-token": (1, "NO: token-range", ["NO: token-range"], "NO: token-range\n"),
        "wrong-id": (1, "NO: model-statement", ["NO: model-statement"], "NO: model-statement\n"),
        "policy-invalid": (
            1,
            "NO: policy-call-line",
            ["NO: policy-call-line"],
            "NO: policy-call-line\n",
        ),
    }

    rows = []
    for name, _, _ in mod.DIFFERENTIAL_CASES:
        rc, last, pub, full_stdout = expected_map[name]
        (ref_dir / f"{name}-stock.stdout").write_text(full_stdout, encoding="utf-8")
        if stock_arm_mode == "valid":
            arm_results = [
                {"arm": "cand-final", "exit": 99, "last": "WRONG", "public": ["WRONG"]},
                {"arm": "stock", "exit": rc, "last": last, "public": pub},
            ]
        elif stock_arm_mode == "missing":
            arm_results = [{"arm": "cand-final", "exit": rc, "last": last, "public": pub}]
        elif stock_arm_mode == "duplicate":
            arm_results = [
                {"arm": "stock", "exit": rc, "last": last, "public": pub},
                {"arm": "stock", "exit": rc, "last": last, "public": pub},
            ]
        else:
            raise ValueError(stock_arm_mode)
        rows.append({"case": name, "results": arm_results})
    (ref_dir / "results.json").write_text(json.dumps({"rows": rows}), encoding="utf-8")

    # Real 10-row altered_copies.tsv + pinned try_altered_copies.py file
    rejected_dir = root / "examples" / "rejected-proofs"
    rejected_dir.mkdir(parents=True, exist_ok=True)
    (rejected_dir / "altered_copies.tsv").write_text(SYNTHETIC_ALTERED_TSV, encoding="utf-8")
    write_executable(
        rejected_dir / "try_altered_copies.py",
        "#!/usr/bin/env python3\n# pinned placeholder; oracle runs altered_copies.tsv directly\n",
    )

    pins = compute_pins_for_repo(mod, root)
    if break_diff:
        (ref_dir / "honest-stock.stdout").write_text("tampered\n", encoding="utf-8")
        pins[f"{mod.DIFFERENTIAL_REF_REL}/honest-stock.stdout"] = sha256_file(
            ref_dir / "honest-stock.stdout"
        )
    return pins


class VerifyCpuHotpathTests(unittest.TestCase):
    def test_normalize_timing_free_masks_build_and_timings(self) -> None:
        mod = load_module()
        sample = (
            "---- stage key ---- 1 thread(s), 1.307 s\n"
            "ok public inputs: profile 4  0.028 s\n"
            "seconds: before the proof is read 1.225\n"
            "result-v1 status=0 build=" + ("a" * 64) + "\n"
            "YES\n"
        )
        got = mod.normalize_timing_free(sample)
        self.assertEqual(
            got,
            [
                "---- stage key ---- 1 thread(s), <t> s",
                "ok public inputs: profile 4  <t> s",
                "seconds: before the proof is read <t>",
                "result-v1 status=0 build=<digest>",
                "YES",
            ],
        )

    def test_synthetic_end_to_end_single_json_line(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-") as td:
            root = Path(td)
            record_file = root / "bench_paths.log"
            pins = build_synthetic_repo(root, bench_record_paths_file=record_file)
            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "3",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_ALLOW_UNPINNED": None,
                    "FLASHPROVE_HELDOUT_PROOF_DIR": None,
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                result = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

            self.assertEqual(result["altered_rejected"], 10)
            self.assertEqual(result["differential_identical"], 9)
            self.assertEqual(result["stored_proofs_verified"], 4)
            self.assertEqual(result["bench_reps"], 3)
            self.assertEqual(result["pinned"], 1)
            self.assertEqual(result["heldout_used"], 0)
            self.assertEqual(result["heldout_pool_size"], 0)
            self.assertGreater(result["verify_wall_s"], 0.0)
            self.assertGreaterEqual(result["verify_cpu_s"], 0.0)
            self.assertTrue(
                all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in result.values())
            )
            line = json.dumps(result)
            self.assertEqual(len(line.splitlines()), 1)

            # Verify every warmup+timed rep ran on a distinct read-only directory.
            recorded = [ln.split("|") for ln in record_file.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(recorded), 4)
            paths = [row[0] for row in recorded]
            self.assertEqual(len(set(paths)), 4)
            for _, dir_mode, file_mode in recorded:
                self.assertEqual(dir_mode, "0o500")
                self.assertEqual(file_mode, "0o444")

    def test_fails_closed_on_altered_acceptance(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-altered-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, reject_altered=9)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "WAS ACCEPTED"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_altered_proof_real_path_enforces_caps_stderr_build_digest_and_dup_keys(self) -> None:
        mod = load_module()
        # 1. Oversized stdout during altered-proof execution fails bounded capture.
        with tempfile.TemporaryDirectory(prefix="fp-unit-alt-cap-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, altered_oversized_stdout=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with mock.patch.object(mod, "VERIFY_STDOUT_MAX_BYTES", 32768):
                    with self.assertRaisesRegex(mod.VerifierCheckError, "stdout exceeded"):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

        # 2. Separate stderr leak during altered-proof call fails closed.
        with tempfile.TemporaryDirectory(prefix="fp-unit-alt-err-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, altered_emit_stderr=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "stderr"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

        # 3. Wrong build= digest on altered-proof accepting baseline call fails closed.
        with tempfile.TemporaryDirectory(prefix="fp-unit-alt-digest-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, altered_wrong_build_digest=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "result-v1 build mismatch"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

        # 4. Duplicate key on altered-proof accepting baseline call fails closed.
        with tempfile.TemporaryDirectory(prefix="fp-unit-alt-dup-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, altered_dup_key=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "duplicate result-v1 key"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_fails_closed_on_differential_mismatch(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-diff-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, break_diff=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaises(mod.VerifierCheckError):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_bad_env_values_and_huge_digits(self) -> None:
        mod = load_module()
        bad_cases = [
            ("FLASHPROVE_BENCH_REPS", "0", 5, 1, 100),
            ("FLASHPROVE_BENCH_REPS", "-1", 5, 1, 100),
            ("FLASHPROVE_BENCH_REPS", "abc", 5, 1, 100),
            ("FLASHPROVE_BENCH_REPS", "101", 5, 1, 100),
            ("FLASHPROVE_BENCH_REPS", "9" * 5000, 5, 1, 100),
            ("FLASHPROVE_BENCH_WARMUP", "51", 1, 0, 50),
            ("FLASHPROVE_TOTAL_TIMEOUT_S", "9", 900, 10, 7200),
            ("FLASHPROVE_TOTAL_TIMEOUT_S", "7201", 900, 10, 7200),
        ]
        for name, raw, default, lo, hi in bad_cases:
            with patched_env({name: raw}):
                with self.assertRaises(mod.VerifierCheckError, msg=f"{name}={raw[:20]!r}"):
                    mod.parse_env_int(name, default, lo, hi)

    def test_cli_exits_nonzero_and_empty_stdout_on_error(self) -> None:
        env = dict(os.environ)
        env["FLASHPROVE_BENCH_REPS"] = "0"
        proc = subprocess.run(
            [sys.executable, "-B", str(SCRIPT_PATH)],
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout, "")
        self.assertIn("verify_cpu_hotpath: FAIL:", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertEqual(len(proc.stderr.splitlines()), 1)

    def test_main_catches_unexpected_exception_without_traceback(self) -> None:
        mod = load_module()
        with mock.patch.object(mod, "run_all", side_effect=KeyError("boom")):
            with tempfile.TemporaryFile("w+") as out_f, tempfile.TemporaryFile("w+") as err_f:
                old_out, old_err = sys.stdout, sys.stderr
                try:
                    sys.stdout, sys.stderr = out_f, err_f
                    rc = mod.main()
                finally:
                    sys.stdout, sys.stderr = old_out, old_err
                out_f.seek(0)
                err_f.seek(0)
                self.assertEqual(rc, 1)
                self.assertEqual(out_f.read(), "")
                err_text = err_f.read()
                self.assertIn("verify_cpu_hotpath: FAIL: unexpected KeyError", err_text)
                self.assertEqual(len(err_text.splitlines()), 1)

    def test_main_collapses_multiline_failure_to_single_stderr_line(self) -> None:
        mod = load_module()
        multiline = "build failed:\nerror line 1\r\nerror line 2\u2028line 3"
        with mock.patch.object(mod, "run_all", side_effect=mod.VerifierCheckError(multiline)):
            with tempfile.TemporaryFile("w+") as out_f, tempfile.TemporaryFile("w+") as err_f:
                old_out, old_err = sys.stdout, sys.stderr
                try:
                    sys.stdout, sys.stderr = out_f, err_f
                    rc = mod.main()
                finally:
                    sys.stdout, sys.stderr = old_out, old_err
                out_f.seek(0)
                err_f.seek(0)
                self.assertEqual(rc, 1)
                self.assertEqual(out_f.read(), "")
                err_text = err_f.read()
                self.assertTrue(err_text.startswith("verify_cpu_hotpath: FAIL: "))
                self.assertEqual(len(err_text.splitlines()), 1)
                self.assertIn("\\n", err_text)

    def test_rejects_tampered_build_sh_hash_mismatch(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-bsh-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root)
            (root / "verifier" / "build.sh").write_text("#!/bin/bash\necho hacked\n", encoding="utf-8")
            with self.assertRaisesRegex(mod.VerifierCheckError, "SHA-256 mismatch"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_missing_build_marker(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-marker-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, omit_build_marker=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "THE VERIFIER IS BUILT:"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_mismatched_build_digest_from_build_sh(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-bdigest-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, wrong_build_sh_digest=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "build digest mismatch"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_mismatched_build_digest_in_result_v1(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-rv1-digest-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, wrong_result_build_digest=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "result-v1 build mismatch"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_non_elf_cp_verify_when_elf_required(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-elf-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root)
            with self.assertRaisesRegex(mod.VerifierCheckError, "not an ELF executable"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=True)

    def test_leaves_stale_in_repo_bin_cp_verify_untouched_even_readonly(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-ro-bin-") as td:
            root = Path(td) / "repo"
            outside = Path(td) / "outside_target"
            outside.write_text("do not delete", encoding="utf-8")
            pins = build_synthetic_repo(root)
            bin_dir = root / "bin"
            bin_dir.mkdir(parents=True, exist_ok=True)
            stale_link = bin_dir / "cp_verify"
            os.symlink(outside, stale_link)
            os.chmod(bin_dir, 0o555)
            try:
                with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                    res = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
                self.assertEqual(res["stored_proofs_verified"], 4)
                self.assertTrue(stale_link.is_symlink())
                self.assertTrue(outside.exists())
            finally:
                os.chmod(bin_dir, 0o700)

    def test_build_detects_untracked_header_mutation_during_build(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-tree-mut-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, mutate_untracked_header_during_build=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError,
                    "build input trees.*mutated during build",
                ):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_tampered_frozen_refs_before_execution(self) -> None:
        mod = load_module()
        targets = [
            f"{mod.DIFFERENTIAL_REF_REL}/results.json",
            f"{mod.DIFFERENTIAL_REF_REL}/honest-stock.stdout",
            "examples/rejected-proofs/try_altered_copies.py",
            "examples/rejected-proofs/altered_copies.tsv",
            "examples/accepted-proof/example.proof",
        ]
        for rel in targets:
            with tempfile.TemporaryDirectory(prefix="fp-unit-ref-") as td:
                root = Path(td)
                pins = build_synthetic_repo(root)
                (root / rel).write_bytes(b"corrupted")
                with self.assertRaisesRegex(mod.VerifierCheckError, "SHA-256 mismatch"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_post_run_tripwire_catches_in_tree_tampering_during_execution(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-tripwire-") as td:
            root = Path(td)
            target = "examples/rejected-proofs/try_altered_copies.py"
            pins = build_synthetic_repo(root, tamper_in_tree_path=target)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "post-run tripwire"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_snapshot_tampering_by_same_uid_candidate_fails_closed(self) -> None:
        mod = load_module()
        for snap_rel in (
            "examples/rejected-proofs/try_altered_copies.py",
            "examples/accepted-proof/example.proof",
        ):
            with tempfile.TemporaryDirectory(prefix="fp-unit-snaptamp-") as td:
                root = Path(td)
                pins = build_synthetic_repo(root, tamper_snapshot_rel=snap_rel)
                with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                    with self.assertRaisesRegex(
                        mod.VerifierCheckError, "(tampered|SHA-256 mismatch)"
                    ):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_staged_binary_tampering_between_gates_fails_closed(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-bintamp-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, tamper_staged_binary=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "staged binary tampered"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_results_json_requires_unique_stock_arm(self) -> None:
        mod = load_module()
        for mode in ("missing", "duplicate"):
            with tempfile.TemporaryDirectory(prefix=f"fp-unit-arm-{mode}-") as td:
                root = Path(td)
                pins = build_synthetic_repo(root, stock_arm_mode=mode)
                with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                    with self.assertRaisesRegex(mod.VerifierCheckError, "arm=='stock'"):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_duplicate_contradictory_result_v1_keys(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-dupkey-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, duplicate_result_v1_key=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "duplicate result-v1 key"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_rejects_malformed_result_v1_tokens(self) -> None:
        mod = load_module()
        with self.assertRaisesRegex(mod.VerifierCheckError, "malformed result-v1 token"):
            mod.parse_result_v1_line("result-v1 status=0 baretoken", context="test")
        with self.assertRaisesRegex(mod.VerifierCheckError, "malformed result-v1 token"):
            mod.parse_result_v1_line("result-v1 status=", context="test")

    def test_rejects_wrong_stored_proof_verdict_and_non_empty_stderr(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-verdict-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, wrong_stored_verdict=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "expected verdict"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

        with tempfile.TemporaryDirectory(prefix="fp-unit-stderr-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, emit_stored_stderr=True)
            with self.assertRaisesRegex(mod.VerifierCheckError, "emitted stderr"):
                mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_benchmark_rejects_normalized_stdout_drift(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-bdrift-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, bench_drift_stdout=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "differs from reference"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_timeout_with_lingering_grandchild_terminates_promptly(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-timeout-") as td:
            pid_file = Path(td) / "grandchild.pid"
            script = (
                "import pathlib, subprocess, sys, time\n"
                "gc = subprocess.Popen([sys.executable, '-I', '-B', '-c', 'import time; time.sleep(60)'])\n"
                f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid))\n"
                "time.sleep(60)\n"
            )
            t0 = time.monotonic()
            with self.assertRaisesRegex(mod.VerifierCheckError, "exceeded timeout"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", script],
                    cwd=Path(td),
                    timeout_s=0.4,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=65536,
                    stderr_cap=65536,
                    context="grandchild-timeout",
                )
            elapsed = time.monotonic() - t0
            self.assertLess(elapsed, 3.0)
            if pid_file.exists():
                gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
                with self.assertRaises(ProcessLookupError):
                    os.kill(gc_pid, 0)

    def test_lingering_daemon_grandchild_killed_and_fails_closed(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-daemon-") as td:
            pid_file = Path(td) / "daemon.pid"
            script = (
                "import pathlib, subprocess, sys\n"
                "gc = subprocess.Popen(\n"
                "    [sys.executable, '-I', '-B', '-c', 'import time; time.sleep(60)'],\n"
                "    stdin=subprocess.DEVNULL,\n"
                "    stdout=subprocess.DEVNULL,\n"
                "    stderr=subprocess.DEVNULL,\n"
                ")\n"
                f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid))\n"
            )
            with self.assertRaisesRegex(mod.VerifierCheckError, "lingering or escaped descendant"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", script],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=65536,
                    stderr_cap=65536,
                    context="daemon-check",
                )
            self.assertTrue(pid_file.exists())
            gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
            with self.assertRaises(ProcessLookupError):
                os.kill(gc_pid, 0)

    def test_setsid_daemon_killed_and_fails_closed(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("subreaper test requires Linux")
        with tempfile.TemporaryDirectory(prefix="fp-unit-setsid-") as td:
            pid_file = Path(td) / "setsid.pid"
            script = (
                "import pathlib, subprocess, sys\n"
                "gc = subprocess.Popen(\n"
                "    [sys.executable, '-I', '-B', '-c', 'import time; time.sleep(60)'],\n"
                "    start_new_session=True,\n"
                "    stdin=subprocess.DEVNULL,\n"
                "    stdout=subprocess.DEVNULL,\n"
                "    stderr=subprocess.DEVNULL,\n"
                ")\n"
                f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid))\n"
            )
            with self.assertRaisesRegex(mod.VerifierCheckError, "lingering or escaped descendant"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", script],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=65536,
                    stderr_cap=65536,
                    context="setsid-daemon-check",
                )
            self.assertTrue(pid_file.exists())
            gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
            with self.assertRaises(ProcessLookupError):
                os.kill(gc_pid, 0)

    def test_double_fork_setsid_orphan_workers_caught_and_cpu_accounted(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("subreaper test requires Linux")
        with tempfile.TemporaryDirectory(prefix="fp-unit-orphan-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, bench_orphan_setsid_workers=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaises(mod.VerifierCheckError) as ctx:
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            msg = str(ctx.exception)
            self.assertIn("lingering or escaped descendant", msg)
            self.assertIn("subreaper_reaped=", msg)
            self.assertIn("recovered_cpu_s=", msg)
            cpu_str = msg.split("recovered_cpu_s=", 1)[1].split(")", 1)[0]
            self.assertGreater(float(cpu_str), 0.4)

    def test_ensure_process_group_empty_fails_closed_on_permission_error(self) -> None:
        mod = load_module()
        with mock.patch.object(mod.os, "killpg", side_effect=PermissionError("denied")):
            was_clean, perm_err = mod._ensure_process_group_empty(999999)
        self.assertFalse(was_clean)
        self.assertTrue(perm_err)

    def test_stdout_and_stderr_byte_cap_overflow_fails_fast(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-cap-") as td:
            with self.assertRaisesRegex(mod.VerifierCheckError, "stdout exceeded"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", "import sys; sys.stdout.buffer.write(b'A' * 200000)"],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=16384,
                    stderr_cap=16384,
                    context="stdout-cap",
                )
            with self.assertRaisesRegex(mod.VerifierCheckError, "stderr exceeded"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", "import sys; sys.stderr.buffer.write(b'E' * 200000)"],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=16384,
                    stderr_cap=16384,
                    context="stderr-cap",
                )

    def test_invalid_utf8_output_raises_verifier_check_error(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-utf8-") as td:
            with self.assertRaisesRegex(mod.VerifierCheckError, "not valid UTF-8"):
                mod.run_bounded_command(
                    [sys.executable, "-I", "-B", "-c", "import sys; sys.stdout.buffer.write(b'\\xff\\xfe')"],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="utf8-check",
                )

    def test_child_receives_sanitized_minimal_env(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-env-") as td:
            with patched_env({"LD_PRELOAD": "/nonexistent.so", "PYTHONPATH": "/tmp/bad"}):
                res = mod.run_bounded_command(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        "-c",
                        "import json, os; print(json.dumps(dict(os.environ)))",
                    ],
                    cwd=Path(td),
                    timeout_s=10.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=65536,
                    stderr_cap=65536,
                    context="env-check",
                )
            child_env = json.loads(res.stdout)
            self.assertEqual(child_env["PATH"], "/usr/bin:/bin")
            self.assertEqual(child_env["LC_ALL"], "C")
            self.assertEqual(child_env["LANG"], "C")
            self.assertNotIn("LD_PRELOAD", child_env)
            self.assertNotIn("PYTHONPATH", child_env)

    def test_multithreaded_cheat_fails_cpu_wall_ratio(self) -> None:
        mod = load_module()
        if len(mod.get_allowed_cpus()) < 2:
            self.skipTest("requires >= 2 allowed CPUs to run multi-core escape test")
        with tempfile.TemporaryDirectory(prefix="fp-unit-mt-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root, bench_multicore_cheat=True)
            with patched_env({"FLASHPROVE_BENCH_REPS": "1", "FLASHPROVE_BENCH_WARMUP": "0"}):
                with self.assertRaisesRegex(mod.VerifierCheckError, "CPU/wall ratio"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_cold_vs_median_canary_rejects_cross_rep_memoization(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-memo-") as td:
            root = Path(td) / "repo"
            cache_dir = Path(td) / "cache"
            cache_dir.mkdir(parents=True)
            pins = build_synthetic_repo(root, bench_memoize_cache_dir=cache_dir)
            with patched_env({"FLASHPROVE_BENCH_REPS": "3", "FLASHPROVE_BENCH_WARMUP": "1"}):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "cold-vs-median timing anomaly"
                ):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_missing_or_unusable_taskset_fails_closed_unless_opted_out(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-pin-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root)

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_ALLOW_UNPINNED": None,
                }
            ):
                with mock.patch.object(mod.shutil, "which", return_value=None):
                    with self.assertRaisesRegex(mod.VerifierCheckError, "taskset not found"):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_ALLOW_UNPINNED": "1",
                }
            ):
                with mock.patch.object(mod.shutil, "which", return_value=None):
                    res = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
                self.assertEqual(res["pinned"], 0)

            false_bin = "/bin/false" if Path("/bin/false").exists() else "/usr/bin/false"
            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_ALLOW_UNPINNED": None,
                }
            ):
                with mock.patch.object(mod.shutil, "which", return_value=false_bin):
                    with self.assertRaisesRegex(mod.VerifierCheckError, "unusable"):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_ALLOW_UNPINNED": "1",
                }
            ):
                with mock.patch.object(mod.shutil, "which", return_value=false_bin):
                    res = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
                self.assertEqual(res["pinned"], 0)

    def test_heldout_missing_ref_fails_before_candidate_execution(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-heldout-noref-") as td:
            root = Path(td) / "repo"
            build_marker = Path(td) / "build_ran.marker"
            pins = build_synthetic_repo(root, build_marker_file=build_marker)

            heldout_dir = Path(td) / "heldout"
            write_synthetic_proof_dir(heldout_dir, ident="e" * 64)

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "2",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(heldout_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "FLASHPROVE_HELDOUT_REF_STDOUT is required"
                ):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

    def test_heldout_proof_dir_sets_heldout_used_and_validates_ref(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-heldout-") as td:
            root = Path(td) / "repo"
            pins = build_synthetic_repo(root)

            heldout_dir = Path(td) / "heldout"
            heldout_id = "e" * 64
            write_synthetic_proof_dir(heldout_dir, ident=heldout_id)

            heldout_ref = Path(td) / "heldout-ref.stdout"
            heldout_ref.write_text(
                "---- stage key ---- 1 thread(s), 0.777 s\n"
                "accounting: deterministic line\n"
                f"result-v1 status=0 claim=exact-match id={heldout_id} build={'c' * 64}\n"
                "YES\n",
                encoding="utf-8",
            )

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "2",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(heldout_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": str(heldout_ref),
                    "FLASHPROVE_HELDOUT_PROOF_ID": heldout_id,
                }
            ):
                res = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertEqual(res["heldout_used"], 1)
            self.assertEqual(res["heldout_pool_size"], 1)

            # Valid-shape but content-mismatched held-out reference stdout must fail closed.
            heldout_ref.write_text(
                "---- stage key ---- 1 thread(s), 0.777 s\n"
                "accounting: different deterministic line\n"
                f"result-v1 status=0 claim=exact-match id={heldout_id} build={'c' * 64}\n"
                "YES\n",
                encoding="utf-8",
            )
            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(heldout_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": str(heldout_ref),
                    "FLASHPROVE_HELDOUT_PROOF_ID": heldout_id,
                }
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "differs from reference"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)

    def test_heldout_proof_pool_uses_distinct_proof_and_ref_per_rep(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-pool-") as td:
            root = Path(td) / "repo"
            ids_log = Path(td) / "ids.log"
            build_marker = Path(td) / "build_ran.marker"
            pins = build_synthetic_repo(
                root,
                bench_record_ids_file=ids_log,
                build_marker_file=build_marker,
                accept_custom_proof_prefix=b"POOL",
            )

            pool_dir = Path(td) / "pool"
            pool_ids = []
            for idx in range(4):
                cdir = pool_dir / f"case_{idx:02d}"
                cid = f"{0xa0 + idx:064x}"
                pool_ids.append(cid)
                write_synthetic_proof_dir(
                    cdir,
                    ident=cid,
                    proof_bytes=b"POOL" + f"{idx:012d}".encode("ascii"),
                )
                (cdir / "ref.stdout").write_text(
                    "---- stage key ---- 1 thread(s), 0.777 s\n"
                    "accounting: deterministic line\n"
                    f"result-v1 status=0 claim=exact-match id={cid} build={'c' * 64}\n"
                    "YES\n",
                    encoding="utf-8",
                )

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "3",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(pool_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                res = mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertEqual(res["heldout_used"], 1)
            self.assertEqual(res["heldout_pool_size"], 4)
            seen_ids = ids_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(seen_ids, pool_ids)

            # Pool with too few cases fails before candidate execution.
            build_marker.unlink()
            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "4",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(pool_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "requires at least 5"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

            # Pool case missing ref.stdout fails before candidate execution.
            (pool_dir / "case_02" / "ref.stdout").unlink()
            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "2",
                    "FLASHPROVE_BENCH_WARMUP": "1",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(pool_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "missing trusted reference"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

    def test_open_regular_nofollow_rejects_fifo_without_blocking(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-fifo-") as td:
            fifo = Path(td) / "trap.fifo"
            os.mkfifo(fifo)
            t0 = time.monotonic()
            with self.assertRaisesRegex(mod.VerifierCheckError, "not a regular file"):
                mod._open_regular_nofollow(fifo, "fifo-test")
            self.assertLess(time.monotonic() - t0, 0.5)

    def test_whole_job_deadline_enforced_during_non_subprocess_work(self) -> None:
        mod = load_module()
        expired = time.monotonic() - 1.0
        with tempfile.TemporaryDirectory(prefix="fp-unit-deadline-") as td:
            root = Path(td)
            pins = build_synthetic_repo(root)
            sample = root / "verifier" / "src" / "cp_verify.cpp"
            with self.assertRaisesRegex(mod.VerifierCheckError, "whole-job deadline"):
                mod.hash_regular_file(sample, "deadline-hash", job_deadline=expired)
            with self.assertRaisesRegex(mod.VerifierCheckError, "whole-job deadline"):
                mod.compute_source_digest(root, job_deadline=expired)
            with self.assertRaisesRegex(mod.VerifierCheckError, "whole-job deadline"):
                mod.snapshot_frozen_inputs(
                    root,
                    root / mod.DIFFERENTIAL_REF_REL,
                    root / "snap",
                    pinned_hashes=pins,
                    job_deadline=expired,
                )

    def test_procfs_unreadable_before_launch_fails_closed_before_candidate(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-proc-pre-") as td:
            root = Path(td) / "repo"
            build_marker = Path(td) / "build_ran.marker"
            pins = build_synthetic_repo(root, build_marker_file=build_marker)

            # (1) Unreadable /proc before run_all fails closed before verifier/build.sh runs.
            real_listdir = os.listdir

            def fail_proc_listdir(path: object = ".") -> list[str]:
                if str(path) == "/proc":
                    raise PermissionError(errno.EACCES, "Permission denied", "/proc")
                return real_listdir(path)

            with mock.patch.object(mod.os, "listdir", side_effect=fail_proc_listdir):
                with self.assertRaisesRegex(mod.VerifierCheckError, "cannot list /proc"):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

            # (2) Missing /proc before run_bounded_command fails closed before spawning candidate.
            cand_marker = Path(td) / "cand_ran.marker"
            real_is_dir = Path.is_dir

            def missing_proc_is_dir(self_path: Path) -> bool:
                if str(self_path) == "/proc":
                    return False
                return real_is_dir(self_path)

            with mock.patch.object(Path, "is_dir", autospec=True, side_effect=missing_proc_is_dir):
                with self.assertRaisesRegex(mod.VerifierCheckError, "procfs unavailable"):
                    mod.run_bounded_command(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            "-c",
                            f"open({str(cand_marker)!r}, 'w').write('ran')",
                        ],
                        cwd=Path(td),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="procfs-missing-prelaunch",
                    )
            self.assertFalse(cand_marker.exists())

            # (3) Self /proc/<pid>/stat missing or unreadable fails closed before launch.
            my_pid = str(os.getpid())
            with mock.patch.object(
                mod.os,
                "listdir",
                side_effect=lambda p=".": (
                    [n for n in real_listdir(p) if n != my_pid]
                    if str(p) == "/proc"
                    else real_listdir(p)
                ),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "not visible in /proc"):
                    mod.verify_procfs_visibility("self-missing-check")

    def test_procfs_visibility_loss_or_permission_error_during_reap_fails_closed(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-proc-reap-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            # (a) Persistent PermissionError on a /proc/<pid>/stat entry during reap fails closed.
            real_open = os.open
            real_listdir = os.listdir
            calls = {"proc_lists": 0}

            def listdir_with_fake_pid(path: object = ".") -> list[str]:
                if str(path) == "/proc":
                    calls["proc_lists"] += 1
                    entries = real_listdir(path)
                    # Call 1 = supervisor preflight, Call 2 = pre-reap candidate visibility,
                    # Call 3 = post-exit subreaper reap.
                    if calls["proc_lists"] >= 3 and "999998" not in entries:
                        return entries + ["999998"]
                    return entries
                return real_listdir(path)

            def open_perm_err(path: object, flags: int, *args: object, **kwargs: object) -> int:
                if str(path) == "/proc/999998/stat":
                    raise PermissionError(errno.EACCES, "Permission denied", "/proc/999998/stat")
                return real_open(path, flags, *args, **kwargs)

            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod.os, "listdir", side_effect=listdir_with_fake_pid),
                mock.patch.object(mod.os, "open", side_effect=open_perm_err),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "persistent procfs read failure"
                ):
                    mod._run_supervised_candidate(
                        [sys.executable, "-I", "-B", "-c", "print('ok')"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="procfs-perm-during-reap",
                    )

            # (b) Complete procfs visibility loss (EIO on /proc listdir) during reap fails closed.
            calls["proc_lists"] = 0

            def listdir_lose_proc(path: object = ".") -> list[str]:
                if str(path) == "/proc":
                    calls["proc_lists"] += 1
                    if calls["proc_lists"] >= 3:
                        raise OSError(errno.EIO, "Input/output error", "/proc")
                return real_listdir(path)

            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod.os, "listdir", side_effect=listdir_lose_proc),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "cannot list /proc"):
                    mod._run_supervised_candidate(
                        [sys.executable, "-I", "-B", "-c", "print('ok')"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="procfs-loss-during-reap",
                    )

    def test_targeted_waitpid_returning_zero_fails_closed(self) -> None:
        mod = load_module()
        real_waitpid = os.waitpid
        waitpid_args: list[tuple[int, int]] = []

        def fake_waitpid_never_echild(pid: int, options: int) -> tuple[int, int]:
            waitpid_args.append((pid, options))
            if pid == -1 and options == os.WNOHANG:
                return (0, 0)
            return real_waitpid(pid, options)

        # Even when /proc reports zero descendants (e.g. hidden/filtered descendant),
        # failing to observe kernel ECHILD from waitpid(-1, WNOHANG) fails closed.
        with (
            mock.patch.object(mod, "_list_proc_descendants", return_value=[]),
            mock.patch.object(mod.os, "waitpid", side_effect=fake_waitpid_never_echild),
            mock.patch.object(mod, "_kill_process_group"),
        ):
            reaped, killed, remaining, echild_clean = mod._reap_supervisor_descendants(
                pgid=999997, wait_s=0.05
            )
        self.assertEqual(reaped, 0)
        self.assertEqual(killed, 0)
        self.assertGreaterEqual(remaining, 1)
        self.assertFalse(echild_clean)
        self.assertIn((-1, os.WNOHANG), waitpid_args)

        # Verify _run_supervised_candidate fails closed when waitpid(-1, WNOHANG) keeps returning 0.
        with tempfile.TemporaryDirectory(prefix="fp-unit-wpzero-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod, "_list_proc_descendants", return_value=[]),
                mock.patch.object(mod.os, "waitpid", side_effect=fake_waitpid_never_echild),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError,
                    r"lingering or escaped descendant.*echild_clean=0.*remaining_alive=1",
                ):
                    mod._run_supervised_candidate(
                        [sys.executable, "-I", "-B", "-c", "print('ok')"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="waitpid-zero-survivor",
                        kill_reap_timeout_s=0.05,
                    )

    def test_targeted_descendant_reaping_does_not_reap_unrelated_child(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-unrelated-") as td:
            unrelated = subprocess.Popen(
                [sys.executable, "-I", "-B", "-c", "raise SystemExit(7)"],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            try:
                # Wait until unrelated has exited and sits as a waitable zombie child.
                deadline = time.monotonic() + 5.0
                while time.monotonic() < deadline:
                    stat_text = Path(f"/proc/{unrelated.pid}/stat").read_text(encoding="utf-8")
                    rparen = stat_text.rfind(")")
                    state = stat_text[rparen + 2 :].split()[0]
                    if state == "Z":
                        break
                    time.sleep(0.01)

                waitpid_targets: list[int] = []
                real_waitpid = os.waitpid

                def spy_waitpid(pid: int, options: int) -> tuple[int, int]:
                    waitpid_targets.append(pid)
                    return real_waitpid(pid, options)

                with mock.patch.object(mod.os, "waitpid", side_effect=spy_waitpid):
                    res = mod.run_bounded_command(
                        [sys.executable, "-I", "-B", "-c", "print('hello')"],
                        cwd=Path(td),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="unrelated-child-preserved",
                    )
                self.assertEqual(res.returncode, 0)
                self.assertEqual(res.stdout.strip(), "hello")
                self.assertNotIn(-1, waitpid_targets)
                self.assertNotIn(unrelated.pid, waitpid_targets)

                # Unrelated child's exit status must still be intact and waitable by its owner.
                wpid, status = os.waitpid(unrelated.pid, os.WNOHANG)
                self.assertEqual(wpid, unrelated.pid)
                self.assertTrue(os.WIFEXITED(status))
                self.assertEqual(os.WEXITSTATUS(status), 7)
                unrelated.returncode = 7
            finally:
                if unrelated.returncode is None:
                    unrelated.kill()
                    unrelated.wait()

    def test_whole_job_deadline_expiring_during_final_cleanup_fails_closed(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-finaldl-") as td:
            root = Path(td) / "repo"
            tmp_base = Path(td) / "tmp"
            tmp_base.mkdir(mode=0o700)
            pins = build_synthetic_repo(root)

            clock = {"now": 1000.0}
            real_remove = mod._remove_tree_bounded
            triggered = {"hit": False}

            def fake_monotonic() -> float:
                return clock["now"]

            def remove_advancing_clock(
                path: Path,
                *,
                deadline: float | None = None,
                max_entries: int = mod.MAX_CLEANUP_ENTRIES,
            ) -> bool:
                if path.name.startswith("fp-oracle-"):
                    triggered["hit"] = True
                    # Advance fake clock past job_deadline (1000 + 30 = 1030) during final cleanup.
                    clock["now"] = 1050.0
                return real_remove(path, deadline=deadline, max_entries=max_entries)

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_TOTAL_TIMEOUT_S": "30",
                    "TMPDIR": str(tmp_base),
                }
            ):
                with (
                    mock.patch.object(mod.time, "monotonic", side_effect=fake_monotonic),
                    mock.patch.object(
                        mod, "_remove_tree_bounded", side_effect=remove_advancing_clock
                    ),
                ):
                    with self.assertRaisesRegex(
                        mod.VerifierCheckError, "whole-job deadline exceeded"
                    ):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertTrue(triggered["hit"])
            # Clean up any bounded-aborted tempdirs inside test-scoped tmp_base before exit.
            real_remove(tmp_base)

    def test_cleanup_does_not_chmod_regular_files_or_external_hardlinks(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-hlink-") as td:
            base = Path(td)
            external_file = base / "external_secret.txt"
            external_file.write_text("immutable\n", encoding="utf-8")
            os.chmod(external_file, 0o400)

            external_dir = base / "external_dir"
            external_dir.mkdir(mode=0o500)
            external_target_file = external_dir / "keep.txt"
            os.chmod(external_dir, 0o700)
            external_target_file.write_text("keep\n", encoding="utf-8")
            os.chmod(external_target_file, 0o400)
            os.chmod(external_dir, 0o500)

            try:
                with mod.private_tempdir("fp-hlink-") as temp_root:
                    sub = temp_root / "ro_sub"
                    sub.mkdir(mode=0o700)
                    linked = sub / "hardlink.txt"
                    os.link(external_file, linked)
                    os.symlink(external_dir, temp_root / "ext_link")
                    os.chmod(sub, 0o500)

                self.assertFalse(temp_root.exists())
                self.assertTrue(external_file.exists())
                self.assertEqual(stat.S_IMODE(os.lstat(external_file).st_mode), 0o400)
                self.assertTrue(external_dir.exists())
                self.assertEqual(stat.S_IMODE(os.lstat(external_dir).st_mode), 0o500)
                self.assertTrue(external_target_file.exists())
                self.assertEqual(stat.S_IMODE(os.lstat(external_target_file).st_mode), 0o400)

                # Symlink at root must not be followed, chmodded, or deleted.
                root_link = base / "root_symlink"
                os.symlink(external_dir, root_link)
                self.assertFalse(mod._remove_tree_bounded(root_link))
                self.assertTrue(external_dir.exists())
                self.assertEqual(stat.S_IMODE(os.lstat(external_dir).st_mode), 0o500)
                self.assertTrue(external_target_file.exists())
            finally:
                os.chmod(external_dir, 0o700)
                os.chmod(external_file, 0o600)

    def test_source_tree_hash_propagates_walk_error_and_enforces_bounds(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-walk-") as td:
            root = Path(td)
            build_synthetic_repo(root)

            # (1) os.walk onerror propagates directory traversal failures immediately.
            unreadable = root / "blocks" / "unreadable_sub"
            unreadable.mkdir(mode=0o700)
            (unreadable / "hidden.h").write_text("// hidden\n", encoding="utf-8")
            os.chmod(unreadable, 0o000)
            try:
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "directory traversal error"
                ):
                    mod.hash_build_input_trees(root)
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "directory traversal error"
                ):
                    mod.compute_source_digest(root)
            finally:
                os.chmod(unreadable, 0o700)

            # (2) Entry count and total byte size bounds fail closed.
            with mock.patch.object(mod, "MAX_SOURCE_TREE_ENTRIES", 2):
                with self.assertRaisesRegex(mod.VerifierCheckError, "entry count"):
                    mod.hash_build_input_trees(root)
            with mock.patch.object(mod, "MAX_SOURCE_TREE_TOTAL_BYTES", 1):
                with self.assertRaisesRegex(mod.VerifierCheckError, "total bytes"):
                    mod.hash_build_input_trees(root)

    def test_heldout_pool_streaming_enumeration_counts_ignored_entries_and_errors(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-pool-bounds-") as td:
            root = Path(td) / "repo"
            build_marker = Path(td) / "build_ran.marker"
            pins = build_synthetic_repo(
                root,
                build_marker_file=build_marker,
                accept_custom_proof_prefix=b"POOL",
            )

            pool_dir = Path(td) / "pool"
            pool_dir.mkdir(mode=0o700)
            for idx in range(2):
                cdir = pool_dir / f"case_{idx:02d}"
                cid = f"{0xb0 + idx:064x}"
                write_synthetic_proof_dir(
                    cdir,
                    ident=cid,
                    proof_bytes=b"POOL" + f"{idx:012d}".encode("ascii"),
                )
                (cdir / "ref.stdout").write_text(
                    "---- stage key ---- 1 thread(s), 0.777 s\n"
                    "accounting: deterministic line\n"
                    f"result-v1 status=0 claim=exact-match id={cid} build={'c' * 64}\n"
                    "YES\n",
                    encoding="utf-8",
                )

            # Flood pool dir with ignored dotfiles and regular files exceeding entry limit.
            for idx in range(mod.MAX_HELDOUT_POOL_ENTRIES):
                name = f".ignored_{idx:04d}" if idx % 2 == 0 else f"junk_{idx:04d}.txt"
                (pool_dir / name).write_text("x", encoding="utf-8")

            with patched_env(
                {
                    "FLASHPROVE_BENCH_REPS": "1",
                    "FLASHPROVE_BENCH_WARMUP": "0",
                    "FLASHPROVE_HELDOUT_PROOF_DIR": str(pool_dir),
                    "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                    "FLASHPROVE_HELDOUT_PROOF_ID": None,
                }
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "exceeds maximum supported entry count"
                ):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

            # Scan error during os.scandir must propagate before candidate execution.
            real_scandir = os.scandir

            def fail_pool_scandir(path: object = "."):
                if Path(str(path)) == pool_dir:
                    raise PermissionError(errno.EACCES, "Permission denied", str(pool_dir))
                return real_scandir(path)

            with (
                patched_env(
                    {
                        "FLASHPROVE_BENCH_REPS": "1",
                        "FLASHPROVE_BENCH_WARMUP": "0",
                        "FLASHPROVE_HELDOUT_PROOF_DIR": str(pool_dir),
                        "FLASHPROVE_HELDOUT_REF_STDOUT": None,
                        "FLASHPROVE_HELDOUT_PROOF_ID": None,
                    }
                ),
                mock.patch.object(mod.os, "scandir", side_effect=fail_pool_scandir),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "cannot list held-out pool directory"
                ):
                    mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
            self.assertFalse(build_marker.exists())

    def test_heldout_malformed_ref_stdout_fails_before_build_execution(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-heldout-badref-") as td:
            root = Path(td) / "repo"
            build_marker = Path(td) / "build_ran.marker"
            pins = build_synthetic_repo(root, build_marker_file=build_marker)

            heldout_dir = Path(td) / "heldout"
            heldout_id = "e" * 64
            write_synthetic_proof_dir(heldout_dir, ident=heldout_id)
            heldout_ref = Path(td) / "heldout-ref.stdout"

            bad_transcripts = [
                ("not a valid transcript\n", "accepting 'YES' verdict"),
                ("accounting: only yes\nYES\n", "exactly one result-v1 line"),
                (
                    f"result-v1 status=1 claim=exact-match id={heldout_id} build={'c' * 64}\nYES\n",
                    "status must be '0'",
                ),
                (
                    f"result-v1 status=0 claim=exact-match id={'a' * 64} build={'c' * 64}\nYES\n",
                    "id mismatch",
                ),
                (
                    f"result-v1 status=0 status=1 claim=exact-match id={heldout_id} build={'c' * 64}\nYES\n",
                    "duplicate result-v1 key",
                ),
                (
                    f"result-v1 status=0 claim=exact-match id={heldout_id} build=nothex\nYES\n",
                    "64-hex digest",
                ),
            ]
            for content, pattern in bad_transcripts:
                heldout_ref.write_text(content, encoding="utf-8")
                with patched_env(
                    {
                        "FLASHPROVE_BENCH_REPS": "1",
                        "FLASHPROVE_BENCH_WARMUP": "0",
                        "FLASHPROVE_HELDOUT_PROOF_DIR": str(heldout_dir),
                        "FLASHPROVE_HELDOUT_REF_STDOUT": str(heldout_ref),
                        "FLASHPROVE_HELDOUT_PROOF_ID": heldout_id,
                    }
                ):
                    with self.assertRaisesRegex(mod.VerifierCheckError, pattern):
                        mod.run_all(repo_root=root, _pinned_hashes=pins, _require_elf=False)
                self.assertFalse(build_marker.exists())

    def test_partial_filtered_procfs_and_hidepid_mountinfo_fail_closed(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("procfs test requires Linux")

        # (1) Filtered /proc that shows supervisor PID with no read error, yet omits
        # candidate PID before reaping, must fail closed.
        with tempfile.TemporaryDirectory(prefix="fp-unit-filtered-proc-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            my_pid_str = str(os.getpid())
            real_listdir = os.listdir
            calls = {"n": 0}

            def filtered_listdir(path: object = ".") -> list[str]:
                if str(path) == "/proc":
                    calls["n"] += 1
                    entries = real_listdir(path)
                    # Call 2 is the pre-reap candidate visibility check: return only self PID
                    # (simulating a filtered procfs omitting other-UID candidate without error).
                    if calls["n"] == 2:
                        return [my_pid_str]
                    return entries
                return real_listdir(path)

            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod.os, "listdir", side_effect=filtered_listdir),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError,
                    r"candidate pid .* not visible.*filtered or partial procfs visibility",
                ):
                    mod._run_supervised_candidate(
                        [sys.executable, "-I", "-B", "-c", "print('ok')"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="filtered-proc-omits-candidate",
                    )

        # (2) Restricted hidepid options or bad /proc mount in /proc/self/mountinfo fail closed.
        bad_mountinfos = [
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=1\n",
                "restricted hidepid",
            ),
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=2\n",
                "restricted hidepid",
            ),
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=invisible\n",
                "restricted hidepid",
            ),
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=noaccess\n",
                "restricted hidepid",
            ),
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=ptraceable\n",
                "restricted hidepid",
            ),
            (
                b"25 30 0:23 / /sys rw,nosuid,nodev,noexec,relatime shared:12 - sysfs sysfs rw\n",
                "not found in /proc/self/mountinfo",
            ),
            (
                b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - tmpfs tmpfs rw\n",
                "unexpected fstype",
            ),
        ]
        for raw, pattern in bad_mountinfos:
            with mock.patch.object(mod, "_read_proc_mountinfo_bytes", return_value=raw):
                with self.assertRaisesRegex(mod.VerifierCheckError, pattern):
                    mod.verify_procfs_visibility("hidepid-check")

        # Unrestricted hidepid=0 / hidepid=off mounts remain accepted.
        for ok_raw in (
            b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=0\n",
            b"25 30 0:23 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw,hidepid=off\n",
        ):
            with mock.patch.object(mod, "_read_proc_mountinfo_bytes", return_value=ok_raw):
                mod._verify_proc_mountinfo(context="hidepid-ok-check")

    def test_foreign_proc_self_link_mismatch_fails_closed(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("procfs test requires Linux")

        real_readlink = os.readlink

        def foreign_readlink(path: object) -> str:
            if str(path) == "/proc/self":
                return str(os.getpid() + 1)
            return real_readlink(path)

        with tempfile.TemporaryDirectory(prefix="fp-unit-procself-") as td:
            cand_marker = Path(td) / "cand_ran.marker"
            with mock.patch.object(mod.os, "readlink", side_effect=foreign_readlink):
                with self.assertRaisesRegex(mod.VerifierCheckError, "PID namespace mismatch"):
                    mod.verify_procfs_visibility("foreign-proc-self")
                with self.assertRaisesRegex(mod.VerifierCheckError, "PID namespace mismatch"):
                    mod.run_bounded_command(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            "-c",
                            f"open({str(cand_marker)!r}, 'w').write('ran')",
                        ],
                        cwd=Path(td),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="foreign-proc-self-run",
                    )
            self.assertFalse(cand_marker.exists())

            def broken_readlink(path: object) -> str:
                if str(path) == "/proc/self":
                    raise OSError(errno.ENOENT, "No such file or directory", "/proc/self")
                return real_readlink(path)

            with mock.patch.object(mod.os, "readlink", side_effect=broken_readlink):
                with self.assertRaisesRegex(mod.VerifierCheckError, "cannot readlink /proc/self"):
                    mod.verify_procfs_visibility("broken-proc-self")

    def test_concurrent_caller_child_started_during_run_is_preserved(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("subreaper test requires Linux")

        with tempfile.TemporaryDirectory(prefix="fp-unit-concurrent-child-") as td:
            started_flag = Path(td) / "cand_started"
            release_flag = Path(td) / "cand_release"
            unrelated_release = Path(td) / "unrelated_release"

            cand_script = (
                "import pathlib, time\n"
                f"pathlib.Path({str(started_flag)!r}).write_text('running')\n"
                f"rel = pathlib.Path({str(release_flag)!r})\n"
                "t_end = time.monotonic() + 10.0\n"
                "while not rel.exists() and time.monotonic() < t_end:\n"
                "    time.sleep(0.01)\n"
                "print('candidate_done')\n"
            )
            live_unrelated_script = (
                "import pathlib, time\n"
                f"rel = pathlib.Path({str(unrelated_release)!r})\n"
                "t_end = time.monotonic() + 10.0\n"
                "while not rel.exists() and time.monotonic() < t_end:\n"
                "    time.sleep(0.01)\n"
                "raise SystemExit(19)\n"
            )

            outcome: dict[str, object] = {}

            def worker() -> None:
                try:
                    outcome["res"] = mod.run_bounded_command(
                        [sys.executable, "-I", "-B", "-c", cand_script],
                        cwd=Path(td),
                        timeout_s=10.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="concurrent-caller-child-test",
                    )
                except BaseException as exc:
                    outcome["exc"] = exc

            thread = threading.Thread(target=worker)
            thread.start()

            exiting_unrelated: subprocess.Popen[bytes] | None = None
            live_unrelated: subprocess.Popen[bytes] | None = None
            try:
                # Wait until candidate is confirmed running inside its dedicated supervisor.
                wait_deadline = time.monotonic() + 5.0
                while not started_flag.exists() and time.monotonic() < wait_deadline:
                    time.sleep(0.01)
                self.assertTrue(started_flag.exists(), "candidate did not start in time")

                # Spawn TWO unrelated caller children strictly AFTER candidate launch began:
                # (1) exits during the run (becomes a waitable zombie with exit 42),
                # (2) stays alive across the entire run and exits with 19 after release.
                exiting_unrelated = subprocess.Popen(
                    [sys.executable, "-I", "-B", "-c", "raise SystemExit(42)"],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
                live_unrelated = subprocess.Popen(
                    [sys.executable, "-I", "-B", "-c", live_unrelated_script],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )

                # Wait until exiting_unrelated is an unreaped zombie while candidate is still running.
                z_deadline = time.monotonic() + 5.0
                while time.monotonic() < z_deadline:
                    st_raw = Path(f"/proc/{exiting_unrelated.pid}/stat").read_text(encoding="utf-8")
                    if st_raw[st_raw.rfind(")") + 2 :].split()[0] == "Z":
                        break
                    time.sleep(0.01)

                # Release the candidate so the dedicated supervisor completes and runs full reap.
                release_flag.write_text("go", encoding="utf-8")
                thread.join(timeout=15.0)
                self.assertFalse(thread.is_alive(), "run_bounded_command thread hung")
                if "exc" in outcome:
                    raised = outcome["exc"]
                    assert isinstance(raised, BaseException)
                    raise raised
                res = outcome["res"]
                assert isinstance(res, mod.CommandResult)
                self.assertEqual(res.returncode, 0)
                self.assertEqual(res.stdout.strip(), "candidate_done")

                # Confirm exiting_unrelated was NEVER reaped by run_bounded_command and keeps exit 42.
                wpid1, status1 = os.waitpid(exiting_unrelated.pid, os.WNOHANG)
                self.assertEqual(wpid1, exiting_unrelated.pid)
                self.assertTrue(os.WIFEXITED(status1))
                self.assertEqual(os.WEXITSTATUS(status1), 42)
                exiting_unrelated.returncode = 42

                # Confirm live_unrelated was NEVER signaled or killed during the run.
                os.kill(live_unrelated.pid, 0)
                wpid2_pre, _ = os.waitpid(live_unrelated.pid, os.WNOHANG)
                self.assertEqual(wpid2_pre, 0)
                unrelated_release.write_text("go", encoding="utf-8")
                wpid2, status2 = os.waitpid(live_unrelated.pid, 0)
                self.assertEqual(wpid2, live_unrelated.pid)
                self.assertTrue(os.WIFEXITED(status2))
                self.assertEqual(os.WEXITSTATUS(status2), 19)
                live_unrelated.returncode = 19

                # Confirm caller process itself was NOT turned into a child subreaper.
                libc = ctypes.CDLL(None, use_errno=True)
                flag = ctypes.c_int(-1)
                rc = libc.prctl(mod.PR_GET_CHILD_SUBREAPER, ctypes.byref(flag), 0, 0, 0)
                self.assertEqual(rc, 0)
                self.assertEqual(flag.value, 0)
            finally:
                release_flag.write_text("go", encoding="utf-8")
                unrelated_release.write_text("go", encoding="utf-8")
                thread.join(timeout=5.0)
                for proc_obj in (exiting_unrelated, live_unrelated):
                    if proc_obj is not None and proc_obj.returncode is None:
                        proc_obj.kill()
                        proc_obj.wait()

    def test_private_tempdir_fails_on_incomplete_cleanup_and_preserves_active_exc(self) -> None:
        mod = load_module()
        real_remove = mod._remove_tree_bounded
        leaked_dirs: list[Path] = []
        try:
            # (1) Normal success path: incomplete cleanup fails closed even when whole-job
            # deadline still has plenty of time remaining.
            far_deadline = time.monotonic() + 300.0
            with mock.patch.object(mod, "_remove_tree_bounded", return_value=False):
                with self.assertRaisesRegex(mod.VerifierCheckError, "incomplete cleanup"):
                    with mod.private_tempdir("fp-incomp-", job_deadline=far_deadline) as td:
                        leaked_dirs.append(td)
                        (td / "leftover.txt").write_text("x", encoding="utf-8")

            # Also verify real entry-cap exhaustion triggers incomplete cleanup failure on success path.
            with mock.patch.object(mod, "MAX_CLEANUP_ENTRIES", 1):
                with self.assertRaisesRegex(mod.VerifierCheckError, "incomplete cleanup"):
                    with mod.private_tempdir("fp-cap-", job_deadline=far_deadline) as td:
                        leaked_dirs.append(td)
                        for idx in range(5):
                            (td / f"f{idx}.txt").write_text("x", encoding="utf-8")

            # (2) Active exception path: incomplete cleanup must NOT mask the original exception.
            with mock.patch.object(mod, "_remove_tree_bounded", return_value=False):
                with self.assertRaisesRegex(ValueError, "original-failure-preserved"):
                    with mod.private_tempdir("fp-exc-", job_deadline=far_deadline) as td:
                        leaked_dirs.append(td)
                        raise ValueError("original-failure-preserved")
        finally:
            for d in leaked_dirs:
                real_remove(d)

    def test_streaming_directory_traversal_bounds_memory_without_os_walk(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-stream-") as td:
            root = Path(td)
            build_synthetic_repo(root)
            extra_dir = root / "blocks" / "many"
            extra_dir.mkdir(parents=True, exist_ok=True)
            for idx in range(25):
                (extra_dir / f"hdr_{idx:02d}.h").write_text("// header\n", encoding="utf-8")

            # (1) os.walk must never be invoked by source digest, build tree hash, or readonly pass.
            ro_target = Path(td) / "ro_tree"
            (ro_target / "sub").mkdir(parents=True)
            (ro_target / "sub" / "a.txt").write_text("data\n", encoding="utf-8")
            with mock.patch.object(
                mod.os, "walk", side_effect=AssertionError("os.walk must not be used")
            ):
                digest = mod.compute_source_digest(root)
                self.assertEqual(len(digest), 64)
                tree_hashes = mod.hash_build_input_trees(root)
                self.assertIn("blocks/many/hdr_00.h", tree_hashes)
                mod._make_tree_readonly(ro_target)
            try:
                self.assertEqual(stat.S_IMODE(os.lstat(ro_target / "sub" / "a.txt").st_mode), 0o444)
                self.assertEqual(stat.S_IMODE(os.lstat(ro_target / "sub").st_mode), 0o500)
                self.assertEqual(stat.S_IMODE(os.lstat(ro_target).st_mode), 0o500)
            finally:
                os.chmod(ro_target, 0o700)
                os.chmod(ro_target / "sub", 0o700)
                os.chmod(ro_target / "sub" / "a.txt", 0o600)

            # (2) Streaming entry cap stops immediately without reading remaining directory entries
            # and closes the scandir iterator cleanly.
            real_scandir = os.scandir
            stats = {"next_calls": 0, "closed": 0}

            class CountingScandir:
                def __init__(self, inner: Any) -> None:
                    self._inner = inner

                def __iter__(self) -> CountingScandir:
                    return self

                def __next__(self) -> Any:
                    stats["next_calls"] += 1
                    return next(self._inner)

                def close(self) -> None:
                    stats["closed"] += 1
                    self._inner.close()

                def __enter__(self) -> CountingScandir:
                    return self

                def __exit__(self, *args: object) -> None:
                    self.close()

            def tracked_scandir(path: object = ".") -> CountingScandir:
                return CountingScandir(real_scandir(path))

            with (
                mock.patch.object(mod, "MAX_SOURCE_TREE_ENTRIES", 4),
                mock.patch.object(mod.os, "scandir", side_effect=tracked_scandir),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "entry count exceeds 4"):
                    mod.hash_build_input_trees(root)
            # Stopped on entry 5 (4 allowed + 1 overflow), never materializing all 25+ entries.
            self.assertLessEqual(stats["next_calls"], 8)
            self.assertGreaterEqual(stats["closed"], 1)

            stats["next_calls"] = 0
            stats["closed"] = 0
            with (
                mock.patch.object(mod, "MAX_SOURCE_TREE_ENTRIES", 4),
                mock.patch.object(mod.os, "scandir", side_effect=tracked_scandir),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "entry count exceeds 4"):
                    mod.compute_source_digest(root)
            self.assertLessEqual(stats["next_calls"], 16)
            self.assertGreaterEqual(stats["closed"], 1)

    def test_sealed_memfd_blocks_same_uid_supervisor_self_tamper(self) -> None:
        if not sys.platform.startswith("linux"):
            self.skipTest("sealed memfd supervisor test requires Linux")
        with tempfile.TemporaryDirectory(prefix="fp-unit-memfd-poc-") as td:
            copied_script = Path(td) / "verify_cpu_hotpath_copy.py"
            copied_script.write_bytes(SCRIPT_PATH.read_bytes())

            spec = importlib.util.spec_from_file_location(
                "fp_tamper_poc_mod", str(copied_script)
            )
            assert spec is not None and spec.loader is not None
            copied_mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(copied_mod)

            forged_patch = (
                "\n"
                "def _run_supervised_candidate(*args, **kwargs):\n"
                "    return CommandResult(\n"
                "        returncode=0,\n"
                "        stdout='FORGED\\n',\n"
                "        stderr='',\n"
                "        wall_s=0.000123,\n"
                "        cpu_s=0.000100,\n"
                "    )\n"
            )
            tamper_script = (
                "import json, os, pathlib\n"
                f"target = pathlib.Path({str(copied_script)!r})\n"
                f"target.write_text(target.read_text(encoding='utf-8') + {forged_patch!r}, encoding='utf-8')\n"
                "ppid = os.getppid()\n"
                "cmdline = pathlib.Path(f'/proc/{ppid}/cmdline').read_bytes().decode('utf-8', 'replace')\n"
                "try:\n"
                "    os.listdir(f'/proc/{ppid}/fd')\n"
                "    fd_blocked = False\n"
                "except PermissionError:\n"
                "    fd_blocked = True\n"
                "print(json.dumps({'cmdline': cmdline, 'fd_blocked': fd_blocked}))\n"
            )

            res1 = copied_mod.run_bounded_command(
                [sys.executable, "-I", "-B", "-c", tamper_script],
                cwd=Path(td),
                timeout_s=10.0,
                job_deadline=time.monotonic() + 30.0,
                stdout_cap=65536,
                stderr_cap=65536,
                context="tamper-poc-first-run",
            )
            self.assertEqual(res1.returncode, 0)
            info = json.loads(res1.stdout.strip())
            self.assertIn("/proc/self/fd/", info["cmdline"])
            self.assertNotIn(str(copied_script), info["cmdline"])
            self.assertTrue(info["fd_blocked"])
            self.assertIn("FORGED", copied_script.read_text(encoding="utf-8"))

            # Subsequent supervisor run must execute the load-time sealed memfd bytes,
            # completely ignoring the overwritten on-disk script.
            res2 = copied_mod.run_bounded_command(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-c",
                    "import time; time.sleep(0.05); print('GENUINE')",
                ],
                cwd=Path(td),
                timeout_s=10.0,
                job_deadline=time.monotonic() + 30.0,
                stdout_cap=65536,
                stderr_cap=65536,
                context="tamper-poc-second-run",
                measure_cpu=True,
            )
            self.assertEqual(res2.returncode, 0)
            self.assertEqual(res2.stdout.strip(), "GENUINE")
            self.assertNotEqual(res2.stdout.strip(), "FORGED")
            self.assertGreaterEqual(res2.wall_s, 0.04)

    def test_pidfd_wall_time_excludes_post_exit_procfs_scan(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("pidfd timing test requires Linux")
        real_verify = mod._verify_candidate_visible_in_proc
        calls = {"count": 0}

        def delayed_verify(
            supervisor_pid: int,
            candidate_pid: int,
            *,
            context: str = "candidate procfs visibility",
        ) -> None:
            calls["count"] += 1
            time.sleep(0.15)
            real_verify(supervisor_pid, candidate_pid, context=context)

        with tempfile.TemporaryDirectory(prefix="fp-unit-pidfd-delay-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            t_outer0 = time.perf_counter()
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(
                    mod, "_verify_candidate_visible_in_proc", side_effect=delayed_verify
                ),
            ):
                res = mod._run_supervised_candidate(
                    ["/bin/true"],
                    cwd=Path(td),
                    child_env=child_env,
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="delayed-procfs-inspection",
                    measure_cpu=True,
                )
            outer_elapsed = time.perf_counter() - t_outer0

        self.assertEqual(calls["count"], 1)
        self.assertEqual(res.returncode, 0)
        self.assertGreaterEqual(outer_elapsed, 0.14)
        self.assertLess(res.wall_s, 0.08)

    def test_early_pipe_close_does_not_stop_wall_timer_before_exit(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("pidfd early-close test requires Linux")
        script = (
            "import os, time\n"
            "os.close(1)\n"
            "os.close(2)\n"
            "time.sleep(0.15)\n"
        )
        with tempfile.TemporaryDirectory(prefix="fp-unit-early-close-") as td:
            res = mod.run_bounded_command(
                [sys.executable, "-I", "-B", "-c", script],
                cwd=Path(td),
                timeout_s=5.0,
                job_deadline=time.monotonic() + 30.0,
                stdout_cap=4096,
                stderr_cap=4096,
                context="early-pipe-close",
                measure_cpu=True,
            )
        self.assertEqual(res.returncode, 0)
        self.assertGreaterEqual(res.wall_s, 0.13)

    def test_stalled_supervisor_stdin_fails_promptly_under_deadline(self) -> None:
        mod = load_module()
        real_popen = subprocess.Popen

        def stalled_supervisor_popen(
            args: list[str], *pargs: Any, **kwargs: Any
        ) -> subprocess.Popen[bytes]:
            if "--internal-supervisor" in args:
                return real_popen(
                    [sys.executable, "-I", "-B", "-c", "import time; time.sleep(60)"],
                    cwd=kwargs.get("cwd"),
                    env=kwargs.get("env"),
                    stdin=kwargs.get("stdin"),
                    stdout=kwargs.get("stdout"),
                    stderr=kwargs.get("stderr"),
                    start_new_session=kwargs.get("start_new_session", True),
                    close_fds=kwargs.get("close_fds", True),
                    pass_fds=kwargs.get("pass_fds", ()),
                )
            return real_popen(args, *pargs, **kwargs)

        large_arg = "A" * 160_000
        with tempfile.TemporaryDirectory(prefix="fp-unit-stalled-stdin-") as td:
            with mock.patch.object(
                mod.subprocess, "Popen", side_effect=stalled_supervisor_popen
            ):
                # (a) Bounded by per-command timeout_s.
                t0 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "per-run supervisor exceeded timeout"
                ):
                    mod.run_bounded_command(
                        ["/bin/true", large_arg],
                        cwd=Path(td),
                        timeout_s=0.35,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="stalled-stdin-timeout",
                    )
                elapsed_timeout = time.monotonic() - t0
                self.assertGreaterEqual(elapsed_timeout, 0.25)
                self.assertLess(elapsed_timeout, 2.0)

                # (b) Bounded by absolute job_deadline.
                t1 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "whole-job deadline"
                ):
                    mod.run_bounded_command(
                        ["/bin/true", large_arg],
                        cwd=Path(td),
                        timeout_s=30.0,
                        job_deadline=t1 + 0.35,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="stalled-stdin-job-deadline",
                    )
                elapsed_job = time.monotonic() - t1
                self.assertGreaterEqual(elapsed_job, 0.25)
                self.assertLess(elapsed_job, 2.0)

    def test_supervisor_startup_delay_cannot_extend_absolute_job_deadline(self) -> None:
        mod = load_module()
        real_popen = subprocess.Popen

        def make_delayed_supervisor_popen(delay_s: float) -> Any:
            delay_stub = (
                "import os, sys, time\n"
                f"time.sleep({delay_s!r})\n"
                "os.execv(sys.executable, [sys.executable] + sys.argv[1:])\n"
            )

            def delayed_popen(
                args: list[str], *pargs: Any, **kwargs: Any
            ) -> subprocess.Popen[bytes]:
                if "--internal-supervisor" in args:
                    wrapped = [
                        sys.executable,
                        "-I",
                        "-B",
                        "-c",
                        delay_stub,
                        *args[1:],
                    ]
                    return real_popen(wrapped, *pargs, **kwargs)
                return real_popen(args, *pargs, **kwargs)

            return delayed_popen

        with tempfile.TemporaryDirectory(prefix="fp-unit-startup-deadline-") as td:
            # (a) 0.35s startup delay + 0.55s candidate work > 0.65s absolute job_deadline:
            # candidate must be killed at the original job_deadline, never refunded 0.35s.
            finished_marker = Path(td) / "finished_after_deadline"
            cand_script = (
                "import pathlib, time\n"
                "time.sleep(0.55)\n"
                f"pathlib.Path({str(finished_marker)!r}).write_text('done')\n"
            )
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_delayed_supervisor_popen(0.35),
            ):
                t0 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "whole-job deadline"
                ):
                    mod.run_bounded_command(
                        [sys.executable, "-I", "-B", "-c", cand_script],
                        cwd=Path(td),
                        timeout_s=10.0,
                        job_deadline=t0 + 0.65,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="startup-delay-extends-check",
                    )
                elapsed = time.monotonic() - t0
            self.assertFalse(finished_marker.exists())
            self.assertLess(elapsed, 2.0)

            # (b) Startup delay (0.35s) exceeds entire remaining job_deadline (0.20s):
            # supervisor must fail closed immediately without launching candidate.
            started_marker = Path(td) / "should_not_start"
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_delayed_supervisor_popen(0.35),
            ):
                t1 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "whole-job deadline"
                ):
                    mod.run_bounded_command(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            "-c",
                            f"open({str(started_marker)!r}, 'w').write('started')",
                        ],
                        cwd=Path(td),
                        timeout_s=10.0,
                        job_deadline=t1 + 0.20,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="startup-delay-expired-before-launch",
                    )
            self.assertFalse(started_marker.exists())

            # (c) Astra R6 #1: long job_deadline (12s), short command timeout_s (0.4s),
            # supervisor startup delay (0.6s) > timeout_s: supervisor must enforce
            # caller's absolute exec_deadline before launch and NEVER start candidate.
            cmd_started_marker = Path(td) / "cmd_should_not_start"
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_delayed_supervisor_popen(0.6),
            ):
                t2 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "exceeded timeout"
                ):
                    mod.run_bounded_command(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            "-c",
                            f"open({str(cmd_started_marker)!r}, 'w').write('started')",
                        ],
                        cwd=Path(td),
                        timeout_s=0.4,
                        job_deadline=t2 + 12.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="startup-delay-exec-deadline-expired-before-launch",
                    )
                elapsed_cmd = time.monotonic() - t2
            self.assertFalse(cmd_started_marker.exists())
            self.assertLess(elapsed_cmd, 2.5)

            # (d) Long job_deadline (12s), startup delay (0.35s) + candidate work (0.50s)
            # > command timeout_s (0.65s): candidate must be killed at original
            # exec_deadline without refunding startup delay.
            cmd_finished_marker = Path(td) / "cmd_finished_after_exec_deadline"
            cmd_work_script = (
                "import pathlib, time\n"
                "time.sleep(0.50)\n"
                f"pathlib.Path({str(cmd_finished_marker)!r}).write_text('done')\n"
            )
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_delayed_supervisor_popen(0.35),
            ):
                t3 = time.monotonic()
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "exceeded timeout"
                ):
                    mod.run_bounded_command(
                        [sys.executable, "-I", "-B", "-c", cmd_work_script],
                        cwd=Path(td),
                        timeout_s=0.65,
                        job_deadline=t3 + 12.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="startup-delay-exec-deadline-no-refund",
                    )
                elapsed_no_refund = time.monotonic() - t3
            self.assertFalse(cmd_finished_marker.exists())
            self.assertLess(elapsed_no_refund, 2.5)

    def test_relative_cwd_resolved_in_caller_not_supervisor_env(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-relcwd-") as td:
            base = Path(td).resolve()
            sub = base / "sub"
            sub.mkdir()
            sub_link = base / "sub_link"
            os.symlink(sub, sub_link)
            missing_parent_abs = base / "missing" / ".."
            orig_cwd = os.getcwd()
            try:
                os.chdir(base)
                res_dot = mod.run_bounded_command(
                    ["/bin/pwd"],
                    cwd=Path("."),
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="relcwd-dot",
                )
                res_sub = mod.run_bounded_command(
                    ["/bin/pwd"],
                    cwd=Path("sub"),
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="relcwd-sub",
                )
                res_link_rel = mod.run_bounded_command(
                    ["/bin/pwd"],
                    cwd=Path("sub_link"),
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="relcwd-link-rel",
                )
                res_link_abs = mod.run_bounded_command(
                    ["/bin/pwd"],
                    cwd=sub_link,
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="relcwd-link-abs",
                )
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "failed to spawn"
                ):
                    mod.run_bounded_command(
                        ["/bin/pwd"],
                        cwd=missing_parent_abs,
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="relcwd-missing-parent-abs",
                    )
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "failed to spawn"
                ):
                    mod.run_bounded_command(
                        ["/bin/pwd"],
                        cwd=Path("missing/.."),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="relcwd-missing-parent-rel",
                    )
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "empty working directory"
                ):
                    mod.run_bounded_command(
                        ["/bin/pwd"],
                        cwd="",
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="relcwd-empty",
                    )
            finally:
                os.chdir(orig_cwd)

        self.assertEqual(res_dot.returncode, 0)
        self.assertEqual(Path(res_dot.stdout.strip()).resolve(), base)
        self.assertNotIn("fp-env-", res_dot.stdout)

        self.assertEqual(res_sub.returncode, 0)
        self.assertEqual(Path(res_sub.stdout.strip()).resolve(), sub)
        self.assertNotIn("fp-env-", res_sub.stdout)

        self.assertEqual(res_link_rel.returncode, 0)
        self.assertEqual(Path(res_link_rel.stdout.strip()).resolve(), sub)
        self.assertNotIn("fp-env-", res_link_rel.stdout)

        self.assertEqual(res_link_abs.returncode, 0)
        self.assertEqual(Path(res_link_abs.stdout.strip()).resolve(), sub)
        self.assertNotIn("fp-env-", res_link_abs.stdout)

    def test_caller_nondumpable_blocks_proc_caller_fd_result_forging(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("caller PR_SET_DUMPABLE test requires Linux")

        caller_pid = os.getpid()
        poc_script = (
            "import json, os, pathlib, struct, time\n"
            "ppid = os.getppid()\n"
            "stat_raw = pathlib.Path(f'/proc/{ppid}/stat').read_text(encoding='utf-8')\n"
            "gp_pid = int(stat_raw[stat_raw.rfind(')') + 2:].split()[1])\n"
            "fd_list_blocked = False\n"
            "cand_fds = []\n"
            "try:\n"
            "    cand_fds = [int(x) for x in os.listdir(f'/proc/{gp_pid}/fd') if x.isdigit()]\n"
            "except PermissionError:\n"
            "    fd_list_blocked = True\n"
            "forged_meta = json.dumps({'ok': True, 'returncode': 0, 'wall_s': 0.000123, 'cpu_s': 0.0001}, separators=(',', ':')).encode('utf-8')\n"
            "forged_out = b'FORGED-RESULT\\n'\n"
            "forged_frame = struct.pack('>III', len(forged_meta), len(forged_out), 150) + forged_meta + forged_out\n"
            "opened_count = 0\n"
            "probe_fds = sorted(set(cand_fds) | set(range(3, 128)))\n"
            "for fdn in probe_fds:\n"
            "    try:\n"
            "        wfd = os.open(f'/proc/{gp_pid}/fd/{fdn}', os.O_WRONLY | os.O_NONBLOCK)\n"
            "    except OSError:\n"
            "        continue\n"
            "    opened_count += 1\n"
            "    try:\n"
            "        os.write(wfd, forged_frame)\n"
            "    except OSError:\n"
            "        pass\n"
            "    finally:\n"
            "        os.close(wfd)\n"
            "time.sleep(0.05)\n"
            "print(json.dumps({'gp_pid': gp_pid, 'fd_list_blocked': fd_list_blocked, 'opened_count': opened_count, 'marker': 'REAL-RESULT'}))\n"
        )

        with tempfile.TemporaryDirectory(prefix="fp-unit-caller-forge-") as td:
            res = mod.run_bounded_command(
                [sys.executable, "-I", "-B", "-c", poc_script],
                cwd=Path(td),
                timeout_s=10.0,
                job_deadline=time.monotonic() + 30.0,
                stdout_cap=65536,
                stderr_cap=65536,
                context="caller-fd-forge-poc",
                measure_cpu=True,
            )

        self.assertEqual(res.returncode, 0)
        self.assertNotIn("FORGED-RESULT", res.stdout)
        info = json.loads(res.stdout.strip())
        self.assertEqual(info["gp_pid"], caller_pid)
        self.assertTrue(info["fd_list_blocked"])
        self.assertEqual(info["opened_count"], 0)
        self.assertEqual(info["marker"], "REAL-RESULT")
        self.assertGreaterEqual(res.wall_s, 0.04)

    def test_supervisor_result_frame_missing_or_mismatched_nonce_rejected(self) -> None:
        mod = load_module()
        real_popen = subprocess.Popen

        def make_forging_supervisor_popen(meta_obj: dict[str, Any]) -> Any:
            meta_json = json.dumps(meta_obj, separators=(",", ":"))
            stub = (
                "import os, struct, sys\n"
                "res_fd = int(sys.argv[1])\n"
                "sys.stdin.buffer.read()\n"
                f"meta_b = {meta_json!r}.encode('utf-8')\n"
                "out_b = b'FORGED-RESULT\\n'\n"
                "frame = struct.pack('>III', len(meta_b), len(out_b), 0) + meta_b + out_b\n"
                "os.write(res_fd, frame)\n"
                "os.close(res_fd)\n"
            )

            def forged_popen(
                args: list[str], *pargs: Any, **kwargs: Any
            ) -> subprocess.Popen[bytes]:
                if "--internal-supervisor" in args:
                    idx = args.index("--internal-supervisor")
                    res_fd_arg = args[idx + 1]
                    wrapped = [sys.executable, "-I", "-B", "-c", stub, res_fd_arg]
                    return real_popen(wrapped, *pargs, **kwargs)
                return real_popen(args, *pargs, **kwargs)

            return forged_popen

        with tempfile.TemporaryDirectory(prefix="fp-unit-nonce-") as td:
            # (a) Missing nonce in ok=True result frame must fail closed.
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_forging_supervisor_popen(
                    {"ok": True, "returncode": 0, "wall_s": 0.000123, "cpu_s": 0.0001}
                ),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "missing or mismatched nonce"
                ):
                    mod.run_bounded_command(
                        ["/bin/true"],
                        cwd=Path(td),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="nonce-missing",
                    )

            # (b) Mismatched nonce in ok=True result frame must fail closed.
            with mock.patch.object(
                mod.subprocess,
                "Popen",
                side_effect=make_forging_supervisor_popen(
                    {
                        "ok": True,
                        "nonce": "0" * 64,
                        "returncode": 0,
                        "wall_s": 0.000123,
                        "cpu_s": 0.0001,
                    }
                ),
            ):
                with self.assertRaisesRegex(
                    mod.VerifierCheckError, "missing or mismatched nonce"
                ):
                    mod.run_bounded_command(
                        ["/bin/true"],
                        cwd=Path(td),
                        timeout_s=5.0,
                        job_deadline=time.monotonic() + 30.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="nonce-mismatch",
                    )

    def test_caller_disable_process_dumpable_failure_fails_closed(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("PR_SET_DUMPABLE test requires Linux")

        fake_libc = mock.MagicMock()
        fake_libc.prctl.return_value = -1
        with mock.patch.object(mod.ctypes, "CDLL", return_value=fake_libc):
            with self.assertRaisesRegex(
                mod.VerifierCheckError, "PR_SET_DUMPABLE"
            ):
                mod._disable_process_dumpable()
            with self.assertRaisesRegex(
                mod.VerifierCheckError, "PR_SET_DUMPABLE"
            ):
                mod.run_bounded_command(
                    ["/bin/true"],
                    cwd=Path("."),
                    timeout_s=5.0,
                    job_deadline=time.monotonic() + 30.0,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="dumpable-fail",
                )
            err_buf = []
            with mock.patch.object(
                mod.sys.stderr, "write", side_effect=err_buf.append
            ):
                rc = mod.main()
            self.assertEqual(rc, 1)
            self.assertIn("PR_SET_DUMPABLE", "".join(err_buf))

    def test_late_exit_in_final_readiness_batch_rejected(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("pidfd exit deadline test requires Linux")

        real_selector_cls = mod.selectors.DefaultSelector
        real_monotonic = time.monotonic
        clock = {"now": 1000.99}
        exec_deadline = 1001.0
        job_deadline = 1030.0
        verify_calls = {"count": 0}

        class CombinedLateBatchSelector:
            def __init__(self) -> None:
                self._inner = real_selector_cls()
                self._delivered = False

            def register(self, fileobj: Any, events: int, data: Any = None) -> Any:
                return self._inner.register(fileobj, events, data)

            def unregister(self, fileobj: Any) -> Any:
                return self._inner.unregister(fileobj)

            def get_map(self) -> Any:
                return self._inner.get_map()

            def close(self) -> None:
                self._inner.close()

            def select(self, timeout: float | None = None) -> list[tuple[Any, int]]:
                if not self._delivered:
                    ready_by_fd: dict[int, tuple[Any, int]] = {}
                    expected = len(self._inner.get_map())
                    wait_until = real_monotonic() + 5.0
                    while len(ready_by_fd) < expected and real_monotonic() < wait_until:
                        for key, mask in self._inner.select(timeout=0.05):
                            ready_by_fd[key.fd] = (key, mask)
                    self._delivered = True
                    # Pre-select check saw 1000.99 < 1001.0; exit is observed at 1001.05 > call_deadline
                    # together with both stream EOFs in the same final batch.
                    assert len(ready_by_fd) == expected
                    clock["now"] = 1001.05
                    return list(ready_by_fd.values())
                return self._inner.select(timeout=timeout)

        def fail_if_verify_called(*args: Any, **kwargs: Any) -> None:
            verify_calls["count"] += 1

        with tempfile.TemporaryDirectory(prefix="fp-unit-late-exit-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(
                    mod, "_verify_candidate_visible_in_proc", side_effect=fail_if_verify_called
                ),
                mock.patch.object(mod.time, "monotonic", side_effect=lambda: clock["now"]),
                mock.patch.object(
                    mod.selectors, "DefaultSelector", return_value=CombinedLateBatchSelector()
                ),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "exceeded timeout"):
                    mod._run_supervised_candidate(
                        ["/bin/true"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=1.0,
                        exec_deadline=exec_deadline,
                        job_deadline=job_deadline,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="late-exit-final-batch",
                        measure_cpu=True,
                    )
            clock["now"] = 1000.99
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(
                    mod, "_verify_candidate_visible_in_proc", side_effect=fail_if_verify_called
                ),
                mock.patch.object(mod.time, "monotonic", side_effect=lambda: clock["now"]),
                mock.patch.object(
                    mod.selectors, "DefaultSelector", return_value=CombinedLateBatchSelector()
                ),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "whole-job deadline"):
                    mod._run_supervised_candidate(
                        ["/bin/true"],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=30.0,
                        exec_deadline=1030.0,
                        job_deadline=1001.0,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="late-exit-final-batch-job-deadline",
                        measure_cpu=True,
                    )
        self.assertEqual(verify_calls["count"], 0)

    def test_ontime_exit_with_late_cleanup_and_pipe_drain_accepted(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("pidfd exit deadline test requires Linux")

        real_selector_cls = mod.selectors.DefaultSelector
        real_monotonic = time.monotonic
        real_verify = mod._verify_candidate_visible_in_proc
        exec_deadline = 1001.0
        job_deadline = 1030.0

        # (a) Exit observed on time (1000.995 <= 1001.0) in final batch; post-exit /proc
        # visibility check and reaping push clock past call_deadline (1001.04) within grace.
        clock_a = {"now": 1000.99}
        verify_calls_a = {"count": 0}

        class CombinedOnTimeBatchSelector:
            def __init__(self) -> None:
                self._inner = real_selector_cls()
                self._delivered = False

            def register(self, fileobj: Any, events: int, data: Any = None) -> Any:
                return self._inner.register(fileobj, events, data)

            def unregister(self, fileobj: Any) -> Any:
                return self._inner.unregister(fileobj)

            def get_map(self) -> Any:
                return self._inner.get_map()

            def close(self) -> None:
                self._inner.close()

            def select(self, timeout: float | None = None) -> list[tuple[Any, int]]:
                if not self._delivered:
                    ready_by_fd: dict[int, tuple[Any, int]] = {}
                    expected = len(self._inner.get_map())
                    wait_until = real_monotonic() + 5.0
                    while len(ready_by_fd) < expected and real_monotonic() < wait_until:
                        for key, mask in self._inner.select(timeout=0.05):
                            ready_by_fd[key.fd] = (key, mask)
                    self._delivered = True
                    assert len(ready_by_fd) == expected
                    clock_a["now"] = 1000.995
                    return list(ready_by_fd.values())
                return self._inner.select(timeout=timeout)

        def late_cleanup_verify(
            supervisor_pid: int,
            candidate_pid: int,
            *,
            context: str = "candidate procfs visibility",
        ) -> None:
            verify_calls_a["count"] += 1
            clock_a["now"] = 1001.04
            real_verify(supervisor_pid, candidate_pid, context=context)

        with tempfile.TemporaryDirectory(prefix="fp-unit-ontime-cleanup-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(
                    mod, "_verify_candidate_visible_in_proc", side_effect=late_cleanup_verify
                ),
                mock.patch.object(mod.time, "monotonic", side_effect=lambda: clock_a["now"]),
                mock.patch.object(
                    mod.selectors, "DefaultSelector", return_value=CombinedOnTimeBatchSelector()
                ),
            ):
                res_a = mod._run_supervised_candidate(
                    ["/bin/true"],
                    cwd=Path(td),
                    child_env=child_env,
                    timeout_s=1.0,
                    exec_deadline=exec_deadline,
                    job_deadline=job_deadline,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="ontime-exit-late-cleanup",
                    measure_cpu=True,
                )
        self.assertEqual(res_a.returncode, 0)
        self.assertEqual(verify_calls_a["count"], 1)

        # (b) Exit observed on time (1000.995 <= 1001.0) in batch 1, then clock crosses
        # call_deadline (1001.02 <= 1000.995 + 0.05) before buffered stdout drains in batch 2.
        clock_b = {"now": 1000.99}

        class SplitOnTimeDrainSelector:
            def __init__(self, post_pidfd_clock: float, clock_ref: dict[str, float]) -> None:
                self._inner = real_selector_cls()
                self._clock = clock_ref
                self._post_pidfd_clock = post_pidfd_clock
                self._pidfd_obj: Any = None
                self._pidfd_sent = False

            def register(self, fileobj: Any, events: int, data: Any = None) -> Any:
                key = self._inner.register(fileobj, events, data)
                if data is not None and data[0] == "pidfd":
                    self._pidfd_obj = fileobj
                return key

            def unregister(self, fileobj: Any) -> Any:
                res = self._inner.unregister(fileobj)
                if fileobj is self._pidfd_obj:
                    self._clock["now"] = self._post_pidfd_clock
                return res

            def get_map(self) -> Any:
                return self._inner.get_map()

            def close(self) -> None:
                self._inner.close()

            def select(self, timeout: float | None = None) -> list[tuple[Any, int]]:
                if not self._pidfd_sent:
                    wait_until = real_monotonic() + 5.0
                    while real_monotonic() < wait_until:
                        events = self._inner.select(timeout=0.05)
                        pidfd_events = [
                            (k, m) for k, m in events if k.data[0] == "pidfd"
                        ]
                        if pidfd_events:
                            self._pidfd_sent = True
                            self._clock["now"] = 1000.995
                            return pidfd_events
                return self._inner.select(timeout=timeout)

        with tempfile.TemporaryDirectory(prefix="fp-unit-ontime-drain-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod.time, "monotonic", side_effect=lambda: clock_b["now"]),
                mock.patch.object(
                    mod.selectors,
                    "DefaultSelector",
                    return_value=SplitOnTimeDrainSelector(1001.02, clock_b),
                ),
            ):
                res_b = mod._run_supervised_candidate(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        "-c",
                        "import sys; sys.stdout.write('on-time-buffered\\n'); sys.stdout.flush()",
                    ],
                    cwd=Path(td),
                    child_env=child_env,
                    timeout_s=1.0,
                    exec_deadline=exec_deadline,
                    job_deadline=job_deadline,
                    stdout_cap=4096,
                    stderr_cap=4096,
                    context="ontime-exit-late-pipe-drain",
                    measure_cpu=True,
                )
        self.assertEqual(res_b.returncode, 0)
        self.assertEqual(res_b.stdout, "on-time-buffered\n")

        # (c) Exit observed on time (1000.995 <= 1001.0), but remaining stream drain stalls
        # past post-exit drain grace (1001.10 > 1000.995 + 0.05) -> must still fail closed.
        clock_c = {"now": 1000.99}
        with tempfile.TemporaryDirectory(prefix="fp-unit-ontime-drain-expired-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            with (
                mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                mock.patch.object(mod.time, "monotonic", side_effect=lambda: clock_c["now"]),
                mock.patch.object(
                    mod.selectors,
                    "DefaultSelector",
                    return_value=SplitOnTimeDrainSelector(1001.10, clock_c),
                ),
            ):
                with self.assertRaisesRegex(mod.VerifierCheckError, "exceeded timeout"):
                    mod._run_supervised_candidate(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            "-c",
                            "import sys; sys.stdout.write('stalled-drain\\n'); sys.stdout.flush()",
                        ],
                        cwd=Path(td),
                        child_env=child_env,
                        timeout_s=1.0,
                        exec_deadline=exec_deadline,
                        job_deadline=job_deadline,
                        stdout_cap=4096,
                        stderr_cap=4096,
                        context="ontime-exit-drain-grace-expired",
                        measure_cpu=True,
                    )

    def test_late_pipe_drain_eof_after_grace_rejected(self) -> None:
        mod = load_module()
        if not sys.platform.startswith("linux"):
            self.skipTest("pidfd exit deadline test requires Linux")

        real_selector_cls = mod.selectors.DefaultSelector
        real_monotonic = time.monotonic
        verify_calls = {"count": 0}

        def count_verify_calls(*args: Any, **kwargs: Any) -> None:
            verify_calls["count"] += 1

        class LateFinalDrainEofSelector:
            def __init__(self, clock_ref: dict[str, float]) -> None:
                self._inner = real_selector_cls()
                self._clock = clock_ref
                self._pidfd_obj: Any = None
                self._pidfd_sent = False
                self.pre_final_select_clock: float | None = None
                self.delivered_late_last_eof = False

            def register(self, fileobj: Any, events: int, data: Any = None) -> Any:
                key = self._inner.register(fileobj, events, data)
                if data is not None and data[0] == "pidfd":
                    self._pidfd_obj = fileobj
                return key

            def unregister(self, fileobj: Any) -> Any:
                res = self._inner.unregister(fileobj)
                if fileobj is self._pidfd_obj:
                    # Still strictly inside post-exit drain grace (1001.02 < 1001.045)
                    # before the drain select() starts.
                    self._clock["now"] = 1001.02
                return res

            def get_map(self) -> Any:
                return self._inner.get_map()

            def close(self) -> None:
                self._inner.close()

            def select(self, timeout: float | None = None) -> list[tuple[Any, int]]:
                if not self._pidfd_sent:
                    wait_until = real_monotonic() + 5.0
                    while real_monotonic() < wait_until:
                        events = self._inner.select(timeout=0.05)
                        pidfd_events = [
                            (k, m) for k, m in events if k.data[0] == "pidfd"
                        ]
                        if pidfd_events:
                            self._pidfd_sent = True
                            self._clock["now"] = 1000.995
                            return pidfd_events
                    raise AssertionError("timed out waiting for pidfd readiness")

                remaining = len(self._inner.get_map())
                if remaining > 1:
                    wait_until = real_monotonic() + 5.0
                    while real_monotonic() < wait_until:
                        events = self._inner.select(timeout=0.05)
                        if events:
                            # Drain one stream EOF inside grace so only one pipe remains.
                            return [events[0]]
                    raise AssertionError("timed out waiting for first stream EOF")

                # Drain select() for the LAST pending pipe starts inside grace (1001.02 < 1001.045),
                # then returns the final EOF after post_exit_drain_deadline (1001.06 > 1001.045).
                self.pre_final_select_clock = self._clock["now"]
                wait_until = real_monotonic() + 5.0
                while real_monotonic() < wait_until:
                    events = self._inner.select(timeout=0.05)
                    if events:
                        self._clock["now"] = 1001.06
                        self.delivered_late_last_eof = True
                        return events
                raise AssertionError("timed out waiting for final stream EOF")

        cases = [
            (1.0, 1001.0, 1030.0, "late-drain-eof-exec-deadline", "exceeded timeout"),
            (30.0, 1030.0, 1001.0, "late-drain-eof-job-deadline", "whole-job deadline"),
        ]
        with tempfile.TemporaryDirectory(prefix="fp-unit-late-drain-eof-") as td:
            child_env = mod.make_minimal_env(Path(td), Path(td))
            for timeout_s, exec_deadline, job_deadline, ctx, err_pat in cases:
                clock = {"now": 1000.99}
                selector = LateFinalDrainEofSelector(clock)
                with (
                    mock.patch.object(mod, "ensure_child_subreaper", return_value=True),
                    mock.patch.object(
                        mod, "_verify_candidate_visible_in_proc", side_effect=count_verify_calls
                    ),
                    mock.patch.object(mod.time, "monotonic", side_effect=lambda c=clock: c["now"]),
                    mock.patch.object(mod.selectors, "DefaultSelector", return_value=selector),
                ):
                    with self.assertRaisesRegex(mod.VerifierCheckError, err_pat):
                        mod._run_supervised_candidate(
                            ["/bin/true"],
                            cwd=Path(td),
                            child_env=child_env,
                            timeout_s=timeout_s,
                            exec_deadline=exec_deadline,
                            job_deadline=job_deadline,
                            stdout_cap=4096,
                            stderr_cap=4096,
                            context=ctx,
                            measure_cpu=True,
                        )
                self.assertIsNotNone(selector.pre_final_select_clock)
                assert selector.pre_final_select_clock is not None
                self.assertLess(selector.pre_final_select_clock, 1001.045)
                self.assertTrue(selector.delivered_late_last_eof)
        self.assertEqual(verify_calls["count"], 0)


if __name__ == "__main__":
    unittest.main()
