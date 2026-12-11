#!/usr/bin/env python3
# Copyright 2026 FlashProve contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for scripts/verify_cpu_hotpath.py."""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "scripts" / "verify_cpu_hotpath.py"


def load_module():
    spec = importlib.util.spec_from_file_location("verify_cpu_hotpath", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def write_executable(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def build_synthetic_repo(root: Path, *, reject_altered: int = 10, break_diff: bool = False) -> None:
    """Create a tiny self-contained repo layout with a stub verifier."""
    build_sh = root / "verifier" / "build.sh"
    fake_cp_verify = r'''#!/usr/bin/env python3
import hashlib
import os
import pathlib
import sys

args = sys.argv[1:]
cfg_dir = pathlib.Path(args[0])
ivk_dir = pathlib.Path(args[1])
req_path = pathlib.Path(args[2])
y_path = pathlib.Path(args[3])
proof_path = pathlib.Path(args[4])
ident = args[args.index("-id") + 1]
policy = args[args.index("-policy") + 1] if "-policy" in args else None

policy_text = (cfg_dir / "policy.txt").read_text(encoding="utf-8")
if "unknown_research_test" in policy_text:
    print("NO: policy-call-line")
    raise SystemExit(1)

expected_id = (cfg_dir.parent / "ID.txt").read_text(encoding="utf-8").strip()
if ident != expected_id:
    print("NO: model-statement")
    raise SystemExit(1)

proof = proof_path.read_bytes()
if len(proof) != 16:
    print("NO: proof-refused")
    raise SystemExit(1)
if proof != b"P" * 16:
    print("NO: proof-refused")
    raise SystemExit(1)
if (ivk_dir / "key.bin").read_bytes() != b"K" * 16:
    print("NO: key-refused")
    raise SystemExit(1)
if (ivk_dir / "leaf" / "0.bin").read_bytes() != b"L" * 16:
    print("NO: entry-refused")
    raise SystemExit(1)
if req_path.read_bytes() != b"R" * 16:
    print("NO: proof-refused")
    raise SystemExit(1)
if y_path.read_bytes() != b"Y" * 4:
    print("NO: token-range")
    raise SystemExit(1)

if os.environ.get("FAKE_BREAK_DIFF") == "1" and "-q" not in args:
    print("accounting: drifted output")
else:
    print("---- stage key ---- 1 thread(s), 0.012 s")
    print("accounting: deterministic line")

digest = "a" * 64
if policy is None:
    print(f"result-v1 status=0 claim=exact-match id={ident} build={digest}")
    print("YES")
else:
    parts = policy.split(",")
    print(f"result-v1 status=0 claim=policy id={ident} build={digest}")
    print(
        f"WITHIN LIMITS: {parts[0]} C={parts[1]} theta={parts[2]} "
        f"cap={parts[3]} s={parts[4]} sh={parts[5]}"
    )
'''

    write_executable(
        build_sh,
        "#!/usr/bin/env bash\n"
        "set -euo pipefail\n"
        "mkdir -p bin\n"
        "cat <<'PYEOF' > bin/cp_verify\n"
        + fake_cp_verify
        + "PYEOF\n"
        "chmod +x bin/cp_verify\n"
        "echo 'THE VERIFIER IS BUILT: bin/cp_verify'\n",
    )

    mod = load_module()
    for idx, case in enumerate(mod.STORED_PROOFS):
        ex = root / case.rel_dir
        (ex / "config").mkdir(parents=True, exist_ok=True)
        (ex / "ivk" / "leaf").mkdir(parents=True, exist_ok=True)
        (ex / "config" / "policy.txt").write_text("version H821\n", encoding="utf-8")
        (ex / "config" / "KL.bin").write_bytes(b"S" * 8)
        (ex / "config" / "layout.txt").write_text("layout\n", encoding="utf-8")
        (ex / "ivk" / "key.bin").write_bytes(b"K" * 16)
        (ex / "ivk" / "leaf" / "0.bin").write_bytes(b"L" * 16)
        (ex / "example.req").write_bytes(b"R" * 16)
        (ex / "example.y").write_bytes(b"Y" * 4)
        (ex / "example.proof").write_bytes(b"P" * 16)
        ident = f"{idx + 1:064x}"
        (ex / "ID.txt").write_text(ident + "\n", encoding="utf-8")

    # Populate frozen differential reference files matching the stub verifier.
    ref_dir = root / "research" / "performance" / "real" / "results" / "differential-final"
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
        "policy-invalid": (1, "NO: policy-call-line", ["NO: policy-call-line"], "NO: policy-call-line\n"),
    }
    rows = []
    for name, (rc, last, pub, stdout_text) in expected_map.items():
        (ref_dir / f"{name}-stock.stdout").write_text(stdout_text, encoding="utf-8")
        rows.append(
            {
                "case": name,
                "results": [{"arm": "stock", "exit": rc, "last": last, "public": pub}],
            }
        )
    (ref_dir / "results.json").write_text(json.dumps({"rows": rows}), encoding="utf-8")

    # Stub try_altered_copies.py
    write_executable(
        root / "examples" / "rejected-proofs" / "try_altered_copies.py",
        "#!/usr/bin/env python3\n"
        "import sys\n"
        f"count = {reject_altered}\n"
        "if count != 10:\n"
        "    print(f'{count} altered sets: 1 NOT AS EXPECTED, 1 of them ACCEPTED')\n"
        "    raise SystemExit(3)\n"
        "print(f'{count} altered sets: all rejected')\n",
    )

    if break_diff:
        (ref_dir / "honest-stock.stdout").write_text("tampered\n", encoding="utf-8")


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
            build_synthetic_repo(root)
            env = dict(os.environ)
            env["FLASHPROVE_BENCH_REPS"] = "3"
            env["FLASHPROVE_BENCH_WARMUP"] = "1"
            old_reps = os.environ.get("FLASHPROVE_BENCH_REPS")
            old_warmup = os.environ.get("FLASHPROVE_BENCH_WARMUP")
            try:
                os.environ["FLASHPROVE_BENCH_REPS"] = "3"
                os.environ["FLASHPROVE_BENCH_WARMUP"] = "1"
                result = mod.run_all(repo_root=root)
            finally:
                if old_reps is None:
                    os.environ.pop("FLASHPROVE_BENCH_REPS", None)
                else:
                    os.environ["FLASHPROVE_BENCH_REPS"] = old_reps
                if old_warmup is None:
                    os.environ.pop("FLASHPROVE_BENCH_WARMUP", None)
                else:
                    os.environ["FLASHPROVE_BENCH_WARMUP"] = old_warmup

            self.assertEqual(result["altered_rejected"], 10)
            self.assertEqual(result["differential_identical"], 9)
            self.assertEqual(result["stored_proofs_verified"], 4)
            self.assertEqual(result["bench_reps"], 3)
            self.assertGreater(result["verify_wall_s"], 0.0)
            line = json.dumps(result)
            self.assertEqual(len(line.splitlines()), 1)

    def test_fails_closed_on_altered_acceptance(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-altered-") as td:
            root = Path(td)
            build_synthetic_repo(root, reject_altered=9)
            with self.assertRaises(mod.VerifierCheckError):
                mod.run_all(repo_root=root)

    def test_fails_closed_on_differential_mismatch(self) -> None:
        mod = load_module()
        with tempfile.TemporaryDirectory(prefix="fp-unit-diff-") as td:
            root = Path(td)
            build_synthetic_repo(root, break_diff=True)
            with self.assertRaises(mod.VerifierCheckError):
                mod.run_all(repo_root=root)

    def test_rejects_bad_env_values(self) -> None:
        mod = load_module()
        old = os.environ.get("FLASHPROVE_BENCH_REPS")
        try:
            os.environ["FLASHPROVE_BENCH_REPS"] = "0"
            with self.assertRaises(mod.VerifierCheckError):
                mod.parse_env_int("FLASHPROVE_BENCH_REPS", 5, 1)
            os.environ["FLASHPROVE_BENCH_REPS"] = "abc"
            with self.assertRaises(mod.VerifierCheckError):
                mod.parse_env_int("FLASHPROVE_BENCH_REPS", 5, 1)
        finally:
            if old is None:
                os.environ.pop("FLASHPROVE_BENCH_REPS", None)
            else:
                os.environ["FLASHPROVE_BENCH_REPS"] = old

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


if __name__ == "__main__":
    unittest.main()
