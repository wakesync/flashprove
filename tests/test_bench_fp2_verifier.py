"""python3 -B -m unittest tests.test_bench_fp2_verifier (includes offline builds)."""

import contextlib
import io
import json
import math
import os
from pathlib import Path
import shutil
import site
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from scripts import bench_fp2_verifier as b

FAST = "proved-fast"
INDEX = "verifier-indexer"
COMMON = """build_wall_s peak_rss_kib verify_wall_s verify_wall_min_s verify_wall_max_s
honest_verified differential_identical altered_rejected corpus_cases bench_reps pinned j1_cpus j8_cpus alike_ok"""
KEYS = {
    FAST: "verify_j1_wall_s verify_j8_wall_s fv_verify_j1_wall_s fv_verify_j8_wall_s same_simd_ok",
    INDEX: "verifier_batch_wall_s compile_circuit_wall_s",
}


def parse(text, profile):
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError("duplicate")
        return dict(pairs)

    if len(text.splitlines()) != 1:
        raise ValueError("lines")
    data = json.loads(text, object_pairs_hook=unique)
    if not isinstance(data, dict) or set(data) != set((COMMON + " " + KEYS[profile]).split()):
        raise ValueError("keys")
    for key, value in data.items():
        if type(value) not in (int, float) or not math.isfinite(value):
            raise ValueError("numeric")
        if not key.endswith("_s") and type(value) is not int:
            raise ValueError("integer")
    return data


class Witness(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.tmp = Path(directory.name)
        self.runner = b.Runner(30, self.tmp, self.tmp)

    def failure(self, code, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = b.main(["--profile", FAST, *args])
        self.assertEqual(out.getvalue(), "")
        self.assertEqual(len(err.getvalue().splitlines()), 1)
        self.assertEqual(rc, code, err.getvalue())

    def test_parser(self):
        valid = json.dumps(dict.fromkeys((COMMON + " " + KEYS[FAST]).split(), 1))
        parse(valid, FAST)
        for bad in ['"pinned":1', '"extra":1']:
            with self.assertRaises(ValueError):
                parse("{" + bad + "," + valid[1:], FAST)
        for bad in ["NaN", "Infinity", "-Infinity", "true", "null", "[]", "{}", '"1"']:
            with self.assertRaises(ValueError):
                parse(valid.replace(": 1", ": " + bad, 1), FAST)

    def test_invalid_bounds(self):
        for option, value in [
            ("threads", "0"),
            ("reps", "101"),
            ("warmup", "-1"),
            ("timeout", "nan"),
            ("timeout", "inf"),
        ]:
            self.failure(2, "--" + option, value)

    def test_flags(self):
        shutil.copy(b.ROOT / "FILES", self.tmp)
        folder = self.tmp / "proved/fast"
        folder.mkdir(parents=True)
        source = b.ROOT
        with patch.object(b, "ROOT", self.tmp):
            self.failure(4)
            for path in (source / "proved/fast").glob("*.flags"):
                shutil.copy(path, folder)
            (folder / "extra.flags").touch()
            self.failure(4, "--json")
            (folder / "extra.flags").unlink()
            shutil.copy(source / "proved/flags", self.tmp / "proved/flags")
            for name in b.FLAGS:
                target = self.tmp / name
                target.write_bytes(b"changed")
                with self.assertRaisesRegex(b.Failure, "flag digest mismatch"):
                    b.frozen(self.tmp, False)
                shutil.copy(source / name, target)

    def test_fixture_tamper(self):
        x = shutil.copytree(b.ROOT / "examples/stored", self.tmp / "examples/stored")
        (x / "given/proof").write_bytes(b"changed")
        with self.assertRaisesRegex(b.Failure, "stored fixture mismatch"):
            b.prepare(self.tmp, self.tmp)

    def executable(self, body, name="fake"):
        path = self.tmp / name
        path.write_text("#!/bin/sh\n" + body + "\n")
        path.chmod(0o700)
        return path

    def test_hostile_binary(self):
        x = b.prepare(self.tmp, b.ROOT)
        self.runner.pin_tree(x)
        for body, code in [("exit 0", 4), ("exit 4", 4), ("echo YES; exit 1", 4), ("exit 1", 1)]:
            fake = self.executable(body)
            with patch.object(b, "bench", side_effect=lambda *_: b.adversarial(self.runner, x, [fake], b.affinity(1))):
                self.failure(code, "--json")

    def test_swap(self):
        target = self.runner.seal(self.executable("echo original"), "candidate")
        self.assertEqual(self.runner.run([target])[1], "original\n")
        target.chmod(0o700)
        target.write_text("#!/bin/sh\necho changed\n")
        with patch.object(b, "bench", side_effect=lambda *_: self.runner.run([target])):
            self.failure(4)

    def test_simd_failure(self):
        (self.tmp / "proved").mkdir()
        summary = "fast/ was compared with src/ for: x86_64-v3 x86_64-v4"
        marker = "fast agrees with src"
        for log in [marker, summary, marker + "\n" + summary, marker + "\n" + summary[:-1] + "3"]:
            self.executable(f"echo '{log}'", "proved/build.sh")
            with patch.object(b, "bench", side_effect=lambda *_: b.simd(self.runner.run, "x86_64-v4")):
                self.failure(1)

    def test_differential(self):
        def read(label):
            cmd = self.executable(
                f"echo 'plan\nfv build\n{label}\nslot 0: YES, m 4, G 0, K 0, E 0, passed, bits 7\nYES: 1 clients, of which 1 passed'; exit 4"
            )
            return b.honest(self.runner.run, [cmd], b.affinity(1))[0]

        ref = read("digest original")
        with patch.object(b, "bench", side_effect=lambda *_: b.parity(ref, read("digest changed"), False, {})):
            self.failure(1)

    def test_affinity(self):
        with patch.object(os, "sched_getaffinity", return_value={0, 5, 11}):
            self.assertEqual(b.affinity(1), [5])
        before = os.sched_getaffinity(0)
        _, text, _ = self.runner.run(
            [sys.executable, "-c", "import os; print(sorted(os.sched_getaffinity(0)))"], b.affinity(1)
        )
        self.assertEqual(json.loads(text), b.affinity(1))
        self.assertEqual(before, os.sched_getaffinity(0))

    def test_kill_group_and_reap(self):
        path = self.tmp / "pid"
        child = 'import os,sys,time; os.setsid(); open(sys.argv[1],"w").write(str(os.getpid())); time.sleep(60)'
        with self.assertRaises(b.Failure) as caught:
            self.runner.run(["sh", "-c", '"$@" & wait', "parent", sys.executable, "-c", child, path], budget=0.5)
        self.assertEqual(caught.exception.code, 124)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(path.read_text()), 0)

    def test_expired_total(self):
        self.runner.deadline = time.monotonic() - 1
        with self.assertRaises(b.Failure) as caught:
            self.runner.run(["missing"])
        self.assertEqual(caught.exception.code, 124)
        self.failure(124, "--timeout", "0.00001")

    def smoke(self, profile):
        home = self.tmp / "readonly"
        home.mkdir(mode=0o500)
        env = dict(
            os.environ,
            PYTHONUSERBASE=site.getuserbase(),
            HOME=str(home),
            RUSTUP_HOME=os.getenv("RUSTUP_HOME", str(Path.home() / ".rustup")),
        )
        script = Path(b.__file__)
        if profile == FAST:
            checkout = self.tmp / "readonly-source"
            for line in (b.ROOT / "FILES").read_text().splitlines() + ["- FILES", "- scripts/bench_fp2_verifier.py"]:
                name = line.split(maxsplit=1)[1]
                target = checkout / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(b.ROOT / name, target)
                target.chmod(target.stat().st_mode & 0o555)
            for folder in [checkout, *(p for p in checkout.rglob("*") if p.is_dir())]:
                folder.chmod(0o500)
            script = checkout / "scripts/bench_fp2_verifier.py"
        done = subprocess.run(
            [
                sys.executable,
                "-B",
                script,
                "--profile",
                profile,
                "--reps",
                "1",
                "--warmup",
                "0",
                "--work-dir",
                self.tmp,
                *(["--json"] if profile == FAST else []),
            ],
            capture_output=True,
            text=True,
            timeout=930,
            env=env,
        )
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(list(home.iterdir()), [])
        data = parse(done.stdout, profile)
        self.assertEqual(data["altered_rejected"], 11 if profile == FAST else 12)
        for key in ("pinned", "bench_reps", "honest_verified", "differential_identical", "corpus_cases"):
            self.assertEqual(data[key], 1)
        self.assertEqual(
            data["verify_wall_s"], data["verify_j1_wall_s" if profile == FAST else "verifier_batch_wall_s"]
        )
        self.assertGreater(data["peak_rss_kib"], 0)
        for key, value in data.items():
            if key.endswith("_s"):
                self.assertGreater(value, 0)

    def test_fast(self):
        self.smoke(FAST)

    def test_index(self):
        self.smoke(INDEX)
