"""python3 -B -m unittest tests.test_bench_fp2_verifier (includes offline builds)."""

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from scripts import bench_fp2_verifier as b

FAST = "proved-fast"
INDEX = "verifier-indexer"
COMMON = "ok profile build_wall_s adversarial_refusal_ok adversarial_cases_tested reps warmup corpus_id peak_rss_kib"
KEYS = {
    FAST: "verify_j1_wall_s verify_j8_wall_s verify_wall_min_s verify_wall_max_s same_simd_ok diff_ok alike_ok flags_digest_ok j1_samples_s j8_samples_s",
    INDEX: "verifier_batch_wall_s compile_circuit_wall_s diff_fv_ok suite_tests_ok batch_samples_s compile_samples_s",
}


class Witness(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.tmp = Path(directory.name)

    def invoke(self, profile, *args):
        output = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(io.StringIO()):
            rc = b.main(["--profile", profile, "--json", *args])
        self.assertEqual(len(output.getvalue().splitlines()), 1)
        data = json.loads(output.getvalue())
        self.assertEqual(set(data), set((COMMON + " " + KEYS[profile]).split()))
        self.assertEqual(data["ok"], rc == 0)
        return rc, data

    def test_digests(self):
        for name in b.FLAGS:
            path = self.tmp / name
            path.parent.mkdir(exist_ok=True, parents=True)
            shutil.copy(b.ROOT / name, path)
        b.frozen(self.tmp)
        for name in b.FLAGS:
            with self.subTest(name=name), patch.object(b, "ROOT", self.tmp):
                path = self.tmp / name
                original = path.read_bytes()
                path.write_bytes(original + b" ")
                rc, r = self.invoke(FAST)
                self.assertEqual(rc, 4)
                self.assertFalse(r["flags_digest_ok"])
                path.write_bytes(original)

    def test_fixture_tamper(self):
        with patch.object(b, "ROOT", self.tmp), self.assertRaises(b.Failure) as caught:
            b.prepare(self.tmp)
        self.assertEqual(caught.exception.code, 4)

    def test_hostile_binary(self):
        for profile, key in [(FAST, "FV"), (INDEX, "V")]:
            for code in (0, 4, 5):
                fake = self.tmp / "fake"
                fake.write_text(f"#!/bin/sh\nexit {code}\n")
                fake.chmod(0o700)
                with self.subTest(profile=profile, code=code), patch.object(b, key, fake), patch.object(b, "build"):
                    rc, r = self.invoke(profile)
                    self.assertEqual(rc, 4)
                    self.assertFalse(r["adversarial_refusal_ok"])
                    self.assertEqual(r["adversarial_cases_tested"], 1)

    def test_no_verdict_is_not_rejection(self):
        x = b.prepare(self.tmp)
        for code in (-9, 1, 3):
            with self.assertRaises(b.Failure) as caught:
                b.adversarial(
                    lambda *a, **kw: (code, "NO VERDICT", 0), x, [(["fake"], [0])], dict(adversarial_cases_tested=0)
                )
            self.assertEqual(caught.exception.code, 1)

    def test_distinct_mutations(self):
        x = b.prepare(self.tmp)
        mutations = list(b.cases(x))
        self.assertEqual(len({bytes(data) for _, _, data in mutations}), 9)
        for label, path, data in mutations:
            original = path.read_bytes()
            self.assertNotEqual(data, original)
            if label.startswith("flip"):
                self.assertEqual((int.from_bytes(data, "little") ^ int.from_bytes(original, "little")).bit_count(), 1)

    def test_affinity(self):
        with patch.object(os, "sched_getaffinity", return_value={5, 11, 19}):
            self.assertEqual(b.affinity(8), [5, 11, 19])
            self.assertEqual(b.affinity(1), [5])
        before = os.sched_getaffinity(0)
        _, text, _ = b.Runner(5).run(
            [sys.executable, "-c", "import os; print(sorted(os.sched_getaffinity(0)))"], b.affinity(1)
        )
        self.assertEqual(json.loads(text), [min(before)])
        self.assertEqual(before, os.sched_getaffinity(0))

    def test_kill_group_and_reap(self):
        path = self.tmp / "pid"
        child = 'import os,signal,sys,time; signal.signal(signal.SIGTERM,signal.SIG_IGN); open(sys.argv[1],"w").write(str(os.getpid())); time.sleep(60)'
        runner = b.Runner(5)
        with self.assertRaises(b.Failure) as caught:
            runner.run(["sh", "-c", '"$@" & wait', "parent", sys.executable, "-c", child, path], budget=0.5)
        self.assertEqual(caught.exception.code, 124)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(path.read_text()), 0)

    def test_expired_total(self):
        runner = b.Runner(1)
        runner.deadline = time.monotonic() - 1
        with self.assertRaises(b.Failure) as caught:
            runner.run(["missing"])
        self.assertEqual(caught.exception.code, 124)

    def test_simd_failure(self):
        with patch.object(b, "build"), patch.object(b, "adversarial"), patch.object(
            b.Runner, "run", side_effect=b.Failure("same_simd failed")
        ) as run:
            code, data = self.invoke(FAST)
        run.assert_called_once_with(["sh", "proved/build.sh", "test"], budget=180)
        self.assertEqual(code, 1)
        self.assertFalse(data["same_simd_ok"])

    def test_invalid_bounds(self):
        for option, value in [
            ("threads", "0"),
            ("reps", "101"),
            ("warmup", "-1"),
            ("timeout", "nan"),
            ("timeout", "inf"),
        ]:
            with self.subTest(option=option), self.assertRaises(SystemExit) as stopped:
                self.invoke(FAST, "--" + option, value)
            self.assertEqual(stopped.exception.code, 2)

    def test_fake_success_on_honest_input(self):
        for index, code in [(True, 0), (False, 4)]:
            with self.assertRaises(b.Failure):
                b.honest(lambda *a, **kw: (code, "YES", 0), ["fake"], [0], index)

    def test_error_json(self):
        for profile in KEYS:
            with patch.object(b, "build", side_effect=FileNotFoundError()):
                self.assertEqual(self.invoke(profile)[0], 3)
            self.assertEqual(self.invoke(profile, "--timeout", "0.000001")[0], 124)

    def smoke(self, profile):
        done = subprocess.run(
            [sys.executable, "-B", b.__file__, "--profile", profile, "--reps", "1", "--warmup", "0", "--json"],
            capture_output=True,
            text=True,
            timeout=930,
        )
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(len(done.stdout.splitlines()), 1)
        data = json.loads(done.stdout)
        self.assertEqual(set(data), set((COMMON + " " + KEYS[profile]).split()))
        self.assertEqual(data["profile"], profile)
        self.assertEqual(data["adversarial_cases_tested"], 9)
        for key, value in data.items():
            if key == "alike_ok":
                self.assertIsNone(value)
            elif key.endswith("ok"):
                self.assertIs(value, True)
            elif key.endswith("_samples_s"):
                self.assertEqual(len(value), 1)
                self.assertGreater(value[0], 0)
            elif key.endswith("_s"):
                self.assertIsInstance(value, float)
                self.assertGreater(value, 0)
        for sample, metric in (
            [("j1", "verify_j1"), ("j8", "verify_j8")]
            if profile == FAST
            else [("batch", "verifier_batch"), ("compile", "compile_circuit")]
        ):
            self.assertEqual(data[sample + "_samples_s"][0], data[metric + "_wall_s"])

    def test_fast(self):
        self.smoke(FAST)

    def test_index(self):
        self.smoke(INDEX)
