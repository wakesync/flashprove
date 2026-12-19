"""python3 -B -m unittest tests.test_bench_fp2_verifier (includes offline builds)."""

import contextlib
import ctypes
import errno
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
from unittest.mock import Mock, patch

from scripts import bench_fp2_verifier as b

FAST = "proved-fast"
INDEX = "verifier-indexer"
COMMON = """fp2_schema build_wall_s peak_rss_kib verify_wall_s verify_wall_min_s verify_wall_max_s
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
        if key.endswith("_s"):
            if type(value) is not float or not math.isfinite(value) or value <= 0:
                raise ValueError("timing")
        else:
            if type(value) is not int or not math.isfinite(value):
                raise ValueError("integer")
    if (
        data["fp2_schema"] != 1
        or data["pinned"] != 1
        or data["j1_cpus"] != 1
        or data["j8_cpus"] < 1
        or data["alike_ok"] not in (0, 1)
        or data["corpus_cases"] < 1
        or data["bench_reps"] < 1
        or data["honest_verified"] < 1
        or data["differential_identical"] < 1
        or data["altered_rejected"] < 9
        or data["peak_rss_kib"] < 1
        or not (data["verify_wall_min_s"] <= data["verify_wall_s"] <= data["verify_wall_max_s"])
    ):
        raise ValueError("invariant")
    if profile == FAST:
        if (
            data["same_simd_ok"] != 1
            or data["verify_wall_s"] != data["verify_j1_wall_s"]
            or data["fv_verify_j1_wall_s"] != data["verify_j1_wall_s"]
            or data["fv_verify_j8_wall_s"] != data["verify_j8_wall_s"]
        ):
            raise ValueError("fast invariant")
    elif data["verify_wall_s"] != data["verifier_batch_wall_s"]:
        raise ValueError("index invariant")
    return data


def _sample(profile):
    data = {
        "fp2_schema": 1,
        "bench_reps": 1,
        "pinned": 1,
        "j1_cpus": 1,
        "j8_cpus": 4,
        "alike_ok": 0,
        "corpus_cases": 1,
        "honest_verified": 1,
        "differential_identical": 1,
        "altered_rejected": 11 if profile == FAST else 12,
        "peak_rss_kib": 1024,
        "build_wall_s": 1.5,
        "verify_wall_s": 2.0,
        "verify_wall_min_s": 1.8,
        "verify_wall_max_s": 2.2,
    }
    if profile == FAST:
        data.update(
            same_simd_ok=1,
            verify_j1_wall_s=2.0,
            verify_j8_wall_s=1.0,
            fv_verify_j1_wall_s=2.0,
            fv_verify_j8_wall_s=1.0,
        )
    else:
        data.update(verifier_batch_wall_s=2.0, compile_circuit_wall_s=0.5)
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
        for profile in (FAST, INDEX):
            sample = _sample(profile)
            valid = json.dumps(sample)
            parse(valid, profile)
            for bad in ['"pinned":1', '"extra":1']:
                with self.assertRaises(ValueError):
                    parse("{" + bad + "," + valid[1:], profile)
            for bad in ["NaN", "Infinity", "-Infinity", "true", "null", "[]", "{}", '"1"']:
                with self.assertRaises(ValueError):
                    parse(valid.replace(": 1,", ": " + bad + ",", 1), profile)
            with self.assertRaises(ValueError):
                parse(json.dumps({**sample, "pinned": 0}), profile)
            with self.assertRaises(ValueError):
                parse(json.dumps({**sample, "verify_wall_min_s": 9.0}), profile)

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

    def test_cpu_scope_frozen(self):
        subset = self.tmp / "cpu-mirror"
        subset.mkdir()
        shutil.copy(b.ROOT / "FILES", subset / "FILES")
        for line in (b.ROOT / "FILES").read_text().splitlines():
            _, name = line.split(maxsplit=1)
            if not b.in_cpu_scope(name):
                continue
            target = subset / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(b.ROOT / name, target)
        # No .gitignore, README.md, lean/, etc. present; frozen() must pass for both profiles.
        b.frozen(subset, False)
        b.frozen(subset, True)
        # Missing an in-scope file fails closed with exit 4.
        (subset / "proved/build.sh").unlink()
        with self.assertRaises(b.Failure) as caught:
            b.frozen(subset, False)
        self.assertEqual(caught.exception.code, 4)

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

    def test_midrun_staged_tamper_and_symlink_pin(self):
        root = self.tmp / "staged"
        runner = b.Runner(30, self.tmp, root)
        staged = b.frozen(b.ROOT, True, root)
        runner.pins.update(staged)
        b.chmod_readonly(root)
        self.addCleanup(b.chmod_writable, root)

        # Direct write from a child to a read-only staged file fails.
        probe = runner.run(
            [
                sys.executable,
                "-c",
                "import pathlib,sys\ntry:\n pathlib.Path('proved/build.sh').write_text('x')\nexcept PermissionError:\n sys.exit(0)\nsys.exit(9)",
            ],
            check=False,
        )
        self.assertEqual(probe[0], 0, probe[1])

        # Child 1 chmods and edits a staged file; Child 2 would restore it if reached.
        # Runner.check() after Child 1 must fail closed (exit 4) before Child 2 runs.
        orig = (root / "proved/build.sh").read_bytes()
        child1 = (
            "import os, pathlib; p = pathlib.Path('proved/build.sh'); "
            "os.chmod(p, 0o600); p.write_bytes(b'tampered')"
        )
        restored = False
        with self.assertRaises(b.Failure) as caught:
            runner.run([sys.executable, "-c", child1])
            # Would restore if not stopped immediately after child 1.
            (root / "proved/build.sh").write_bytes(orig)
            restored = True
        self.assertEqual(caught.exception.code, 4)
        self.assertFalse(restored)

        # Restore file, then test root/V symlink retargeting pin.
        (root / "proved/build.sh").write_bytes(orig)
        (root / "proved/build.sh").chmod(0o444)
        v_dir = self.tmp / "v-target"
        (v_dir / "release").mkdir(parents=True)
        b.chmod_writable(root / "verifier")
        (root / "verifier/target").symlink_to(v_dir)
        sealed = runner.seal(self.executable("echo ok", "real-v"), "sealed-v")
        link = root / b.V
        link.symlink_to(sealed)
        runner.pins[link] = (sealed, runner.pins[sealed])
        runner.check()

        # Retarget symlink to another executable -> fails closed with exit 4.
        decoy = self.executable("echo decoy", "decoy-v")
        link.unlink()
        link.symlink_to(decoy)
        with self.assertRaises(b.Failure) as caught:
            runner.check()
        self.assertEqual(caught.exception.code, 4)

    def test_simd_failure(self):
        (self.tmp / "proved").mkdir()
        expected = ["x86_64-v3", "x86_64-v4"]
        summary = "fast/ was compared with src/ for: x86_64-v3 x86_64-v4"
        marker = "fast agrees with src"
        for log in [
            marker,
            summary,
            marker + "\n" + summary,
            marker + "\n" + summary[:-1] + "3",
            marker + "\nfast/ was compared with src/ for: x86_64-v3",
        ]:
            self.executable(f"echo '{log}'", "proved/build.sh")
            with patch.object(b, "bench", side_effect=lambda *_: b.simd(self.runner.run, "x86_64-v4", expected)):
                self.failure(1)

    def test_expected_simd_kinds_and_no_simd_exit_3(self):
        self.assertEqual(b.expected_simd_kinds(b.ROOT, "x86_64", "flags : fpu sse2\n"), [])
        self.assertEqual(
            b.expected_simd_kinds(
                b.ROOT, "x86_64", "flags : avx2 bmi1 bmi2 abm movbe popcnt pclmulqdq\n"
            ),
            ["x86_64-v3"],
        )
        self.assertEqual(
            b.expected_simd_kinds(
                b.ROOT,
                "x86_64",
                "flags : avx2 bmi1 bmi2 abm movbe popcnt pclmulqdq avx512f avx512cd avx512dq avx512bw avx512vl\n",
            ),
            ["x86_64-v3", "x86_64-v4"],
        )
        self.assertEqual(b.expected_simd_kinds(b.ROOT, "aarch64", "Features : aes pmull\n"), ["aarch64-aes"])
        with patch.object(b, "bench", side_effect=lambda *_: b.simd(self.runner.run, "x86_64", [])):
            self.failure(3)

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

    def test_cleanup_leader_timeout_fails_even_after_late_reap(self):
        p = Mock(pid=123, returncode=None)
        p.wait.side_effect = subprocess.TimeoutExpired("child", 0)
        with patch.object(os, "killpg"), patch.object(os, "waitpid", side_effect=[(123, 0), ChildProcessError]):
            self.assert_cleanup_failure_closes_fd(p)
        self.assertEqual(p.returncode, 0)

    def test_cleanup_descendant_deadline_fails(self):
        p = Mock(pid=123, returncode=0)
        with patch.object(os, "waitpid", return_value=(0, 0)) as waitpid:
            self.assert_cleanup_failure_closes_fd(p)
        waitpid.assert_called_once_with(-123, os.WNOHANG)

    def assert_cleanup_failure_closes_fd(self, p):
        fd = os.open(os.devnull, os.O_RDONLY)
        with self.assertRaisesRegex(b.Failure, "cleanup incomplete for process group 123"):
            b.cleanup(p, fd, wait_s=0)
        with self.assertRaises(OSError) as caught:
            os.fstat(fd)
        self.assertEqual(caught.exception.errno, errno.EBADF)

    def test_cleanup_failure_preserves_setup_error(self):
        error = OSError(errno.EMFILE, "pidfd unavailable")
        with patch.object(subprocess, "Popen"), patch.object(os, "pidfd_open", side_effect=error), \
                patch.object(b, "cleanup", side_effect=b.Failure("incomplete reap")), \
                self.assertRaises(OSError) as caught:
            self.runner.run(["true"])
        self.assertIs(caught.exception, error)
        self.assertIn("cleanup error: incomplete reap", caught.exception.__notes__)

    def test_cleanup_failure_after_successful_exit(self):
        cleanup = b.cleanup

        def incomplete(p, fd):
            self.assertEqual(p.returncode, 0)
            with patch.object(os, "waitpid", return_value=(0, 0)):
                cleanup(p, fd, wait_s=0)

        with patch.object(b, "cleanup", incomplete), self.assertRaisesRegex(b.Failure, "cleanup incomplete"):
            self.runner.run(["true"])

    def test_pidfd_open_failure_reaps_group(self):
        self.check_setup_failure("pidfd_open", errno.EMFILE)

    def test_affinity_restore_failure_reaps_group(self):
        self.check_setup_failure("sched_setaffinity", errno.EPERM)

    def check_setup_failure(self, operation, code):
        # Adopt the orphan so a missing group reap cannot be hidden by init.
        prctl = ctypes.CDLL(None).prctl
        previous = ctypes.c_int()
        self.assertEqual(prctl(37, ctypes.byref(previous), 0, 0, 0), 0)  # PR_GET_CHILD_SUBREAPER
        self.assertEqual(prctl(36, 1, 0, 0, 0), 0)  # PR_SET_CHILD_SUBREAPER
        self.addCleanup(prctl, 36, previous.value, 0, 0, 0)
        ready = self.tmp / "ready"
        cmd = ["sh", "-c", 'sleep 30 & echo "$$ $!" > ready; wait']
        error = OSError(code, os.strerror(code))
        calls = 0

        def fail(*args):
            nonlocal calls
            calls += 1
            if operation == "sched_setaffinity" and calls == 1:
                return  # Mock the initial pin without changing test affinity.
            deadline = time.monotonic() + 5
            while not ready.exists() or not ready.stat().st_size:
                if time.monotonic() >= deadline:
                    self.fail("grandchild not started")
                time.sleep(0.01)
            raise error

        with patch.object(os, operation, side_effect=fail), self.assertRaises(OSError) as caught:
            self.runner.run(cmd, cpus=b.affinity(1) if operation == "sched_setaffinity" else None)
        self.assertIs(caught.exception, error)
        leader, child = map(int, ready.read_text().split())
        for pid in (leader, child):
            with self.assertRaises(ProcessLookupError):
                os.kill(pid, 0)
        with self.assertRaises(ChildProcessError):
            os.waitpid(-leader, os.WNOHANG)

    def test_owned_cleanup_kills_group_and_preserves_unrelated_children(self):
        unrelated_same_pgid = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
        unrelated_own_sess = subprocess.Popen(
            [sys.executable, "-c", "import time; time.sleep(60)"], start_new_session=True
        )

        def stop(proc):
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=5)

        self.addCleanup(stop, unrelated_same_pgid)
        self.addCleanup(stop, unrelated_own_sess)

        # Timeout path: benchmark child spawns a background grandchild in its own group.
        pid_file = self.tmp / "grandchild.pid"
        grandchild = 'import os,sys,time; open(sys.argv[1],"w").write(str(os.getpid())); time.sleep(60)'
        with self.assertRaises(b.Failure) as caught:
            self.runner.run(
                ["sh", "-c", '"$@" & wait', "parent", sys.executable, "-c", grandchild, pid_file], budget=0.5
            )
        self.assertEqual(caught.exception.code, 124)
        deadline = time.monotonic() + 2.0
        gpid = int(pid_file.read_text())
        while time.monotonic() < deadline:
            try:
                os.kill(gpid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.02)
        with self.assertRaises(ProcessLookupError):
            os.kill(gpid, 0)

        # Normal exit path leaving a lingering background grandchild in the owned group.
        lingering_file = self.tmp / "lingering.pid"
        rc, _, _ = self.runner.run(
            [
                "sh",
                "-c",
                '"$@" & while [ ! -s "$4" ]; do sleep 0.01; done; exit 0',
                "parent",
                sys.executable,
                "-c",
                grandchild,
                lingering_file,
            ],
            budget=5.0,
        )
        self.assertEqual(rc, 0)
        lpid = int(lingering_file.read_text())
        deadline = time.monotonic() + 2.0
        while time.monotonic() < deadline:
            try:
                os.kill(lpid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.02)
        with self.assertRaises(ProcessLookupError):
            os.kill(lpid, 0)

        # Both unrelated pre-existing children must still be alive.
        self.assertIsNone(unrelated_same_pgid.poll())
        self.assertIsNone(unrelated_own_sess.poll())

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
        checkout = self.tmp / f"readonly-{profile}"
        in_scope = [
            line.split(maxsplit=1)[1]
            for line in (b.ROOT / "FILES").read_text().splitlines()
            if b.in_cpu_scope(line.split(maxsplit=1)[1])
        ]
        for name in [*in_scope, "FILES", "scripts/bench_fp2_verifier.py"]:
            target = checkout / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(b.ROOT / name, target)
            target.chmod(target.stat().st_mode & 0o555)
        for folder in sorted([checkout, *(p for p in checkout.rglob("*") if p.is_dir())], key=lambda p: len(p.parts), reverse=True):
            folder.chmod(0o500)
        self.addCleanup(b.chmod_writable, checkout)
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
                "--json",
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
        for key in ("fp2_schema", "pinned", "bench_reps", "honest_verified", "differential_identical", "corpus_cases"):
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
