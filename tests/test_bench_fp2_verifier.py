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
import tarfile
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

from scripts import bench_fp2_verifier as b

REFUSE = "echo 'NO: line 1 (work, ): the proof of work fails'; exit 1"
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

    def test_cleanup_zero_waitpid_caps_sleep_and_fails_on_expiry(self):
        for remaining in (0, 1 / 256):
            ticks = [10, 10.5 - remaining, 10.5]
            with self.subTest(remaining=remaining), patch.object(os, "killpg"), \
                    patch.object(b.time, "monotonic", side_effect=ticks), \
                    patch.object(b.time, "sleep") as sleep, \
                    patch.object(os, "waitpid", side_effect=[(0, 0), ChildProcessError]) as probe:
                fd = os.open(os.devnull, os.O_RDONLY)
                with self.assertRaisesRegex(b.Failure, "cleanup incomplete"):
                    b.cleanup(Mock(pid=123, returncode=0), fd, wait_s=0.5)
                with self.assertRaises(OSError) as caught:
                    os.fstat(fd)
                self.assertEqual(caught.exception.errno, errno.EBADF)
                probe.assert_called_once_with(-123, os.WNOHANG)
                if remaining:
                    sleep.assert_called_once_with(remaining)
                else:
                    sleep.assert_not_called()

    def test_xdg_vars_isolated_and_logs_dir_tamper_fails(self):
        keys = ("XDG_CACHE_HOME", "XDG_STATE_HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_RUNTIME_DIR")
        with patch.dict(os.environ, dict.fromkeys(keys, "/host")):
            runner = b.Runner(30, self.tmp, self.tmp)
        for key in keys:
            self.assertEqual(Path(runner.env[key]).parent, self.tmp)
        with tempfile.TemporaryFile(dir=runner.logs_dir):
            runner.check()
        (runner.logs_dir / "named").touch()
        for check in (runner.check, lambda: runner.run(["true"])):
            with self.assertRaisesRegex(b.Failure, "fixture tree changed") as caught:
                check()
            self.assertEqual(caught.exception.code, 4)

    def test_cleanup_descendant_deadline_fails(self):
        p = Mock(pid=123, returncode=0)
        with patch.object(os, "waitpid", return_value=(0, 0)) as waitpid:
            self.assert_cleanup_failure_closes_fd(p)
        waitpid.assert_called_once_with(-123, os.WNOHANG)

    def test_cleanup_deadline_expires_during_consecutive_reaps(self):
        p = Mock(pid=123, returncode=0)
        # First call establishes deadline=10.0 + 0.5 = 10.5; after two positive
        # reaps monotonic() crosses 10.5 before ECHILD can be observed.
        ticks = iter([10.0, 10.2, 10.6])
        wait_results = [(456, 0), (457, 0), ChildProcessError]
        with patch.object(b.time, "monotonic", side_effect=ticks), \
                patch.object(os, "waitpid", side_effect=wait_results) as waitpid:
            fd = os.open(os.devnull, os.O_RDONLY)
            with self.assertRaisesRegex(b.Failure, "cleanup incomplete for process group 123"):
                b.cleanup(p, fd, wait_s=0.5)
            with self.assertRaises(OSError) as caught:
                os.fstat(fd)
            self.assertEqual(caught.exception.errno, errno.EBADF)
        self.assertEqual(waitpid.call_count, 2)

    def test_main_collapses_note_whitespace(self):
        exc = b.Failure("primary\n  failure  message", 4)
        exc.add_note("cleanup\n\terror:   line1\n  line2  ")
        out, err = io.StringIO(), io.StringIO()
        with patch.object(b, "bench", side_effect=exc), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = b.main(["--profile", FAST, "--json"])
        self.assertEqual(rc, 4)
        self.assertEqual(out.getvalue(), "")
        self.assertEqual(
            err.getvalue().splitlines(),
            ["primary failure message", "cleanup error: line1 line2"],
        )

    def test_pin_tree_rejects_added_file_in_root_and_symlink_base(self):
        root = self.tmp / "staged-root"
        (root / "proved").mkdir(parents=True)
        (root / "verifier").mkdir(parents=True)
        (root / "keep.py").write_text("ok = True\n")
        proved_out = self.tmp / "p-out"
        verifier_target = self.tmp / "v-tgt"
        root_out = self.tmp / "r-out"
        for folder in (proved_out, verifier_target, root_out):
            folder.mkdir()
        runner = b.Runner(30, self.tmp, root)
        root_links = frozenset({root / "proved/out", root / "verifier/target", root / "out"})
        for link, target in (
            (root / "proved/out", proved_out),
            (root / "verifier/target", verifier_target),
            (root / "out", root_out),
        ):
            link.symlink_to(target)
            runner.pins[link] = (target, None)
        runner.pin_tree(root, allowed_symlinks=root_links)
        for link in root_links:
            self.assertIsInstance(runner.pins[link], tuple)

        # Child drops root/sitecustomize.py during Runner.run() -> fails closed with exit 4.
        with self.assertRaises(b.Failure) as caught:
            runner.run(
                [sys.executable, "-c", "import pathlib; pathlib.Path('sitecustomize.py').write_text('x=1')"]
            )
        self.assertEqual(caught.exception.code, 4)
        (root / "sitecustomize.py").unlink()
        runner.check()

        # Unallowed symlink inside base fails pin_tree with exit 4.
        bad_link = root / "rogue"
        bad_link.symlink_to(root_out)
        with self.assertRaises(b.Failure) as caught:
            runner.pin_tree(root, allowed_symlinks=root_links)
        self.assertEqual(caught.exception.code, 4)
        bad_link.unlink()
        runner.check()

        # Replacing pinned base directory with a symlink fails Runner.check() with exit 4.
        moved = self.tmp / "moved-root"
        root.rename(moved)
        root.symlink_to(moved)
        with self.assertRaises(b.Failure) as caught:
            runner.check()
        self.assertEqual(caught.exception.code, 4)

    def test_pinned_readonly_scratch_tamper_fails(self):
        root = self.tmp / "scratch-root"
        root.mkdir()
        runner = b.Runner(30, self.tmp, root)
        ro_home = self.tmp / "ro-home"
        root_out = self.tmp / "root-out"
        suite_dir = self.tmp / "suite-dir"
        ro_home.mkdir(mode=0o500)
        root_out.mkdir()
        suite_dir.mkdir()
        (suite_dir / "marker").write_text("ok\n")
        self.addCleanup(b.chmod_writable, self.tmp)
        for folder in (root_out, suite_dir):
            b.chmod_readonly(folder)
            runner.pin_tree(folder)
        runner.pin_tree(ro_home)
        runner.env.update(
            HOME=str(ro_home),
            TMPDIR=str(ro_home),
            CARGO_HOME=str(ro_home),
            XDG_CACHE_HOME=str(ro_home),
            XDG_STATE_HOME=str(ro_home),
        )
        # Runner.logs_dir is never exported in runner.env, and Runner.run() succeeds with ro-home.
        self.assertNotIn(str(runner.logs_dir), runner.env.values())
        probe = runner.run(
            [
                sys.executable,
                "-c",
                "import os, pathlib, sys\n"
                "try:\n"
                " pathlib.Path(os.environ['HOME'], 'x').write_text('no')\n"
                "except PermissionError:\n"
                " sys.exit(0)\n"
                "sys.exit(9)",
            ],
            check=False,
        )
        self.assertEqual(probe[0], 0, probe[1])

        # Child chmods and writes a file into each pinned read-only scratch dir -> exit 4.
        for target_dir in (root_out, suite_dir, ro_home):
            injected = target_dir / "cache.bin"
            with self.assertRaises(b.Failure) as caught:
                runner.run(
                    [
                        sys.executable,
                        "-c",
                        "import os, pathlib, sys; d = pathlib.Path(sys.argv[1]); "
                        "os.chmod(d, 0o700); (d / 'cache.bin').write_bytes(b'cached')",
                        str(target_dir),
                    ]
                )
            self.assertEqual(caught.exception.code, 4)
            injected.unlink()
            target_dir.chmod(0o500)
            runner.check()

    def test_compile_circuit_locked_tape_parent_and_sibling_detection(self):
        root = self.tmp / "cc-root"
        suite_dir = self.tmp / "cc-suite"
        tape_parent = self.tmp / "tape-run"
        root.mkdir()
        (suite_dir / "circuit").mkdir(parents=True)
        (suite_dir / "circuit/program").write_text("prog\n")
        tape_parent.mkdir(mode=0o500)
        self.addCleanup(b.chmod_writable, self.tmp)
        runner = b.Runner(30, self.tmp, root)

        # tape_parent must be distinct from suite_dir.
        with self.assertRaises(b.Failure) as caught:
            b.compile_circuit(runner.run, suite_dir, suite_dir, b.affinity(1), "true")
        self.assertEqual(caught.exception.code, 4)

        # Normal compile_circuit run: parent of --tape folder is tape_parent, distinct
        # from suite_dir, and locked 0o500 while the child runs.
        check_parent = self.executable(
            f"""exec {sys.executable} -c '
import os, pathlib, stat, sys
folder = pathlib.Path(sys.argv[3])
parent = folder.parent
assert parent.resolve() == pathlib.Path({json.dumps(str(tape_parent))}).resolve(), parent
assert parent.resolve() != pathlib.Path({json.dumps(str(suite_dir))}).resolve()
assert stat.S_IMODE(parent.stat().st_mode) == 0o500, oct(parent.stat().st_mode)
try:
    (parent / "escape").write_text("x")
except PermissionError:
    pass
else:
    sys.exit(9)
(folder / "addresses").write_bytes(b"addr")
(folder / "steps").write_bytes(b"step")
print("THE TAPE AGREES in 2422 outputs")
sys.exit(6)
' "$@" """,
            "fake-cc-ok",
        )
        expected_hashes = {
            "addresses": "8d26e7377262641541058e5a55f6bcff298e9e06a70f11a1e7debd0048b9313e",
            "steps": "2a4eb19bca3dfbd2040f86ade94f050cac0801a73ff2e855c6a655442633084f",
        }
        real_digest = b.digest

        def fake_digest(path):
            # Preserve real regular-file / non-symlink enforcement.
            real_digest(path)
            return expected_hashes[path.name]

        with patch.object(b, "digest", side_effect=fake_digest):
            elapsed = b.compile_circuit(runner.run, suite_dir, tape_parent, b.affinity(1), check_parent)
        self.assertGreater(elapsed, 0.0)
        self.assertEqual(list(tape_parent.iterdir()), [])

        # Child writes symlink for addresses -> digest() fails closed with exit 4.
        symlink_out = self.executable(
            f"""exec {sys.executable} -c '
import pathlib, sys
folder = pathlib.Path(sys.argv[3])
real = folder / "real"
real.write_bytes(b"addr")
(folder / "addresses").symlink_to(real)
(folder / "steps").write_bytes(b"step")
print("THE TAPE AGREES in 2422 outputs")
sys.exit(6)
' "$@" """,
            "fake-cc-sym",
        )
        with self.assertRaises(b.Failure) as caught:
            b.compile_circuit(runner.run, suite_dir, tape_parent, b.affinity(1), symlink_out)
        self.assertEqual(caught.exception.code, 4)
        self.assertEqual(list(tape_parent.iterdir()), [])

        # Child chmods tape_parent and leaves behind a sibling file -> fails closed with exit 4.
        sibling_drop = self.executable(
            f"""exec {sys.executable} -c '
import os, pathlib, sys
folder = pathlib.Path(sys.argv[3])
os.chmod(folder.parent, 0o700)
(folder.parent / "sibling.cache").write_bytes(b"persist")
(folder / "addresses").write_bytes(b"addr")
(folder / "steps").write_bytes(b"step")
print("THE TAPE AGREES in 2422 outputs")
sys.exit(6)
' "$@" """,
            "fake-cc-sibling",
        )
        with patch.object(b, "digest", side_effect=fake_digest), self.assertRaises(b.Failure) as caught:
            b.compile_circuit(runner.run, suite_dir, tape_parent, b.affinity(1), sibling_drop)
        self.assertEqual(caught.exception.code, 4)
        tape_parent.chmod(0o700)
        (tape_parent / "sibling.cache").unlink()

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
        for name in [*in_scope, "FILES", "scripts/bench_fp2_verifier.py", b.BASE_ARCHIVE]:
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
        self.assertGreater(data["altered_rejected"], b.DIFF_FUZZ_COUNT)
        for key in ("fp2_schema", "pinned", "bench_reps"):
            self.assertEqual(data[key], 1)
        for key in ("honest_verified", "differential_identical", "corpus_cases"):
            self.assertEqual(data[key], 3)
        self.assertEqual(
            data["verify_wall_s"], data["verify_j1_wall_s" if profile == FAST else "verifier_batch_wall_s"]
        )
        self.assertGreater(data["peak_rss_kib"], 0)
        for key, value in data.items():
            if key.endswith("_s"):
                self.assertGreater(value, 0)

    def test_seed(self):
        self.assertEqual(b.derive_seed("a"), b.derive_seed("a"))
        self.assertNotEqual(b.derive_seed("a"), b.derive_seed("b"))
        self.assertNotEqual(b.derive_seed(), b.derive_seed())
        self.assertEqual(len(b.derive_seed()), 32)
        draw = lambda tag: b.child_rng(b.derive_seed("a"), tag).randbytes(16)
        self.assertEqual(draw(b"x"), draw(b"x"))
        self.assertNotEqual(draw(b"x"), draw(b"y"))

    def test_base_archive(self):
        sources = b.base_verifier_sources(b.ROOT)
        self.assertIn(b"the opened columns do not lead to the root", sources["verifier/src/commitments.rs"])
        shutil.copy(b.ROOT / "FILES", self.tmp)
        archive = self.tmp / b.BASE_ARCHIVE
        archive.parent.mkdir()
        with self.assertRaisesRegex(b.Failure, "missing base verifier archive"):
            b.base_verifier_sources(self.tmp)

        def pack(files):
            with tarfile.open(archive, "w:xz") as tar:
                for name, data in files:
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))

        whole = list(sources.items())
        pack(whole)
        self.assertEqual(b.digest(archive), b.BASE_ARCHIVE_DIGEST)
        self.assertEqual(b.base_verifier_sources(self.tmp), sources)
        pack(list(reversed(whole)))
        with self.assertRaisesRegex(b.Failure, "base verifier archive mismatch") as caught:
            b.base_verifier_sources(self.tmp)
        self.assertEqual(caught.exception.code, 4)
        name, data = whole[0]
        for files in (whole[1:], [(name, data + b" "), *whole[1:]], [*whole, whole[0]], [*whole, ("../x", b"")]):
            pack(files)
            with patch.object(b, "BASE_ARCHIVE_DIGEST", b.digest(archive)):
                with self.assertRaisesRegex(b.Failure, "base verifier archive mismatch") as caught:
                    b.base_verifier_sources(self.tmp)
                self.assertEqual(caught.exception.code, 4)

    def fuzz(self, candidate, index=True, seed="test", oracle_script=REFUSE):
        """The differential stage on stand-ins. Each gets the proof's path last."""
        sub = Path(tempfile.mkdtemp(dir=self.tmp))
        runner = b.Runner(30, sub, sub)
        x = b.prepare(sub, b.ROOT)
        runner.pin_tree(x)
        oracle_bin = sub / "oracle"
        oracle_bin.write_text("#!/bin/sh\n" + oracle_script + "\n")
        oracle_bin.chmod(0o700)
        cand_bin = sub / "candidate"
        cand_bin.write_text("#!/bin/sh\n" + candidate + "\n")
        cand_bin.chmod(0o700)
        proof = x / "given/proof"
        oracle = [oracle_bin, proof]
        fake = [cand_bin, proof]
        return b.differential_fuzz(
            runner, x, b.ROOT, index, b.derive_seed(seed), b.affinity(4), oracle, oracle, fake,
            cand_fv_check=None if index else fake, base_verifier_cmd=oracle if index else None,
        )

    def test_differential_counts(self):
        for index in (True, False):
            refusals, count = self.fuzz(REFUSE, index)
            random_ones = [x for x in refusals if x.startswith("rand_proof_")]
            self.assertEqual(len(random_ones), b.DIFF_FUZZ_COUNT)
            self.assertEqual(len({x.rsplit("_", 1)[1] for x in random_ones}), b.DIFF_FUZZ_COUNT)
            self.assertEqual(count, len(refusals))
            self.assertLessEqual({label for label, _ in b.TARGETED_PROOF_MUTATIONS}, refusals.keys())
        self.assertGreaterEqual(b.DIFF_FUZZ_COUNT, 300)

    def test_differential_seed_varies_offsets(self):
        r1, _ = self.fuzz(REFUSE, True, seed="seed-one")
        r2, _ = self.fuzz(REFUSE, True, seed="seed-two")
        o1 = {x.rsplit("_", 1)[1] for x in r1 if x.startswith("rand_proof_")}
        o2 = {x.rsplit("_", 1)[1] for x in r2 if x.startswith("rand_proof_")}
        self.assertNotEqual(o1, o2)

    def test_differential_rejects(self):
        for candidate in ("echo 'YES: fine'; exit 0", "exit 0", "exit 3", "echo 'NO: YES'; exit 1"):
            with self.subTest(candidate):
                with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS") as caught:
                    self.fuzz(candidate)
                self.assertEqual(caught.exception.code, 4)
        with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS: candidate refusal diverged") as caught:
            self.fuzz("echo 'NO: other words'; exit 1", index=False)
        self.assertEqual(caught.exception.code, 4)

    def test_differential_rejects_a_lost_commitment_check(self):
        # Accepts only proofs whose sole change lies on one path to a root, as without commitments.rs:68.
        good = b.ROOT / "examples/stored/given/proof"
        offset = dict(b.TARGETED_PROOF_MUTATIONS)["merkle sibling early 421"]
        candidate = (
            f"[ \"$(cmp -l \"$1\" {good} 2>&1 | awk '{{print $1}}')\" = {offset + 1} ] && {{ echo YES; exit 0; }}; "
            + REFUSE
        )
        with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS.*merkle sibling early 421") as caught:
            self.fuzz(candidate)
        self.assertEqual(caught.exception.code, 4)

    def test_pow_tampers_leave_one_fault(self):
        proof = (b.ROOT / "examples/stored/given/proof").read_bytes()
        before, bits, name = b.STORED_LAST_TOSS
        before, name = bytes.fromhex(before), bytes.fromhex(name)
        last = (512 << bits) - 1

        def works(nonce):  # transcript.rs, toss()
            passes = lambda v: b.pow_value(before, v) % (1 << bits) == 0
            return nonce <= last and passes(nonce) or nonce == last and not any(map(passes, range(last)))

        self.assertTrue(works(int.from_bytes(proof[-8:], "little")))
        tampers = dict(b.pow_tampers(proof, before, bits, name))
        self.assertEqual(
            {x.removeprefix("pow-only ") for x in tampers}, {"fails", "a bit too few", "out of range", "search not empty"}
        )
        for label, changed in tampers.items():
            self.assertEqual(changed[:-8], proof[:-8], label)
            self.assertFalse(works(int.from_bytes(changed[-8:], "little")), label)
        few = b.pow_value(before, int.from_bytes(tampers["pow-only a bit too few"][-8:], "little"))
        self.assertEqual(few % (1 << bits - 1), 0)
        far = int.from_bytes(tampers["pow-only out of range"][-8:], "little")
        self.assertTrue(far > last and b.pow_value(before, far) % (1 << bits) == 0)
        # A probe on another proof, or behind another transcript, isn't sound.
        for args in [(proof[:-1] + b"\1", before, bits, name), (proof, name, bits, name), (proof, before, bits, before)]:
            with self.assertRaisesRegex(b.Failure, "doesn't fit"):
                b.pow_tampers(*args)

    def test_differential_rejects_a_lost_proof_of_work(self):
        # Each candidate accepts one PoW-only probe and refuses all else as the oracle does.
        proof = (b.ROOT / "examples/stored/given/proof").read_bytes()
        before, bits, name = b.STORED_LAST_TOSS
        tampers = b.pow_tampers(proof, bytes.fromhex(before), bits, bytes.fromhex(name))
        for index in (True, False):
            for label, changed in tampers:
                end = changed[-8:].hex()
                same = f"cmp -s -n {len(proof) - 8} \"$1\" {b.ROOT}/examples/stored/given/proof"
                tail = "$(tail -c 8 \"$1\" | od -An -tx1 | tr -d ' \\n')"
                candidate = f"{same} && [ \"{tail}\" = {end} ] && {{ echo YES; exit 0; }}; {REFUSE}"
                with self.subTest(label, index=index), self.assertRaisesRegex(
                    b.Failure, "REJECTED_VACUOUS: candidate accepted.*" + label
                ) as caught:
                    self.fuzz(candidate, index)
                self.assertEqual(caught.exception.code, 4)

    def test_pow_probe_wants_the_reason(self):
        # Refused, but by some other check: the proof of work itself went unseen.
        with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS: candidate missed the proof of work") as caught:
            self.fuzz("echo 'NO: line 9 (open, ): the proof ends too soon'; exit 1")
        self.assertEqual(caught.exception.code, 4)
        # An oracle that refuses for another reason, or at another line, shows an unsound probe, not a bad candidate.
        with self.assertRaisesRegex(b.Failure, "unsound probe") as caught:
            self.fuzz(REFUSE, oracle_script="echo 'NO: refused'; exit 1")
        self.assertEqual(caught.exception.code, 1)
        said = "NO: line 64 (work, layer0): the proof of work fails"
        b.check_pow_refusal("x", said, said, "line 64 (work,")
        with self.assertRaisesRegex(b.Failure, "unsound probe"):
            b.check_pow_refusal("x", said, said, "line 6 (work,")

    def test_spoil_plan_covers_each_kind_of_line(self):
        program = self.tmp / "program"
        kinds = list(b.POW_OPS)
        ops = [{"op": x, "who": "pv", ("bits" if x == "work" else "work"): 2} for x in kinds]
        idle = [{"op": "work", "who": "pv", "bits": 0}, {"op": "sumcheck", "who": "p", "work": 2}]
        program.write_text("\n".join(json.dumps(x) for x in [{"format": 4}, *idle, *ops]) + "\n")
        plan = b.spoil_plan(program, b.child_rng(b.derive_seed("a"), b"x"))
        self.assertEqual([(op, line) for op, line, _ in plan], [(op, i + 4) for i, op in enumerate(kinds)])
        self.assertTrue(all(turn < b.POW_OPS[op] for op, _, turn in plan))
        program.write_text("\n".join(json.dumps(x) for x in [{"format": 4}, *ops[1:]]) + "\n")
        with self.assertRaisesRegex(b.Failure, "no line with work"):
            b.spoil_plan(program, b.child_rng(b.derive_seed("a"), b"x"))

    def test_private_folder_for_each_run(self):
        homes = self.tmp / "homes"
        self.runner.isolate(homes)
        memo = self.executable(
            f"for v in {' '.join(b.PRIVATE_VARIABLES)}; do\n"
            '  eval "d=\\$$v"; [ -d "$d" ] || exit 8; [ ! -e "$d/memo-$v" ] || exit 9\n'
            '  : > "$d/memo-$v" || exit 7\n'
            'done; mkdir "$HOME/locked"; : > "$HOME/locked/x"; chmod 500 "$HOME/locked"; echo "$HOME"'
        )
        seen = set()
        # The timed path, the bracketed path and the threaded path; a caller's environment can't undo it.
        for run in (self.runner.run, self.runner.run_batch_item, self.runner.run_unpinned) * 2:
            rc, text, _ = run([memo], check=False, env_override={"TMPDIR": str(self.tmp)})
            self.assertEqual(rc, 0, text)
            home = Path(text.strip())
            self.assertEqual(home.parent, homes)
            self.assertFalse(home.exists())
            seen.add(home)
        self.assertEqual(len(seen), 6)
        self.assertEqual(list(homes.iterdir()), [])
        # It goes when the run fails or times out, too.
        for cmd, budget in ((["false"], 5), (["sleep", "9"], 0.2)):
            with self.assertRaises(b.Failure):
                self.runner.run(cmd, budget=budget)
            self.assertEqual(list(homes.iterdir()), [])

    def test_private_folder_escape_fails(self):
        self.runner.isolate(self.tmp / "homes")
        for run in (self.runner.run, self.runner.run_batch_item):
            with self.assertRaisesRegex(b.Failure, "private folders changed") as caught:
                run([self.executable(': > "$HOME/../memo"')])
            self.assertEqual(caught.exception.code, 4)
            with self.assertRaisesRegex(b.Failure, "private folders changed"):
                self.runner.run(["true"])
            (self.tmp / "homes/memo").unlink()
        self.runner.run(["true"])

    def test_fresh_verifier_output_oracle_and_normalize(self):
        case = {
            "name": "tick_c1",
            "proof_size": 451882,
            "batch_hex": "aa" * 32,
            "weights_id": "bb" * 32,
            "safeguard_id": "cc" * 32,
        }
        base = [
            "program " + "11" * 32,
            "weights " + "bb" * 32 + " 1234",
            "safeguard " + "cc" * 32 + " 5678",
            "batch " + "aa" * 32,
            "index " + "dd" * 32 + " 99",
            "YES TOY UNCERTIFIED: 451882 bytes, 4 checks, 0 requests, 0.123 s",
        ]
        cand_same = [*base[:-1], "YES TOY UNCERTIFIED: 451882 bytes, 4 checks, 0 requests, 0.089 s"]
        b.check_fresh_verifier_output(cand_same, case, base_verifier_lines=base)
        bad_batch = [*base[:3], "batch " + "ff" * 32, *base[4:]]
        with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS"):
            b.check_fresh_verifier_output(bad_batch, case, base_verifier_lines=base)
        with self.assertRaisesRegex(b.Failure, "REJECTED_VACUOUS"):
            b.check_fresh_verifier_output(bad_batch, case, base_verifier_lines=None)
        self.assertEqual(
            b.normalize_fv_lines(["line0", "fv 0.20.0 for x86_64-v3, plain", "line2"]),
            b.normalize_fv_lines(["line0", "fv 0.20.0 for x86_64-v4, fast", "line2"]),
        )

    def test_emit_samples_opt_in(self):
        captured = {}

        def fake_bench(args, tmp):
            captured["emit_samples"] = args.emit_samples
            captured["seed"] = args.seed
            out = _sample(FAST)
            if args.emit_samples:
                out.update(
                    verify_samples_s=[2.0],
                    verify_warmup_samples_s=[2.1],
                    secondary_samples_s=[1.0],
                    secondary_warmup_samples_s=[1.1],
                )
            return out

        for extra, expect_samples in (([], False), (["--emit-samples", "--seed", "s1"], True)):
            out, err = io.StringIO(), io.StringIO()
            with patch.object(b, "bench", side_effect=fake_bench), patch.object(b, "frozen", return_value={}):
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    rc = b.main(["--profile", FAST, "--reps", "1", "--warmup", "1", "--json", *extra])
            self.assertEqual(rc, 0, err.getvalue())
            self.assertEqual(captured["emit_samples"], expect_samples)
            if expect_samples:
                self.assertEqual(captured["seed"], "s1")
                raw = json.loads(out.getvalue())
                self.assertEqual(raw["verify_samples_s"], [2.0])
                self.assertEqual(raw["verify_warmup_samples_s"], [2.1])
                self.assertEqual(raw["secondary_samples_s"], [1.0])
                self.assertEqual(raw["secondary_warmup_samples_s"], [1.1])
            else:
                parse(out.getvalue(), FAST)

    def test_stage_mutation_file_preserves_thin_and_sidecars(self):
        kit = self.tmp / "kit"
        kit.mkdir()
        thin = kit / "proof.thin"
        seal = kit / "proof.seal"
        late = kit / "proof.thin.late"
        thin.write_bytes(b"thin-orig")
        seal.write_bytes(b"seal-bytes")
        late.write_bytes(b"late-bytes")
        seal.chmod(0o444)
        work = self.tmp / "w0"
        work.mkdir()
        self.addCleanup(b.chmod_writable, self.tmp)

        staged = b.stage_mutation_file(work, thin, b"thin-mut")
        self.assertEqual(staged, work / "mutated.thin")
        self.assertEqual(staged.read_bytes(), b"thin-mut")
        self.assertEqual((work / "mutated.seal").read_bytes(), b"seal-bytes")
        self.assertEqual((work / "mutated.thin.late").read_bytes(), b"late-bytes")

        # Stale sidecars are removed when a subsequent .thin target lacks them.
        late.unlink()
        staged2 = b.stage_mutation_file(work, thin, b"thin-mut-2")
        self.assertEqual(staged2.read_bytes(), b"thin-mut-2")
        self.assertTrue((work / "mutated.seal").exists())
        self.assertFalse((work / "mutated.thin.late").exists())

        # Non-.thin targets keep using mutated.bin.
        other = self.tmp / "proof"
        other.write_bytes(b"proof-orig")
        staged_other = b.stage_mutation_file(work, other, b"proof-mut")
        self.assertEqual(staged_other, work / "mutated.bin")
        self.assertEqual(staged_other.read_bytes(), b"proof-mut")

    def test_fast(self):
        self.smoke(FAST)

    def test_index(self):
        self.smoke(INDEX)
