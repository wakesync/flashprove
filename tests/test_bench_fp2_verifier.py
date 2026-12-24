"""python3 -B -m unittest tests.test_bench_fp2_verifier (includes offline builds)."""

import contextlib
import ctypes
import errno
import hashlib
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


TIMING = """fp2_schema bench_reps pinned j1_cpus j8_cpus corpus_cases honest_verified differential_identical
altered_rejected peak_rss_kib verify_wall_s verify_wall_min_s verify_wall_max_s"""
TIMING_KEYS = {FAST: KEYS[FAST].replace(" same_simd_ok", ""), INDEX: KEYS[INDEX]}
QUALIFY = """fp2_schema corpus_cases honest_verified differential_identical altered_rejected alike_ok
build_wall_s"""
FV_LINES = [
    b.SOURCE_MARK + "/plan is trusted",
    "fv 0.20.0 for x86_64, without fast/",
    "digest 6bd2",
    "slot 0: YES, m 4, G 0, K 0, E 0, passed, bits 7",
    "YES: 1 clients, of which 1 passed",
]
# A stand-in for fv: it says yes to the inputs with one sum, and refuses all others.
FAKE = """#!{python} -IS
import hashlib, os, sys
h = hashlib.sha256()
for x in sys.argv[1:]:
    path = x.split("=", 1)[-1]
    if os.path.isfile(path):
        h.update(open(path, "rb").read())
{extra}
if h.hexdigest() != "{honest}":
    print("NO: altered")
    sys.exit(1)
print("""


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

    def fake_bundle(self, extra="", profile=FAST, name="bundle"):
        """A bundle whose candidate is a script. Returns its folder and its manifest's digest."""
        scratch = self.tmp / ("make-" + name)
        root = scratch / "source"
        scratch.mkdir()
        staged = b.frozen(b.ROOT, profile == INDEX, root)
        x = b.prepare(scratch, root)
        command = b.commands(x, root)[profile == INDEX]
        h = hashlib.sha256()
        for arg in command[1:]:
            path = Path(str(arg).split("=", 1)[-1])
            if path.is_file():
                h.update(path.read_bytes())
        body = FAKE.format(python=sys.executable, honest=h.hexdigest(), extra=extra)
        lines = ["os.getcwd() + '/plan is trusted'", "'fv 0.20.0 for x86_64-v3, with fast/'", *map(repr, FV_LINES[2:])]
        body += ", ".join(lines) + ", sep='\\n')\nsys.exit(4)\n"
        blobs = {"candidate": body.encode()}
        flags = {"alike_ok": 0, "same_simd_ok": 1}
        if profile == INDEX:
            blobs["program"] = b"program\n"
            del flags["same_simd_ok"]
        refusals = {label: "NO: altered" for label, _, _ in b.cases(x, False)}
        rejected = {label: "NO: altered" for label, _, _ in b.cases(x, profile == INDEX)}
        names = {path.relative_to(root).as_posix(): observed for path, observed in staged.items()}
        source = b.source_record(names, profile == INDEX)
        manifest = b.make_manifest(profile, source, blobs, FV_LINES, refusals, rejected, flags)
        b.publish(manifest, blobs, self.tmp / name)
        self.addCleanup(b.chmod_writable, self.tmp / name)
        shutil.rmtree(scratch)
        return self.tmp / name, hashlib.sha256(manifest).hexdigest()

    def stage(self, *args, profile=FAST):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = b.main(["--profile", profile, "--work-dir", str(self.tmp), *map(str, args)])
        return rc, out.getvalue(), err.getvalue()

    def time_stage(self, bundle, sha, *args, profile=FAST):
        args = ["--reps", "1", "--warmup", "0", "--threads", "1", *args]
        return self.stage("--stage", "time", "--bundle", bundle, "--manifest-sha256", sha, *args, profile=profile)

    def refused(self, bundle, sha, why, *args, profile=FAST, launches=0):
        """The time stage refuses with exit code 4 and no stdout, after so many launches at most."""
        seen = []
        original = b.Runner.run

        def run(runner, cmd, *rest, **named):
            seen.append(cmd)
            return original(runner, cmd, *rest, **named)

        with patch.object(b.Runner, "run", run):
            rc, out, err = self.time_stage(bundle, sha, *args, profile=profile)
        self.assertEqual((rc, out), (4, ""), err)
        self.assertIn(why, err)
        self.assertLessEqual(len(seen), launches)

    def rewrite(self, bundle, change):
        """Changes a manifest and returns its new digest, as a caller would who trusts whoever made it."""
        b.chmod_writable(bundle)
        path = bundle / b.MANIFEST
        data = json.loads(path.read_text())
        change(data)
        path.write_bytes(b.canonical(data))
        return hashlib.sha256(path.read_bytes()).hexdigest()

    def test_split_options(self):
        sha = "0" * 64
        for args in (
            ["--stage", "qualify"],
            ["--export", self.tmp / "x"],
            ["--stage", "time", "--bundle", self.tmp],
            ["--stage", "time", "--manifest-sha256", sha],
            ["--bundle", self.tmp],
            ["--manifest-sha256", sha],
            ["--stage", "time", "--bundle", self.tmp, "--manifest-sha256", sha.replace("0", "A")],
            ["--stage", "time", "--bundle", self.tmp, "--manifest-sha256", sha, "--export", self.tmp / "x"],
            ["--stage", "qualify", "--export", self.tmp],
            ["--stage", "qualify", "--export", self.tmp / "none/x"],
            ["--stage", "qualify", "--export", b.ROOT / "x"],
        ):
            with self.subTest(args=args):
                rc, out, err = self.stage(*args)
                self.assertEqual((rc, out), (2, ""), err)

    def test_time_stage(self):
        bundle, sha = self.fake_bundle()
        seen = []
        original = b.Runner.run

        def run(runner, cmd, *rest, **named):
            seen.append(str(cmd[0]))
            return original(runner, cmd, *rest, **named)

        with patch.object(b.Runner, "run", run):
            rc, out, err = self.time_stage(bundle, sha)
        self.assertEqual(rc, 0, err)
        # It launches nothing but the candidate: gate, batch, gate.
        self.assertEqual({Path(x).parent.name for x in seen}, {"candidate"})
        self.assertEqual(len(seen), 12 + b.FV_BATCH + 12)
        data = json.loads(out)
        manifest = json.loads((bundle / b.MANIFEST).read_text())
        self.assertEqual((data["stage"], data["profile"], data["manifest_sha256"]), ("time", FAST, sha))
        self.assertEqual(data["candidate_sha256"], manifest["files"]["candidate"]["sha256"])
        self.assertEqual(set(data["metrics"]), set((TIMING + " " + TIMING_KEYS[FAST]).split()))
        self.assertEqual(data["metrics"]["altered_rejected"], 11)
        costs = "setup gate_before reps_primary gate_after scratch_after bundle_after checkout_after total"
        self.assertEqual(set(data["costs"]), {x + "_s" for x in costs.split()})
        self.assertLessEqual(sum(v for k, v in data["costs"].items() if k != "total_s"), data["costs"]["total_s"])

    def test_cache_obstacle(self):
        device = self.tmp.stat().st_dev
        mount = f"1 0 {os.major(device)}:{os.minor(device)} / / rw - "
        ext4 = mount + "ext4 /dev/x rw\n"
        good = "CapInh:\t0\nCapPrm:\t0\nCapEff:\t0\nCapAmb:\t0\nNoNewPrivs:\t1\n"
        self.assertIsNone(b.cache_obstacle(self.tmp, good, ext4, 1000))
        for status, mounts, euid, why in [
            (good, ext4, 0, "root"),
            (good.replace("CapEff:\t0", "CapEff:\t2000000"), ext4, 1000, "capabilities"),
            (good.replace("CapPrm:\t0\n", ""), ext4, 1000, "capabilities"),
            (good.replace("Privs:\t1", "Privs:\t0"), ext4, 1000, "gain privileges"),
            ("", ext4, 1000, "capabilities"),
            (good, mount + "tmpfs tmpfs rw\n", 1000, "ext4 or xfs"),
            (good, ext4 + mount + "overlay overlay rw\n", 1000, "ext4 or xfs"),
            (good, "", 1000, "ext4 or xfs"),
        ]:
            self.assertIn(why, b.cache_obstacle(self.tmp, status, mounts, euid))

    def test_cached_checks_fall_back_or_fail_closed(self):
        bundle, sha = self.fake_bundle()
        reads = []
        original = b.digest

        def digest(path):
            reads.append(path)
            return original(path)

        def count(obstacle, *args):
            reads.clear()
            with patch.object(b, "cache_obstacle", return_value=obstacle), patch.object(b, "digest", digest):
                rc, out, err = self.time_stage(bundle, sha, *args)
            return rc, out, err, sum(path.name == "weights.proof" for path in reads)

        rc, out, err, full = count("runs as root")
        self.assertEqual(rc, 0, err)
        self.assertEqual(json.loads(out)["checks"], "full: runs as root")
        # Without the cache every file is read on both sides of every launch.
        self.assertGreaterEqual(full, 2 * (12 + b.FV_BATCH + 12))
        rc, out, err, cached = count(None)
        self.assertEqual(rc, 0, err)
        self.assertEqual(json.loads(out)["checks"], "cached")
        self.assertLess(cached, full / 3)
        rc, out, err, _ = count("runs as root", "--require-cached-checks")
        self.assertEqual((rc, out), (3, ""), err)
        self.assertEqual(self.stage("--require-cached-checks")[0], 2)

    def test_cached_runner(self):
        folder = self.tmp / "tree"
        folder.mkdir()
        path = folder / "file"
        path.write_bytes(b"one")
        runner = b.CachedRunner(30, self.tmp, self.tmp)
        runner.pin_tree(folder)
        time.sleep(0.15)
        runner.check()
        self.assertIn(path, runner.known)
        with patch.object(b, "digest", side_effect=AssertionError):
            runner.check()
        # Same size, and the old times put back: the ctime still tells.
        old = path.stat()
        path.write_bytes(b"two")
        os.utime(path, ns=(old.st_atime_ns, old.st_mtime_ns))
        with self.assertRaisesRegex(b.Failure, "integrity mismatch"):
            runner.check()
        path.write_bytes(b"one")
        runner.check()
        self.assertNotIn(path, runner.known)  # it changed too recently to be trusted by its times
        time.sleep(0.15)
        runner.check()
        # A file put in its place, a link, a new file and one that a stale entry hides are all found.
        other = self.tmp / "other"
        other.write_bytes(b"two")
        os.replace(other, path)
        with self.assertRaisesRegex(b.Failure, "integrity mismatch"):
            runner.check()
        path.unlink()
        path.symlink_to(self.tmp / "nowhere")
        with self.assertRaisesRegex(b.Failure, "fixture tree changed"):
            runner.check()
        path.unlink()
        path.write_bytes(b"two")
        x = path.stat()
        mark = (x.st_dev, x.st_ino, x.st_mode, x.st_nlink, x.st_size, x.st_mtime_ns, x.st_ctime_ns)
        runner.known[path] = mark, runner.pins[path]
        runner.check()
        with self.assertRaisesRegex(b.Failure, "integrity mismatch"):
            runner.recheck()

    def test_combined_and_time_measure_alike(self):
        # bench() and the time stage share Session. From the lock on, both launch the same commands.
        bundle, sha = self.fake_bundle()
        logs = {}
        original = b.Runner.run

        def traced(name):
            def run(runner, cmd, cpus=None, budget=30, check=True):
                text = [str(x).replace(str(runner.tmp), "@") for x in cmd]
                logs.setdefault(name, []).append((text, cpus, budget, check))
                return original(runner, cmd, cpus, budget, check)

            return patch.object(b.Runner, "run", run)

        with traced("time"):
            self.assertEqual(self.time_stage(bundle, sha)[0], 0)
        manifest, blobs = b.read_bundle(bundle, FAST, sha)

        def build_session(a, tmp):
            root, record = tmp / "source", {}
            runner = b.Runner(a.timeout, tmp, root)
            b.frozen(b.ROOT, False, record=record)
            x = b.stage_inputs(runner, record, tmp, root)
            f, _ = b.commands(x, root)
            f[0] = b.place(runner, tmp / "candidate", "fv", blobs["candidate"], 0o500)
            ref = [line.replace(b.SOURCE_MARK, str(root)) for line in FV_LINES]
            result = dict(b.counters(a), same_simd_ok=1, build_wall_s=1.0)
            session = b.Session(a, tmp, runner, False, x, f, ref, manifest["oracle"]["refusals"], result)
            session.lock(root, {})
            return session

        with traced("combined"), patch.object(b, "build_session", build_session):
            rc, out, err = self.stage("--reps", "1", "--warmup", "0", "--threads", "1")
        self.assertEqual(rc, 0, err)
        parse(out, FAST)
        self.assertEqual(logs["combined"], logs["time"])

    def test_bundle_tamper(self):
        bundle, sha = self.fake_bundle()
        candidate, manifest = bundle / "candidate", bundle / b.MANIFEST
        good = {path: path.read_bytes() for path in (candidate, manifest)}
        self.refused(bundle, "0" * 64, "manifest digest mismatch")
        b.chmod_writable(bundle)

        def restore():
            for path in list(bundle.iterdir()):
                shutil.rmtree(path) if path.is_dir() and not path.is_symlink() else path.unlink()
            for path, data in good.items():
                path.write_bytes(data)

        changed = bytearray(good[candidate])
        changed[-2] ^= 1
        outside = self.tmp / "outside"
        outside.write_bytes(good[candidate])
        cases = {
            "candidate changed": (lambda: candidate.write_bytes(changed), "bundle digest mismatch"),
            "candidate longer": (lambda: candidate.write_bytes(good[candidate] + b"\n"), "bundle digest mismatch"),
            "candidate empty": (lambda: candidate.write_bytes(b""), "wrong size"),
            "candidate missing": (candidate.unlink, "missing entry"),
            "manifest changed": (lambda: manifest.write_bytes(good[manifest] + b" "), "manifest digest mismatch"),
            "manifest missing": (manifest.unlink, "can't be read"),
            "extra file": (lambda: (bundle / "extra").touch(), "unexpected entry"),
            "extra folder": (lambda: (bundle / "extra").mkdir(), "unexpected entry"),
            "symlink": (lambda: (candidate.unlink(), candidate.symlink_to(outside)), "can't be read"),
            "hard link": (lambda: (candidate.unlink(), os.link(outside, candidate)), "no plain file"),
            "folder": (lambda: (candidate.unlink(), candidate.mkdir()), "can't be read"),
            "fifo": (lambda: (candidate.unlink(), os.mkfifo(candidate)), "no plain file"),
            "too large": (lambda: os.truncate(candidate, b.BUNDLE_LIMITS[FAST]["candidate"] + 1), "wrong size"),
            "large manifest": (lambda: os.truncate(manifest, b.MANIFEST_LIMIT + 1), "wrong size"),
        }
        for label, (change, why) in cases.items():
            with self.subTest(label):
                change()
                self.refused(bundle, sha, why)
                restore()
        link = self.tmp / "link"
        link.symlink_to(bundle)
        self.refused(link, sha, "can't be read")
        self.refused(self.tmp / "nowhere", sha, "can't be read")
        self.assertEqual(self.time_stage(bundle, sha)[0], 0)

    def test_manifest_drift(self):
        # Even under a digest that the caller vouches for, what doesn't fit this checkout, driver and host is refused.
        bundle, _ = self.fake_bundle()
        good = (bundle / b.MANIFEST).read_bytes()

        def put(*keys, value):
            def change(data):
                for key in keys[:-1]:
                    data = data[key]
                data[keys[-1]] = value

            return change

        cases = [
            (put("schema", value=2), "another profile or schema"),
            (put("schema", value=True), "another profile or schema"),
            (put("kind", value="x"), "another profile or schema"),
            (put("profile", value=INDEX), "another profile or schema"),
            (put("driver_sha256", value="0" * 64), "another driver"),
            (put("policy", "batch", value=1), "another policy"),
            (put("policy", "corpus_sha256", value="0" * 64), "another policy"),
            (put("cpu", "features", value=[]), "another kind of processor"),
            (put("source", "tree_sha256", value="0" * 64), "another source"),
            (put("source", "editable", "proved/fast/par.rs", value="0" * 64), "another source"),
            (put("files", "other", value={"size": 1, "sha256": "0" * 64}), "inventory mismatch"),
            (put("files", "candidate", "size", value=1), "bundle digest mismatch"),
            (put("files", value=[]), "inventory mismatch"),
            (put("qualified", "same_simd_ok", value=0), "lacks a qualification"),
            (put("qualified", value={}), "lacks a qualification"),
            (put("oracle", "refusals", value={}), "lacks a refusal"),
            (put("oracle", "refusals", "short", value="YES"), "lacks a refusal"),
            (put("candidate_refusals", value={}), "lacks a refusal"),
            (put("oracle", "lines", value=[]), "lacks the oracle's answers"),
            (put("extra", value=1), "malformed"),
            (lambda data: data.pop("cpu"), "malformed"),
        ]
        for change, why in cases:
            with self.subTest(why=why):
                self.refused(bundle, self.rewrite(bundle, change), why)
                (bundle / b.MANIFEST).write_bytes(good)
        # The oracle's answers and refusals bind the candidate as in a combined run, but only once it runs.
        for change, why in [
            (put("oracle", "lines", 2, value="digest other"), "differential mismatch"),
            (put("candidate_refusals", "short", value="NO: other"), "refusals differ"),
            (put("oracle", "refusals", "short", value="NO: other"), "refusal mismatch"),
        ]:
            with self.subTest(why=why):
                rc, out, err = self.time_stage(bundle, self.rewrite(bundle, change))
                self.assertNotEqual(rc, 0)
                self.assertEqual(out, "")
                self.assertIn(why, err)
                (bundle / b.MANIFEST).write_bytes(good)
        for text in (b"[]\n", b"{\n", b"[" * 100000, good[:-1], b"NaN\n", good.replace(b"{", b'{"cpu":1,', 1)):
            (bundle / b.MANIFEST).write_bytes(text)
            self.refused(bundle, hashlib.sha256(text).hexdigest(), "malformed")
        (bundle / b.MANIFEST).write_bytes(good)
        self.refused(bundle, hashlib.sha256(good).hexdigest(), "without alike.sh", "--require-alike")

    def test_cross_profile_reuse(self):
        for made, used in ((FAST, INDEX), (INDEX, FAST)):
            bundle, sha = self.fake_bundle(profile=made, name=made)
            self.refused(bundle, sha, "another profile or schema", profile=used)
        # The circuit's program is as bound as the candidate.
        b.chmod_writable(bundle)
        (bundle / "program").write_bytes(b"Program\n")
        self.refused(bundle, sha, "bundle digest mismatch: program", profile=INDEX)
        (bundle / "program").unlink()
        self.refused(bundle, sha, "missing entry", profile=INDEX)

    def test_mutation_while_timing(self):
        # The candidate of the time stage runs as this user, so it can undo the modes. The next check finds it.
        attacks = {
            "itself": "p = sys.argv[0]; os.chmod(p, 0o700); d = open(p, 'rb').read(); os.unlink(p); open(p, 'wb').write(d + b'#')",
            "source": "p = 'proved/programs.sums'; os.chmod(p, 0o600); open(p, 'a').write('x')",
            "new file": "os.chmod('.', 0o700); open('new', 'w').close()",
            "new file beside": "os.chmod('..', 0o700); open('../new', 'w').close()",
        }
        for label, attack in attacks.items():
            with self.subTest(label):
                if label == "itself":
                    attack = "os.chmod(os.path.dirname(sys.argv[0]), 0o700); " + attack
                bundle, sha = self.fake_bundle(attack, name=label.replace(" ", "-"))
                rc, out, err = self.time_stage(bundle, sha)
                self.assertEqual((rc, out), (4, ""), err)

    def test_bundle_changed_while_timing(self):
        bundle, sha = self.fake_bundle()
        original = b.Session.measure

        def measure(session):
            result = original(session)
            b.chmod_writable(bundle)
            (bundle / "candidate").write_bytes(b"other")
            return result

        with patch.object(b.Session, "measure", measure):
            self.refused(bundle, sha, "bundle digest mismatch", launches=99)

    def test_time_never_builds(self):
        bundle, sha = self.fake_bundle()
        fail = Mock(side_effect=AssertionError)
        with patch.multiple(b, build_session=fail, suite=fail, simd=fail):
            rc, _, err = self.time_stage(bundle, sha)
        self.assertEqual(rc, 0, err)

    def test_failed_qualification_exports_nothing(self):
        for code in (1, 3, 4, 124):
            with patch.object(b, "build_session", side_effect=b.Failure("no", code)):
                rc, out, _ = self.stage("--stage", "qualify", "--export", self.tmp / "out")
            self.assertEqual((rc, out), (code, ""))
            self.assertEqual([p.name for p in self.tmp.iterdir()], ["logs"])
        # A checkout that changes during the qualification fails after all else has passed.
        with (
            patch.object(b, "qualify", return_value=(b"{}\n", {"candidate": b"x"}, {})),
            patch.object(b, "frozen", side_effect=b.Failure("frozen mismatch", 4)),
        ):
            rc, out, _ = self.stage("--stage", "qualify", "--export", self.tmp / "out")
        self.assertEqual((rc, out), (4, ""))
        self.assertEqual([p.name for p in self.tmp.iterdir()], ["logs"])

    def split(self, profile):
        """A real qualification, and two timings of its bundle."""
        bundle = self.tmp / "bundle"
        self.addCleanup(b.chmod_writable, bundle)
        rc, out, err = self.stage("--stage", "qualify", "--export", bundle, "--threads", "2", profile=profile)
        self.assertEqual(rc, 0, err)
        made = json.loads(out)
        self.assertEqual(set(made["metrics"]), set((QUALIFY + " same_simd_ok" * (profile == FAST)).split()))
        self.assertEqual({p.name for p in bundle.iterdir()}, {b.MANIFEST, *b.BUNDLE_LIMITS[profile]})
        self.assertNotIn(str(self.tmp).encode(), (bundle / b.MANIFEST).read_bytes())
        for _ in range(2):
            rc, out, err = self.time_stage(bundle, made["manifest_sha256"], profile=profile)
            self.assertEqual(rc, 0, err)
            data = json.loads(out)
            self.assertEqual(data["candidate_sha256"], made["candidate_sha256"])
            self.assertEqual(set(data["metrics"]), set((TIMING + " " + TIMING_KEYS[profile]).split()))
            self.assertEqual(data["metrics"]["altered_rejected"], 11 if profile == FAST else 12)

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

    def test_split_fast(self):
        self.split(FAST)

    def test_split_index(self):
        self.split(INDEX)
