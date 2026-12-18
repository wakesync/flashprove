"""Offline FP2 witness. Run in an isolated checkout, not as a security sandbox.

Verification samples sum 16 full fv or 32 indexer runs without cached heads. Neither
CLI accepts a job count: both inherit the selected Linux CPU mask. fv's
stored toy YES is exit 4, unrelated to this driver's hostile exit 4.
Only one offline stored case is staged, not a multi-key corpus. Counts are
unique inputs, never repetitions. The 11 shared refusals include both names;
indexer also takes proof.thin directly, unlike fv (12 refusals).

Success is one flat numeric line. verify_wall_s and its extrema use the
pack primary (verify_j1_wall_s or verifier_batch_wall_s). fv_verify_jN_wall_s
aliases the issue's verify_jN_wall_s. On one CPU reuse j1 and report j8_cpus=1.
Indexer has no fv timing or SIMD fields. alike_ok=0 means skipped. Failure
has no stdout. SwarmLab must separately enforce Surface B (no print, exit,
abort, process or syscall escapes in fast/) and isolate same-uid code.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import re
import select
import shutil
import signal
import site
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import suppress
from pathlib import Path

DEFAULT_TOTAL_TIMEOUT_S = 900
FV_BATCH = 16
INDEX_BATCH = 32
FLAGS = {
    "proved/flags": "0482a97306e5e73ea06c604c5e9ce492e90610e79a8cf4e39b7e320e208098f3",
    "proved/fast/aarch64-aes.flags": "89ec86e988b47a80509e7dd9da38f2eed9f58073598fd2439029b9f4c6e65198",
    "proved/fast/x86_64-v3.flags": "cbf1b7cb15000571a6df94ccb5c997957231e9c9e4a26319544d2bfacb9e9994",
    "proved/fast/x86_64-v4.flags": "f43896bd251fec929247c30a3f0d5a99fd89a74d06d331583620d90ff60de399",
}

ROOT = Path(__file__).resolve().parents[1]
FV = Path("proved/out/fv")
V = Path("verifier/target/release/verifier")


def commands(x, root):
    ids = json.loads((x / "ids").read_text())
    plan, _, _, _, folder = next(
        line.split() for line in (root / "proved/programs.sums").read_text().splitlines() if " plan stored " in line
    )
    g = x / "given"
    k = g / "keep"
    f = [
        FV,
        "verify",
        root / "proved/stored" / folder,
        "plan=" + plan,
        "toy=yes",
        "id=" + ids["weights"],
        "gid=" + ids["safeguard"],
    ]
    v = [V, x / "kit/proof.thin", g / "proof", "--toy"]
    for prefix, key in [("", "weights"), ("g", "safeguard")]:
        for field, option, ext in [("weights", "--head", "proof"), ("names", "--names", "names")]:
            path = k / f"{key}.{ext}"
            f.append(f"{prefix}{field}={path}")
            v.extend([option, f"{key}={path}"])
    f.extend([f"batch={g}/proof", f"receipts={g}/receipts", f"requests={x}/requests"])
    v.extend(["--receipts", g / "receipts", "--requests", x / "requests"])
    return f, v


class Failure(Exception):
    def __init__(self, message, code=1):
        super().__init__(message)
        self.code = code


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise Failure("not a regular file: " + path.name, 4)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frozen(root, index, dest=None):
    manifest = root / "FILES"
    if digest(manifest) != "f18bd1aa7434ca7db03f6bb3798004255600aa77eb88f605e6c090180d47f085":
        raise Failure("FILES mismatch", 4)
    if set((root / "proved/fast").glob("*.flags")) != {root / f for f in FLAGS if f.endswith(".flags")}:
        raise Failure("flag set mismatch", 4)
    for name, expected in FLAGS.items():
        if digest(root / name) != expected:
            raise Failure("flag digest mismatch: " + name, 4)
    fast = {f"proved/fast/{f}.rs" for f in ("par", "simd", "simd_clmul", "heap")}
    staged = {}
    for line in manifest.read_text().splitlines():
        expected, name = line.split(maxsplit=1)
        source = root / name
        editable = name.startswith("verifier/src/") if index else name in fast
        observed = digest(source)
        if not editable and observed != expected:
            raise Failure("frozen mismatch: " + name, 4)
        # Only manifest inputs enter the build. No targets, caches or local configs.
        if dest and not name.startswith(("lean/", "lean-spec/", "readable/")):
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(source, target)
            # Native build overlays src with fast in its own copy.
            target.chmod(target.stat().st_mode | 0o200)
            staged[target] = observed
            if digest(target) != observed:
                raise Failure("copy mismatch: " + name, 4)
    return staged


def affinity(threads):
    return sorted(os.sched_getaffinity(0), key=lambda n: (n == 0, n))[: min(threads, 8)]


def subreaper():
    if ctypes.CDLL(None).prctl(36, 1, 0, 0, 0):  # PR_SET_CHILD_SUBREAPER
        raise Failure("cannot reap orphaned children")


def cleanup(p):
    with suppress(ProcessLookupError):
        os.killpg(p.pid, signal.SIGKILL)
    p.wait()
    # Standalone single-threaded witness: orphaned setsid descendants are
    # adopted here too. Reap each generation before looking for the next.
    children = Path(f"/proc/self/task/{os.getpid()}/children")
    while ids := children.read_text().split():
        for pid in map(int, ids):
            with suppress(ProcessLookupError):
                os.kill(pid, signal.SIGKILL)
            with suppress(ChildProcessError):
                os.waitpid(pid, 0)


class Runner:
    def __init__(self, timeout, tmp, root):
        self.deadline = time.monotonic() + timeout
        self.root, self.tmp = root, tmp
        self.pins = {}
        self.trees = {}
        self.rss = 0
        self.env = dict(
            os.environ,
            PYTHONPATH=str(root),
            PYTHONUSERBASE=site.getuserbase(),  # retain installed packages under scratch HOME
            PYTHONDONTWRITEBYTECODE="1",
            RUSTUP_HOME=os.environ.get("RUSTUP_HOME", str(Path.home() / ".rustup")),
            HOME=str(tmp),
            TMPDIR=str(tmp),
            CARGO_HOME=str(tmp / "cargo"),
            XDG_CACHE_HOME=str(tmp / "cache"),
            XDG_STATE_HOME=str(tmp / "state"),
        )
        subreaper()

    def seal(self, source, name):
        expected = digest(source)
        folder = self.tmp / name
        folder.mkdir()
        target = folder / source.name
        shutil.copyfile(source, target)
        target.chmod(0o500)
        folder.chmod(0o500)
        self.pins[target] = expected
        self.check()
        return target

    def pin_tree(self, base):
        files = set(base.rglob("*"))
        self.trees[base] = files
        self.pins.update({p: digest(p) for p in files if not p.is_dir()})

    def check(self):
        for base, files in self.trees.items():
            if set(base.rglob("*")) != files or any(p.is_symlink() for p in files):
                raise Failure("fixture tree changed", 4)
        for path, expected in self.pins.items():
            if digest(path) != expected:
                raise Failure("integrity mismatch: " + path.name, 4)

    def run(self, cmd, cpus=None, budget=30, check=True):
        self.check()
        start = time.monotonic()
        end = min(start + budget, self.deadline)
        if end <= start:
            raise Failure("deadline exceeded", 124)
        with tempfile.TemporaryFile(dir=self.tmp) as log:
            mask = os.sched_getaffinity(0)
            try:
                if cpus:
                    os.sched_setaffinity(0, cpus)
                p = subprocess.Popen(
                    cmd,
                    cwd=self.root,
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                    env=self.env,
                )
            finally:
                if cpus:
                    os.sched_setaffinity(0, mask)
            try:
                # pidfd avoids Popen.wait(timeout)'s exponential sleep bias.
                fd = os.pidfd_open(p.pid)
                try:
                    if not select.select([fd], [], [], max(0, end - time.monotonic()))[0] or time.monotonic() > end:
                        raise Failure(f"timeout: {cmd[0]}", 124)
                finally:
                    os.close(fd)
                _, status, usage = os.wait4(p.pid, 0)
                rc = p.returncode = os.waitstatus_to_exitcode(status)
                self.rss = usage.ru_maxrss
                elapsed = time.monotonic() - start
            finally:
                cleanup(p)
            self.check()
            if not check and log.seek(0, 2) > 65536:
                raise Failure("oversized verifier output")
            log.seek(max(0, log.tell() - 65536))
            text = log.read(65536).decode(errors="replace")
            if check and rc:
                raise Failure(f"{cmd[0]} exited {rc}: {text[-1500:]}", 3 if rc == 3 else 1)
            return rc, text, elapsed


def corpus_digest(root):
    manifest = hashlib.sha256()
    for path in sorted((root / "examples/stored").rglob("*"), key=str):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise Failure("nonregular fixture", 4)
        if path.is_file():
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            manifest.update(f"{digest}  {path.relative_to(root)}\n".encode())
    return manifest.hexdigest()


def prepare(tmp, root):
    if corpus_digest(root) != "d86db626131041a88cb0d684b6c8e3147b4b789b22d418832433bafd2faa7109":
        raise Failure("stored fixture mismatch", 4)
    x = shutil.copytree(root / "examples/stored", tmp / "stored", copy_function=shutil.copyfile)
    path = x / "requests"
    path.write_text(json.dumps(dict(json.loads(path.read_text()), number=0, stops=[])) + "\n")
    return x


def cases(x, index):
    proof = x / "given/proof"
    data = proof.read_bytes()
    for i in (0, len(data) // 2, len(data) - 1):
        changed = bytearray(data)
        changed[i] ^= 1
        yield f"flip {i}", proof, changed
    yield "short", proof, data[:-1]
    yield "trailing", proof, data + b"junk"
    yield "foreign proof", proof, (x / "given/keep/safeguard.proof").read_bytes()
    head = x / "given/keep/weights.proof"
    changed = bytearray(head.read_bytes())
    changed[16] ^= 1
    yield "commitment", head, changed
    path = x / "requests"
    req = json.loads(path.read_text())
    req["prompt"].reverse()
    yield "other request", path, json.dumps(req).encode() + b"\n"
    path = x / "given/receipts"
    receipt = json.loads(path.read_text())
    opening = receipt["opening"]
    receipt["opening"] = opening[:8] + opening[72:136] + opening[8:72] + opening[136:]
    yield "swap opening blocks", path, json.dumps(receipt).encode() + b"\n"

    for key in ("weights", "safeguard"):
        path = x / f"given/keep/{key}.names"
        yield key, path, path.read_bytes()[:-1]
    if index:
        path = x / "kit/proof.thin"
        yield "program", path, path.read_bytes()[:-1]


def adversarial(runner, x, cmd, mask, index=False):
    refusals = {}
    runner.check()
    for label, path, data in cases(x, index):
        old = path.read_bytes()
        expected = runner.pins[path]
        try:
            path.write_bytes(data)
            runner.pins[path] = hashlib.sha256(data).hexdigest()
            rc, text, _ = runner.run(cmd, mask, check=False)
            lines = text.splitlines()
            if rc in (0, 2, 4, 5) or any("YES" in line for line in lines):
                raise Failure("accepted " + label, 4)
            if rc != 1 or not lines or not lines[-1].startswith("NO:"):
                raise Failure(f"{label}: no refusal ({rc})")
            refusals[label] = lines[-1]
        finally:
            path.write_bytes(old)
            runner.pins[path] = expected
    return refusals


def honest(run, cmd, mask, index=False):
    rc, text, elapsed = run(cmd, mask, check=False)
    lines = text.splitlines()
    if index:
        # Pin every stable line from the frozen stored baseline, including
        # batch, both columns of each head, index, scores and revealed bits.
        stable = hashlib.sha256("\n".join(lines[:-1]).encode()).hexdigest()
        ok = (
            rc == 0
            and stable == "2bd3739273779c70eb482fbfa758148f7c94fce19f5536471cca6c9f901d9ae7"
            and re.fullmatch(r"YES TOY UNCERTIFIED: 1783474 bytes, 4 checks, 1 requests, [0-9]+\.[0-9]+ s", lines[-1])
        )
    else:
        ok = (
            rc == 4
            and len(lines) >= 3
            and lines[1].startswith("fv ")
            and lines[-2] == "slot 0: YES, m 4, G 0, K 0, E 0, passed, bits 7"
            and lines[-1].startswith("YES: 1 clients, of which 1 passed")
        )
    if not ok:
        raise Failure(f"honest proof failed ({rc}): {text[-300:]}")
    return lines, elapsed


def parity(ref, actual, index, receipt):
    if index:
        # Both commands consume the same pinned receipt (including opening).
        # fv reports m and pass, indexer reports check count and toy YES.
        score = ", ".join(f"{k} {v}" for k, v in zip("GKE", receipt["score"], strict=True))
        bits = f"bits {receipt['bits']}"
        program = actual[2].split()[-1]
        identity = actual[-2].split()[1]
        if (
            actual[:2] == [f"request 0: {score}", f"request 0: {bits}"]
            and ref[-2] == f"slot 0: YES, m 4, {score}, passed, {bits}"
            and any(line.startswith("batch.program binds " + program) for line in ref)
            and ref[2].endswith(", index " + identity)
        ):
            return
    elif ref[:1] + ref[2:] == actual[:1] + actual[2:]:
        return
    raise Failure("differential mismatch")


def suite(run, tmp, verifier):
    tmp.mkdir()
    # own.scratch authorizes reuse by the successive upstream tests.
    (tmp / ".scratch").touch()

    def test(name, *args):
        # Bound OpenMP for the untimed CPU prover tests, not measured verifiers.
        run([sys.executable, "-B", f"tests/{name}.py", *args], affinity(2), budget=120)

    for name, args in [("binary", []), ("ops", ["bare"])]:
        test(name, *args, "--cards", "2", "--dir", tmp, "--verifier", verifier)
    test("tick", tmp / "tick", "--cards", "2")
    test("form", tmp)
    test(
        "tick",
        tmp / "circuit",
        "--cards",
        "2",
        "--set",
        json.dumps(dict(tape="11 4 22 68 9", position_bits=6, weight_running=2048)),
    )


def compile_circuit(run, tmp, mask, verifier):
    with tempfile.TemporaryDirectory(dir=tmp) as folder:
        rc, text, elapsed = run(
            [verifier, tmp / "circuit/program", "--tape", folder, "--blind", "1"], mask, check=False
        )
        if rc != 6 or "THE TAPE AGREES in 2422 outputs" not in text:
            raise Failure("compiler: " + text[-300:])
        for name, digest in {
            "addresses": "8d26e7377262641541058e5a55f6bcff298e9e06a70f11a1e7debd0048b9313e",
            "steps": "2a4eb19bca3dfbd2040f86ade94f050cac0801a73ff2e855c6a655442633084f",
        }.items():
            if hashlib.sha256((Path(folder) / name).read_bytes()).hexdigest() != digest:
                raise Failure("circuit mismatch: " + name)
        return elapsed


def simd(run, native):
    _, log, _ = run(["sh", "proved/build.sh", "test"], budget=180)
    lines = log.splitlines()
    prefix = "fast/ was compared with src/ for:"
    summaries = [line for line in lines if line.startswith(prefix)]
    kinds = lines[-1].removeprefix(prefix).split() if lines else []
    if (
        not lines
        or summaries != [lines[-1]]
        or not kinds
        or [k for k in kinds if k != "web"][-1:] != [native]
        or len(set(kinds)) != len(kinds)
        or lines.count("fast agrees with src") != len(kinds)
        or any(f"proved/fast/{kind}.flags" not in FLAGS for kind in kinds if kind != "web")
    ):
        raise Failure("same_simd incomplete")


def bench(a, tmp):
    index = a.profile == "verifier-indexer"
    root = tmp / "source"
    runner = Runner(a.timeout, tmp, root)
    run = runner.run
    mask = affinity(a.threads)
    staged = frozen(ROOT, index, root)
    x = prepare(tmp, root)
    f, v = commands(x, root)
    for base in (x, f[2]):
        runner.pin_tree(base)
    receipt = json.loads((x / "given/receipts").read_text())
    # Plain never compiles fast/. Keep the candidate sources out entirely.
    plain = tmp / "plain"
    plain.mkdir()
    for name in ("VERSION", "rust-toolchain.toml"):
        shutil.copy(root / name, plain)

    def exclude_fast(folder, names):
        return {"heap.rs", "par.rs", "simd.rs", "simd_clmul.rs"} if Path(folder).name == "fast" else set()

    for name in ("proved", "third_party"):
        shutil.copytree(root / name, plain / name, ignore=exclude_fast)
    run(["sh", plain / "proved/build.sh", "plain"], budget=180)
    oracle = [runner.seal(plain / FV, "oracle"), *f[1:]]
    ref, _ = honest(run, oracle, mask[:1])
    refusals = adversarial(runner, x, oracle, mask[:1])
    result = dict(
        bench_reps=a.reps,
        pinned=1,
        j1_cpus=1,
        j8_cpus=len(mask),
        alike_ok=0,
        corpus_cases=1,
        honest_verified=1,
        differential_identical=1,
        peak_rss_kib=0,
    )
    suite_dir = tmp / "suite"
    if index:
        _, _, build = run(["sh", "build.sh", "verifier"], budget=350)
        v[0] = runner.seal(root / V, "candidate")
        (root / V).unlink()
        (root / V).symlink_to(v[0])  # plan.blind uses this fixed path
        run(["make", "-C", "cpu", "-j", str(len(affinity(6))), "prove"], budget=240)
        runner.pins[root / "cpu/prove"] = digest(root / "cpu/prove")
        run(["sh", "build.sh", "test"], budget=300)
        suite(run, suite_dir, v[0])
        runner.pins[suite_dir / "circuit/program"] = digest(suite_dir / "circuit/program")
    else:
        _, _, build = run(["sh", "proved/build.sh", "native"], budget=180)
        f[0] = runner.seal(root / FV, "candidate")
        pin = next(
            line.split("=")[1]
            for line in (root / "proved/pins").read_text().splitlines()
            if line.startswith("charon_rust=")
        )
        if a.require_alike or run(["rustup", "run", pin, "rustc", "--version"], check=False)[0] == 0:
            # The offline web MIR leg needs vendored sources, not compiled outputs.
            shutil.copytree(ROOT / "proved/out/crates", root / "proved/out/crates")
            run(["sh", "proved/alike.sh"], budget=450)
            result["alike_ok"] = 1
        native = honest(run, f, mask)[0][1].split(" for ")[-1].split(",")[0]
        simd(run, native)
        result["same_simd_ok"] = 1
    result["build_wall_s"] = build
    cmd = v if index else f

    def verify(cpus):
        actual, elapsed = honest(run, cmd, cpus, index)
        parity(ref, actual, index, receipt)
        return elapsed

    def gate():
        for cpus in [mask] if index or len(mask) == 1 else [mask, mask[:1]]:
            rejected = adversarial(runner, x, cmd, cpus, index)
            if not index and rejected != refusals:
                raise Failure("refusal mismatch")
            if not refusals.keys() <= rejected.keys():
                raise Failure("missing refusal")
            verify(cpus)
        return rejected

    before = gate()
    result["altered_rejected"] = len(before)

    def batch(cpus):
        total = 0.0
        for _ in range(INDEX_BATCH if index else FV_BATCH):
            total += verify(cpus)
            if i >= 0:
                result["peak_rss_kib"] = max(result["peak_rss_kib"], runner.rss)
        return total

    primary, secondary = [], []
    for i in range(-a.warmup, a.reps):
        first = batch(mask if index else mask[:1])
        if index:
            second = sum(compile_circuit(run, suite_dir, mask, v[0]) for _ in range(2))
        else:
            second = batch(mask) if len(mask) > 1 else first
        if i >= 0:
            primary.append(first)
            secondary.append(second)
    if gate() != before:
        raise Failure("refusals changed", 4)
    runner.check()
    if any(digest(path) != expected for path, expected in staged.items()):
        raise Failure("staged source changed", 4)
    first, second = map(statistics.median, (primary, secondary))
    result.update(verify_wall_s=first, verify_wall_min_s=min(primary), verify_wall_max_s=max(primary))
    if index:
        result.update(verifier_batch_wall_s=first, compile_circuit_wall_s=second)
    else:
        result.update(
            verify_j1_wall_s=first, verify_j8_wall_s=second, fv_verify_j1_wall_s=first, fv_verify_j8_wall_s=second
        )
    if time.monotonic() > runner.deadline:
        raise Failure("total timeout", 124)
    return result


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure(message, 2)


def main(argv=None):
    try:
        p = Parser()
        p.add_argument("--profile", choices=["proved-fast", "verifier-indexer"], required=True)
        for key, value in [("reps", 5), ("warmup", 1), ("threads", 8), ("timeout", DEFAULT_TOTAL_TIMEOUT_S)]:
            p.add_argument("--" + key, type=float if key == "timeout" else int, default=value)
        p.add_argument("--require-alike", action="store_true")
        p.add_argument("--json", action="store_true")
        p.add_argument("--work-dir", type=Path)
        a = p.parse_args(argv)
        if a.reps > 100 or min(a.threads, a.reps, a.timeout) <= 0 or a.warmup < 0 or not math.isfinite(a.timeout):
            p.error("invalid benchmark bounds")
        work = (a.work_dir or Path(tempfile.gettempdir())).resolve()
        if work.is_relative_to(ROOT):
            p.error("scratch must be outside checkout")
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="fp2-", dir=work) as tmp:
            try:
                result = bench(a, Path(tmp))
            finally:
                frozen(ROOT, a.profile == "verifier-indexer")
        if time.monotonic() - start > a.timeout:
            raise Failure("total timeout", 124)
        print(json.dumps(result, allow_nan=False, separators=(",", ":")))
        return 0
    except Exception as e:
        print(" ".join(str(e).split()) or type(e).__name__, file=sys.stderr)
        return e.code if isinstance(e, Failure) else 3 if isinstance(e, FileNotFoundError) else 1


if __name__ == "__main__":
    sys.exit(main())
