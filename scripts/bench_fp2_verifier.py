"""Offline FP2 witness. Run in an isolated checkout, not as a security sandbox.

Verification samples sum 16 full fv or 32 indexer runs without cached heads. Neither
CLI accepts a job count: both inherit the selected Linux CPU mask. fv's
stored toy YES is exit 4, unrelated to this driver's hostile exit 4.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import resource
import select
import shutil
import signal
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
FV = ROOT / "proved/out/fv"
V = ROOT / "verifier/target/release/verifier"


def commands(x):
    ids = json.loads((x / "ids").read_text())
    plan, _, _, _, folder = next(
        line.split() for line in (ROOT / "proved/programs.sums").read_text().splitlines() if " plan stored " in line
    )
    g = x / "given"
    k = g / "keep"
    f = [
        FV,
        "verify",
        ROOT / "proved/stored" / folder,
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


def frozen(root):
    for name, digest in FLAGS.items():
        path = root / name
        if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise Failure("frozen flags: " + name, 4)


def affinity(threads):
    return sorted(os.sched_getaffinity(0))[:threads]


def subreaper():
    if ctypes.CDLL(None).prctl(36, 1, 0, 0, 0):  # PR_SET_CHILD_SUBREAPER
        raise Failure("cannot reap orphaned children")


def cleanup(p):
    try:
        os.killpg(p.pid, signal.SIGTERM)
    except ProcessLookupError:
        p.wait()
        return
    time.sleep(0.05)
    with suppress(ProcessLookupError):
        os.killpg(p.pid, signal.SIGKILL)
    p.wait()
    with suppress(ChildProcessError):
        while True:
            os.waitpid(-p.pid, 0)


class Runner:
    def __init__(self, timeout):
        self.deadline = time.monotonic() + timeout
        subreaper()

    def run(self, cmd, cpus=None, budget=30, check=True):
        start = time.monotonic()
        end = min(start + budget, self.deadline)
        if end <= start:
            raise Failure("deadline exceeded", 124)
        with tempfile.TemporaryFile() as log:
            mask = os.sched_getaffinity(0)
            try:
                if cpus:
                    os.sched_setaffinity(0, cpus)
                p = subprocess.Popen(
                    cmd,
                    cwd=ROOT,
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                    env=dict(os.environ, PYTHONPATH=str(ROOT), PYTHONDONTWRITEBYTECODE="1", OMP_NUM_THREADS="2"),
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
                rc = p.wait()
                elapsed = time.monotonic() - start
            finally:
                cleanup(p)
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


def prepare(tmp):
    if corpus_digest(ROOT) != "d86db626131041a88cb0d684b6c8e3147b4b789b22d418832433bafd2faa7109":
        raise Failure("stored fixture mismatch", 4)
    x = shutil.copytree(ROOT / "examples/stored", tmp / "stored")
    path = x / "requests"
    path.write_text(json.dumps(dict(json.loads(path.read_text()), number=0, stops=[])) + "\n")
    return x


def cases(x):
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


def adversarial(run, x, targets, result):
    for label, path, data in cases(x):
        old = path.read_bytes()
        try:
            path.write_bytes(data)
            result["adversarial_cases_tested"] += 1
            for cmd, mask in targets:
                rc, text, _ = run(cmd, mask, check=False)
                if rc in (0, 2, 4, 5) or any(line.startswith("YES") for line in text.splitlines()):
                    raise Failure(f"{cmd[0]} accepted {label}", 4)
                if rc != 1 or not any(line.startswith("NO:") for line in text.splitlines()):
                    raise Failure(f"{label}: no refusal ({rc}): {text[-300:]}")
        finally:
            path.write_bytes(old)
    result["adversarial_refusal_ok"] = True


def honest(run, cmd, mask, index=False):
    rc, text, elapsed = run(cmd, mask, check=False)
    lines = text.splitlines()
    if index:
        expected = ["request 0: G 0, K 0, E 0", "request 0: bits 7"]
        ok = rc == 0 and lines[:2] == expected and lines[-1].startswith("YES TOY UNCERTIFIED:")
        verdict = lines[:-1]
    else:
        ok = (
            rc == 4
            and "slot 0: YES, m 4, G 0, K 0, E 0, passed, bits 7" in lines
            and lines[-1].startswith("YES: 1 clients, of which 1 passed")
        )
        verdict = [line for line in lines if not line.startswith("fv ")]
    if not ok:
        raise Failure(f"{cmd[0]}: honest proof failed ({rc}): {text[-300:]}")
    return verdict, elapsed


def suite(run, tmp):
    (tmp / ".scratch").touch()

    def test(name, *args):
        run([sys.executable, "-B", f"tests/{name}.py", *args], budget=120)

    for name, args in [("binary", []), ("ops", ["bare"])]:
        test(name, *args, "--cards", "2", "--dir", tmp, "--verifier", V)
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


def compile_circuit(run, tmp, mask):
    with tempfile.TemporaryDirectory(dir=tmp) as folder:
        rc, text, elapsed = run([V, tmp / "circuit/program", "--tape", folder, "--blind", "1"], mask, check=False)
        if rc != 6 or "THE TAPE AGREES in 2422 outputs" not in text:
            raise Failure("compiler: " + text[-300:])
        for name, digest in {
            "addresses": "8d26e7377262641541058e5a55f6bcff298e9e06a70f11a1e7debd0048b9313e",
            "steps": "2a4eb19bca3dfbd2040f86ade94f050cac0801a73ff2e855c6a655442633084f",
        }.items():
            if hashlib.sha256((Path(folder) / name).read_bytes()).hexdigest() != digest:
                raise Failure("circuit mismatch: " + name)
        return elapsed


def build(run, tmp, index, args, result):
    start = time.monotonic()
    run(["sh", "proved/build.sh", "native"], budget=180)
    if args.require_alike:
        run(["sh", "proved/alike.sh"], budget=450)
        if not index:
            result["alike_ok"] = True
    if index:
        run(["sh", "build.sh", "verifier"], budget=350)
        run(["make", "-C", "cpu", "-j", str(min(6, len(affinity(args.threads)))), "prove"], budget=240)
    else:
        # build.sh writes both variants to out/fv. Never replace native.
        for name in ("VERSION", "rust-toolchain.toml"):
            shutil.copy(ROOT / name, tmp)
        for name in ("third_party", "proved"):
            shutil.copytree(ROOT / name, tmp / name, ignore=shutil.ignore_patterns("out", ".lake", "target"))
        run(["sh", tmp / "proved/build.sh", "plain"], budget=180)
    result["build_wall_s"] = time.monotonic() - start


def bench(a, r, tmp):
    runner = Runner(a.timeout)
    run = runner.run
    index = a.profile == "verifier-indexer"
    mask = affinity(a.threads)
    frozen(ROOT)
    if not index:
        r["flags_digest_ok"] = True
    build(run, tmp, index, a, r)
    x = prepare(tmp)
    f, v = commands(x)
    plain = [tmp / "proved/out/fv", *f[1:]]
    targets = [(v, mask), (f, mask[:1])] if index else [(f, mask), (f, mask[:1]), (plain, mask[:1])]
    adversarial(run, x, targets, r)
    if index:
        run(["sh", "build.sh", "test"], budget=300)
        suite(run, tmp)
        r["suite_tests_ok"] = True
        fv, _ = honest(run, f, mask[:1])
        ref, _ = honest(run, v, mask, True)
        ids = json.loads((x / "ids").read_text())
        if (
            not all(any(l.startswith(k + " " + value + " ") for l in ref) for k, value in ids.items())
            or not any("batch.program binds " + f[2].name in l for l in fv)
            or "program ints " + f[2].name not in ref
        ):
            raise Failure("fv identity mismatch")
        r["diff_fv_ok"] = True
    else:
        _, log, _ = run(["sh", "proved/build.sh", "test"], budget=180)
        if "fast agrees with src" not in log:
            raise Failure("same_simd unavailable", 3)
        r["same_simd_ok"] = True
        ref, _ = honest(run, plain, mask[:1])

    def batch(cpus):
        total = 0.0
        for _ in range(INDEX_BATCH if index else FV_BATCH):
            verdict, t = honest(run, v if index else f, cpus, index)
            if verdict != ref:
                raise Failure("differential mismatch")
            total += t
        return total

    for i in range(-a.warmup, a.reps):
        first = batch(mask if index else mask[:1])
        second = sum(compile_circuit(run, tmp, mask) for _ in range(2)) if index else batch(mask)
        if i >= 0:
            r["batch_samples_s" if index else "j1_samples_s"].append(first)
            r["compile_samples_s" if index else "j8_samples_s"].append(second)
    if index:
        r.update(
            verifier_batch_wall_s=statistics.median(r["batch_samples_s"]),
            compile_circuit_wall_s=statistics.median(r["compile_samples_s"]),
        )
    else:
        both = r["j1_samples_s"] + r["j8_samples_s"]
        r.update(
            diff_ok=True,
            verify_j1_wall_s=statistics.median(r["j1_samples_s"]),
            verify_j8_wall_s=statistics.median(r["j8_samples_s"]),
            verify_wall_min_s=min(both),
            verify_wall_max_s=max(both),
        )
    if time.monotonic() > runner.deadline:
        raise Failure("total timeout", 124)


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("--profile", choices=["proved-fast", "verifier-indexer"], required=True)
    for key, value in [("reps", 5), ("warmup", 1), ("threads", 8), ("timeout", DEFAULT_TOTAL_TIMEOUT_S)]:
        p.add_argument("--" + key, type=float if key == "timeout" else int, default=value)
    p.add_argument("--require-alike", action="store_true")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    if a.reps > 100 or min(a.threads, a.reps, a.timeout) <= 0 or a.warmup < 0 or not math.isfinite(a.timeout):
        p.error("invalid benchmark bounds")
    r = dict(
        ok=False,
        profile=a.profile,
        build_wall_s=0.0,
        adversarial_refusal_ok=False,
        adversarial_cases_tested=0,
        reps=a.reps,
        warmup=a.warmup,
        corpus_id="stored-v1-x16" if a.profile == "proved-fast" else "stored-v1-x32-tick-x2",
        peak_rss_kib=None,
    )
    if a.profile == "proved-fast":
        r.update(
            flags_digest_ok=False,
            alike_ok=False if a.require_alike else None,
            diff_ok=False,
            same_simd_ok=False,
            j1_samples_s=[],
            j8_samples_s=[],
            verify_j1_wall_s=0.0,
            verify_j8_wall_s=0.0,
            verify_wall_min_s=0.0,
            verify_wall_max_s=0.0,
        )
    else:
        r.update(
            diff_fv_ok=False,
            suite_tests_ok=False,
            batch_samples_s=[],
            compile_samples_s=[],
            verifier_batch_wall_s=0.0,
            compile_circuit_wall_s=0.0,
        )
    try:
        with tempfile.TemporaryDirectory(prefix="fp2-") as tmp:
            bench(a, r, Path(tmp))
        r["ok"] = True
        code = 0
    except (Failure, OSError, ValueError) as e:
        print(e, file=sys.stderr)
        code = e.code if isinstance(e, Failure) else 3 if isinstance(e, FileNotFoundError) else 1
    try:
        frozen(ROOT)
    except Failure as e:
        print(e, file=sys.stderr)
        if "flags_digest_ok" in r:
            r["flags_digest_ok"] = False
        code = 4
        r["ok"] = False
    r["peak_rss_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss or None
    print(json.dumps(r, indent=None if a.json else 2))
    return code


if __name__ == "__main__":
    sys.exit(main())
