#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Examples, whole roads, builds and tests; ./fp has the single steps. Each command builds what it needs, and says what is missing before it starts.

    python3 start.py                        what this machine can run
    python3 start.py example                checks the stored proofs (1 minute)
    python3 start.py browser [--serve]      the same in WebAssembly; --serve shows the page
    python3 start.py demo [DIR] [--gpus N]  makes keys, commits, proves and verifies a made-up model, on the CPU or on 1 or 2 GPUs; --long with a long request
    python3 start.py all CHECKPOINT DIR --spec fastest|hidden|bf16|hidden-bf16
                                            from released weights to a client's yes, on 8 GPUs (hours; all -h has the options)
    python3 start.py all toy DIR --spec V [--cards]
                                            the same road on a made-up model
    python3 start.py member CHECKPOINT ...  whether another model fits, and how close it is (run/member.py)
    python3 start.py test [slow|long]       the quick tests (30 minutes on 12 cores), the slow ones (16 hours), or those of long requests (45 minutes)
    python3 start.py build PART...          client, verifier, cpu, gpu, writer or wasm
    python3 start.py check|kit|serve ...    runs check.py, kit.py or serve.py with the words that follow

Logs go to out/logs. The exit code is 0 if all went as it should, 1 if not, and 3 if something is missing or the call is wrong.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
os.umask(os.umask(0o77) | 0o22)  # What is built here is closed to the group.
import platform
import re
import shlex
import shutil
import subprocess
import tempfile
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from importlib.util import find_spec
from hashlib import sha256
from pathlib import Path

from own import sheltered, usage

ROOT = Path(__file__).resolve().parent
LOGS, STORED = ROOT / "out/logs", ROOT / "examples/stored"
CUTLASS = Path(os.environ.get("CUTLASS") or Path.home() / "cutlass")
WARN = partial(print, "They could change what you run:", file=sys.stderr)
MEMORY = min(
    os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE"),
    *(int(x) for path in Path("/sys/fs/cgroup").glob("memory.max") for x in re.findall(r"\d+", path.read_text())),
    2**60,
)
JOBS = str(min(len(os.sched_getaffinity(0)), max(8, MEMORY >> 33)))
MAKE = f"flock Makefile make -j{JOBS}"  # A second call waits.
BUILDS = {
    "client": (".", "sh build.sh road proved", "rust"),
    "verifier": (".", "sh build.sh verifier", "rust"),
    "cpu": ("cpu", MAKE, "g++"),
    "gpu": (".", f"{MAKE} CUTLASS={shlex.quote(str(CUTLASS))} build/prove", "g++ nvcc cutlass"),
    "writer": (".", f"{MAKE} CUTLASS={shlex.quote(str(CUTLASS))} build/write", "g++ nvcc cutlass"),
    "wasm": (".", "sh build.sh wasm", "rust"),
}
PASSED = "PATH", "HOME", "TMPDIR", "LANG"  # to make; build.sh drops what steers it
ROUTES = {
    "example": "machine numpy rust",
    "browser": "machine rust node",
    "demo": "machine numpy torch rust g++ memory",
    "demo --gpus 1": "machine numpy torch rust g++ nvcc cutlass gpu1",
    "demo --gpus 2": "machine numpy torch rust g++ nvcc cutlass gpu2",
    "test": "machine numpy torch scipy tokenizers jinja2 ortools rust g++",
    "full size (run/README.md, and run/ROOMS.md for long requests)": "machine numpy torch scipy rust g++ nvcc cutlass uv host gpu8",
}
TESTS = {
    kind: path
    for kind, path in dict(quick="tests/quick.sh", slow="tests/slow.sh", long="tests/long/quick.sh").items()
    if (ROOT / path).exists()
}


def said(*words):
    return (
        subprocess.run(words, capture_output=True, text=True, env=os.environ | {"RUSTUP_AUTO_INSTALL": "0"}).stdout
        if shutil.which(words[0])
        else ""
    )


def lacks(need):
    """What to do about it, or None if it is there."""
    match need:
        case "machine":
            fits = platform.machine() in ("x86_64", "aarch64") and sys.version_info >= (3, 12)
            return None if fits else "Linux on x86-64 or arm64, and Python 3.12 or newer"
        case "numpy" | "torch" | "scipy" | "tokenizers" | "jinja2" | "transformers" | "ortools" | "z3":
            return None if find_spec(need) else f"the Python package {need}"
        case "rust" if not shutil.which("xz"):
            return "xz"
        case "rust":
            pin = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
            has = said("rustup", "target", "list", "--installed", "--toolchain", pin)
            return (
                None
                if f"{platform.machine()}-unknown-linux-musl" in has
                else "the pinned Rust: ./build.sh fetch" if shutil.which("rustup") else "rustup (rustup.rs)"
            )
        case "g++" if not {"avx2", "pclmulqdq"} <= {*Path("/proc/cpuinfo").read_text().split()}:
            return "an x86-64 CPU with AVX2 and PCLMULQDQ"
        case "g++":
            return (
                None
                if re.search(r"\) 13\.", said("g++", "--version")) and shutil.which("make") and shutil.which("flock")
                else "g++ 13, make and flock"
            )
        case "node":
            return None if re.match(r"v(22\.\d\d|2[3-9]|[3-9]\d)", said("node", "--version")) else "Node 22.10 or newer"
        case "nvcc":
            return None if re.search(r"release 13\.[4-9]", said("nvcc", "--version")) else "CUDA 13.4 with nvcc on PATH"
        case "cutlass":
            return (
                None
                if (CUTLASS / "include/cutlass").exists()
                else "CUTLASS 4.5 in ~/cutlass, or in the folder that CUTLASS names"
            )
        case "uv":
            return None if shutil.which("uv") else "uv, which installs vLLM"
        case "host" if Path("/proc/swaps").read_text().splitlines()[1:]:
            return "a machine without swap, where secrets would stay"
        case "host" if "Disabled" in said("nvidia-smi", "--query-gpu=ecc.mode.current", "--format=csv,noheader"):
            return "ECC on all GPUs"
        case "host":
            total = int(re.search(r"MemTotal: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**30
            return (
                None if total >= 1.7 else "about 2 TB of memory, and the disk that run/README.md names for the spec"
            )
        case "memory":
            free = int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20
            return None if free >= 20 else f"20 GB of free memory, where {free:.1f} are free; is another run going?"
    count = int(need.removeprefix("gpu"))
    return None if said("nvidia-smi", "-L").count("H100") >= count else f"{count} H100"


def need(words):
    if missing := [*filter(None, map(lacks, words.split()))]:
        print(
            "MISSING:",
            "; ".join(missing)
            + " (is the virtual environment active? . ~/venv/bin/activate)"
            * any("Python package" in x for x in missing),
        )
        sys.exit(3)


def quietly(name, command, folder=ROOT, env=None):
    """Runs a long step with its output in a log, and shows that it is alive."""
    LOGS.mkdir(parents=True, exist_ok=True)
    began, log = time.time(), LOGS / f"{name.replace(' ', '-')}.log"
    print(f"{name}: see {log}", file=sys.stderr)
    with open(log, "w") as out, subprocess.Popen(command, cwd=folder, stdout=out, stderr=out, env=env) as step:
        while step.poll() is None:
            try:
                step.wait(60)
            except subprocess.TimeoutExpired:
                print(f"{name}: {time.time() - began:.0f} s", file=sys.stderr)
    if step.returncode:
        killed = (
            " It was killed, most likely for memory." if step.returncode < 0 or "exit -9" in log.read_text() else ""
        )
        print("".join(log.read_text().splitlines(True)[-8:]) + f"FAILED: {name}.{killed}")
        sys.exit(3 if name.startswith("build") else 1)


def toolkit():
    """The libraries are nvcc's own."""
    top = Path(shutil.which("nvcc") or "/").resolve().parent.parent
    return {"CUDA": str(top)} if (top / "lib64/stubs").exists() else {}


def listed_cutlass():
    top = CUTLASS / "include"
    files = (x for x in sorted(top.glob("cut*/**/*")) if x.is_file() and x.relative_to(top).parts[1] != "util")
    return sha256(b"".join(bytes(x.relative_to(top)) + sha256(x.read_bytes()).digest() for x in files)).hexdigest() == (
        "e77e5d6598f33c61ec856b323402840c04dda8e30e554f6f33f43b347f6abad7"
    )


def build(*parts):
    if not parts or {*parts} - BUILDS.keys():
        usage(f"The parts are {', '.join(BUILDS)}.")
    need(" ".join(dict.fromkeys(" ".join(BUILDS[part][2] for part in parts).split())))
    if {"gpu", "writer"} & {*parts}:
        [sheltered(x, stop=WARN) for x in (CUTLASS, *toolkit().values())]
        listed_cutlass() or print(f"{CUTLASS} isn't the copy of CUTLASS that all runs used (README.md).")

    def one(part):
        folder, command, needs = BUILDS[part]
        quietly(
            f"build {part}",
            ["sh", "-c", command],
            ROOT / folder,
            {key: x for key, x in os.environ.items() if needs == "rust" or key.startswith(PASSED)} | toolkit(),
        )

    with ThreadPoolExecutor() as pool:
        [*pool.map(one, {*parts} - {"writer"})]
    "writer" in parts and one("writer")  # It shares the prover's files.


def checked(example):
    """A client accepts, and a changed byte is refused."""
    with tempfile.TemporaryDirectory() as work:

        def check(given, *role):
            words = [sys.executable, "-I", ROOT / "check.py", example / "kit", example / "ids", given, *role, "--toy"]
            done = subprocess.run(
                words, stdout=subprocess.PIPE, text=True, env=os.environ | {"XDG_CACHE_HOME": f"{work}/cache"}
            )
            return done.returncode, done.stdout.splitlines()[-1]

        client = "--requests", example / "requests"
        shutil.copytree(example / "given", changed := Path(work, "changed"))
        (proof := bytearray((changed / "proof").read_bytes()))[len(proof) // 2] ^= 1
        (changed / "proof").write_bytes(proof)
        results = {
            "client": (check(example / "given", *client), 0),
            "client, with one byte of the proof changed": (check(changed, *client), 1),
        }
    for who, ((_, last), _) in results.items():
        print(f"{who}: {last}")
    good = all(code == wanted for (code, _), wanted in results.values())
    if all(code == 3 for (code, _), _ in results.values()):
        sys.exit(print("NO VERDICT: this machine couldn't check, and the lines above say why.") or 3)
    print("AS EXPECTED" if good else "FAILED: a check ended otherwise than it should.")
    sys.exit(not good)


def example():
    need(ROUTES["example"])
    build("client")
    checked(STORED)


def browser(serve=None):
    need(ROUTES["browser"])
    build("wasm")
    if serve:
        print(
            f"Open the address below, tick the box for toys, and give the page kit, ids, requests and given from {STORED}.",
            flush=True,
        )
        os.execv(sys.executable, [sys.executable, "-u", ROOT / "client/page.py", "0"])
    words = [
        "node",
        "tests/page.mjs",
        *map(STORED.joinpath, ("kit", "ids", "given")),
        "--requests",
        STORED / "requests",
        "--toy",
        "--alone",
    ]
    sys.exit(subprocess.run(words, cwd=ROOT).returncode)


def demo(*words):
    words = [*words]
    gpus = words.pop(words.index("--gpus") + 1) if "--gpus" in words[:-1] else ""
    long = ["--long"] * ("--long" in words and "long" in TESTS and gpus != "1")  # It lies on two cards.
    words = [x for x in words if x not in ("--gpus", *long)]
    if gpus not in ("", "1", "2") or len(words) > 1 or "".join(words).startswith("-"):
        usage(__doc__)
    need(ROUTES["demo" + f" --gpus {gpus}" * bool(gpus)])
    build("client", "verifier", "gpu" if gpus else "cpu")
    (ROOT / "out").mkdir(exist_ok=True)
    folder = (sheltered(words[0]) if words else Path(tempfile.mkdtemp(prefix="demo.", dir=ROOT / "out"))).resolve()
    print(
        f"This takes {'up to 5 minutes' if gpus else '5 to 12 minutes on six cores or more'}, in {folder}. The same call with that folder goes on where it stopped.",
        flush=True,
    )
    quietly("demo", [sys.executable, ROOT / "examples/toy.py", folder, *["--gpus", gpus] * bool(gpus), *long])
    checked(folder / "example")


def test(kind="quick"):
    need(ROUTES["test"])
    os.execv(ROOT / TESTS[kind], [TESTS[kind]])


def machine():
    print("version", (ROOT / "VERSION").read_text(), end="")
    for number, (route, needs) in zip("1 2 3 4 4 - 5".split(), ROUTES.items()):
        missing = [*filter(None, map(lacks, needs.split()))]
        print(f"{number} {route}{', all toy' * (route == 'demo')}: {'needs ' + '; '.join(missing) if missing else 'ready'}")
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    if not Path(os.environ.get("KL") or cache / "proved-inference/lean/built", "emit").exists():
        print("Not all of Lean's programs are built. Full size then takes --lean, with elan and the network (run/README.md).")
    if lacks("numpy"):
        print("Is the virtual environment active? Call . ~/venv/bin/activate, and then this again.")


if __name__ == "__main__":
    command, *words = sys.argv[1:] or ["machine"]
    sheltered(ROOT, stop=WARN)
    if os.environ.get("SUDO_UID"):
        print("Under sudo the builds and logs belong to root, and a later plain run can't replace them.")
    if {"-h", "--help"} & {command, *words}:
        if command not in ("check", "kit", "serve", "all", "member"):
            usage(__doc__)
        os.execv(
            sys.executable, [sys.executable, ROOT / ("run/" * (command in ("all", "member")) + f"{command}.py"), "-h"]
        )
    if command in ("check", "kit", "serve"):
        sys.excepthook = lambda *why: os._exit(sys.__excepthook__(*why) or 3)  # Python's own code 1 would read as a no.
        build("client", *["verifier"] * bool(command != "check" or {"--toy", "--unkept"} & {*words}))
        os.execv(sys.executable, [sys.executable, *["-I"] * (command == "check"), ROOT / f"{command}.py", *words])
    if command == "all" and not {"--spec", "--version"} & {*words}:
        usage(
            "Name a spec: python3 start.py all CHECKPOINT DIR --spec fastest|hidden|bf16|hidden-bf16. all -h has the options."
        )
    if command == "all":
        route = (
            "demo --gpus 2"
            if "--cards" in words
            else "demo" if re.match("toy($|:)", "".join(words[:1])) else [*ROUTES][-1]
        )
        need(
            ROUTES[route]
            + " tokenizers jinja2"
            + " transformers" * (bool({"hidden", "hidden-bf16"} & {*words}) or "demo" not in route and not {"fastest", "long"} & {*words})
        )
        build("client", "verifier", "cpu" if route == "demo" else "gpu", *["writer"] * ("--exact" in words))
        os.execv(sys.executable, [sys.executable, ROOT / "run/all.py", *words])
    if command == "member":
        converts = len(words) - 2 * sum(x[:2] == "--" for x in words) > 1
        need("machine numpy torch transformers tokenizers jinja2" + " g++ nvcc cutlass gpu1" * converts)
        converts and build("gpu")
        os.execv(sys.executable, [sys.executable, ROOT / "run/member.py", *words])
    own = dict(machine=machine, example=example, browser=browser, demo=demo, test=test, build=build)
    allowed = dict(machine=[], example=[], browser=["--serve"], test=[*TESTS])
    if command not in own or command in allowed and (len(words) > 1 or {*words} - {*allowed[command]}):
        usage(__doc__)
    own[command](*words)
