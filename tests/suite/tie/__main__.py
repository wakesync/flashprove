# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Reads each program of a prover key beside the schedule and plan that Lean checks, and proves nothing.

    python3 tests/suite/tie PK DIR [--plants]

PK is by kit.py plan --lean. Messages, masks, their factors and places must be the plan's (tie.py), and no line may read what none wrote (unwritten.py).
With --plants, faults are put into PK's first batch and link, and must be found. A new folder in DIR takes the logs, which can show the model. JOBS limits the programs at a time. It calls nothing in plan/.
"""

import json
import os
import resource
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from threading import Condition

import own
from grammar import grammar
from plants import planted

HERE = Path(__file__).resolve().parent
SETUPS = dict.fromkeys(("proof", "ranges", "link"), "setup master guard.setup") | dict(twin="setup root.setup")
SETUPS |= {x + y: f"{x}.setup {x}.master" for x in ("guard", "root") for y in ("", "-link")}
turn, taken = Condition(), []


def limit(name, most):
    """The control group's limit, if it is lower."""
    words = path.read_text().split() if (path := Path("/sys/fs/cgroup", name)).exists() else ["max"]
    return min(most, -(-int(words[0]) // int([1, *words[1:]][-1]))) if words[0].isdigit() else most


def run(room, out, *words):
    """Waits until so many bytes and a core are free, or nothing else runs."""
    with turn:
        turn.wait_for(lambda: not taken or sum(taken) + room <= MEMORY and len(taken) < CORES)
        taken.append(room)
    try:
        with open(out, "wb") as file:
            return subprocess.run(words, stdout=file, stderr=subprocess.PIPE, text=True)
    finally:
        with turn:
            taken.remove(room), turn.notify_all()


def body(path):
    return sha256(path.read_bytes().partition(b"\n")[2]).digest()


def programs(key):
    """Each distinct program, with its schedule and setups. A member of a class goes by the class's schedules. A setup has none."""
    found = {}
    for path in sorted(x for end in ("", ".own") for x in key.rglob(f"*.jsonl{end}")):
        home, *rest = x if (key / (x := path.relative_to(key).parts)[0] / "master.jsonl").exists() else ("0", *x)
        if (kind := path.name.partition(".jsonl")[0]) in SETUPS:
            moves = key.joinpath(*["0"] * (kind not in ("proof", "ranges")), *rest).with_name(f"{kind}.jsonl.moves")
            setups = [key / home / f"{x}.jsonl" for x in SETUPS[kind].split()]
            setups += {*path.parent.glob("setup.jsonl")} - {*setups} if kind == "proof" else ()
            found.setdefault((moves, *map(body, (path, *setups))), (path, moves, setups))
            found |= {body(x): (x, None, ()) for x in setups}
        elif Path(f"{path}.moves").exists():
            print(f"not read: {path.relative_to(key)}")
    return sorted(found.values(), key=lambda x: -x[0].stat().st_size)


def reduced(kind, path, out):
    done = run(2e9, out, out.with_name("reduce"), out.with_name("grammar"), kind, path)
    return sys.exit(f"{path} can't be read: {done.stderr}") if done.returncode else out


def judged(name, wanted, path, texts, setups):
    """Whether all is well, a fault is found, or the test broke off; and what it said."""
    large = path.name == "ranges.jsonl" and not json.loads(next(path.open()))["toy"]
    checks, word, said = [("unwritten.py", 1e9, path)], "ok", []
    if texts:
        room = 13e9 if large else 5e8 + 70 * path.stat().st_size
        checks.append(("tie.py", room, path, *(x.result() for x in texts), *setups))
    for script, room, *words in checks:
        done = run(room, log := DIR / f"{name}.{script}.log", sys.executable, HERE / script, *words)
        if done.stderr or done.returncode not in (0, 1):
            return "broke", done.stderr[-300:] or "Killed"
        said += (lines := log.read_text().splitlines())[-1:] + [x for x in lines if x.startswith("note")]
        if done.returncode:
            said.append(str(log))
            if (word := "found") == wanted:
                break
    return word, "; ".join(said)


def main(key, plants):
    lean = next(filter(Path.exists, (own.ROOT / "lean", own.ROOT.with_name("lean"))), None)
    lean or sys.exit("not run without lean/")
    lean.stat().st_uid == own.ROOT.stat().st_uid or sys.exit(f"{lean} is another account's")
    (DIR / "grammar").write_text(grammar(lean / "KL"))
    subprocess.run(["g++", "-std=c++20", "-O2", "-o", DIR / "reduce", HERE / "reduce.cpp"], check=True)
    most = resource.getrlimit(resource.RLIMIT_STACK)[1]  # Terms and leaves nest deeply.
    resource.setrlimit(resource.RLIMIT_STACK, (2**32 if most < 0 else min(most, 2**32), most))
    jobs = [(str(x.relative_to(key)), "ok", x, *more) for x, *more in programs(key)]
    any(x[2].name == "proof.jsonl" for x in jobs) or sys.exit(f"{key} has no batch")
    if plants:
        firsts, jobs = [min(x for x in jobs if x[2].name == name) for name in ("proof.jsonl", "link.jsonl")], []
        for what, path, *more in ((*x, *first[3:]) for first in firsts for x in planted(first[2], DIR)):
            jobs.append((what, "ok" if path.name.startswith("harmless") else "found", path, *more))
    with ThreadPoolExecutor(4 * len(jobs)) as pool:
        texts = {None: ()}
        for n, moves in enumerate({x[3]: 0 for x in jobs if x[3]}):
            kinds = ("moves", moves), ("plans", f"{moves}.plans")
            texts[moves] = [pool.submit(reduced, kind, path, DIR / f"{n}.{kind}") for kind, path in kinds]
        results = [pool.submit(judged, n, *x[1:3], texts[x[3]], x[4]) for n, x in enumerate(jobs)]
        failed = 0
        for (name, wanted, *_), job in zip(jobs, results):
            word, said = job.result()
            failed += word != wanted
            print(word if word == wanted else "FAIL", name, "|", said, flush=True)
    for path in [x.result() for both in texts.values() for x in both] + [x[2] for x in jobs if plants]:
        path.unlink()
    sys.exit(f"{failed} of {len(jobs)} failed" if failed else print("ok"))


if len(sys.argv) < 3 or sys.argv[3:] not in ([], ["--plants"]):
    own.usage(__doc__)
(given := own.scratch(sys.argv[2])).mkdir(parents=True, exist_ok=True)
MEMORY = 0.8 * limit("memory.max", 1024 * int(Path("/proc/meminfo").read_text().split("MemAvailable:")[1].split()[0]))
CORES = int(os.environ.get("JOBS") or limit("cpu.max", len(os.sched_getaffinity(0))))
DIR = Path(mkdtemp(prefix="tie.", dir=given))
main(Path(sys.argv[1]).resolve(), sys.argv[3:])
