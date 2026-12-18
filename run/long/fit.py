# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Finds the prover's words on memory for one program on this machine. It needs build/prove and the weights, but no card.

    python3 run/long/fit.py PROGRAM WEIGHTS [--out FILE] [--beside GB] [--card GB] [--abreast N | --memory GB] [--slow] [the prover's other words]
    build/prove PROGRAM PROOF --weights WEIGHTS --keep DIR --fit [FILE] ...

It writes PROGRAM.fit: those words, the others on memory or speed that were given, and what a start needs. About 2 GB of each card stay spare.
The other words are --check --defer --pin for batches (and --padding skip in a bounded shape), unless others are given, and --packed for long integers. --beside is what other programs keep on a card, such as
vLLM in sleep (5.5) or provers that sleep (a fit's "asleep"). It must cover PROVE_BESIDE. --card is a card's memory, if nvidia-smi can't tell.
--memory is the host's memory that its loads may take at once (else four fifths of what is free). --spare replaces the 2 GB, and with --no-rest no buffer waits on the host. --first marks a try that others follow. --slow writes FILE.slow, for the slow route of faults.py. A fit shows the model, like PROGRAM.own.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import own

GB = 10**9
SPARE, CONTEXT, UNSEEN, H100 = (
    2 * GB,
    0.55 * GB,
    0.35 * GB,
    84.9 * GB,
)  # The first three are our allowances.
EAGER = 0.45 * GB  # our allowance, if all kernels are loaded at the start
USUAL = {"check": "1", "defer": "1", "pin": "1", "padding": "skip"}
SLOW = {
    "check": "1",
    "pin": "1",
    "padding": "skip",
    "no-fuse": "1",
    "one-track": "1",
    "no-wait": "1",
    "host-heap": "64",
}  # the last try of faults.py
TRIES, SEARCHES = 40, 6
LIMBS = (
    0.35 * GB
)  # more that no dry load sees, if folds of rare limbs lie in managed memory (prover/limbrows.cu); an allowance, picked on Maverick in bf16


class Unfit(Exception):
    pass


def card_bytes():
    if not shutil.which("nvidia-smi"):
        return H100
    said = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.total,memory.reserved", "--format=csv,noheader,nounits"], text=True
    )
    return min((int(total) - int(reserved)) << 20 for total, reserved in re.findall(r"(\d+), (\d+)", said))


def free_on_host():
    return int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) << 10


def dry_prover():
    if not (out := ROOT / "build/dry").exists() or out.stat().st_mtime < (ROOT / "build/prove").stat().st_mtime:
        subprocess.run(["make", "-s", "build/dry"], cwd=ROOT, check=True)
    return out


def spelled(words):
    return [x for name, value in words.items() for x in (f"--{name}", value)]


def parsed(words):
    """As the prover reads them."""
    pairs = zip(words, [*words[1:], "--"])
    return {name[2:]: "1" if value.startswith("--") else value for name, value in pairs if name.startswith("--")}


def rungs(room, words, waits, short):
    """In the order of choice. Buffers wait on the host only if they must: beside the work, and at last in its way."""
    slowly = [("rest", [1, 2], {"link": "5"})] * (short and "link" not in words)
    kinds = [(None, [0], {}), *slowly, ("rest", [1, 2, 4, 6, 9, 13, 18], {}), ("park", [2, 6, 12], {})]
    for kind, unders, more in kinds if waits and "rest" not in words else kinds[:1]:
        for under in unders:
            for large in "8", "4", "2":
                yield {"large": large} | more | ({kind: f"{room / GB * (1 - under / 80):.3f}"} if kind else {})


class Fitting:
    def __init__(self, program, weights, work, abreast):
        self.program, self.weights, self.work, self.abreast = program, weights, work, abreast
        self.prover, self.running, self.over = dry_prover(), set(), False

    def load(self, words, *more):
        """What the prover noted, or None if it gave up for want of room or was stopped."""
        folder = Path(tempfile.mkdtemp(dir=self.work))
        command = [
            self.prover,
            self.program,
            "/dev/null",
            "--weights",
            self.weights,
            *spelled(words),
            "--redraw",
            "1",
            "--dry",
            folder / "taken",
            *more,
        ]
        with open(folder / "log", "w") as log, open(folder / "errors", "w") as errors:
            self.running.add(
                child := subprocess.Popen(
                    command,
                    stdout=log,
                    stderr=errors,
                    cwd=folder,
                    env=os.environ | {"CARD_BYTES": "1e13", "PROVE_BESIDE": "0"},
                )
            )
            if self.over:
                child.kill()
            _, status, used = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
            self.running.discard(child)
        if child.returncode < 0 and not self.over:
            raise Unfit("A load was killed, probably for want of memory. Try a smaller --abreast.")
        if child.returncode > 0 and child.returncode != 10:
            raise Unfit(f"The prover can't load {self.program}:\n{(folder / 'errors').read_text()[-1500:]}")
        if child.returncode:
            return None
        said = (folder / "log").read_text()
        pinned, moved = (sum(map(float, re.findall(rf"([\d.]+) GB {x}", said))) * GB for x in ("pinned on the host", "move in"))
        return json.loads((folder / "taken").read_text()) | {
            "pinned": int(pinned),
            "moved": int(moved),
            "own": used.ru_maxrss << 10,
        }

    def place(self, words, room, *how):
        """The first rung on which the buffers find places, with its file of their order."""

        def attempt(number, rung):
            found = []
            for tries in range(TRIES, TRIES + (1 if "tries" in words else SEARCHES)):
                own = (
                    {"tries": str(tries)}
                    | words
                    | rung
                    | {"room": f"{room / GB:.2f}", "order": str(self.work / f"order.{room}.{number}.{tries}")}
                )
                taken = not self.over and self.load(own, "--memory")
                if not taken or taken["arena"] > room:
                    break
                found.append((taken["moved"], tries, own))
                if taken["moved"] <= 2 * room:  # Some searches end on an order that moves far more in each batch.
                    break
            return min(found)[2] if found else None

        self.over = False
        with ThreadPoolExecutor(self.abreast) as pool:
            attempts = [pool.submit(attempt, *x) for x in enumerate(rungs(room, words, *how))]
            try:
                return next(filter(None, (x.result() for x in attempts)), None)
            finally:
                self.over = True
                for child in [*self.running]:
                    child.kill()


def fit(
    program,
    weights,
    words=None,
    out=None,
    beside=0,
    card=None,
    abreast=None,
    slow=False,
    memory=None,
    spare=SPARE,
    rests=True,
):
    """Returns the words that stand for all these."""
    program, weights, out = (
        Path(program).resolve(),
        Path(weights).resolve(),
        Path(f"{out or f'{program}.fit'}{'.slow' * slow}"),
    )
    with open(program) as file:
        header = json.loads(next(file))
        batches = any(line.startswith('{"op":"batch"') for line in file)
    with open(program) as file:
        unseen = UNSEEN + LIMBS * any(line.startswith('{"op":"restsums"') for line in file)
    given = parsed([*map(str, words or [])])
    total = header["config"].get("total")
    usual = SLOW if slow else {"check": "1", "padding": "skip"} if total else USUAL if batches else {}
    usual = usual | ({"patience": "30"} if total else {})
    usual = usual | ({"queries": "host"} if total and header["config"]["length"] > 2**14 else {})
    ints = header["name"].startswith("ints")
    if header["name"] == "menu" or ints and not any(
        '"padding"' in path.read_text() for path in weights.glob("private.json")
    ):
        usual = {name: x for name, x in usual.items() if name != "padding"}
    # It gives up heap before buffers wait on the host, and its weights take most of the link.
    short = header["name"].startswith("exact") and "chunks" not in header["config"]
    words = (
        ({"packed": "1"} if ints and "spread" in header["config"] else {})
        | (given if given.keys() - {"thin", "binary-runs"} else usual | given)
        | ({"batches": "1"} if batches else {})
    )
    context = CONTEXT + EAGER * (os.environ.get("CUDA_MODULE_LOADING") == "EAGER")
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        fitting = Fitting(program, weights, Path(work), abreast)
        for heap in "0.6", "0.4", "0.25":
            fitting.over = False
            taken = fitting.load(words | {"heap": heap, "room": "1000"})
            waits = rests and (not (short and taken["heap"]) or heap == "0.25" or "heap" in given)
            if taken["heap"] and "heap" not in given:
                words["heap"] = heap
            fitting.abreast = abreast or max(
                1, min(len(os.sched_getaffinity(0)) // 2, int((memory or 0.8 * free_on_host()) / taken["own"]))
            )
            budget = (card or card_bytes()) - beside - context - unseen - spare - taken["pinners"]
            room = int(budget - taken["outside"]) // 10**7 * 10**7
            while found := fitting.place(words, room, waits, short):
                fitting.over = False
                taken = fitting.load(found)
                if (over := taken["arena"] + taken["outside"] - budget) <= 0:
                    break
                room -= int(over) // 10**7 * 10**7 + 10**8
            if found or "heap" in given or not taken["heap"]:
                break
        if not found:
            raise Unfit(
                f"{program} doesn't fit cards with {budget / GB:.1f} GB to use. Plan it with a shorter length, or up to 8K with fewer slots."
            )
        order = Path(found.pop("order"))
        if order.exists():
            shutil.copyfile(order, f"{out}.order")
            found["order"] = f"{out.name}.order"
    found.pop("thin", None)
    beyond = taken["outside"] + unseen + taken["pinners"]
    needs = {
        "card": taken["arena"] + beyond + spare,
        "spare": spare,
        "later": taken["outside"] - taken["sized"] + unseen,
        "asleep": context + beyond,
        "beside": beside,
    }
    out.write_text(json.dumps({"words": found} | taken | {key: int(x) for key, x in needs.items()}) + "\n")
    return ["--fit", str(out)]


def told(path):
    x = json.loads(Path(path).read_text())
    return (
        f"{' '.join(spelled(x['words']))}\n{x['cards']} cards with {x['card'] / GB:.1f} GB free each, {x['asleep'] / GB:.1f} of them also in sleep; on the host {x['pinned'] / GB:.0f} GB pinned, "
        f"{x['own'] / GB:.0f} more, and {x['weights'] / GB:.0f} of weights; {x['saved'] / GB:.0f} GB of disk"
    )


if __name__ == "__main__":
    os.umask(0o77)
    parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
    for name in "program", "weights", "--out":
        parser.add_argument(name, type=Path)
    parser.add_argument("--beside", type=float, default=os.environ.get("PROVE_BESIDE", 0))
    parser.add_argument("--card", type=float, default=0)
    parser.add_argument("--abreast", type=int)
    parser.add_argument("--memory", type=float, default=0)
    parser.add_argument("--spare", type=float, default=SPARE / GB)
    parser.add_argument("--no-rest", action="store_true")
    parser.add_argument("--first", action="store_true")
    parser.add_argument("--slow", action="store_true")
    o, words = parser.parse_known_args()
    if o.out and o.out.is_file() and not own.replaceable(o.out.resolve()):
        sys.exit(f"{o.out} exists, so it stays as it is.")
    try:
        print(
            told(
                fit(
                    o.program,
                    o.weights,
                    words,
                    o.out,
                    o.beside * GB,
                    o.card * GB,
                    o.abreast,
                    o.slow,
                    o.memory * GB,
                    o.spare * GB,
                    not o.no_rest,
                )[1]
            )
        )
    except Unfit as why:
        sys.exit(print("No fit with these words.") or 3 if o.first else str(why))
