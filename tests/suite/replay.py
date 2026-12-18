# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Walks proofs (walk.py), and tests what no verifier does.

    python3 tests/suite/replay.py DIR VK FOLDER ... [--keep KEEP] [--same-keys] [--every N] [--changed]

A FOLDER is a batch's, as for check.py, and its openings may lie beside it, as toys.py lays them. KEEP has what its folder keep lacks.
Each nonce must be the least that passes, each element be reduced, and no salt, seal or masked value be small or come twice.
That holds across all proofs, or with --same-keys, for test keys, in each alone. --every tries each N-th nonce of over 14 bits.
--changed tests the test on the first batch: it reads a nonce, an element and a salt as a careless prover would have written them.
"""

import argparse
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import count
from pathlib import Path

import numpy as np

sys.path.append(str(ROOT := Path(__file__).resolve().parents[2]))
import own
from walk import P, Walk, chained, little, number, passes, plain

ADVICE = 29  # numbers in the test of the advice, which has no mask
ONCE = {"weights": ("ranges", "link"), "safeguard": ("guard", "guard-link"), "root": ("root", "root-link")}
KINDS = dict(  # The first that fits counts.
    zero="attempt|spare",
    public="head|.* bare|open index, column",
    hashes="open own, (salt|path)|.*open, (path|neighbour)|.*commit root|root of requests",
    words="bit|fold",
    elements="open own|tie|send|(late)?turns|sum-check|commit",
    salt=".*salt",
    kept=".*(column|answers)",
    other="",
)


class Replay(Walk):
    def __init__(self, *files):
        self.works, self.found, self.kept, self.prime, self.bare = [], defaultdict(list), set(), None, []
        super().__init__(*files)

    def read(self, how, kind, n, bits=0):
        x = super().read(how, kind, n, bits)
        self.steps.clear()
        match next(name for name, pattern in KINDS.items() if re.match(pattern, kind)):
            case "salt":
                self.salt = x
            case "kept":  # Another proof may open the same place.
                self.kept.add((self.salt, x))
            case "zero":
                assert not any(x), "free bytes are set"
            case name:
                self.found[name].append(x)
        assert kind != "lateturns" or all(number(x[i : i + 16]) < self.prime for i in range(0, n, 16)), "not under q"
        return x

    def turn(self, step, proof, state, waits, seeds):
        if step[4]:
            ahead = chained(state, b"m", proof[waits : step[2]]) if waits < step[2] else state
            self.works.append((step[4], ahead.hex(), number(proof[step[2] : step[3]])))
        return super().turn(step, proof, state, waits, seeds)

    def on_batch(self, x):
        """A sum-check with masks begins with their sum. Under the circuit the last two without it are bare, with their last values."""
        turns = [y for y in self.lines if y["op"] == "turns"]
        unled = [i for i, y in enumerate(turns) if min(y["n"], y["fill"]) > 1 < turns[i - 1]["fill"]]
        self.bare = [id(y) for i in unled[-2:] for y in turns[i : i + 2]]
        super().on_batch(x)

    def on_turns(self, x):
        super().on_turns(x | {"op": "turns" + " bare" * (id(x) in self.bare)})

    def on_prime(self, x):
        drawn = (2**125 + 1 + 2 * (self.S(int(x["first"]) + 209 * i) % (7 * 2**121)) for i in range(16384))
        self.prime = next(q for q in drawn if pow(2, q - 1, q) == pow(3, q - 1, q) == 1)

    def on_send(self, x):
        self.send("advice bare", ADVICE) if self.prime and x["n"] == ADVICE else super().on_send(x)


def walked(job):
    program, proof, heads, layout, told = job
    walk = Replay(program, proof.read_bytes(), {x: [*map(Path.read_bytes, y)] for x, y in heads.items()}, layout)
    for line in (json.loads(x) for path in told for x in open(path)):  # spec/ENDS.md, section 2
        if x := bytes.fromhex(line.get("receipt", "")):
            assert not any(x[:1] + x[165:185]), "a receipt's free bytes are set"
            walk.kept.add((x[69:101] + x[125:157], x[109:125], x[1:5], walk.state))
        if (x := bytes.fromhex(line.get("opening", ""))) and "safeguard" in walk.header:
            walk.kept.add((x[4:116], b"", x[:4], walk.state))  # Its mask is sent as it is, if no bit is set.
            walk.found["public"].append(x[100:116])
    return walk.works, {kind: b"".join(x) for kind, x in walk.found.items()}, walk.kept


def faults(found):
    """Of these walks together."""
    kept = {x for _, _, own in found for x in own}
    read = lambda kind, *more: np.frombuffer(b"".join([*(x[1].get(kind, b"") for x in found), *more]), "<u8").reshape(-1, 2)
    elements, words, hashes = read("elements", *(x[1] for x in kept)), read("words"), read("hashes", *(x[0] for x in kept))
    every = np.concatenate([elements, read("public")])
    twice = lambda x: len(x) - len(np.unique(x.view("V16")))
    said = {
        "elements aren't under p": ((every[:, 1] == 2**64 - 1) & (every[:, 0] >= P % 2**64)).sum(),
        "masked elements are small": (elements[:, 1] + np.uint64(1) < 2).sum(),
        "masked words are 0": (words == 0).sum(),
        "masked elements come twice": twice(elements),
        "masked words come twice": twice(words),
        "halves of salts, seals or digests come twice": twice(hashes),
    }
    counts.update(elements=len(every), masked=len(elements), words=2 * len(words), hashes=len(hashes) // 2)
    return [f"{n} {what}" for what, n in said.items() if n]


def late(works):
    """How many nonces aren't the least."""
    tried = [x for i, x in enumerate(works) if x[0] < 15 or i % o.every == 0]
    counts.update(nonces=len(tried), untried=len(works) - len(tried))
    said = "".join("%d %s %d\n" % x for x in tried)
    return int(subprocess.run(least, input=said, text=True, check=True, stdout=subprocess.PIPE).stdout)


def jobs(folder):
    there = lambda *paths: [x for x in paths if x.exists()]
    keeps = there(folder / "keep", *filter(None, [o.keep]))
    kept = lambda name: there(*(keep / name for keep in keeps))
    heads = {x: [*there(names.with_suffix(".link")), *kept(f"{x}.proof")][:1] + [names] for x in ONCE for names in kept(f"{x}.names")[:1]}
    room = "".join(x.read_text().strip() + "." for x in there(folder / "room"))
    program = o.vk / f"{room}{'total' if (folder / 'total').exists() else 'proof'}.thin"
    layout = b"".join(x.read_bytes() for x in there(folder / "layout"))
    yield program, folder / "proof", heads, layout, there(folder / "receipts", folder.with_name(f"{folder.name}.openings".removeprefix("given.")))
    for stack, programs in ONCE.items():
        for name, end in zip(programs, ("proof", "link")):
            yield from ((o.vk / f"{name}.thin", x, {}, b"", []) for x in kept(f"{stack}.{end}"))
    for x in kept("twin.proof"):
        yield o.vk / "twin.thin", x, dict(weights=[*map(x.with_name, ("weights.proof", "twin.names"))], safeguard=heads["root"]), b"", []


def changed(works, found, kept):
    bits, state, nonce = min(works)
    later = next(v for v in count(nonce + 1) if passes(bytes.fromhex(state), v, bits))
    assert late([(bits, state, later)]) == 1
    for kind, x, word in (
        ("public", little(16, P + 1), "under p"),
        ("elements", little(16, P - 5), "small"),
        ("words", bytes(8) + min(kept)[0][:8], "are 0"),
        ("elements", max(x[1] for x in kept)[:16], "elements come"),
        ("words", found["words"][16:32], "words come"),
        ("hashes", min(kept)[0][:16], "salts"),
    ):
        [said] = faults([(works, found | {kind: x + found[kind][16:]}, kept)])
        assert word in said, said
    assert len(faults([(works, found, kept)] * 2)) == 3


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    for name, more in dict(dir={}, vk={}, folders=dict(nargs="+")).items():
        parser.add_argument(name, type=Path, **more)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--every", type=int, default=1)
    for name in "--same-keys", "--changed":
        parser.add_argument(name, action="store_true")
    o, counts = parser.parse_args(), Counter()
    (least := own.scratch(o.dir) / "least").parent.mkdir(parents=True, exist_ok=True)
    least.unlink(missing_ok=True)
    subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++20", ROOT / "tests/suite/least.cpp", "-o", least], check=True)
    distinct = [*{plain(job[1].read_bytes()): job for folder in o.folders for job in jobs(folder)}.values()]
    with ProcessPoolExecutor(4) as pool:
        found = [*pool.map(walked, distinct)]
    if o.changed:
        sys.exit(changed(*found[0]) or print("ok"))
    bad = [] if o.same_keys else faults(found)
    for job, x in zip(distinct, found):
        said = bool(n := late(x[0])) * [f"{n} nonces aren't the least"] + (faults([x]) if o.same_keys else [])
        print(job[1], "by", job[0].name, *said, flush=True)
        bad += said
    print(len(found), "proofs;", ", ".join(f"{what} {n:,}" for what, n in counts.items()))
    sys.exit("; ".join(bad) or print("ok"))
