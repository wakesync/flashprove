# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Spread ends (spec/LONG.md section 11) around no layers: requests at the edges of cards and rooms, long windows, a judge and a classifier.

PYTHONPATH=.:tests python3 tests/long/long_ends.py DIR [edges] [judge] [classifier] [widths]
"""

import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

import safeguard as toy
from batches import Batches
from functions.ends import gumbel, model, patterns, safeguard
from functions.ends.model import call  # for the prover
from functions.ends.shape import PIECE
from functions.planes.ends import SpreadEnds

SIZES, Q, PROMPT = toy.SIZES | {"rows": 64}, len(toy.QUESTION), [*range(40, 110)]
toy.rules.Ends, draw = SpreadEnds, np.random.default_rng(3)


def written(prompt, n, temperature, embedding, head):
    """As the model would write it."""
    x, request = draw.integers(len(head), size=prompt).tolist(), {
        "seed": draw.bytes(32).hex(),
        "temperature": temperature,
    }
    while len(x) < n:
        noise = model.noise_at(request, len(x) - 1, len(head), np.array(gumbel.table()))
        x.append(int(((head @ embedding[x[-1]].astype(int) >> SIZES["unit"] - gumbel.UNIT) + noise).argmax()))
    return request | {"prompt": x[:prompt], "reply": x[prompt:], "stops": x[-1:]}


class Toy:
    def __init__(self, out, cards, slots, clear=9, **more):
        out.mkdir(parents=True, exist_ok=True)
        self.out, self.weights, toy.MORE = out, [*toy.toy.write_weights(out, **SIZES)], more
        self.probes = draw.integers(-(2**14), 2**14, (2, len(toy.POOLS), SIZES["length"]))
        safeguard.write(
            out,
            self.probes,
            toy.THRESHOLDS,
            toy.COUNTS,
            toy.QUESTION,
            patterns.made_up(SIZES["lines"], toy.SOUGHT),
            ([0] * len(toy.POOLS) + PROMPT) * bool(more),
        )
        toy.function(cards, False, clear, **SIZES | {"slots": slots, "at_once": 2}).finish(
            out / "program", setup=out / "setup"
        )
        self.files = [
            out / "proof",
            "--keep",
            out,
            *(x for kind in ("receipts", "openings") for x in (f"--{kind}", out / kind)),
        ]
        self.options = [
            *self.files,
            "--test-keys",
            "--weights",
            out,
            "--replay",
            out,
            "--model",
            __file__,
            "--requests",
            out / "requests",
        ]
        subprocess.run(["tests/commit.py", out / "setup", *self.options], check=True, stdout=subprocess.DEVNULL)

    def said(self, requests):
        """The scores and the verdicts."""
        (self.out / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
        subprocess.run(["cpu/prove", self.out / "program", *self.options], check=True, stdout=subprocess.DEVNULL)
        said = subprocess.check_output(
            ["verifier/target/release/verifier", "--toy", self.out / "program", *self.files], text=True
        )
        return re.findall(r": G (\d+), K (\d+), E (\d+)", said), [*map(int, re.findall(r": bits (\d+)", said))]


def edges(out):
    cards, rows, toy.WINDOW = 4, SIZES["rows"], 100
    out.mkdir(parents=True, exist_ok=True)
    embedding, head = toy.toy.write_weights(out, **SIZES)
    clear = int((head @ embedding[toy.QUESTION[-1]].astype(int)).argmax())
    made, room = Toy(out, cards, 4, clear), cards * rows
    lengths = [
        (1, 2),
        (1, room - Q),
        (room - Q - 1, room - Q),
        (rows, rows + 1),
        (rows - 1, rows),
        (rows + 1, 2 * rows - 2),
        (5, 3 * rows - Q),
        (rows // 2 - 1, rows // 2 + 1),
    ]
    requests = [written(*x, 256 * (i % 2), *made.weights) for i, x in enumerate(lengths)]
    requests[2]["seed"] = PIECE
    for batch in requests[:4], requests[4:]:
        scores, verdicts = made.said(batch)
        assert scores == [("0", "0", "1")] * 4 and verdicts == [
            toy.verdict(r, *made.weights, made.probes, clear) for r in batch
        ], (scores, verdicts)
        print("verdicts", *verdicts, flush=True)


def judge(out):
    J, SIZES["length"] = len(toy.POOLS), 448
    made = Toy(out, 2, 2, patterns=0, judge=len(PROMPT), names=[["answer", J], ["cut", J + 2]], shown=[J])
    shape, longest = Batches(out / "program"), 2 * SIZES["rows"] - Q - len(PROMPT)
    asked = [shape.judged(written(9, n, 0, *made.weights), None) for n in (longest, 12, longest + 1)]
    assert asked[2] is None and made.said(asked[:2]) == ([("2816", "1", "0")] * 2, [1, 1])


def classifier(out):
    J, SIZES["length"] = len(toy.POOLS), 448
    embedding, head = toy.toy.write_weights(out, **SIZES)
    for clear, bit in (9, 1), (int((head @ embedding[toy.QUESTION[-1]].astype(int)).argmax()), 0):
        made = Toy(out, 2, 4, clear, patterns=0, classifier=len(PROMPT), shown=[J + 2])
        batch, _ = Batches(out / "program").take(
            [written(9, n, 256, *made.weights) for n in (2 * SIZES["rows"] - Q - len(PROMPT), 40)], PROMPT
        )
        assert made.said(batch) == ([("0", "0", "1")] * 2, [bit, bit, 0, 0])


def widths(out):
    """The planner shows that no rule wraps, at 2^20 rows with a real model's levels and the widest settings."""
    out.mkdir(parents=True, exist_ok=True)
    safeguard.Safeguard.level_bits = lambda *_: 49
    toy.MORE = dict(
        windows=[1024, 2, 1, 33],
        comparisons=["mean_at_least", "mean_at_most", "mean_at_most", "sum_at_least"],
        bias=[True] * 4,
    )
    F = toy.function(8, False, 9, **SIZES | {"slots": 1, "rows": 2**17, "at_once": 1, "length": 128})
    F.finish(out / "program", setup=out / "setup")
    print(F.report().splitlines()[-1], "\nwidest:", max(t.width for t in F.tables if t.name.startswith("safeguard/")))


if __name__ == "__main__":
    for task in edges, judge, classifier, widths:
        if task.__name__ in sys.argv[2:] or not sys.argv[2:]:
            task(Path(sys.argv[1], task.__name__))
            print(task.__name__, "ok", flush=True)
