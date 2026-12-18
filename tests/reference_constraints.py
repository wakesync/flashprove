# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The reference's scores and bits equal those of proofs, on the toy of tests/safeguard.py under written constraints.

PYTHONPATH=.:tests python3 tests/reference_constraints.py DIR
"""

import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

import safeguard as toy
from batches import Batches, Shape
from functions.ends import safeguard, spelled
from reference import constraints
from reference.opening import Opening
from reference.run import Run
from statement import guards, spec

FILE = spelled.written({i: b"%x" % i for i in range(toy.SIZES["lines"]) if i % 7})
RULE = "node", "Scored", tuple(
    dict(
        clip=2816,
        padding=128,
        outlier_interval=1024,
        end_bound=512,
        sum_levels=("list", (0, 4, 8, 16, 32, 64, "any")),
        outlier_levels=("list", (0, 1, "any")),
    ).items()
)
TOKENS = f"tokenizer = file(0x{spelled.digest(FILE)})"
SPECS = [
    """a = Probe(at = private, pool = any_token(window = 3, min_hits = private), threshold = private)
    b = Probe(at = final, pool = last_token, window = 40, compare = mean_at_most, threshold = 1000000, bias = private)
    c = Probe(at = layer[0].input, pool = mean, threshold = private, bias = private)
    d = Probe(at = [layer[0].input, final], pool = after_question, window = 2, compare = mean_at_least, threshold = -5)
    e = Question(length = 5, expect = CLEAR)
    f = Saturation
    g = Regex(private(id = 0, states = 64), on = prompt)
    h = Regex(private(id = 0, states = 64), on = reply)
    i = Regex("^[a-c]|\\\\A1|7\\\\b|3\\\\m$", on = prompt, control = read)
    z = Piece
    flag = a and not d or (c and h)
    TOKENS reveal = [a, b, c, d, e, f, g, h, i, flag, z]""",
    """z = Piece  d = Probe(at = private, pool = after_question, threshold = 5, min_hits = private)
    g = Regex(private(id = 1, states = 64), on = reply)  k = Classifier(prompt_length = 4, expect = 9)
    e = Question(length = 5, expect = CLEAR)  flag = z or d and not g  reveal = [z, flag, k, e, d]""",
    "c = Probe(at = private, pool = mean, threshold = private)  f = Saturation  z = Piece  reveal = [f, c, z]",
    "z = Piece  reveal = [z]",
    """e = Question(length = 5, expect = CLEAR)
    g = Regex("(?:a|[e-f]{2}).{0,3}7", on = prompt)
    h = Regex("^\\\\d\\\\B.*[a-f]$", on = reply)
    k = Classifier(prompt_length = 4, expect = 9)
    z = Piece
    TOKENS reveal = [e, g, h, k, z]""",
]


guards.judges = lambda s: False  # The model has a vocabulary alone.


def read(block, clear, vocab):
    own = spec.read(f"constraints S {{ {block.replace('TOKENS', TOKENS).replace('CLEAR', clear)} }}")
    return spec.Spec([spec.Model({}, ("node", "model", (("vocab", vocab),)))], False, blocks=(own,), files={spelled.digest(FILE): FILE})


def main(top):
    toy.SIZES["length"], draw, lines, toy.QUESTION[0] = 128, np.random.default_rng(3), toy.SIZES["lines"], 64
    run = lambda x: Run([embedding[x]] * 2, lambda rows: embedding[x][rows] @ head.T >> 3, np.array(x) % 32 == 0)
    for case, block in enumerate(SPECS):
        folder, packed = f"{top}/{case}", "Classifier" not in block
        embedding, head = (x.astype(int) for x in toy.toy.write_weights(folder, **toy.SIZES))
        s = read(block, str(run(toy.QUESTION).logits([4]).argmax()), len(head))
        toy.MORE = given = guards.settings(s)
        probes, n = draw.integers(-32896, 32640, (2, J := len(given["pools"]), 128)), given["patterns"]
        for j, reads in enumerate(given.get("reads", ())):
            probes[[i for i, x in enumerate([0, "output"]) if reads and x not in reads], j] = 0
        steps = spelled.steps(public := given.get("expressions", [None] * n), given.get("joined", [True] * n), FILE, lines)[0]
        for i in (i for i, x in enumerate(public) if x is None):
            steps[:, i] = draw.integers(64, size=(lines, 64)) + draw.choice([0, 64, -128, -64], (lines, 64), p=[0.8, 0.01, 0.18, 0.01])
        T = np.array([draw.integers(10**6) if x is None else x for x in given.get("thresholds", [None] * J)])
        counts = np.array([x or (20 if pool == "any" else 1) for x, pool in zip(given.get("counts", [None] * J), given["pools"])])
        biases, asked, prompt = draw.integers(-(10**6), 10**6, J), toy.QUESTION[: given["question"]], [3, 1, 4, 1][: given.get("classifier", 0)]
        safeguard.write(folder, probes, T, counts, asked, steps, [*biases, *prompt])
        toy.function(2, packed, 0, **toy.SIZES).finish(f"{folder}/program", setup=f"{folder}/setup")
        requests = list(toy.toy.toy_requests(16, embedding, head, 100))
        requests[0]["seed"] = "f" * 64
        batch = Batches(Path(folder, "program")).take(requests, prompt)[0]
        Path(folder, "requests").write_text("".join(json.dumps(r) + "\n" for r in batch))
        files = [x for kind in ("receipts", "layout", "openings") for x in (f"--{kind}", f"{folder}/{kind}")] + ["--keep", folder]
        more = "--test-keys", "--weights", folder, "--replay", folder, "--model", toy.__file__, "--requests", f"{folder}/requests"
        for prover, program in ("tests/commit.py", "setup"), ("cpu/prove", "program"):
            subprocess.run([prover, f"{folder}/{program}", f"{folder}/proof", *files, *more], check=True)
        said = subprocess.check_output(["verifier/target/release/verifier", "--toy", f"{folder}/program", f"{folder}/proof", *files], text=True)
        told, own = re.findall(r": bits (\d+)", said), constraints.Block(s, Opening(folder), 2)
        for r in map(json.loads, open(f"{folder}/receipts")):
            bits = own.bits(r, whole := run(own.text(r)), run)
            assert [*bits] == Shape(Path(folder, 'program')).bits
            *score, E = constraints.best_score(RULE, constraints.gaps(whole, r))
            print(r["score"], verdict := sum(x << i for i, x in enumerate(bits.values())))
            assert r["score"][:2] == score and r["score"][2] <= E and int(told[r["number"]]) == verdict, (score, told[r["number"]])
    for x in draw.integers(lines, size=(300, 6)).tolist():
        for i, name in enumerate("gh"):
            assert own.regex(s.blocks[0].items[name], dict.fromkeys(["prompt", "reply"], x)) == constraints.accepts(steps[x, i])
    print("ok")


if __name__ == "__main__":
    main(*sys.argv[1:])
