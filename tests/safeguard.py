# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up safeguard around no layers. Its verdicts are worked out apart.

PYTHONPATH=.:tests python3 tests/safeguard.py DIR CARDS [--packed] [--clear | --tie] [--clamps]
"""

import json
import re
import subprocess
import sys

import numpy as np

import ends as toy
from functions.ends import gumbel, layout, patterns, rules, safeguard
from functions.ends import model
from functions.ends.shape import PIECE
from functions.ints.rules import clamp_rules
from plan.function import Function, axes

SIZES = toy.TOY | {"slots": 4, "rows": 128, "length": 96, "width": 22, "at_once": 2}
POOLS, WINDOW, QUESTION = ["any", "last", "mean", "question"], 3, [5, 900, 77, 1200, 31]
THRESHOLDS, COUNTS = [5 * 10**6, -(10**6), 10**5, 0], [8, 1, 0, 1]
CLAMPS = "--clamps" in sys.argv
MORE = {}  # further settings
SOUGHT = (rb"^[1-3]|\b9", rb"[a-f]$")


def function(cards, packed, clear, slots, rows, length, engine={}, **sizes):
    F = Function("safeguard", cards, **dict(few_roots=True) | engine)
    slot, span, pos, *D = axes(slot=slots, span=rows // 32, pos=32, group=length // 32, lane=32)
    T, settings = (F.card, slot, span, pos), {
        "layers": 1,
        "pools": POOLS,
        "window": WINDOW,
        "question": len(QUESTION),
        "clear": clear,
    } | MORE
    ends = rules.Ends(
        F, T, D, embedding_digits=1, head_digits=1, layout=packed and layout.Layout(F, T), safeguard=settings, **sizes
    )
    X = ends.embed()
    for capped in 0, 0 if CLAMPS else ends.tables[-1].on.at({ends.V[-1]: 0}):  # as if a cap acted at every 32nd word
        F.hash(ends.safeguard.probe(X, capped)[0])
    if CLAMPS:
        t = F.table("held", (T[1:], D[0]), (), D[1], {"low": 4, "top": 2, "excess": 2}, D[0])
        t.rule(t.low + 16 * (t.top - 2 + clamp_rules(t, t.top, 2, True)) - X)
        F.call("held", {}, {"X": X}, {"table": t})
        F.tick(t)
    F.fetch(ends.head)
    ends.judge(X)
    return F


def call(name, args, bufs, config):
    """For the prover."""
    if name != "held":
        return model.call(name, args, bufs, config)
    top = (cell := (bufs["X"] >> 4) + 2).clip(0, 3)
    model.lay(bufs["table"], model.bits(bufs["X"] % 16 + 16 * top + 64 * (cell - top + 3 * (top < 2)), 8))


def verdict(request, embedding, head, probes, clear):
    x = request["prompt"] + request["reply"]
    rows, n = embedding[x + QUESTION].astype(int), len(x)
    level = rows @ probes.sum(0).T
    hit = np.array([level[max(t - WINDOW + 1, 0) : t + 1].sum(0) for t in range(len(rows))]) >= THRESHOLDS
    logits = head @ rows[-1] >> SIZES["unit"] - gumbel.UNIT
    bits = [
        hit[:n, 0].sum() >= COUNTS[0],
        hit[n - 1, 1],
        level[:n, 2].sum() >= n * THRESHOLDS[2],
        hit[-1, 3],
        np.argmax(logits) != clear,
        abs(2 * rows + 1).max() > 96 if CLAMPS else any(token % 32 == 0 for token in x + QUESTION),
    ]
    texts = [b"".join(b"%x" % token for token in request[part]) for part in ("prompt", "reply")]
    bits += [bool(re.search(pattern, text)) for pattern in SOUGHT for text in texts]
    bits.append(request["seed"] == PIECE)
    return sum(int(bit) << i for i, bit in enumerate(bits))


def write(folder, cards, words, **engine):
    """Weights, programs and requests. Returns the right verdicts by number."""
    embedding, head = toy.write_weights(folder, **SIZES)
    if CLAMPS:  # It halves numbers of few tokens, and in pairs of both signs.
        embedding[:] = embedding.clip(-48, 47)
        embedding[1::70, ::32] = 48, -49, 0
        embedding.base.tofile(f"{folder}/embedding/lines")
    probes = np.random.default_rng(2).integers(-(2**14), 2**14, (2, len(POOLS), SIZES["length"]))
    safeguard.write(folder, probes, THRESHOLDS, COUNTS, QUESTION, patterns.made_up(SIZES["lines"], SOUGHT))
    clear = int((head @ embedding[QUESTION[-1]].astype(int)).argmax()) if {"--clear", "--tie"} & {*words} else 9
    head[clear - 1 if "--tie" in words else clear + 1] = head[clear]
    head.base.tofile(f"{folder}/head/lines")
    F = function(int(cards), "--packed" in words, clear, engine=engine, **SIZES)
    F.finish(f"{folder}/program", setup=f"{folder}/setup")
    print(F.report().splitlines()[-1], flush=True)

    slots = int(cards) * SIZES["slots"]
    requests = list(toy.toy_requests(2 * slots, embedding, head, SIZES["rows"] - len(QUESTION) - 1))
    requests[0]["seed"] = PIECE
    requests = (
        layout.batch(requests, slots, SIZES["rows"] // 32, len(QUESTION)) if "--packed" in words else requests[:slots]
    )
    with open(f"{folder}/requests", "w") as file:
        print(*map(json.dumps, requests), sep="\n", file=file)
    return {r.get("number", i): verdict(r, embedding, head, probes, clear) for i, r in enumerate(requests)}


def main(folder, cards, *words):
    right = write(folder, cards, words)
    files = [
        "--keep",
        folder,
        "--receipts",
        f"{folder}/receipts",
        "--layout",
        f"{folder}/layout",
        "--openings",
        f"{folder}/openings",
    ]
    options = [
        *files,
        "--test-keys",
        "--weights",
        folder,
        "--replay",
        folder,
        "--model",
        __file__,
        "--requests",
        f"{folder}/requests",
    ]
    subprocess.run(["tests/commit.py", f"{folder}/setup", f"{folder}/proof", *options], check=True)
    subprocess.run(["cpu/prove", f"{folder}/program", f"{folder}/proof", *options], check=True)
    said = subprocess.check_output(
        ["verifier/target/release/verifier", "--toy", f"{folder}/program", f"{folder}/proof", *files], text=True
    )
    verdicts = [*map(int, re.findall(r": bits (\d+)", said))]
    assert right == {number: verdicts[number] for number in right}
    print("The verdicts are right:", *right.values())


if __name__ == "__main__":
    main(*sys.argv[1:])
