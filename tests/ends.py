# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The two ends around no layers, with made-up weights.

    PYTHONPATH=. python3 tests/ends.py DIR CARDS          a toy batch, which passes, and fails once its files are changed
    PYTHONPATH=. python3 tests/ends.py DIR CARDS SLOTS    writes weights and programs of real size, for timing

With --packed, requests share slots. --fewer tries a model that lacks the last tokens, --parts logits for less than a slot, and --exact a program that lists G = 0 alone, up to the temperature 256.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

import numpy as np

from functions.ends import gumbel, layout, model, rules
from functions.ends.model import call
from plan.check import check
from plan.function import Function, axes

TOY = {
    "slots": 8,
    "rows": 64,
    "length": 32,
    "unit": 13,
    "width": 21,
    "vocabulary": 1248,
    "lines": 1280,
    "at_once": 4,
    "stops": range(0, 1248, 2),
}
if "--fewer" in sys.argv:
    TOY |= {"vocabulary": 2528, "lines": 2560, "used": 1801}
REAL = {"rows": 1024, "length": 10240, "unit": 14, "width": 24, "vocabulary": rules.VOCABULARY, "lines": rules.LINES}


def function(F, slots, rows, length, packed=False, **sizes):
    slot, span, pos, feature = axes(slot=slots, span=rows // 32, pos=32, feature=length)
    T = F.card, slot, span, pos
    ends = rules.Ends(F, T, feature, embedding_digits=1, head_digits=1, layout=packed and layout.Layout(F, T), **sizes)
    X = ends.embed()
    F.fetch(ends.head)
    ends.judge(X)
    return F


def write_weights(folder, lines, length, vocabulary, used=None, **_):
    for seed, name in enumerate(("embedding", "head")):
        w = np.random.default_rng(seed).integers(-64, 64, (lines, length), np.int8)
        w[used or vocabulary :] = 0
        os.makedirs(f"{folder}/{name}", exist_ok=True)
        w.tofile(f"{folder}/{name}/lines")
        yield w[:vocabulary]


def toy_requests(count, embedding, head, rows=TOY["rows"]):
    """Replies as the model would write them, but every third has one wrong token and every fifth many."""
    draw, table = np.random.default_rng(1), np.array(gumbel.table())
    for i in range(count):
        x = draw.integers(len(head), size=3 + i % 7).tolist()
        request = {"prompt": x[:], "seed": draw.bytes(32).hex(), "temperature": [256, 0, 320, 100][i % 4]}
        while len(x) < min([40, 129, 64, 32, 33, 65, 96, 21, 128, 50, 12][i % 11], rows + 1):
            noisy = (head @ embedding[x[-1]].astype(int) >> TOY["unit"] - gumbel.UNIT) + model.noise_at(
                request, len(x) - 1, len(head), table
            )
            wrong = i % 3 == 2 and len(x) == 20 or i % 5 == 4
            x.append(int(noisy.argmin() if wrong else noisy.argmax()))
        yield request | {"reply": x[len(request["prompt"]) :], "stops": x[-1:] * (x[-1] in TOY["stops"])}


def prove(folder, program):
    subprocess.run(
        [
            "tests/commit.py" if program == "setup" else "cpu/prove",
            f"{folder}/{program}",
            f"{folder}/proof",
            "--test-keys",
            "--keep",
            folder,
            "--weights",
            folder,
            "--replay",
            folder,
            "--model",
            __file__,
            "--requests",
            f"{folder}/requests",
            "--receipts",
            f"{folder}/receipts",
            "--layout",
            f"{folder}/layout",
        ],
        check=True,
    )


def accepted(folder):
    return not subprocess.call(
        [
            "verifier/target/release/verifier",
            "--toy",
            f"{folder}/program",
            f"{folder}/proof",
            "--keep",
            folder,
            "--receipts",
            f"{folder}/receipts",
            "--layout",
            f"{folder}/layout",
        ]
    )


def refused_once_changed(folder):
    """A byte of the proof, and then each part of the first receipt."""
    proof, receipts = Path(folder, "proof"), Path(folder, "receipts")
    whole, (first, *others) = proof.read_bytes(), receipts.read_text().splitlines(True)
    proof.write_bytes(whole[:99] + bytes([whole[99] ^ 1]) + whole[100:])
    assert not accepted(folder), "false accept"
    proof.write_bytes(whole)
    r = json.loads(first)
    for change in (
        {"prompt": [r["prompt"][0] ^ 1, *r["prompt"][1:]]},
        {"reply": r["reply"][:-1]},
        {"seed": "0" * 64},
        {"temperature": 255},
        {"score": [r["score"][0] + 1, *r["score"][1:]]},
    ):
        receipts.write_text("".join([json.dumps(r | change) + "\n", *others]))
        assert not accepted(folder), ("false accept", change)
    receipts.write_text("".join([first, *others]))


def only_listed(folder):
    """Leaves the receipts that are listed. Each of the others gets a no."""
    lines = (receipts := Path(folder, "receipts")).read_text().splitlines(True)
    listed = [x for x in lines if (r := json.loads(x))["score"][0] == 0 and r["temperature"] <= 256]
    others = [x for x in lines if x not in listed]
    assert listed and {json.loads(x)["score"][0] > 0 for x in others} == {True, False}
    for x in others:
        receipts.write_text(x)
        assert not accepted(folder), ("false accept", x)
    receipts.write_text("".join(listed))


def main(packed, folder, cards, slots=None):
    sizes = REAL | {"slots": slots} if slots else TOY | ({"slots": 4, "rows": 128, "at_once": 2} if packed else {})
    rules.LOGIT_ROWS = rules.LOGIT_ROWS if slots else 32 if "--parts" in sys.argv else 128
    F = function(Function("ends", cards, toy=not slots, **({"listed": (sum(1 << i for i in range(0, 42, 7)), 256)} if "--exact" in sys.argv else {})), packed=packed, **sizes)
    weights = list(write_weights(folder, **sizes))
    F.finish(f"{folder}/program", setup=f"{folder}/setup")
    if slots:
        return print(F.report())
    requests = list(toy_requests(cards * TOY["slots"], *weights, sizes["rows"]))
    if packed:
        requests = layout.batch(requests, cards * sizes["slots"], sizes["rows"] // 32)
    with open(f"{folder}/requests", "w") as file:
        print(*map(json.dumps, requests), sep="\n", file=file)
    print(F.report().splitlines()[-1])
    assert packed or check(
        function(Function("ends", cards, plan=False), **sizes), call, folder, {"request_lines": requests}
    )
    prove(folder, "setup")
    prove(folder, "program")
    "--exact" in sys.argv and only_listed(folder)
    refused_once_changed(folder)
    assert accepted(folder)


if __name__ == "__main__":
    words = [word for word in sys.argv[1:] if not word.startswith("--")]
    main("--packed" in sys.argv, words[0], *map(int, words[1:]))
