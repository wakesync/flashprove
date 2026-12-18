# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's scores and bits equal the reference's, under the blocks of tests/reference_constraints.py, on a made-up model in int.

    python3 tests/lean_rules.py KLE [CASE ...]
"""

import json
import sys
from collections import Counter
from pathlib import Path
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import reference_transformer as toy
from functions.ends import safeguard, spelled
from reference import constraints, lean, opening
from reference.__main__ import Served
from reference_constraints import FILE, SPECS, read
from statement import spec
from statement.spec import get, of_kind

LEVELS = "[0, 4, 8, 16, 32, 64, any]", "[0, 1, any]", "[8, 64]", "[1]"
RULE = """s = Scored(unit_bits = 10, clip = 2816, padding = 128, outlier_interval = 1024, end_bound = 512, max_temperature = 320,
    sum_levels = %s, outlier_levels = %s)  reveal = [s, """
START, JUDGED = 5, """z = Piece  n = Zero  j = Judge(model = file(0xMODEL), max_input = 17, prompt_length = 2, question_length = 2, expect = CLEAR, start_token = 6)
    flag = z or not j  reveal = [j, flag, n, z]"""


def model():
    def found(s, opening):
        raise StopIteration(s, opening.folder)

    try:
        with patch.object(toy, "member_of", found):
            toy.main("fine-random")
    except StopIteration as x:
        return x.args


def secrets(g, folder, m, draw):
    J, total = len(of_kind(g, "Probe")) or 1, lambda name, key: sum(get(x, key) for x in of_kind(g, name).values())
    shape = m["vocab"], 2, 64
    steps = draw.integers(64, size=shape) + draw.choice([0, 64, -128, -64], shape, p=[0.7, 0.02, 0.26, 0.02])
    probes, numbers = draw.integers(-32896, 32640, (m["depth"] + 1, J, m["d_model"])), draw.integers(-(10**9), 10**9, (2, J))
    prompt = [START, 1, 4, 1][: total("Classifier", "prompt_length")]
    question = draw.integers(99, size=total("Question", "length") or 1)
    safeguard.write(folder, probes, numbers[0], draw.integers(1, 9, J), question, steps.astype(np.int8), [*numbers[1], *prompt])


def request(served, i, draw):
    """Most tokens of the reply are the model's own choice."""
    seed, T = "f" * 64 if i == 0 else draw.bytes(32).hex(), int(draw.choice([0, 77, 320])) * bool(served.rule)
    text = [served.start, *draw.integers(300, size=(n := int(draw.integers(1, 9)))).tolist()]
    for t in range(n, n + draw.integers(1, 9)):
        noisy = served.run(text).logits([t])[0] + constraints.noise(bytes.fromhex(seed), t, served.model["vocab"], T)
        text.append(int(np.argsort(-noisy, kind="stable")[draw.choice([0, 0, 0, 1, 9, 999][: 1 + i])]))
    return dict(prompt=text[: n + 1], reply=text[n + 1 :], seed=seed, temperature=T)


def main(program, *cases):
    (s, folder), draw, seen = model(), np.random.default_rng(5), Counter()
    m = Served(s, folder).model
    safeguard.write(folder / "judge", np.zeros((m["depth"] + 1, 1, m["d_model"]), int), [0], [1], [8, 9], np.zeros(1, np.int8), [0, 6, 2])
    [(folder / "judge" / x.name).symlink_to(x) for x in folder.iterdir() if x.name[:4] in "head embe laye" and not (folder / "judge" / x.name).exists()]
    judge, s = Served(s, folder / "judge"), s._replace(files=s.files | {spec.digest(s): s})
    for case, block in enumerate([*SPECS, JUDGED.replace("MODEL", spec.digest(s))]):
        if cases and str(case) not in cases:
            continue
        block = f"start_token = {START} " + block.replace("reveal = [", [RULE % LEVELS[:2], RULE % LEVELS[2:], "reveal = ["][case % 3]).replace(", ]", "]")
        own = s._replace(blocks=read(block, "7", 0).blocks, files=s.files | {spelled.digest(FILE): FILE})
        secrets(own.blocks, folder, m, draw)
        opening.mapped.cache_clear()
        served = Served(own, folder)
        asked = [request(served, i, draw) for i in range(8)]
        x = served.block.text(asked[1])
        x = [6, 2, 6, *x[1:], 8, 9] if "Judge" in block else x
        answer = served.run(x).logits([len(x) - 1])[0].argmax()  # It is the expected one.
        served = Served(own := own._replace(blocks=read(block, str(answer), 0).blocks), folder)
        (folder / "asked").write_text("".join(json.dumps(r) + "\n" for r in asked))
        for r, second in zip(asked, lean.says(program, own, served, folder / "asked", judge), strict=True):
            lean.agrees(second, said := served.says(r, judge))
            seen.update(f"{case}{x}{y}" for x, y in said["bits"].items())
            print(case, said["score"], *said["bits"].values(), flush=True)
    print("ok; never seen:", *(x[:-1] + "10"[int(x[-1])] for x in seen if x[:-1] + "10"[int(x[-1])] not in seen))


if __name__ == "__main__":
    main(*sys.argv[1:])
