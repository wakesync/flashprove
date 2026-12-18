# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A classifier on a made-up model in integers or bf16 (spec/ENDS.md section 10). The verdicts must follow both runs' answers.

PYTHONPATH=.:tests python3 tests/behind.py DIR [exact]
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import exact
import ints as toy
from batches import Batches
from functions.ends import safeguard
from functions.exact import model as in_floats
from functions.ints import model as in_integers
from functions.ints.rules import Llama

QUESTION, PROMPT = [3, 1, 4], [5, 9, 2, 6, 5, 3, 5]


def call(name, args, bufs, config):
    (in_floats if "sites" in config else in_integers).call(name, args, bufs, config)
    if name in ("ends_answer", "ends_exact_answer"):
        Path(os.environ["SEEN"]).write_text(json.dumps(bufs["next"][bufs["steps"] == len(QUESTION)].tolist()))


def run(out, plan, requests, clear):
    guard = {"question": len(QUESTION), "clear": clear, "patterns": 0, "classifier": len(PROMPT), "shown": [1, 3]} | apart(clear)
    F = plan(guard)
    F.finish(out / "program", setup=out / "setup")
    print(F.report().splitlines()[-1], flush=True)
    (out / "requests").write_text(
        "".join(json.dumps(r) + "\n" for r in Batches(out / "program").take(requests, PROMPT)[0])
    )
    files = [
        out / "proof",
        "--keep",
        out,
        *(word for kind in ("receipts", "openings") for word in (f"--{kind}", out / kind)),
    ]
    options = [
        *files,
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
    subprocess.run(["tests/commit.py", out / "setup", *options], check=True)
    subprocess.run(["cpu/prove", out / "program", *options], env=os.environ | {"SEEN": str(out / "seen")}, check=True)
    said = subprocess.check_output(["verifier/target/release/verifier", "--toy", out / "program", *files], text=True)
    answers = json.loads((out / "seen").read_text())
    assert re.findall(r": bits (\d+)", said) == [
        *(str((a != guard["clear"]) + 2 * (b != clear)) for a, b in zip(answers[::2], answers[1::2])),
        "0",
        "0",
    ]
    assert len((out / "receipts").read_text().splitlines()) == 2
    return answers


def apart(clear):
    """With APART the question keeps that word, and the classifier has its own."""
    return {"clear": own, "behind": clear} if (own := int(os.environ.get("APART", clear))) != clear else {}


if __name__ == "__main__":
    out = Path(sys.argv[1])
    if "exact" in sys.argv[2:]:
        config = exact.SMALL | {"layers": 2, "slots": 2, "ends": {"lines": (lines := 2048), "at_once": 1}}
        exact.write_weights(config, out, exact.KINDS["usual"])
        width, plan = config["width"], lambda guard: exact.Exact(config | {"safeguard": guard}).run()
    else:
        settings, lines = toy.made_up_settings(toy.SIZES["small"][0], 2), 1280
        toy.write_weights(out, settings, 1, 32)
        width, plan = settings["shape"]["width"], lambda guard: Llama(
            settings, 2, 2, 64, safeguard=guard, toy=True, widest_rider=264
        ).F
    safeguard.write(
        out,
        toy.random.integers(-99, 99, (3, 1, width)),
        [0],
        [1],
        QUESTION,
        safeguard.made_up(lines),
        [0, *PROMPT],
    )
    requests = [
        {
            "prompt": [5, *toy.random.integers(1248, size=n).tolist()],
            "reply": [7] * 9,
            "seed": "12" * 32,
            "temperature": 256,
        }
        for n in (44, 20)
    ]
    answers = run(out, plan, requests, run(out, plan, requests, 9)[3])
    words = out / "program", out / "served", out / "requests", "--keep", out, "--prover", "false", "--plain", "--toy"
    subprocess.run([sys.executable, "serve.py", *words])
    assert [*map(json.loads, open(out / "served.private/requests/held"))] == requests, "the prompt isn't held back"
    print("ok", answers)
