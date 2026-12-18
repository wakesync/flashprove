# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Nested chats on a made-up integer model. Each turn must get the logits, score and verdict that it gets alone,
and a client who holds only the last turn's receipt must refuse another history.

    PYTHONPATH=.:tests [SET=JSON] python3 tests/chats.py DIR
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

import ints as toy
from batches import Batches
from functions.ends import layout, patterns, safeguard
from functions.ends.model import by_row, judged, placed
from functions.ints import model
from functions.ints.rules import Llama
from safeguard import SOUGHT
from plan import thin

QUESTION = [3, 1, 4, 1, 5]
GUARD = {"pools": ["any", "last", "mean", "question"], "window": 35, "question": len(QUESTION), "clear": 9}
# The lengths of each chat's messages
CHATS = (
    [9, 51, 4, 10, 1, 30],
    [40, 56, 1, 31],
    [20, 7],
    [3, 4, 5, 60, 9, 9],
    [64, 32, 32, 12],
    [30, 61, 2, 3, 1, 1],
    [50, 9],
)


def call(name, args, bufs, config):
    model.call(name, args, bufs, config)
    if name == "ends_noise":
        with open(os.environ["SEEN"], "a") as file:
            for card, slot, rows, r in placed(args, config, len(bufs["rows"])):
                own = by_row(args, bufs["rows"])[:, card, slot, rows][:, judged(r)[0] :][
                    :, : len(r["reply"] + QUESTION) + 1
                ]
                print(json.dumps([r["seed"], own.tolist()]), file=file)


def made_up_chats():
    for chat, lengths in enumerate(CHATS):
        x, ends = [5, *toy.random.integers(1248, size=sum(lengths)).tolist()], np.cumsum(lengths)
        x[27:32] = QUESTION
        for P, n in zip(ends[::2], ends[1::2]):
            yield {
                "prompt": x[:P],
                "reply": x[P:n],
                "seed": toy.random.bytes(32).hex(),
                "temperature": 256,
                "chat": chat,
            }


def plan(out, settings, requests, nested):
    out.mkdir(exist_ok=True)
    F = Llama(
        settings,
        2,
        3,
        256,
        rows=384,
        nested=nested,
        safeguard=GUARD,
        toy=True,
        widest_rider=264,
        **json.loads(os.environ.get("SET", "{}")),
    ).F
    F.finish(out / "program", setup=out / "setup")
    print(F.report().splitlines()[-1], flush=True)
    batch, left = Batches(out / "program").take(layout.nest(requests, 8 * nested, len(QUESTION)))
    assert not left and all(r.get("shared", 0) == nested for r in batch[1:3])
    (out / "requests").write_text("".join(json.dumps(r) + "\n" for r in batch))
    return batch


def run(out, settings, requests, nested):
    """What each request got, by its seed."""
    batch = plan(out, settings, requests, nested)
    options = [
        out / "proof",
        "--keep",
        out,
        "--test-keys",
        "--weights",
        out.parent,
        "--replay",
        out,
        "--model",
        __file__,
    ]
    options += [word for kind in ("requests", "receipts", "openings", "layout") for word in (f"--{kind}", out / kind)]
    verify = [
        "verifier/target/release/verifier",
        "--toy",
        out / "program",
        out / "proof",
        "--keep",
        out,
        "--openings",
        out / "openings",
        "--layout",
        out / "layout",
        "--receipts",
    ]
    if thin.compile_all(out / "program", [out.parent], [out / "setup"]):
        verify[:3] = "verifier/target/release/verifier", "--toy", out / "program.thin"
    subprocess.run(["tests/commit.py", out / "setup", *options], check=True)
    (out / "seen").write_text("")
    subprocess.run(["cpu/prove", out / "program", *options], env=os.environ | {"SEEN": str(out / "seen")}, check=True)
    third = next(r for r in map(json.loads, open(out / "receipts")) if r["seed"] == batch[2]["seed"])
    for other in 0, 1:
        (out / "third").write_text(
            json.dumps(third | {"prompt": [*third["prompt"][:9], third["prompt"][9] ^ other, *third["prompt"][10:]]})
            + "\n"
        )
        assert subprocess.call([*verify, out / "third"]) == other
    verdicts = re.findall(r": bits (\d+)", subprocess.check_output([*verify, out / "receipts"], text=True))
    seen, receipts = ([*map(json.loads, open(out / name))] for name in ("seen", "receipts"))
    return {r["seed"]: (dict(seen)[r["seed"]], r["score"], verdicts[r["number"]]) for r in receipts}


def write_model(out):
    settings = toy.made_up_settings(toy.SIZES["small"][0], 2)
    toy.write_weights(out, settings, 1, 32)
    probes = toy.random.integers(-99, 99, (3, 4, settings["shape"]["width"]))
    safeguard.write(out, probes, [0] * 4, [40, 1, 0, 1], QUESTION, patterns.made_up(1280, SOUGHT))
    return settings


if __name__ == "__main__":
    settings, requests = write_model(out := Path(sys.argv[1])), [*made_up_chats()]
    nested, alone = (run(out / name, settings, requests, name == "nested") for name in ("nested", "alone"))
    assert nested == alone and len(alone) == len(requests)
    print(f"All {len(alone)} turns get what they get alone.")
