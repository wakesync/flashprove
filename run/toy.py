# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A toy of a spec: prover and commit keys (OUT/plan), and made-up checkpoints. It hides and proves nothing.

    python3 run/toy.py make OUT [--packed] [--linked] [--length-keys all|128K] --fastest|--hidden|--bf16|--hidden-bf16 [run/further.py's options]
    python3 run/setup.py OUT/maverick OUT/plan SITE --safeguards OUT/guard --cards

make writes OUT/plan, OUT/guard and OUT/maverick, in hidden-bf16 also OUT/nemotron. With --packed requests share slots. For GPUs, --length-keys 128K takes --cards. In fastest and bf16 --unplanned leaves the keys out.
A prompt of 16 tokens fits the toys in integers, and one of 10 that in bf16. --linked is as for run/kit.py. If the variable KL names Lean's programs (run/lean.py), the keys have schedules.
With --full the toy in bf16 fills its shape. The heads are zero, but with --heads, so each model's own choice follows from the seed's noise alone.
"""

import argparse
import json
import os
import shutil
import sys
from functools import partial
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:1] = str(ROOT), str(ROOT / "tests")
import kit
import row
from functions.ends.gumbel import table
from functions.ends.model import choice
from functions.exact.frame import made_up
from own import begun, fresh, sheltered, usage
from run import further, guard
from run.made_up import CONTROLS, TEMPLATE, tokenizer
from run.text import Chat
from run.examples import common, listed
from statement import derive, fitted, spec, specified

SAFEGUARD = {"clear": 0, "question": 28}  # All logits are equal, so token 0 is the answer.
LEAN = row.KL and Path(row.KL).resolve()
SLOTS, POSITIONS, draw = 2, 128, np.random.default_rng(0)
ALONE = {"--fastest": "ten", "--bf16": "exact"}
ALONE["--hidden-bf16"] = "whole"


def checkpoint(folder, converted, size, start, no, config):
    if converted:
        shutil.copytree(converted, folder / "converted")
        "--heads" in sys.argv or (head := folder / "converted/head/lines").write_bytes(bytes(head.stat().st_size))
    tokenizer(size, CONTROLS | {"<|begin|>": start}, no).save(
        str(folder / "tokenizer.json")
    )
    (folder / "chat_template.jinja").write_text(TEMPLATE)
    (folder / "config.json").write_text(json.dumps({"toy": True} | config | {"vocab_size": size, "eos_token_id": 7}))


def applied(model):
    given = json.loads(o.record.read_text()) if o.record else {}
    guard = given.get("safeguard", {}) | ({"classifier": o.classifier} if o.classifier else {})
    return model | given | ({"safeguard": model.get("safeguard", SAFEGUARD) | guard} if guard else {})


def worded(model):
    """The record of the same sizes from texts, which judges take."""
    (s, par), work = listed("toy-served"), model["settings"]
    text, files = fitted.written(work)
    files = {spec.hashed(x): x for x in files.values()}
    [(work / name).write_bytes(x) for name, x in files.items()]
    s, [key] = specified.with_files(spec.read(text), files)._replace(blocks=s.blocks), spec.get(par, "keys")[1]
    key = spec.changed(key, slots=model["cards"] * model["slots"], length=model["positions"])
    par = spec.changed(par, keys=("list", (key,)), batching="shared" if model.get("packed") else "whole")
    try:
        return derive.recorded(*further.worded(s, par, o, work), work) | {"settings": work}
    except specified.FAULTS as why:
        sys.exit(f"NO: {specified.spec.said(why)}")


def alone(out, version):
    (model, more, *_), folder, work = row.TOYS[version], out / "maverick", version == "ten" and out / "work"
    if work:
        checkpoint(folder, row.toy_weights(version, work)[0], 1248, 5, 0, {"model_type": "llama4"})
        lines = np.memmap(folder / "converted/embedding/lines", np.int8).reshape(3, 1280, -1)
        lines[:, 7] = lines[:, 8]  # A clamp would halve the end token's numbers, and flag every text.
    else:
        numbers = lambda name, shape: draw.normal(0, 0.1 if shape[1:] else 1, shape) * (name != "lm_head.weight" or "--heads" in sys.argv)
        made_up(folder, numbers, 2, *(128, 4, 2) if "--full" in sys.argv else (64, 2, 1), 128, 4, 1248)
        if version == "whole":
            from functions.hybrid import experts, frame, scan

            frame.made_up(out / "nemotron", numbers, "MEM*E", 128, 2, 1, 1248, scan.TOY, experts.TOY)
            model = model | {"fixes": common("hidden-bf16")["fixes"] | {"query_factor": []}}
        for start, folder in enumerate(sorted(x.parent for x in out.glob("*/config.json")), 5):
            checkpoint(
                folder,
                None,
                1248,
                start,
                0 if o.record and json.loads(o.record.read_text()).get("long") else 295 + start,
                json.loads((folder / "config.json").read_text()) | {"toy": POSITIONS},
            )
    model = model | {
        "slots": SLOTS,
        "positions": POSITIONS,
        "packed": "--packed" in sys.argv,
        "safeguard": SAFEGUARD | {"question": 12 if o.classifier and not work else 20},
        "settings": work or out,
    }
    model = applied(model)
    if o.rooms:
        n = model["positions"]
        model["rooms"] = [["1k", model.pop("slots"), n], ["2k", 1 + bool(o.classifier), 2 * model.pop("positions")]]
    if o.judges or o.judge:
        model = worded(model)
    model |= dict.fromkeys(["moves", "plans"] * bool(LEAN), True)
    "--unplanned" in sys.argv or kit.plan(
        model,
        fresh(out / "plan", itself=True),
        partial(lambda model, name, out: row.planner(model, name, out, more, True), model),
    )


def in_class(out):
    packed = {"packed": "--packed" in sys.argv or bool(o.rooms)}
    rooms = {"rooms": [["1k", 4, 64], ["2k", 2, 128]]} if o.rooms else {}
    chunk = 256 if (far := o.rooms == "128K") and "--cards" in sys.argv else 128  # The kernels take no less.
    if far:  # Requests of two and of four slots.
        rooms = {"rooms": [["4k", 2, 2 * chunk], ["8k", 2, 4 * chunk]]}
    rooms and os.environ.update(TINY="1", CELLS="1", LONG="0", PLANNERS="4")
    lengths = {"lengths": [x[1:] for x in rooms["rooms"]], "long": chunk, "positions": chunk} if rooms else {}
    row.run(
        *["env", "FAR=2", 'JOIN={"own": 2}'] * far,
        sys.executable,
        *os.environ.get("MENU", "tests/menu.py").split(),
        "made",
        "llama",
        json.dumps({"layers": 2, "slots": 2, "folder": str(out / "work"), "safeguard": SAFEGUARD} | (lengths if far else packed | lengths)),
    )
    checkpoint(
        out / "maverick",
        out / "work/llama/own",
        1248,
        5,
        300,
        {"model_type": "llama4", "num_hidden_layers": 2, "hidden_size": 512},
    )
    "--unplanned" in sys.argv or kit.planned(
        applied({"function": "menu", "frame": str(out / "work"), "settings": out} | packed | rooms),
        fresh(out / "plan", itself=True),
        True,
        LEAN,
    )


def make(out):
    planned(out)
    for setup in out.glob("plan/0/guard.setup.jsonl"):
        guard.asks(json.loads(next(setup.open()))["guards"]) or (out / "guard/question").unlink()
    "--linked" in sys.argv and kit.apart(out / "plan", LEAN)


def planned(out):
    any(begun(out).glob("[!.]*")) or (out / ".scratch").touch()
    os.environ.setdefault("JOB_FOLDER", str(out))  # for the tests that make the toy
    (out / "guard").mkdir(mode=0o700)
    (out / "guard/question").write_text("Code?" if o.classifier else "Code? Yes or No.")
    (o.classifier or o.judges) and (out / "guard/prompt").write_text("Read.")
    for version in ALONE.keys() & sys.argv:
        return alone(out, ALONE[version])
    in_class(out)


def serve(site):
    """As run/write.py, but it writes each reply at once."""
    chat, noise = Chat(site / "text"), np.array(table())
    print(json.dumps({"did": "start", "seats": 8}), flush=True)
    for r in map(json.loads, sys.stdin):
        reply, closed = [], type(r) is str
        while (
            not closed
            and len(reply) < min(r["limit"], chat.most - len(r["prompt"]))
            and not {*reply[-1:]} & {*chat.stops}
        ):
            reply, closed = chat.cut(
                reply + [int(choice(np.zeros(chat.rows), r, len(r["prompt"]) + len(reply) - 1, noise))]
            )
        print(
            json.dumps(
                {"did": r}
                if type(r) is str
                else {"seed": r["seed"], "reply": reply, "stops": chat.stops} | ({"ended": "closed"} if closed else {})
            ),
            flush=True,
        )


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:] or sys.argv[1] == "make" and not {"--hidden", *ALONE} & {*sys.argv}:
        usage(__doc__)
    further.words(parser := argparse.ArgumentParser(allow_abbrev=False))
    parser.add_argument("--rooms")
    o, (task, *words) = parser.parse_known_args()
    further.passed(o)
    if (o.judges or o.judge) and (o.record or o.rooms or "--fastest" not in words):
        usage("Toys with a judge are of fastest, without --record and length keys.")
    {"make": make, "serve": serve}[task](*(sheltered(word).resolve() for word in words if word[0] != "-"))
