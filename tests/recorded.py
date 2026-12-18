# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Toys that kit.py plans from records like those of the listed keys, for tests/rehearse.py.

python3 tests/recorded.py KL NAME ...
"""

import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from functools import partial
from pathlib import Path
from unittest.mock import patch

import row

sys.path.append(str(row.ROOT / "tests/long"))
import exact
import ints
import kit
import record
from functions.ends import once as second
from functions.ints.cells import served
from joined import NAMES, lines
from plan import link
from plan.first_visit import header_of
from run.examples import common

OUT = row.ROOT / "out/recorded"
TEN = dict(function="ints", cards=2, slots=2, positions=64, group=4, turns=64)
ALONE, PAIRED = (row.EXACT | common(x) for x in ("bf16-alone", "bf16"))
GUARDS = dict(quiet={"shown": []}, classifier={"classifier": 7}, stated=row.STATED, judge=row.JUDGE)
TIGHT = dict(ints=dict(room=-1, frugal=True, ahead=1, ring=64), exact=dict(copy_along=64, ring=64))
RECORDS = dict(fastest=TEN, alone=ALONE, paired=PAIRED)
RECORDS["long"] = dict(function="ints", cards=2, slots=1, positions=512, spread=True, group=4)
RECORDS["far"] = common("long-bf16") | dict(for_tests=True, rooms=[[128, None]])
RECORDS["mixed"] = row.TOYS["whole"][0]
BLOCKS = dict(llama="*G", mamba="ME", plain="*E")


def described(name):
    """NAME is a record's, and behind it shared, rooms, tight, a number of layers, a member's kind or a safeguard's. Returns the record, the engine's settings and further words."""
    (base, *more), tight, layers = name.split("-"), {}, 1
    model = RECORDS[base] | dict(safeguard=row.GUARD, settings=OUT / name / "made", moves=True, plans=True)
    for word in more:
        if word == "shared":
            model |= dict(packed=True)
        elif word == "tight":  # as in longer keys
            tight = TIGHT[model["function"]]
            model |= {"tight": 1} if model["function"] == "exact" else {}
        elif word in BLOCKS:  # of the member
            from functions.hybrid.rules import TOY

            model |= {"shape": {key: TOY[key] for key in record.SHAPE.keys() & TOY.keys()} | {"layers": 1}}
        elif word.isdigit():
            layers = word
        elif word == "rooms":
            n = model.pop("positions")
            model |= dict(rooms=[["a", model.pop("slots"), n], ["b", 1, 2 * n]], turns=2 * n)
        else:
            model |= dict(safeguard=row.GUARD | GUARDS[word], slots=2)
    small = row.SMALL | {"slopes": 2**12} if model["function"] == "ints" else dict(weight_rate_bits=1, weight_cosets=1)
    return model, small | tight, [f"toy_layers={layers}"] * (base in ("paired", "far"))


def planner(small, words, model, program, out):
    if model.get("spread") and program != "ranges":
        import whole

        small = small | whole.rooms(1, 2, 128, 12) | dict(keeps=0, away=False)
    small = {key: x for key, x in small.items() if program != "ranges" or key not in ("slopes", "frugal", "copy_along")}
    return [*row.planner(model, program, out, small, True), *words]


def write(name, model, words):
    made, guard, longest = model["settings"], model["safeguard"], model.get("turns", model.get("positions"))
    n, prompt = len(guard.get("pools", "1")), {"classifier", "judge"} & guard.keys()
    if model["function"] == "ints":
        shape = ints.SIZES["small"][0]
        if model.get("spread"):
            import whole

            whole.write(made, shape, 1, 2 * longest - 4, 2, longest, finer=9, keys=128)
        else:
            settings = served(ints.narrow(ints.made_up_settings(shape, 2)), "unsigned", "longer")
            ints.write_weights(made, settings, 4, 25 if prompt or model.get("packed") else 60)
        layers, width, tokens = 2, shape["width"], 1280
    else:
        import far_tokens

        c = {"everywhere": True, "fixes": model["fixes"], "model": {"heads": 2, "sources": 1, "vocabulary": 300}}
        if model["function"] == "hybrid":
            import hybrid
            from functions.hybrid.rules import WIDE, with_kinds

            [blocks] = (BLOCKS[x] for x in name.split("-") if x in BLOCKS)
            c = WIDE | hybrid.TOY | model["shape"] | dict(slots=1, positions=longest, safeguard=row.GUARD, fixes=model["fixes"])
            hybrid.write_weights(c := with_kinds(c) | {"model": dict(vocabulary=300, blocks=blocks)}, made, exact.KINDS["usual"])
        elif name.startswith("alone"):
            exact.write_weights(c := far_tokens.rules.TOY | c | dict(slots=1, positions=longest, safeguard=row.GUARD), made, exact.KINDS["usual"])
        else:
            c = far_tokens.write(made, far_tokens.SMALL | c | dict(layers=int(words[0][-1]), positions=longest or 64, length=2 * (longest or 64)), "usual")
        if model["function"] != "far":
            asked, most = [*map(json.loads, open(made / "requests"))] * 2, 15 if prompt or model.get("packed") else 50
            asked = [x | {"prompt": x["prompt"][:9], "reply": x["reply"][:most], "seed": f"{i:064}"} for i, x in enumerate(asked)]
            (made / "requests").write_text("".join(json.dumps(x) + "\n" for x in asked))
        layers, width, tokens = c["layers"], c["width"], c["ends"]["lines"]
    ints.safeguard.write(
        made,
        ints.random.integers(-99, 99, (layers + 1, n, width)),
        [0] * n,
        [1] * n,
        [3, 1, 4],
        ints.safeguard.made_up(tokens),
        [*range(n), 5, *range(6)] * bool(prompt),
    )
    "classifier" in guard and (made / "prompt").write_text(str([5, *range(6)]))


def again(name, room, kind, work):
    """Plans the kit's program once more, in this process, and asks for the same texts."""
    model, small, words = described(name)
    plan = OUT / name / "plan"
    kept = plan / room / "proof.jsonl" if kind == "proof" else plan / ("0" * (kind != "ranges")) / f"{kind}.jsonl"
    path, setup, tape = work / f"{kind}.jsonl", plan / f"0/{'guard.' * ('guard' in kind)}setup.jsonl", header_of(kept).get("tape")
    sizes = " ".join(map(str, [tape["unit"], *tape["blocks"]])) if tape else ""
    work.mkdir()
    if kind == "guard":
        second.plan(setup, "plans", thin=sizes).write(path)
    elif "link" in kind:
        link.plan(setup, "weights" if kind == "link" else "safeguard", f"{path}.moves", plans=True, thin=True)
    else:
        env, rooms = {"TAPE" if kind == "proof" else "THIN": sizes}, record.rooms(model) if "rooms" in model else {}
        if room or model["function"] == "far":
            model = rooms[room or [*rooms][0]][0]
        env |= {"COMMON": json.dumps({"room": [*rooms].index(room)})} if room else {}
        argv = planner(small, words, model, "total" if "total" in room else kind, work)
        with patch.dict(os.environ, env), patch.object(sys, "argv", [*map(str, argv)]):
            runpy.run_module(argv[0], run_name="__main__", alter_sys=True)
    assert "link" in kind or lines(path) == lines(kept), f"{kept} is another program"
    for text in {*work.glob("*.moves*")} - {*work.glob("*.texts"), *work.glob("*.bound"), *work.glob("*.keyed")}:
        assert text.read_bytes() == kept.with_name(text.name).read_bytes(), f"{text.name} isn't the kit's"


def lay(kl, name, kind, out):
    """Fills the folder for tests/prove.py. NAME may end in /ROOM. Returns the prover's model."""
    kit.settle(Path(kl).resolve())
    name, _, room = name.partition("/")
    model, plan = described(name)[0], OUT / name / "plan"
    room = room or next(iter(record.rooms(model)), "")
    home, batch = plan / "0", plan / room
    for path in *model["settings"].iterdir(), *home.glob("tape*"):
        path.name in ("requests", "layout") or (out / path.name).symlink_to(path)
    (out / "tape").exists() or (out / "tape").symlink_to(batch / "0/tape")
    for old, new in NAMES.items():
        for path in {"proof": batch, "ranges": plan}.get(old, home).glob(f"{old}.jsonl*"):
            path.suffix == ".seal" or (out / path.name.replace(f"{old}.jsonl", new)).symlink_to(path)  # kit.py make lays these
    for x, folder in ("guard", home), ("index", batch):
        (out / f"{x}.setup").symlink_to(folder / f"{x}.setup.jsonl")
    for old, new in ("once", "weights.link"), ("safeguard.once", "safeguard.link"):
        (out / f"{new}.moves.bound").exists() or shutil.copy(out / f"{old}.moves.bound", out / f"{new}.moves.bound")
    more = [*model["settings"].glob("prompt"), *[batch / "proof.jsonl"] * ("judge" in model["safeguard"])]
    words = "batches.py", batch / "proof.jsonl", model["settings"] / "requests", out / "batches", *more
    subprocess.run([sys.executable, *words], check=True)
    shutil.copy(out / "batches/0", out / "requests")
    again(name, room * (kind == "proof"), kind, out / "again.plan")
    os.environ["LABELS"] = str(out / "labels.npy")
    return "tests/long/far_labels.py" if model["function"] == "far" else f"functions/{model['function']}/model.py"


if __name__ == "__main__":
    kit.settle(Path(sys.argv[1]).resolve())
    for name in sys.argv[2:]:
        re.fullmatch(r"[a-z]+(-\w+)*", name) or sys.exit(f"{ascii(name)} is no record's name")
        model, *more = described(name)
        shutil.rmtree(OUT / name, ignore_errors=True)
        model["settings"].mkdir(parents=True)
        write(name, model, more[1])
        kit.plan(model, OUT / name / "plan", partial(lambda *words: planner(*more, *words), model))
