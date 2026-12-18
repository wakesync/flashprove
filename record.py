# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The record of spec and protocol parameters, from which kit.py plans every program. It names a function, with any of its KEYS below; all else are the planner's defaults.

    {"function": "exact", "packed": true}

For function menu the frame is a class or names its file, and "settings" a folder of functions/menu/fill.py, which only join reads, but in toys.
With "rooms": a list of [name, slots, positions] (in a class: the tokens of a request, which may take several slots), each gets a batch's program and a length key, and all share weights and safeguard (plan/common.py).
A fourth entry gives the sizes of its circuit, and a fifth its own "packed" or "rows".
With "moves": true programs get the kernel's schedule (plan/moves), and with "plans": true also the honest prover's plans.
"turns" is the longest text that the weights' commitment serves: 8,192, or in a toy its longest key's. "group" says how integers lay their weights (functions/ints/small.py).
With "long": true short programs in bf16 share the commitment of long ones. "listed" has the header's two numbers, if they aren't the usual ones (spec/ENDS.md, section 3).
"work" is the work ahead of a batch's queries, in bits, if it isn't the usual.
"chosen" has by program (proof or a key's name, and ranges) what the parameters set: circuit, byte_price and matrices. "shape" has the sizes in bf16, and "dealt" says that a class's requests take several slots.
statement/derive.py derives it from the texts, which it then has as "specs". Only a toy's is written by hand.
"""

import hashlib
import json
import re
import sys
from pathlib import Path

from own import loads
from plan import usual
from plan.extra import extra

KEYS = {
    "exact": "slots positions turns tight packed nested safeguard moves plans fixes rooms shape listed work chosen",
    "hybrid": "slots positions turns tight packed safeguard moves plans fixes rooms shape listed work chosen",
    "menu": "frame settings cards slots positions packed safeguard moves plans rooms listed work chosen dealt",
    "ints": "settings cards slots positions turns packed nested spread group rows safeguard moves plans rooms listed work chosen",
}
TYPES = dict(
    function=str,
    settings=str,
    frame=str,
    cards=int,
    slots=int,
    positions=int,
    packed=bool,
    nested=bool,
    spread=bool,
    group=int,
    listed=list,
    work=int,
    rows=int,
    turns=int,
    tight=int,
    safeguard=dict,
    moves=bool,
    plans=bool,
    fixes=dict,
    rooms=list,
    shape=dict,
    chosen=dict,
    dealt=bool,
)
SHAPE = dict.fromkeys("layers width heads sources neurons experts pool chosen latent picked shared scan_heads groups".split(), int)
SHAPE |= dict(ends=dict, alone=list, kinds=list, sees=list, late=dict)
SAFEGUARD = dict(
    pools=list,
    window=int,
    question=int,
    clear=int,
    patterns=int,
    reads=list,
    thresholds=list,
    counts=list,
    windows=list,
    comparisons=list,
    bias=list,
    first_token=int,
    expressions=list,
    joined=list,
    token_bytes=str,
    logits=list,
    classifier=int,
    behind=int,
    policy=list,
    names=list,
    shown=list,
    judge=int,
    unasked=bool,
)
FIXES = dict(rotary=list, plain=bool, query_factor=list, strict=list, pins=dict)  # statement/FIXES.md
FLOATS = "exact", "hybrid"
OWN = "packed", "rows"  # of a room
CLASS = "../class"  # So a plan's record names the file of its class.
STACKS = {"weights": ("ranges", "link"), "safeguard": ("guard", "guard-link")}  # their one-time programs and links
if far := extra("functions.far.record"):
    KEYS["far"], TYPES = far.KEYS, TYPES | far.TYPES
    KEYS["exact"] += " long"

APART = {"weights": ("twin", "root")}  # the batch that compares a stack with its rows alone, and these


def circuits(model):
    """The sizes of tapes that the parameters set, by program."""
    return {name: " ".join(map(str, x["circuit"])) for name, x in model.get("chosen", {}).items() if "circuit" in x}


def read_model(path, toy=False):
    if path.is_dir():
        from statement import derive, keys, specified

        try:
            s, par = specified.given(*map(path.joinpath, keys.names(path)))
            derive.is_toy(par) == toy or sys.exit("NO: the parameters are a toy's (--toy) or aren't")
            return derive.recorded(s, par, path)
        except keys.FAULTS as why:
            sys.exit(f"NO: {specified.spec.said(why)}")
    model = loads(path.read_text())
    if not (toy or model.get("frame", CLASS) == CLASS):
        sys.exit("only a toy names the file of its class")
    return checked(model, path)


def checked(model, path):
    if (function := model.get("function")) not in list(KEYS):
        sys.exit(f"the function must be one of {list(KEYS)}")
    if function == "far":
        far.check(model)
    if (model.get("spread") or model.get("rooms")) and "judge" in (model.get("safeguard") or {}):
        sys.exit("A judge has one key, and not for long requests.")
    types = {key: TYPES[key] for key in ("function", *KEYS[function].split())}
    for record, known in (model, types), (model.get("safeguard") or {}, SAFEGUARD), (model.get("fixes", {}), FIXES), (model.get("shape", {}), SHAPE):
        for key, value in record.items():
            if type(value) is not known.get(key) and (key, value) not in (("safeguard", None), ("late", None)) and (key, type(value)) not in (("frame", dict), ("settings", dict)):
                sys.exit(f"the model cannot have {key!r}: {value!r}")
    for own in (own for room in model.get("rooms", ()) if function != "far" for own in room[4:]):
        if type(own) is not dict or any(key not in {*OWN} & types.keys() or type(x) is not TYPES[key] for key, x in own.items()):
            sys.exit(f"a length key cannot have {own!r}")
    if model.get("long") and (model.get("fixes", {}).keys() - {"rotary", "strict", "pins"} or "judge" in (model.get("safeguard") or {})):
        sys.exit('With "long", fixes take rotary, strict and pins alone, and the model judges nothing.')
    if "listed" in model and ([*map(type, model["listed"])] != [int, int] or "judge" in (model.get("safeguard") or {})):
        sys.exit('"listed" has two numbers, and isn\'t for a judge.')
    if model.get("work", 1) not in range(1, 29):
        sys.exit("work is from 1 to 28")
    if (turns := model.get("turns", 32)) < 1 or turns % 32:
        sys.exit("turns must be a positive multiple of 32")
    if function == "menu" and "frame" not in model:
        sys.exit("the record must name its class as the frame")
    if not all(
        re.fullmatch(r"(?!(\d\d?|own|other|far|record|samples|words|tape\d*|tapes|format|index|ranges|guard|model|prove|constraints|par|spec)$|found|judge-)\w[\w-]*", str(name), re.A)
        for name in rooms(model)
    ):
        sys.exit("a length key's name has letters, digits and - alone, and isn't that of another folder of the prover key")
    if any(re.search("judge-|-total$", str(x[0])) for x in model.get("rooms", ()) if type(x) is list) or {
        str(x[0]) for x in (model.get("safeguard") or {}).get("names", ())
    } & {"rooms", "program", "total", "keep"}:
        sys.exit("a name of a length key or a detector is one that verifier keys use otherwise")
    if model.get("frame") == CLASS:
        model = model | {"frame": str(path.resolve().parent.with_name("class"))}
    own = model.get("settings", ".")
    return {"safeguard": {}} | model | {"settings": own if type(own) is dict else path.parent / own, "folder": path.parent}


def usual_work(model, toy):
    return 4 if toy else 24 if model["function"] == "far" else 23


def planner(model, program, out, toy):
    """The command that writes a batch's program ("proof") or the weights' one-time program ("ranges")."""
    work = {} if program == "ranges" else {"query_work": model.get("work") or usual_work(model, toy)}
    work |= usual.chosen(model.get("chosen", {}).get(program, {}), model)
    if "specs" in model:
        from statement.keys import states

        work["states"] = states(model["specs"], None if program == "ranges" else model.get("room", None if "rooms" in model else ""))
    if model["function"] == "far":
        return far.planner(model, program, out, toy, work)
    moves, plans = model.get("moves", False), model.get("plans", False)
    if model["function"] in ("ints", *FLOATS) and not model.get("spread"):
        lengths = [room[2] for room in model.get("rooms", ())]
        if len({*lengths}) > 1 and (toy or min(lengths) < 1024):
            model = {"turns": max(lengths) if toy else 8192} | model
        if model.get("long") and program == "ranges":
            n = model.get("turns") or model.get("positions") or max(lengths, default=0)
            words = far.planner(model, program, out, toy, work)
            return words + [f"toy_positions={n}", f"length={2 * n}"] * (toy and n != 64)
    price = (usual.by_length(model) if program == "proof" and not toy else {}) | work
    price |= {"rarer": 3} if program == "proof" and (model.get("safeguard") or {}).get("judge") else {}
    engine = json.dumps(
        {"moves": moves and ("plans" if plans else True), "laid": moves}
        | {key: model[key] for key in ("fixes", "follows", "listed") if key in model}
        | price
    )
    function, ranges = model["function"], program == "ranges"
    given = [
        key
        for key in KEYS[function].split()
        if TYPES[key] is not str
        and key in model.keys() - {"moves", "plans", "fixes", "rooms", "listed", "work", "chosen", "dealt"}
        and model[key] is not False
    ]
    words = [f"{key}={json.dumps(model[key])}" for key in given]
    flags = ["--" + word.removesuffix("=true") for word in words] + ["--toy"] * toy
    words += [f"engine={engine}"] * bool(moves or price or "fixes" in engine or "listed" in engine) + ["toy=true"] * (
        toy and function in FLOATS
    )
    if function == "menu":
        return [
            f"functions.menu.{'ranges' if ranges else 'rules'}",
            model["frame"],
            model["settings"],
            out,
            "--set",
            json.dumps({key: model[key] for key in given if model[key] != {}} | {"engine": json.loads(engine)}),
            *["--toy"] * toy,
        ]
    if function in FLOATS and ranges:
        least = min(model.get("turns", model.get("positions", 1024)), 1024)  # It is one program for all lengths.
        return [
            f"functions.{function}.once",
            out / "ranges.jsonl",
            f"positions={least}",
            *(word for word in words if word.startswith(("turns", "engine", "toy", "shape"))),
        ]
    if function in FLOATS:
        return [f"functions.{function}.rules", out / "proof.jsonl", out / "setup.jsonl", *words, "25MB"]
    return [
        "functions.ints.small",
        model["settings"],
        out,
        "--set",
        engine,
        *flags,
        *["--ranges"] * ranges,
        *["--listed"] * (not toy),
    ]


def rooms(model):
    """By name, each room's record and the sizes of its circuit, if they are given."""
    if model["function"] == "far":
        return far.rooms(model)
    return {
        name: (model | {"slots": slots, "positions": positions, "room": name} | dict(*more[1:]) | of_room(model, name), next(iter(more), None))
        for name, slots, positions, *more in model.get("rooms", ())
    }


def of_room(model, name):
    return {"chosen": own | {"proof": own[name]}} if name in (own := model.get("chosen", {})) else {}


def chunked(model):
    """Whether a class's record has a room whose requests take several slots."""
    if model.get("function") != "menu" or "dealt" in model:
        return model.get("dealt", False)
    from functions.menu.classes import listed

    lengths = listed(model["frame"]).get("lengths", {})
    named = [lengths.get(str(x.get("positions")), ()) for x in (model, *(x for x, _ in rooms(model).values()))]
    return any("chunks" in x for x in named) or all("chunks" in x for x in lengths.values() or [()])


def digest(*things):
    things = [hashlib.blake2b(x.read_bytes()).hexdigest() if isinstance(x, Path) else x for x in things]
    return hashlib.blake2b(json.dumps(things).encode(), digest_size=32).hexdigest()


def tagged(x):
    """H(x; 9) of spec/MACHINE.md."""
    return hashlib.blake2b(x + (b"\0\x89" if len(x) % 2 else b"\x09")).hexdigest()[:64]


def folder_sum(folder):
    return tagged("".join(f"{path.name} {tagged(path.read_bytes())}\n" for path in sorted(folder.iterdir())).encode())
