# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's part of record.py. It has one form: "thin": true, "rooms", and if wanted "safeguard" and "fixes" (rotary, strict and pins alone).
"rooms" lists lengths of LENGTHS, or [length, the sizes of its tape]. All their programs share weights and safeguard (plan/common.py).
Only tests take other lengths, or one "length" in place of rooms, with "for_tests": true."""

import json
import sys

KEYS = "length safeguard for_tests thin rooms fixes shape listed work chosen"
TYPES = dict(length=int, thin=bool, for_tests=bool, long=bool)
LENGTHS = [2**14, 2**15, 2**16, 2**17]  # the longest requests
WINDOW, FAR_CHUNKS = 2**10, 16  # chunks in the longest request
TAPES = (
    ("14 8 28 72 15", "14 8 28 72 17"),
    ("14 6 58 44 16", "14 5 60 56 18"),
)  # the sizes to try first in a room and for its total program, with the compiler of verifier/ and with Lean's


def sees_far(layer, c={}):
    return layer in c["sees"] if "sees" in c else layer % 4 == 3


def rooms(model):
    """By name, each room's record and the sizes of its tape. A room is a length, [length, tape] or [name, length, tape]; a length alone names it. A total program is a room of its own, whose tape is fitted if the room's is."""
    usual, larger = TAPES[bool(model.get("moves"))]
    listed = [
        [*x, usual][:3] if isinstance(x[0], str) else [x[0], *x, usual][:3]
        for x in ([x] if isinstance(x, int) else x for x in model.get("rooms", ()))
    ]
    from record import of_room

    return {
        f"{name}{kind}": (model | {"length": n, "room": str(name)} | of_room(model, name), (tape and larger if kind else tape) if model.get("thin") else "")
        for kind in ("", "-total")
        for name, n, tape in listed
    }


def check(model):
    if model.get("fixes", {}).keys() - {"rotary", "strict", "pins"}:
        sys.exit("Long requests in bf16 take the fixes rotary, strict and pins alone.")
    for room in [x for x, _ in rooms(model).values()] or [model] if model.get("for_tests") is not True else ():
        one_form(room)


def one_form(model):
    if model.get("thin") and not model.get("rooms"):
        sys.exit('Long requests in bf16 take "thin" only with "rooms".')
    if model.get("length") not in LENGTHS:
        sys.exit(
            'Long requests in bf16 need a "length" of 16384, 32768, 65536 or 131072 tokens. Shorter requests fit too, and longer ones can\'t be proved.'
        )
    guard = model.get("safeguard") or {}
    if guard.keys() & {"classifier", "judge"} or max([guard.get("window", 1), *guard.get("windows", ())]) > WINDOW:
        sys.exit(f"Long requests in bf16 take no classifier and judge nothing, and a probe's window has at most {WINDOW:,} tokens.")


def planner(model, program, out, toy, work={}):
    """As in record.py. The program "total" refuses no row."""
    words = [
        f"{key}={json.dumps(model[key])}"
        for key in KEYS.split()
        if key not in ("for_tests", "rooms", "fixes", "listed", "work", "chosen") and model.get(key, False) is not False
    ]
    engine = dict(moves="plans" if model.get("plans") else True, laid=True) if model.get("moves") else {}
    engine |= {key: model[key] for key in ("fixes", "listed") if model.get(key)} | work
    words += [f"engine={json.dumps(engine)}"] * bool(engine) + ["toy=true"] * toy
    if program == "ranges":
        return [
            "functions.far.once",
            out / "ranges.jsonl",
            f"length={128 if toy else LENGTHS[0]}",  # It is one program for all lengths.
            *(word for word in words if word.startswith(("engine", "toy", "shape"))),
        ]
    if program == "total":
        words = [word for word in words if word != "thin=true" or model.get("rooms")] + ["total=true"]
    return ["functions.far.rules", out / "proof.jsonl", out / "setup.jsonl", *words, "25MB"]
