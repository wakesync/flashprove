# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Gives settings a curve in cells for exp (FUNCTION.md), and a finer rotary table. The weights stay, and OUT links to them.

    python3 -m functions.ints.cells WEIGHTS OUT [bent] [unsigned] [longer] [joined [even]]

The curve is in cells.json. A bent one has one more plane, and suits the recipe "twelve".
With unsigned, the norms' excesses have no sign of their own. With longer, as rows of 8,192 keys need, the multiplier that
divides o has more bits, and the curve is that of wider.json, for which k shrinks.
With joined, they also serve requests of several chunks (FUNCTION.md, "Past a chunk"). The recipe "ten" is served with all three.
With even, late queries aren't scaled.
"""

import json
import sys
from pathlib import Path

import own

import numpy as np

from functions.ints import joined
from functions.ints.settings import curve_planes, curve_value, place_cells
from statement.turns import whole_factors

AMPLITUDE = 2048
CODE, wider = (json.loads(Path(__file__).with_name(f"{name}.json").read_text()) for name in ("cells", "wider"))


def exp_cells(octave_bits, bent=False, code=CODE):
    """A unit is half an octave of the converter's scores."""
    cell, code = octave_bits - 1, code | (code["bent"] if bent else {})
    fine, names = code["fine"], lambda field, values, first=0: {f"{field}{first + i}": x for i, x in enumerate(values)}
    gates = [names("gap", [1, 1], cell - 2)] * len(
        fine.get("gates", [])
    )  # whether a unit's two upper planes are both set
    forms = (
        names("gap", fine["within"] + fine["pinned"], cell - 6)
        | names("code", fine["code"])
        | names("gates", fine.get("gates", []))
    )
    return {key: code[key] for key in ("pins", "cells", "lengths", "rule")} | {
        "cell": cell,
        "gates": gates,
        "forms": [names("code", code["coarse"]), {"one": fine["one"], "top0": fine["top"]} | forms],
    }


def least_o(bent):
    """The least scale of o that leaves its multiplier 18 on a flat row of a chunk, once it has three more bits."""
    curve = place_cells(exp_cells(16, bent, CODE if bent else wider), 1)
    coarse, fine = (int(curve_value(form, curve_planes(curve, np.zeros(1, int)))[0]) for form in curve["forms"])
    return 18 * joined.CHUNK // 8 * coarse * fine + 2


def in_cells(settings):
    return "cells" in settings["layers"][0]["exp"]


def with_cells(settings, bent=False, code=CODE):
    settings = json.loads(json.dumps(settings))
    more = max(AMPLITUDE // settings["rotary"]["amplitude"], 1).bit_length() - 1
    alike = len({layer["q"]["shift"] for layer in settings["layers"]}) == 1  # as a frame needs them
    settings["rotary"]["amplitude"] <<= more
    for layer in settings["layers"]:
        for numbers in layer["q"], layer["k"]:
            numbers["shift"] += more * (layer["rotary"] or alike)
            if alike and not layer["rotary"]:
                numbers |= {key: [x << more for x in numbers[key]] for key in numbers.keys() & {"scale", "reach"}}
        layer["exp"] = exp_cells(layer["exp"]["low"] - 4, bent, code)
    return settings


def longer(settings, undo=False):
    for layer in settings["layers"]:
        for numbers, times, shift in (layer["o"], 8, 3), (layer["k"], wider["times"], wider["shift"]):
            numbers["shift"] += -shift if undo else shift
            for key in numbers.keys() & {"scale", "reach"}:
                numbers[key] = [x // times if undo else x * times for x in numbers[key]]
        layer["exp"] = exp_cells(layer["exp"]["cell"] + 1, code=CODE if undo else wider)
    return settings


def is_longer(layer):
    return layer["exp"] == exp_cells(layer["exp"]["cell"] + 1, code=wider)


def falling(live, step):
    """round(2^(live - e step)) while that isn't 0. A step is a / b octaves."""
    (a, b), weights = step, []
    while (bits := (live + 1) * b - len(weights) * a) > 0:
        twice = max(x for x in range(int(2 ** (bits / b)) - 1, int(2 ** (bits / b)) + 2) if x**b <= 1 << bits)
        weights.append(twice + 1 >> 1)
    return weights


def lengthened(settings, chunk=joined.CHUNK, chunks=joined.CHUNKS, live=22, finer=None, keys=None, step=None, even=False):
    """By default o's remainder gets 70 planes in global layers, but its products stay under 2^110. Segments have so many keys, or are chunks.
    Two units are a step of so many octaves, as a fraction."""
    keys = joined.KEYS * (chunk == joined.CHUNK) if keys is None else keys
    step = step or ((1 << wider["shift"], wider["times"]) if is_longer(settings["layers"][0]) else (1, 1))

    def join(layer):
        most = finer or min(48 - layer["o"]["shift"], 7)
        listed = {"weights": falling(live, step)} if step != (1, 1) else {}
        if not keys:
            return {} if layer["rotary"] else {"join": {"live": live, "finer": most} | listed}
        own = 0 if layer["rotary"] else most
        return {"join": {"live": live, "finer": own, "keys": keys} | listed}

    layers = [layer | join(layer) for layer in settings["layers"]]
    warmth = whole_factors(0.1, chunks + 1, joined.WARMTH_BITS)
    return settings | {"layers": layers, "chunk": chunk, "warmth": warmth[:1] * len(warmth) if even else warmth}


def served(settings, *words):
    assert {*words} <= {"bent", "unsigned", "longer", "joined", "even"}
    settings = with_cells(settings, "bent" in words)
    "longer" in words and longer(settings)
    if "unsigned" in words:
        for norm in settings["start"], *(layer[key] for layer in settings["layers"] for key in ("inner", "outer")):
            norm["unsigned"] = 1
    return lengthened(settings, even="even" in words) if "joined" in words else settings


def main(weights, out, *words):
    weights, out = Path(weights), Path(out)
    settings = served(json.loads((weights / "settings.json").read_text()), *words)
    out.mkdir(parents=True)
    (out / "settings.json").write_text(json.dumps(settings))
    for path in weights.iterdir():
        if path.name not in ("settings.json", "keep"):
            (out / path.name).symlink_to(path.resolve())


if __name__ == "__main__":
    main(*sys.argv[1:])
