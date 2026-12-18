# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The constants in spec/semantics/int_*.json are those of functions/.

    python3 tests/schemes.py [transformer|hybrid|general]    with a name it prints that file
"""

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
from class_numbers import constants
from functions.ints import ranges
from functions.ints.cells import exp_cells, wider
from functions.ints.settings import CODES, curve_planes, place_curve
from statement.fitted import sigmoid

NAMES = dict(TWO="code10x2", THREE="code9x3", FINE="code11x2", FINEST="code11x3")
HYBRID = """AFTER_EXPERTS AFTER_NARROW AFTER_WIDE AVERAGE BC_CONV BC_UNIT BONUS BRAID BUCKET CONV_BIAS CURVE_GRID C_FINER DECAY EMBEDDING FALL_READ FALL_STEP
FEATURES FINER_CONV FINER_GATE FULL GAIN GAIN_OCTAVES GAP GATE GATHERED HEAD_ROOT INPUT INVERSE KEY LATENT LATENT_BOX LOG_STEP MIXED NARROW QUERY RATE RATIO ROUTED
SHARE SHARED SIGMOID SKIP START STATE_SHIFT STREAM SURFACE TOTAL_BITS VALUE WEIGHT WIDE X_CONV Y_CUT codes curves lower segment_weights weights"""
LAYOUT = "total size excess marks pieces codes fine gates slope".split()
FIELDS = "step x bc z wide_out out q k v o router latent routed_out up finer_up down shared_up shared_down".split()  # The text has these.
UNREAD = "address addresses factors k_normed norms peak_room q_normed roots routed serves silu_room".split()


def by_cells(curve):
    """At 0, and then in steps of a 64th of a unit."""
    units = np.array([(code, pins + i) for code, pins, width in curve["cells"] for i in range(width)])
    gap = np.arange(-1, 64 * len(units))
    (code, pins), cut = units[gap.clip(0) >> 6].T, curve["cell"] - 6
    fields = dict(gap=(gap % 64 + 64 * pins) << cut, code=code, top=1 * (gap < 0))
    planes = {"one": 1} | {f"{name}{i}": x >> i & 1 for name, x in fields.items() for i in range(40) if name != "gap" or i >= cut}
    value = lambda form: sum(c * planes[x] for x, c in form.items())
    planes |= {f"gates{i}": value(x) >> 1 for i, x in enumerate(curve["gates"])}
    return np.prod([*map(value, curve["forms"])], 0).tolist()


def by_window(curve, bits):
    low = curve["low"]
    assert all(int(x[3:]) >= low - bits if x[:3] == "low" else x[:4] in ("one", "gate", "abov", "belo") for y in curve["gates"] + curve["forms"] for x in y)
    a = (np.arange(-(2**bits), 2 ** (bits + 1)) << low - bits) - curve["offset"]
    placed = place_curve(curve, int(a[0]), int(a[-1]))
    found = np.prod([np.dot(x, [1 + 0 * a, *curve_planes(placed, a)]) for x in placed["forms"]], 0)
    return dict(bits=bits) | dict(zip(("below", "within", "above"), found.reshape(3, -1).tolist()))


def limits(own):
    norm = lambda at: {key: own[at + x] for key, x in dict(root="length/root", m="scale/m", over="scale/over").items() if at + x in own}
    assert own["reach"] == own["routed_reach"]
    return {key: own[key] for key in ("score", "reach", "logit")} | dict(first=norm("start/outer/"), inner=norm("inner/"), outer=norm("outer/"))


def transformer(c):
    bars = lambda name: [[(np.array(x) @ CODES[name].across).tolist(), n] for x, n in ranges.STRAIGHT[CODES[name]].items()]
    assert c["ints"]["exp_top"] == c["ints"]["exp_most"] == max(exp := by_cells(c["ints"]["layer"]["exp"])) == exp[0]
    return dict(
        codes={NAMES[name]: x | {"bars": bars(name)} for name, x in c["codes"].items()},
        exp16=exp,
        exp18=by_cells(exp_cells(15, code=wider)),
        sigmoid10=by_window(sigmoid("sigmoid10", 31), 11),
        sigmoid11=by_window(c["ints"]["layer"]["router"]["sigmoid"], 12),
        limits=limits(c["ints"]["limits"]),
        word_bits={key: x for key, x in c["word_bits"].items() if key not in UNREAD},
    )


def hybrid(c):
    bare = lambda key, x: {k: y for k, y in x.items() if k not in LAYOUT or (key, k) in (("", "slope"), ("", "fine"))} if type(x) is dict else x
    found = {key: bare("", x := c["super"][key]) if key.isupper() else x for key in HYBRID.split() if (x := c["super"].get(key)) is not None}
    found |= {key: {name: bare(key, x) for name, x in found[key].items()} for key in ("codes", "curves")}
    for key in "DECAY", "WEIGHT", "GAIN":
        del found[key]["held"]
    found["HEAD_ROOT"].pop("bits")
    found["weights"] = {key: x[:3] for key, x in found["weights"].items() if key not in FIELDS}
    return found


def general(c):
    own, layer = c["wide"], c["wide"]["layer"]
    assert layer["halves"][0] == layer["halves"][1] and layer["router"] == c["ints"]["layer"]["router"] and layer["q"] == layer["k"]
    norms = dict(first=own["start"], inner=layer["inner"], outer=layer["outer"])
    return dict(
        exp=dict(shift=layer["exp"]["low"]) | by_window(layer["exp"] | {"offset": 0}, 11),
        norms={name: {key: x[key] for key in ("target", "shift", "top")} for name, x in norms.items()},
        stages=layer["halves"][0]["stages"],
        shifts=dict(qk=layer["q"]["shift"], v=layer["v"]["shift"], h=layer["halves"][0]["shift"], sigmoid=layer["router"]["sigmoid"]["low"]),
        v_top=layer["v"]["top"],
        max_sum=own["sum"],
        exp_top=own["exp_top"],
        exp_most=own["exp_most"],
        limits=limits(own["limits"]),
        **{key: c["numbers"][key] for key in "ONES FINER ROOT_TWO ROOT_BITS LIFT NEAR SHARE_SHIFT".split()},
    )


def text(x):
    return "{\n" + ",\n".join(f"{json.dumps(key)}: {json.dumps(y)}" for key, y in x.items()) + "\n}\n"


listed = [*map(constants, ("far", "rooms", "round"))]
due = dict(HEAD=128, GROUP=128, GATE_SCALES=96, CARRY_BITS=24, CARRY_SHIFT=32, REACH=[2**19, 2**10, 2**26], SLACK=16, TURN=46, SPAN=31, LEAST=9, ANGLES=2)
assert all(c["numbers"].items() >= due.items() for c in listed) and (listed[0]["join"]["warmest"], listed[0]["join"]["scan"]) == (2764, 4)
for read, (first, *others) in (transformer, listed), (hybrid, listed), (general, listed[1:]):
    path, own = ROOT / f"spec/semantics/int_{read.__name__}.json", read(first)
    assert all(own.items() >= read(c).items() for c in others)
    if sys.argv[1:]:
        sys.argv[1] == read.__name__ and print(text(own), end="")
    else:
        assert path.read_text() == text(own), path
sys.argv[1:] or print("ok")
