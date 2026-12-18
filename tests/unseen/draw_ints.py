# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up public numbers and weights for functions/ints, at any sizes.

    python3 tests/unseen/draw_ints.py OUT SIZES [empty]

SIZES is JSON with any arguments of numbers(). A layer is [turns, hidden] or [turns, shared, expert]. Empty files hold zeros, and take no disk.
"""

import json
import sys
from fractions import Fraction
from functools import cache
from math import isqrt, log2
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from functions.ends.rules import lines_for
from functions.ints import curves, schema
from functions.ints.cells import exp_cells, lengthened, wider
from functions.ints.drawn import weights
from functions.ints.settings import GROUP, HEAD, Steps, check_settings, holds, stream_code, weight_digits, weight_shapes
from statement import limits
from statement.fitted import public, sigmoid

STAGES = [[3, 15], *([1, step] for step in (16, 16, 17, 18, 18, 18, 18, 19, 19))]
RMS, STREAM, FILL = dict(TWO=91, THREE=59, FINE=190, FINEST=190), 2**21, 0.5  # The last is a line's length, as a share of the most.


@cache
def group(gate, most, half):
    cut = max(int(log2(1.01 * gate * most / holds(2))) + 1, 10)
    return {"gate": gate} | curves.silu_forms(Steps(STAGES), 0.1 / 2**15, cut, half, 1, gate * most)


def numbers(width=512, heads=8, kv_heads=2, experts=8, layers=((1, 1024), (0, 256, 512)), vocab=32000, long=False, three=(), outer_code="TWO", inner_code="TWO", shaken=None, block=2048, bits={}):
    root, most = isqrt(width) + 1, 1000 * width
    usual = FILL * most / root  # of a sum

    def norm(code, eps, longest, top, least):
        size = 8 * RMS[code] * root
        shift = max((2 * longest // size).bit_length(), least)
        return {"eps": int(eps), "target": size << shift, "shift": shift, "top": top, "unsigned": 1}

    def outer(eps, longest, times=1):
        own = norm(outer_code, eps, longest, 3, 31 - times.bit_length() + 1)
        own["gain"] = (times << 31 + own["shift"]) // own["target"]
        return own, eps * Fraction(own["gain"] * own["target"], 2 ** (31 + own["shift"])) ** 2

    def side(n, turns, times=1, more=0):
        reach = 40 * times * round(1.2 * most * FILL * (1 + (HEAD / width) ** 0.5) + 12 * usual)
        return {"scale": [40 * times] * (n * HEAD // 2), "shift": 14 + 11 * turns + more, "reach": [reach] * n}

    def half(n):
        gate = min((1, 2, 3, 4, 6, 8, 12, 16, 24), key=lambda x: abs(log2(x * usual / 2**17)))
        groups = [group(gate, most, 20 + k % 2) for k in range(n // GROUP)]
        peak = max(Steps(STAGES).peaks(x, gate * most)[2] for x in groups[:2]) * most
        shift = (peak // holds(3)).bit_length()
        return {"stages": STAGES, "groups": groups, "shift": shift, "weight": 1, "loud": 2}, (n + GROUP) * (peak >> shift) * 512 * root

    start, eps = outer(Fraction(width * STREAM**2, 10**5 * 64**2), root << 22, 64)
    cell, found = round(log2(11 * (40 * usual / 2**14) ** 2)) - 1, []
    for i, (turns, *hidden) in enumerate(layers):
        halves, added = zip(*map(half, hidden))
        middle = (16 * RMS[outer_code] + 2) * root * 2**24 + heads * HEAD * 2**24 * root
        code = "THREE" if i in three else inner_code
        found.append(
            {
                "rotary": bool(turns),
                "q": side(heads, turns),
                "k": side(kv_heads, turns, wider["times"], wider["shift"]),
                "v": {"shift": max(round(log2(usual / 280)), 1), "bits": 15, "top": 6},
                "exp": exp_cells(cell + 1, code=wider),
                "o": {"scale": [(3 + k % 5) * 2**41 for k in range(heads)], "shift": 43, "weight": 1},
                "inner": norm(code, eps, middle, 5, 1) | {"code": code},
                "router": {"bits": 10, "sigmoid": sigmoid("sigmoid10", 4 + round(log2(16 * RMS[code] * 1000 * root)))} if hidden[1:] else None,
                "halves": [*halves],
                "keep": 1,
            }
        )
        found[-1]["outer"], eps = outer(eps, middle + sum(added))
    first = lambda k: next((x[-1] for x in layers if len(x) == k), GROUP)
    words = {"vocabulary": (n := vocab + -vocab % 32), "lines": lines_for(n), "start": 5, "stops": [7]} | ({"used": vocab} if vocab < n else {})
    settings = {
        "shape": dict(width=width, queries=heads // kv_heads, key_heads=kv_heads, dense=first(2), neurons=first(3), experts=experts),
        "sum": most,
        "logit": most,
        "start": start,
        "unit": min(13, most.bit_length() - 7),
        "layers": found,
        "rotary": {"theta": 10000, "amplitude": 2048},
        "code": outer_code,
        "bits": {"o": 10, "down": 10, "router": 15, "embedding": 23} | bits,
        "words": words,
    }
    settings = json.loads(json.dumps(lengthened(settings, keys=block % 8192) if long else settings))
    return settings if shaken is None else shake(settings, np.random.default_rng(shaken))


def shake(s, draw):
    """Moves numbers at random, as far as they are taken."""

    def spots(x, path=()):
        for key, y in x.items() if type(x) is dict else enumerate(x[:3]):
            if type(y) is int and not {"shape", "words", "exp", "router", "warmth", "chunk", "weights"} & {*path, key}:
                yield x, key
            elif type(y) in (dict, list):
                yield from spots(y, (*path, key))

    for layer in s["layers"]:
        cell, low = (int(x) for x in draw.integers(-3, 4, 2))
        layer["exp"] = exp_cells(layer["exp"]["cell"] + 1 + cell, *[(True,), (False, wider)][draw.integers(2)])
        if layer["router"]:
            bits = int(draw.integers(10, 12))
            layer["router"] = {"bits": bits, "sigmoid": sigmoid(f"sigmoid{bits}", layer["router"]["sigmoid"]["low"] + low)}
    for _ in range(60):
        x, key = (every := [*spots(s)])[draw.integers(len(every))]
        old, far = x[key], 2 ** int(draw.integers(-6, 7))
        x[key] = old + int(draw.integers(-4, 5)) if abs(old) < 50 else int(old * far) if key != "target" else old * int(draw.integers(1, 4))
        if key == "unsigned":
            x[key] = 1 - old
        try:
            public(s)
            schema.check(s, True), check_settings(s)
            limits.check({"function": "ints", "settings": s})
        except (ValueError, limits.Error):
            x[key] = old
    return s


def empty(s, folder):
    code = stream_code(s)
    sizes = {f"{key}/lines": n * s["words"]["lines"] * s["shape"]["width"] for key, n in (("embedding", weight_digits("embedding", s)), ("head", code.features))}
    for i, layer in enumerate(s["layers"]):
        sizes |= {f"layer{i}/{key}": int(np.prod(x)) * weight_digits(key, s, layer) for key, x in weight_shapes(s["shape"], layer, code).items()}
    for name, n in sizes.items():
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        open(folder / name, "wb").truncate(n)


if __name__ == "__main__":
    out, s = Path(sys.argv[1]), numbers(**json.loads(sys.argv[2]))
    empty(s, out) if "empty" in sys.argv else weights(s, out, 0, 3775)
    (out / "settings.json").write_text(json.dumps(s))
