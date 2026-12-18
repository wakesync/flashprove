# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""reference/ranges/keygen.py against the commit program's facts: weights move until the page refuses, and the program must turn at the same step.

    [KLE=PROGRAM] python3 tests/ranges_keygen.py [PATTERN]
"""

import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path

sys.path[:0] = str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parent.parent)
import numpy as np
import reference_transformer as made
from functions.ints.known import Misfit
from functions.ints.settings import CODES, inner_code, stream_code, weight_bits, weight_digits, weight_shapes
from reference import lean
from reference.int_transformer import C
from reference.opening import Opening
from reference.ranges import keygen

PLAIN = dict(TWO=[-124, 31], THREE=[126, 0, -63], FINE=[100, 125], FINEST=[93, 93, 124])  # These read no strays.
TOP, ints = made.ROOT / "out/ranges_keygen", made.ints


def write(name, kind):
    made.draw, folder = np.random.default_rng(7), TOP / f"{name}-{kind}"
    ints.write_weights(folder, s := made.shaken(made.made_up(name, 4)), 4, 64)
    made.write_wild(folder, s, kind)
    made.save(folder / "embedding/lines", made.wild(kind, (1280, s["shape"]["width"]), weight_bits("embedding", s, {})), weight_digits("embedding", s))
    (folder / "settings.json").write_text(json.dumps(s))


def moves(s, key, layer, x):
    """By name, put(k) on the file's numbers, and the most steps."""
    bits, first = weight_bits(key, s, layer), x.copy()
    top, code = 2 ** (bits - 1), inner_code(layer) if key.endswith(("gate", "up")) else stream_code(s)

    def filling(part, value):
        def put(k):
            part(x)[...] = part(first)
            part(x)[..., :k] = value

        return put, part(x).shape[-1]

    if bits > 8 and not (key == "first_k" and "reach" in layer["k"]):
        yield from [("over", (lambda k: x.__setitem__((0, 0), top - 2 + k), 2))] * bool(bits % 8)
        yield "under", (lambda k: x.__setitem__((0, -1), 1 - top - k), 2)
    if key == "head":
        yield "unused", filling(lambda y: y[1200], 1)
        yield "used", filling(lambda y: y[1199], 0)
    if key == "o" or key.endswith("down"):
        yield "column", filling(lambda y: y[: s["shape"]["width"], 3], top - 1)
    elif key == "first_k":
        yield "loud", filling(lambda y: y[0], top - 1)
    elif x.shape[1] == s["shape"]["width"] and key == "head":
        yield "long", filling(lambda y: y[5], -top)
    elif key in "q k v gate up routed_gate routed_up head".split():
        first[5], places = 0, lambda y: y[5].reshape(code.features, -1)
        name = next(x for x, y in CODES.items() if y is code)
        yield "long", filling(places, np.c_[PLAIN[name]])
        yield from ((f"stray {i}", filling(places, 9 * np.c_[a])) for i, (a, _) in enumerate(dict(zip(CODES, C["codes"].values()))[name]["bars"]))
        yield "alike", filling(lambda y: y[:128].T, first[:128][(first[:128].astype(float) ** 2).sum(1).argmax(), None].T)


def run(case):
    name, path, move = case
    shutil.rmtree(folder := TOP / "moved" / re.sub(r"\W", "-", "-".join(case)), ignore_errors=True)
    shutil.copytree(TOP / name, folder)
    s, key = json.loads((folder / "settings.json").read_text()), path.removesuffix("/lines").split("/")[-1]
    layer = s["layers"][int(path[5])] if path.startswith("layer") else {}
    file = np.memmap(folder / path, np.int8, "r+").reshape(weight_digits(key, s, layer), -1)
    length = weight_shapes(s["shape"], layer, stream_code(s))[key][-1] if layer else file.shape[1] // 1280
    x, member = Opening(folder).lines(path, len(file), length), made.opened(s, folder)
    put, most = dict(moves(s, key, layer, x))[move]

    def fails(k):
        put(k)
        y = x.ravel()
        for row in file:
            row[:] = (y + 128) % 256 - 128
            y = y + 128 >> 8
        own = (x for x in keygen.files(member) if x[0] in (path, path.replace("first_", "")))
        return [f"{name}: {fact}" for name, facts in own for fact, holds in facts if not holds][:1]

    def program():
        if kle := os.environ.get("KLE"):  # Lean's rules stand in for the program.
            lean.laid(folder / "lean", member)
            assert (code := subprocess.run([kle, "ranges", folder / "lean/member.json"]).returncode) in (0, 1), f"Lean ended with {code}"
            return "Lean says no" * code
        try:
            made.admitted(s, folder, 2)
        except Misfit as why:
            return str(why)

    assert not (why := fails(0) or keygen.faults(member)), f"the member fails: {why}"
    low, high = (0, most) if fails(most) else (most, most)
    while high - low > 1:
        low, high = (low, middle) if fails(middle := (low + high) // 2) else (middle, high)
    fails(low)
    assert not (why := program()), f"at {low} the page takes it, and the program says {why}"
    assert not (said := low < high and fails(high)) or program(), f"at {high} the program takes it, and the page says {said}"
    shutil.rmtree(folder)
    return f"{low}, then {said or 'no end'}"


def told(case):
    try:
        return f"{' '.join(case)}: {run(case)}"
    except AssertionError as why:
        return f"FAULT {' '.join(case)}: {why}"


def cases(name):
    s = json.loads((TOP / name / "settings.json").read_text())
    for i in 0, 3:
        for key, dims in weight_shapes(s["shape"], layer := s["layers"][i], stream_code(s)).items():
            yield from ((name, f"layer{i}/{key}", x) for x, _ in moves(s, key, layer, np.zeros((256, dims[-1]), int)))
    for key in "embedding", "head":
        length = (TOP / name / key / "lines").stat().st_size // 1280 // weight_digits(key, s)
        yield from ((name, key + "/lines", x) for x, _ in moves(s, key, {}, np.zeros((1280, length), int)))


if __name__ == "__main__":
    names = [("coarse", "random"), ("fine", "extreme"), ("lean", "random")][:: 1 + ("KLE" in os.environ)]  # Lean admits no Linear head here.
    [write(*x) for x in names if not (TOP / "-".join(x) / "settings.json").exists()]
    every = [x for name in names for x in cases("-".join(name)) if re.search("".join(sys.argv[1:]), " ".join(x))]
    with ProcessPoolExecutor(len(os.sched_getaffinity(0)) // 2, get_context("spawn")) as pool:
        found = [x for x in pool.map(told, every) if not print(x, flush=True)]
    sys.exit("faults") if any(x.startswith("FAULT") for x in found) else print("ok")
