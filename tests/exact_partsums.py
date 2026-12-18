# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Sums and folds of parts, from their codes and from their residues written out.

PYTHONPATH=. python3 tests/exact_partsums.py write|time DIR
build/prove DIR/program DIR/proof --weights DIR --test-keys --heap 176 --dump last [--padding skip]
PYTHONPATH=. python3 tests/exact_partsums.py check DIR
"""

import json
import math
import random
import sys
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

import numpy as np

from functions.exact import format as f

mode, folder, draw = sys.argv[1], Path(sys.argv[2]), random.Random(1)
if mode == "check":
    same = {
        path.name: path.read_bytes() == Path(f"{path}-coded").read_bytes() for path in folder.glob("proof.last.*-out")
    }
    print(len(same), "sums; wrong:", [name for name in same if not same[name]])
    sys.exit(not (same and all(same.values())))

slots, spans, heads, places = (12, 32, 48, 288) if mode == "time" else (2, 3, 12, 12)
lines = [{"format": 4, "name": "partsums", "cards": 1, "toy": True, "config": (config := f.config() | {"alike": []})}]
folder.mkdir(parents=True, exist_ok=True)


def line(op, tag="prepare", **more):
    lines.append({"op": op, "who": "p", "tag": tag} | more)


def call(name, args, reads, writes, **more):
    line("call", name=name, args=args, bufs=reads | writes, writes=list(writes), **more)


def buffer(kind, n, name=None, each=True):
    lines.append({"op": "buf", "name": name or f"b{len(lines)}", "kind": kind, "n": n, "each": each})
    return lines[-1]["name"]


def given(kind, numbers, size=4):
    data = b"".join((int(x) % 256**size).to_bytes(size, "little") for x in numbers)
    name = buffer(kind, len(data) // (16 if kind == "field" else 4))
    (folder / name).write_bytes(data)
    for step in "fetch", "await":
        call(step, {"file": name}, {}, {"out": name})
    return name


def record(site, live):
    m, e = int(draw.gauss(*(16, 4) if site == "score" else (0, 1)) * 2**50), -50
    if mode != "time" and draw.random() < 0.7:
        bits = draw.choice([0, 1, 2, 30, 60, 90, 120, 130])
        m, e = draw.randint(-(2**bits), 2**bits), draw.randint(draw.choice([-130, -10]), 20) - bits
    return (
        (abs(m) if site == "score" else m % 2 ** max(-e, 0) if "second" in site else m) * live << 64
        | (9 if "second" in site else 5) << 32
        | e % 2**32
    )


def encoded(tag, site, n, row, live):
    codes = {
        role: buffer("raw", size, f"{tag}/{role}")
        for role, size in (("distances", f.distance_bytes(site, n)), ("cells", f.cell_bytes(n)))
    }
    config["alike"].append({"buffers": [tag], "row": row, "live": live})
    call(
        "exact_encode",
        {"site": site},
        {"in": given("list", [record(site, i % row < live) for i in range(20000 // row * row)], 4 * 44)},
        codes,
    )
    return codes


def coins(n):
    return given("field", [draw.getrandbits(125) for _ in range(n)], 16)


def fold(tag, site, parts, J1, A, J2, live):
    codes, weights = encoded(tag, site, n := 32 * J1 * A * J2, 32 * J2, 32 * live), {
        part: coins(J1 * J2) for part in parts.split()
    }
    reads = {"0" + role: x for role, x in codes.items()} | {f"0{part}_weights": x for part, x in weights.items()}
    call(
        "exact_fold",
        {"sites": [site], "J1": J1, "A": A, "J2": J2, "slots": 1},
        reads | late,
        {f"0{part}_fold": buffer("field", 32 * A, f"{tag}-{part}-out-coded") for part in weights},
        tag=tag,
        **late,
    )
    for part in weights if mode != "time" else ():
        call("exact_part", {"site": site, "part": part}, codes | late, {"out": (x := buffer("field", n))}, **late)
        operands = [{"b": weights[part], "s": [J2, 0, 1, 0]}, {"b": x, "s": [32 * J2 * A, 32 * J2, 32, 1]}]
        line(
            "sum",
            dims=[J1, A, J2, 32],
            out={"b": buffer("field", 32 * A, f"{tag}-{part}-out"), "s": [0, 32, 0, 1]},
            **{"in": operands},
            **late,
        )


def case(tag, site, part, dims, out, *weights, row=128, live=128, scale=1):
    """A view is the dims it has, from the slowest. The first may be a list along dim 1."""

    def view(on, make):
        v, n = {"s": [0] * len(dims)}, 1
        for d in reversed(on):
            if isinstance(d, int):
                v["s"][d], n = n, n * dims[d]
            else:
                v["l"], v["ls"], n = {"b": given("list", d), "s": [int(i == 1) for i in range(len(dims))]}, n, n * spans
        return v | {"b": make(n)}

    args, codes, weights = (
        {"site": site, "part": part},
        encoded(tag, site, math.prod(dims), row, live),
        [view(on, coins) for on in weights],
    )
    for coded in (True, False)[: 1 if mode == "time" else 2]:
        x, result = view(range(len(dims)), lambda n: buffer("field", n)), view(
            out, lambda n: buffer("field", n, tag + "-out" + "-coded" * coded)
        )
        call(
            "exact_part",
            args,
            codes | late,
            {"out": x["b"]},
            **late,
            **{"coded": {"out": args | codes | {"codes": codes["cells"]}}} if coded else {},
        )
        line("zero", out=result["b"])
        line("sum", tag, dims=dims, out=result, scale=scale, add="l" in result, **{"in": [*weights, x]}, **late)


late, (queries, keys) = {"prime": buffer("field", 4097, each=False)}, np.tril_indices(spans)
line("prime", who="pv", out=late["prime"], first=0)
scores, neurons = ("score", "value", [slots, len(keys), 32, heads, 32]), [slots * spans * 32 * places, 32]
case("by_key", *scores, (keys, 0, 3, 4), (queries, 0, 2, 3))
case("by_query", *scores, (queries, 0, 2, 3), (keys, 4))
case("by_tile", *scores, (1, 0, 2, 3), (4,))
case("factors", *scores, (keys, 0, 4, 3), (queries, 0, 2, 3), (2,), scale=-3)
case(
    "turn", "sums", "distance", [slots, 32 * spans, heads, 128], (1, 3), (0, 2), row=128 * heads, live=128 * (heads - 9)
)
for site, part in ("sums", "distance"), ("routed_gate", "sum"), ("score", "value"), ("gate", "value"):
    case(site, site, part, neurons, (0,), (1,), row=32 * places, live=places * 2 // 9 * 128)
    case(site + "_odd", site, part, [7, 2048], (1,))
case("gate_even", "gate", "value", [8, 2048], (1,))
case("stream", "stream", "sum", neurons, (0,), (1,))
for tag, site, parts, J1, A, J2, live in [
    ("scores", "score", "D line size highest", 12, 16896, 48, 40),
    ("gates", "gate", "D edge line", 1, 12288, 576, 512),
    ("neurons", "neuron", "D edge size", 1, 12288, 576, 512),
    ("middle", "stream", "D edge size", 1, 12288, 192, 160),
    ("x", "stream", "D edge", 1, 12288, 192, 160),
    ("size", "stream", "size", 1, 12288, 192, 160),
    ("idle", "value", "D size", 1, 12288, 64, 0),
    ("copy", "score", "D line", 48, 3712, 1, 1),
    ("second", "stream/second", "D line", 1, 21456, 2, 2),
    ("other", "score", "D masked", 3, 11, 5, 5),
]:
    fold("fold_" + tag, site, parts, J1, A if mode == "time" else 11, J2, live)
(folder / "program").write_text("".join(json.dumps(x) + "\n" for x in lines))
