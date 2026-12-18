# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of the exact function's ends alone, for each kind of weights.

python3 tests/exact_ends.py FOLDER write     then, for each D in FOLDER/*:  prove D/program D/proof --weights D --dump last
python3 tests/exact_ends.py FOLDER compare
python3 tests/exact_ends.py FOLDER CHECKPOINT     writes one program of real size, for timing
"""

import json
import sys
from pathlib import Path

import numpy as np

from exact import KINDS, Filler, made_up, pieces, rng
from functions.exact import ends_model, format, model
from plan.program import Program


def write(folder, draw, checkpoint=None):
    lines, width, slots, few, rows, probes = (2**18, 6144, 12, 6, 1024, 1) if checkpoint else (16896, 256, 2, 1, 32, 2)
    if not checkpoint:
        made_up(folder, lambda _, shape: draw(shape), 0, 128, 1, 1, 0, 0, 16501)
    (
        filler := Filler(
            {"layers": 0, "taken": 0, "positions": rows, "width": width, "ends": {"lines": lines}},
            checkpoint or folder,
            folder,
        )
    ).fill()
    p, n, used = (
        Program("ends", 1, True, format.config() | {"private": "config"}),
        slots * rows,
        filler.about["vocabulary"],
    )

    def given(name, digits, data):
        a = p.new(
            "int" if digits else "list",
            name,
            not isinstance(data, int),
            digits,
            i=data if isinstance(data, int) else data.size // (1 + (digits == 2)),
        )
        isinstance(data, int) or filler.write(name, data.astype(data.dtype if digits else "u4"))
        for step in "fetch", "await":
            p.call(step, {"file": name}, writes={"out": a})
        return a

    x = pieces(draw((n, width)) * (np.arange(width) < filler.about["width"]))
    m, e = np.frexp(((model.floats(x, width) ** 2).mean(1) + 1e-5) ** -0.5)
    normed = {
        "in": given("x", "bf16", x),
        "gain": given("last/gain", "bf16", width),
        "factor": given("factor", None, m * 2**14 // 1 + 65536 * (e + 134)),
    }
    head, next = normed | {"weights": given("head/lines", "bf16", lines * width)}, given(
        "next", None, rng.integers(used - 999, min(used + 300, lines), n)
    )
    words, before, args = given("words", 2, rng.integers(-128, 128, 8 * width, "i1")), {}, {"used": used}
    for line in range(2):
        p.call(
            "ends_exact_level",
            {"line": line},
            normed | {"words": words} | before,
            {"table": (level := p.planes("level", probes * n, 20))},
        )
        before = {"before": level}
    p.call("ends_exact_logit", args, head | {"tokens": next}, {"table": (chosen := p.planes("chosen", n, 28))})
    p.call("ends_exact_logit", args | {"token": 9}, head, {"table": p.planes("clear", n, 28)})
    reads = {"rows": given("closing", None, np.arange(7, n, 32)), "steps": given("steps", None, np.ones(n))}
    p.call(
        "ends_exact_answer",
        args | {"step": 1, "clear": 9, "ranked": 1},
        head | reads,
        {"next": given("answers", None, np.zeros(n))},
    )
    p.call("noise", {"width": 15}, writes={"out": (values := p.ints("values", 2, i=few * rows * lines))})
    for first in range(0, slots, few):
        raw = {
            role: p.new("raw", role, True, i=size)
            for role, size in (("distances", format.distance_bytes("margin", values.size)), ("rows", 24 * few * rows))
        }
        p.call(
            "ends_exact_margins",
            args | {"first": first, "slots": few, "rows": rows, "lines": lines},
            head | {"values": values, "next": next, "chosen": chosen},
            raw | {"ceiling": p.planes("ceiling", few * rows, 12)},
        )
    p.write(folder / "program")


def compare(folder):
    def load(name):
        buf, data = declared[name], np.fromfile(folder / f"proof.last.{name.replace('/', '_')}", "u1")[None]
        return (
            [[1, 256]] @ data.view("i1").reshape(2, -1)
            if buf.get("digits") == 2
            else data.view({"int": "u2", "raw": "u1"}.get(buf["kind"], "u4"))
        )

    lines = [*map(json.loads, open(folder / "program"))][1:]
    declared = {line["name"]: line for line in lines if line["op"] == "buf"}
    for line in (line for line in lines if line.get("name", "").startswith("ends_")):
        ends_model.call(
            line["name"], line["args"], bufs := {role: load(name) for role, name in line["bufs"].items()}, {}
        )
        for role in line["writes"]:
            same = (theirs := load(line["bufs"][role])[0]) == bufs[role]
            if role == "distances":  # Boxes aren't in the file.
                c = model.get(bufs)
                x = np.array([1, 2**32, 2**64]) @ theirs[: -c.k.size].view("u4").reshape(3, -1)
                same = (c.k == theirs[-c.k.size :]) & (
                    (boxed := x >= 31 << 91) | (x << format.POINT - 86 == (c.D << format.POINT) + c.phi)
                )
            assert same.all(), f"{folder}: {line['name']} differs in {role}"
    print(f"{folder} is right, with {boxed.mean():.4f} boxed", flush=True)


folder, what = Path(sys.argv[1]), sys.argv[2]
for kind in sys.argv[3:] or KINDS if what in ("write", "compare") else ["usual"]:
    compare(folder / kind) if what == "compare" else write(folder / kind, KINDS[kind], what != "write" and what)
