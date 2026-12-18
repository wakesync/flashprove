# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Commits made-up bf16 weights as limbs, spells claims on them and opens them (spec/MACHINE.md, section 14).

    python3 tests/limbs.py DIR [--cards 2] [--size 1] [--cosets 1] [--values usual|mixed|wild|largest] [--padded]
    python3 tests/prove.py DIR OUT cpu/prove

The claims' coefficients are sent in the clear, and join as true at a random point.
"""

import argparse
import json
import sys
from pathlib import Path

import numpy as np

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from plan.function import Function, axes


def made_up(n, values, rng=np.random.default_rng(1)):
    usual = (rng.standard_normal(n, np.float32) / 64).view(np.uint16)[1::2] * (rng.random(n) > 0.01)
    words = np.where(
        rng.random(n) < dict(usual=0, mixed=0.003).get(values, 1), rng.integers(0x7F80, size=n) | usual & 0x8000, usual
    )
    return (words * 0 + 0x407F if values == "largest" else words).astype(np.uint16)


def claim(F, w, spelled):
    p, e, x = F.program, F.engine, w.commitment.long_rows.tensors[w.part]
    if not x.buffer.exact:
        a, b = e.coins(row=x.axes["row"]), e.coins(col=x.axes["col"])
        e.constant(p.send(p.sum("", a, b, x, each=False)), scale=-1)
        return e.claim_rows(w.commitment.handle, w.part, a, b)
    digits = {
        axis: p.const(np.random.default_rng(2).integers(-128, 128, 16 * n), **{axis: n}, digit=16)
        for axis, n in x.axes.items()
    }
    coefs, bytes_ = p.zero(p.field("coefs", True, digit=64)), p.const([256**d for d in range(16)], digit=16)
    factors, whole = [p.sum(axis, digits[axis], bytes_) for axis in digits], p.copy("digit", coefs)
    sums = p.digitfold(coefs, x, *factors)
    p.digitfold(whole, x, *factors, carried=True)
    p.send(whole)  # for comparing provers
    coefs, point, powers = p.send(p.sum("digit", coefs, each=False)), e.coins(), p.field("powers", digit=64)
    for d in range(64):
        p.copy(powers.at(digit=d), p.sum("", point, powers.at(digit=d - 1)) if d else p.const(1))
    e.constant(coefs, powers, scale=-1)
    low = powers.slice("digit", 0, 16)
    e.claim_rows(
        w.commitment.handle,
        w.part,
        *(p.sum(axis, digits[axis], low) for axis in digits),
        p.sum("limb col", sums, low) if spelled else None,
        powers.substitute("digit", limb=(4, 8)),
    )


def late_folds(p, n):
    """For comparing provers."""
    x = p.ints("x", "bf16", i=n)
    for step in "fetch", "await":
        p.call(step, {"file": "x"}, writes={"out": x})
    p.draw_prime()
    with p.late():
        for width in (64, 1536, 48):
            y = x.reshape(row=x.size // width, col=width).slice("row", 0, x.size // width - 3)
            a, b = (p.coins(**{axis: n}) for axis, n in y.axes.items())
            p.send(p.sum("", p.sum("col", a, y), b))
            p.send(p.sum("", p.sum("row", b, y), a))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("dir", type=Path)
    for name, default in dict(cards=2, size=1, cosets=1, values="mixed").items():
        parser.add_argument("--" + name, type=type(default), default=default)
    parser.add_argument("--padded", action="store_true")
    o = parser.parse_args()

    expert, line, feature, odd = axes(expert=3, line=32, feature=96 * o.size, odd=5)
    padding = {
        "file": "live",
        "own": [24, 128 * o.size],
        "room": [32, 192 * o.size],
        "blocks": [b for k in range(o.cards) for b in (2 * k, 2 * k + 1, -1)],
    }
    F = Function(
        "limbs",
        o.cards,
        config={"padding": {"first/experts": padding}} if o.padded else {},
        limbs=4,
        weight_cosets=o.cosets,
        weight_running=4 * 16 * feature.size * o.cards,
        running_width=32 * o.size,
    )
    matrices = {
        "experts": ((F.card, expert, line), feature, "bf16"),
        "dense": (line, feature, "bf16"),
        "narrow": (line, odd, "bf16"),
    }
    for weights in [
        F.weights(name, shapes)
        for name, shapes in dict(first=matrices, words={"ints": (line, feature, 2)}, second=matrices).items()
    ]:
        F.fetch(weights)
        F.wait(weights)
        (o.dir / weights.name).mkdir(parents=True, exist_ok=True)
        for w in weights.values():
            made_up(w.array.size * (o.cards if w.card else 1), o.values).tofile(o.dir / w.name)
            claim(F, w, True)
            claim(F, w, False)
        F.engine.open_weights(weights.handle)
        F.engine.flush()
    made_up(2 * o.cards * 24 * 64 * o.size, o.values).tofile(o.dir / "live")
    (o.dir / "requests").write_text(json.dumps({"seed": "0" * 64, "temperature": 0, "prompt": [1], "reply": [1]}))
    made_up(n := o.size * 3 * 2**15, o.values).repeat(o.cards).tofile(o.dir / "x")
    late_folds(F.program, n)
    F.engine.open_all()
    F.program.write(o.dir / "program")
    F.setup().write(o.dir / "setup")
