# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Sum-checks and folds on the exact function's parts. The quick kernels must write the same proof as the general ones.

python3 tests/parts.py DIR [SLOTS]      with SLOTS: a layer's sizes and ordinary sums, for --profile
build/prove DIR/program DIR/quick --weights DIR --heap 176 --padding skip
build/prove DIR/program DIR/plain --weights DIR --heap 176 --plain-rounds
"""

import math
import sys
from functools import cache
from pathlib import Path

import numpy as np
from entries import EXP, POINT, SITES, Test, format, words

OF_CELL = {
    "Store": ["E edge", "size E", "E1 E2"],
    "Exp": ["E size", "E1 E2"],
    "Gate": ["E edge", "E mantissa", "E1 E2", "size rate"],
}
FOLDED = {"Store": "edge size", "Exp": "line size", "Gate": "edge line", "Fraction": "line", "Sign": ""}


class Parts(Test):
    def buffer(self, kind, *args, **more):
        self.lines[-1]["name"] = name = super().buffer(kind, *args, **more) + "/codes" * (kind == "raw")
        return name

    def late(self, name, args, reads, writes, tag=""):
        self.call(name, args, reads | {"prime": self.prime}, writes, tag)
        self.lines[-1]["prime"] = self.prime

    def residues(self, n):
        self.op("work", bits=0)
        self.op("coins", out=(b := self.buffer("field", n)), first=0, prime=self.prime)
        return b

    def part(self, site, codes, n, name):
        role = "distances" if name in ("distance", "B", "B1", "B2") else "cells"
        self.late(
            "exact_part", {"site": site, "part": name}, {role: codes[role]}, {"out": (out := self.buffer("field", n))}
        )
        self.lines[-1]["coded"] = {"out": {"site": site, "part": name, role: codes[role], "codes": codes[role]}}
        return out

    def sumcheck(self, tag, products):
        summands, rounds = [], 0
        for dims, operands in products:
            bits = [(n - 1).bit_length() for n in dims]
            views = [
                dict(b=b, s=[math.prod(dims[d + 1 :]) for d in range(len(dims))], secret=True, pow=3 - len(operands))
                for b in operands
            ]
            views += [
                dict(b=self.residues(n), s=[int(d == e) for e in range(len(dims))])
                for d, n in enumerate(dims if operands[1:] else dims[:-2])
            ]
            summands.append({"dims": [dict(n=n, at=sum(bits[d + 1 :])) for d, n in enumerate(dims)], "in": views})
            rounds = max(rounds, sum(bits))
        self.op(
            "sumcheck",
            rounds=rounds,
            work=0,
            summands=summands,
            masks={"b": self.residues(999)},
            prime=self.prime,
            **{key: {"b": self.buffer("field", 999)} for key in ("maskw", "phi", "r", "coef")},
        )
        self.lines[-1]["tag"] = tag

    def made(self, site, n, row):
        def ordinary():
            return int(
                (abs(self.gauss(14, 4)) if SITES[site].cell is EXP else self.gauss(0, 0.5)) * 2**bits
            ) ^ self.getrandbits(bits - 30)

        bits = 32 * SITES[site].words - 8
        live = 1152 if row == 4096 else row
        sums = [
            self.some_sum(site, 0.7) if i % 500 < 200 and not self.tokens else ordinary() << POINT - bits
            for i in range(13000 // row * row)
        ]
        codes = self.encoded(site, [S * (i % row < live) for i, S in enumerate(sums)], n)
        self.lines[0]["config"].setdefault("alike", []).append(
            dict(buffers=[b.removesuffix("/codes") for b in codes.values()], row=row, live=live)
        )
        return codes

    def site(self, site, dims, codes=None):
        n, cell = math.prod(dims), type(format.entry(site).cell).__name__
        codes = codes or self.made(site, n, 32 * dims[-2])
        part = cache(lambda name: self.part(site, codes, n, name))
        products = {names: [*map(part, names.split())] for names in ["distance B", "B1 B2", *OF_CELL.get(cell, [])]}
        if cell == "Gate":
            ups = "bare_sums" if dims[3:] else "sums"
            products["value up"] = [
                self.part(site, codes, n, "value"),
                self.part(ups, sums := self.made(ups, n, 32 * dims[-2]), n, "distance"),
            ]
            reads = {
                "places": self.given(words(range(12), 1), self.buffer("list", 12)),
                "in_distances": sums["distances"],
            }
            self.call("exact_draw", dict(site=ups, entries=n, run=32), reads, self.codes("sums", 384))
        if site == "stream":
            x = [
                (
                    format.code_of(int(self.gauss(0, 2**133)))
                    if self.tokens
                    else self.randrange(0x7F80) + 0x8000 * self.flip()
                )
                for _ in range(9973)
            ]
            products["x"] = [self.given(np.resize(np.array(x, "<u2"), n), self.bf16(n))]
        for names, operands in products.items():
            self.sumcheck(f"{site}:{names.replace(' ', '_')}", [(dims, operands)])
        if cell == "Store":
            self.sumcheck(site + ":twins", [(dims, products[names]) for names in OF_CELL[cell][:2]])
        J1, names = math.gcd(dims[0], 12 if cell == "Exp" else 1), ["D", *FOLDED[cell].split()]
        A = n // (32 * J1 * dims[-2])
        self.late(
            "exact_fold",
            dict(sites=[site], J1=J1, A=A, J2=dims[-2], slots=1),
            {"0" + role: b for role, b in codes.items()}
            | {f"0{name}_weights": self.residues(J1 * dims[-2]) for name in names},
            folds := {f"0{name}_fold": self.buffer("field", 32 * A) for name in names},
            site,
        )
        if self.tokens:
            return
        for b in folds.values():
            self.op("send", in_={"b": b}, n=32 * A)
        self.sumcheck(site + ":together", [(dims, operands) for operands in products.values()])
        if site == "neuron":
            second, places = self.codes(site + "/second", 384), self.given(words(range(12), 1), self.buffer("list", 12))
            self.call(
                "exact_draw",
                dict(site=site, entries=n, run=32),
                {"places": places} | {"in_" + role: b for role, b in codes.items()},
                self.codes(site, 384) | {"second_" + role: b for role, b in second.items()},
            )
            self.site(site + "/second", [6, 2, 32], second)


if __name__ == "__main__":
    folder, slots = Path(sys.argv[1]), int(*sys.argv[2:])
    folder.mkdir(parents=True, exist_ok=True)
    test = Parts(folder, 1024 * slots)
    test.lines[0]["config"] |= {} if slots else {"positions": 36}
    LAYER = {
        "score": [528 * slots, 32, 40, 32],
        "stream": [32 * slots, 32, 256, 32],
        "gate": [32 * slots, 32, 256, 32],
        "neuron": [32 * slots, 32, 256, 32],
    }
    for site, dims in (
        LAYER.items()
        if slots
        else [(site, dims) for site in [*LAYER, "mixed"] for dims in ([18, 2, 128, 32], [60, 120, 32], [7, 6, 32])]
    ):
        test.op("work", bits=0)
        test.prime = test.buffer("field", 4097)
        test.op("prime", out=test.prime, first=0)
        test.site(site, dims)
    test.save(folder / "program")
