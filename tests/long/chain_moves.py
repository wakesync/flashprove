# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The toy of chain.py, with a statement of its pairs for the kernel's schedule (plan/moves).

    python3 tests/long/chain_moves.py [--cards 2] [--no-lines] [--second] [--balance] [--check] [--thin] [--kernel moves|plans]

writes the program, proves on the CPU and verifies. --check only tests the rules on the model's trace.
"""

import argparse
import functools
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from plan.chain import Function, Push, Region, Run, tied
from plan.check import check
from plan.function import axes
from plan.program import log2

LAYERS, SPANS, G = *map(int, os.environ.get("LAYERS_SPANS", "2 2").split()), 16
HI, LO = [2 ** (90 - 9 * j) for j in range(11)], [4090 - 250 * c for c in range(8)]
SECOND = [5, 3], range(1, 9)
POWERS = [Fraction(2) ** e for e in (-133, -8, 0, 120)]
UNIT, WORDS, ANCHOR = Fraction(1, 2**100), 16, 100
span, pos, d, word = axes(span=SPANS, pos=32, d=32, word=32)


class Layer(Region):
    def __init__(self, toy, i):
        F, T, H = toy.F, toy.T, toy.H
        self.i, self.qk = i, F.table(f"qk{i}", (T[1:], H), (), d, {"q": 1, "k": 1, "a": 1, "b": 1}, H, hashed=True)
        self.values = F.table(f"v{i}", (T[1:], H), (), d, {"mantissa": 8, "power": len(POWERS)}, H, hashed=True)
        self.sums = F.table(f"sums{i}", (T[1:], H), (), word, dict.fromkeys(toy.names, WORDS), H, hashed=True)
        power = F.stored("power", sum(self.values.power[j] * c for j, c in enumerate(POWERS)), self.values.axes, "late")
        power.make = lambda: F.program.call("power", {"layer": i}, {}, {"out": power.array})
        v = F.stored("v", (self.values.mantissa - 128) * power, self.values.axes, "bf16")
        v.carried = True
        super().__init__(F, f"layer{i}", [self.qk, self.values], G, T, H, d, v, Fraction(1, 2**133))
        total, mix = self.total(UNIT, 120), self.mix(UNIT, 390)
        others = [self.other(UNIT, 30) for _ in toy.names[2:]]
        for name, x in zip(toy.names, (total, mix, *others)):
            x.make = lambda name=name, x=x: F.program.call(name, {"layer": i}, {}, {"out": x.array})
        number = {
            name: (
                sum(getattr(self.sums, name)[j] * 2 ** (32 * j) for j in range(WORDS))
                * F.public(word, [2**j for j in range(32)])
            ).sum(word)
            for name in toy.names
        }
        F.exact(number["total"] * UNIT - total)
        for other in others:
            F.exact(number["other"] * UNIT - other)
        F.exact((number["mix"] - 2**500) * mix.unit - (mix * F.public(d, range(1, 33))).sum(d))
        F.call("pass", {"layer": i}, {}, {"qk": self.qk, "values": self.values, "sums": self.sums, "v": v})
        F.hash(self.qk, self.values)
        F.tick(self.sums, hash=[self.sums])

    def statement(self):
        s = self.squares()
        dot = lambda x, y: (x * y.at({self.tokens: s.keys})).sum(d)
        return SimpleNamespace(
            **vars(s),
            gate=(s.both * s.below).sum(s.square),
            earlier=None,
            seen=self.v,
            tables=[self.qk],
            bounding=[],
            follows=[],
            named=[],
            d=[ANCHOR - 4 * dot(self.qk.q, self.qk.k), dot(self.qk.a, self.qk.b)],
        )

    def write_fold(self, a, c0, c, out):
        self.F.program.call("fold", {"layer": self.i}, {"a": a, "c0": c0, "c": c}, {"out": out})


class Toy(Run):
    """Push 0's label is ANCHOR - 4 q.k less phi of push 1's, which is a.b. Later keys of a band's own block have class 1."""

    def __init__(self, cards, lines=True, second=False, kernel=None, thin=False, **options):
        options |= dict(moves=kernel, few_roots=True, sides=2, limbs=4, weight_running=2**15 - 1024) if kernel else {}
        self.names = ["total", "mix", "other"][: 2 + second]
        self.F = F = Function(
            "chain",
            cards,
            config={"cards": cards, "lines": lines, "second": second} | ({"thin": True} if thin else {}),
            chain=(
                {"slots": 5, "again": (2, 2), "lends": True}
                if lines
                else {"trials": 6, "items": 16, "again": (1, 1), "parks": False}
            ),
            **options,
        )
        self.T, self.H = (F.card, span, pos), axes(h1=2, h2=cards)
        weights = [
            F.weights("w", {"first": (*axes(output=8, input=128), "bf16" if kernel else 1)})
        ]  # The audit and the kernel want a first stack.
        F.fetch(*weights)
        F.wait(*weights)
        layers, X = [Layer(self, i) for i in range(LAYERS)], 64 * cards
        bands, blocks = np.tril_indices(cards * SPANS * 32 // G)
        near = bands // (2 * SPANS) == blocks // (2 * SPANS)
        pushes = [
            Push([max(X, 256), 2 * max(X, 256)], 9, 1100, 2),
            Push(X, 1, X, 1, [max(0, 8 - x // 4) for x in range(X)]),
        ]
        super().__init__(
            F,
            HI,
            LO,
            pushes,
            [("near", bands[near], blocks[near], 1, 1), ("far", bands[~near], blocks[~near], 2, 2)],
            second=second and SECOND,
        )
        F.program.header["config"]["live"] = {key: list(range(self.units)) for key in ("near", "far")}
        F.tick(*self.prove(), *(r.qk for r in layers), *(r.values for r in layers), open=weights)

    def args(self, lot):
        return {"first": lot.first * self.per_page, "tiles": lot.pages * self.per_page}

    def write_u(self, lot, limbs, out):
        self.p.call("u", self.args(lot), {"limbs": limbs}, {"out": out})

    def write_e(self, lot, t, out):
        self.p.call("e", self.args(lot), {"t": t}, {"out": out})

    def take(self, lot, states):
        pass

    def push(self, m, i, factor, out):
        states = {f"states{j}": x for j, x in enumerate(self.states)}
        self.p.call("push", {"m": m, "i": i}, {"factor": factor} if factor else {}, states | {"out": out})

    def link(self, on_unit, on_half, on_page, on_place):
        F, p, card = self.F, self.p, self.F.card
        s, on_key = self.to_squares(on_unit, on_half, on_page, on_place)
        x, t = self.regions[0].squares(), p.sum("push which m", self.t, on_half.rename(k="h"))
        (band, block), (m, j), upper = x.square, x.within, F.public(x.within, np.triu(np.ones((G, G), int), 1))
        given = [F.given(a, s.point.eq(at, i=a.size)) for a, at in ((band, log2(band.size)), (block, 0))] + [
            F.given(j, on_key)
        ]
        on_head = p.field("weights", layer=LAYERS, seat=self.seats, card=card.size)
        p.sum(on_head.by_card("card"), on_unit.reshape(seat=self.seats, layer=LAYERS), s.coefs[0])
        p.note("plain_link", self, given=given, t=t, on_head=on_head)
        t = [[F.given(m, t.at(push=i, which=w)) for w in range(2)] for i in range(2)]
        for i, r in enumerate(self.regions):
            dot = lambda a, b: (x.cell * a * b.at({self.T: x.keys})).sum(self.T, x.keys, d)
            e = (
                t[0][0] * (ANCHOR + 9 - 4 * dot(r.qk.q, r.qk.k))
                + t[0][1] * tied(band, block) * upper
                + t[1][0] * (1 + dot(r.qk.a, r.qk.b))
            )
            e = e * x.below * math.prod(given) * F.given(self.H, on_head.at(layer=i))
            p.note("link_term", r, kind="all")
            F.terms.add(e.sum(e.axes).terms)


# With a byte for each coefficient, an integer product multiplies two elements of G.
spaced = np.frompyfunc(lambda x: int.from_bytes(bytes(x >> i & 1 for i in range(127)), "little"), 1, 1)
joined = np.frompyfunc(lambda x: sum(bit << i for i, bit in enumerate(x.to_bytes(127, "little"))), 1, 1)
ONES = int.from_bytes(bytes([1] * 253), "little")


def times(a, b):
    x = spaced(a) * spaced(b) & ONES
    for _ in range(2):
        high = x >> 8 * 127
        x = x ^ high ^ high << 8 * 63 ^ high << 8 * 127
    return joined(x)


class Model:
    def __init__(self, cards, lines, both):
        self.toy, random, n, heads = (
            Toy(cards, lines, second=both, plan=False),
            np.random.default_rng(0),
            cards * SPANS * 32,
            2 * cards,
        )
        self.fields = {
            name: random.integers(0, top, (LAYERS, n, heads, 32))
            for name, top in dict(q=2, k=2, a=2, b=2, mantissa=256, e=len(POWERS)).items()
        }
        f, self.cards = self.fields, cards
        second = np.einsum("lihd,ljhd->lhij", f["a"], f["b"])
        first = ANCHOR - 4 * np.einsum("lihd,ljhd->lhij", f["q"], f["k"])
        self.d, self.labels = (first, second), (first - np.array(self.toy.pushes[1].phi)[second], second)
        self.later = np.triu(np.ones((n, n), int), 1)
        lows = np.array([*LO * len(HI), *[*SECOND[1]] * 2 * both, *[0] * 512])
        self.piece, self.low = np.minimum(self.labels[0] // 8, len(HI) + 2 * both - 1), lows[self.labels[0]] * (
            1 - self.later
        )
        weight = np.array(HI + [0, 0], object)[self.piece] * self.low
        self.other = (np.array([0] * len(HI) + SECOND[0], object)[self.piece] * self.low).sum(-1).transpose(0, 2, 1)
        self.v = (f["mantissa"] - 128).astype(object) * np.array([int(x * 2**133) for x in POWERS], object)[f["e"]]
        self.total, self.mix = weight.sum(-1).transpose(0, 2, 1), np.einsum("lhij,ljhd->lihd", weight, self.v)

    def cells(self, x, first, tiles):
        """From (layer, head, row, key) to (card, unit, tile, m, key)."""
        toy = self.toy
        bands, blocks, exists = (a[first : first + tiles] for a in (toy.band_of, toy.block_of, toy.exists))
        x = x.reshape(LAYERS, toy.seats, self.cards, -1, G, x.shape[-1] // G, G)[:, :, :, bands, :, blocks]
        return x.transpose(3, 2, 1, 0, 4, 5).reshape(self.cards, toy.units, tiles, G, G), exists[:, None] > 0

    def call(self, name, args, bufs):
        toy, i, q = self.toy, args.get("layer"), bufs["prime"][0, 4096] if "prime" in bufs else None
        r, f = toy.regions[i or 0], {key: x[i or 0] for key, x in self.fields.items()}
        if name == "pass":
            words = lambda x: [[[int(y) >> 32 * j + b & 1 for b in range(32)] for y in x.flat] for j in range(WORDS)]
            number = lambda x: sum(np.array(w, object) << j for j, w in enumerate(words(x)))
            bufs["qk"][:], bufs["values"][:] = r.qk.pack({key: f[key] for key in "qkab"}), r.values.pack(
                dict(mantissa=f["mantissa"], power=1 << f["e"])
            )
            bufs["sums"][:] = r.sums.pack(
                dict(
                    zip(toy.names, map(number, (self.total[i], self.mix[i] @ np.arange(1, 33) + 2**500, self.other[i])))
                )
            )
            bufs["v"].flat = self.v[i] * Fraction(1, 2**133)
        elif name == "power":
            bufs["out"].flat = np.array([c.numerator * pow(c.denominator, -1, q) % q for c in POWERS], object)[f["e"]]
        elif name in toy.names:
            bufs["out"].flat = getattr(self, name)[i] * pow(2, -100 - 133 * (name == "mix"), q) % q
        elif name == "fold":
            rows = (
                self.total[i] * bufs["c0"][0, 0] + self.other[i] * bufs["c0"][0, -1] + self.mix[i] @ bufs["c"][0]
            ).reshape(self.cards, -1, G, 2 * self.cards)
            a = bufs["a"].reshape(2 * self.cards, self.cards, -1)
            fold = np.einsum("hcb,cbmh->cm", a, rows)
            in_words = lambda fold: [
                x >> 32 * j if j == 23 else x >> 32 * j & 2**32 - 1 for x in fold.flat for j in range(24)
            ]
            bufs["out"].flat = in_words(fold)
        elif name == "u":
            (piece, exists), (low, _) = (self.cells(x, **args) for x in (self.piece, self.low))
            limbs = bufs["limbs"].reshape(3, G, -1)
            bufs["out"].flat = np.stack(
                [(limbs[k][np.arange(G)[:, None], piece] * low).sum(-2) * exists for k in range(3)], 2
            )
        elif name == "e":
            t = bufs["t"].reshape(G, 2, 2, 2)
            later = np.broadcast_to(self.later, self.d[0].shape)
            (first, exists), (second, _), (later, _) = (self.cells(x, **args) for x in (*self.d, later))
            e = [
                (
                    (first + 9) * t[:, 0, 0, h, None] + later * t[:, 0, 1, h, None] + (second + 1) * t[:, 1, 0, h, None]
                ).sum(-2)
                * exists
                for h in range(2)
            ]
            bufs["out"].flat = np.stack(e, 2)
        else:
            self.push(args["m"], args["i"], bufs)

    def push(self, m, i, bufs):
        def entries(lot, m, i):
            later = np.broadcast_to(self.later, self.labels[0].shape) * toy.pushes[0].X[0] * (i == 0)
            x, exists = self.cells(self.labels[i] + later, lot.first * toy.per_page, lot.pages * toy.per_page)
            return x[..., m, :], np.broadcast_to(exists, x[..., m, :].shape)

        toy = self.toy
        bufs["out"][:] = 0
        for lot in toy.lots:
            states = bufs[f"states{lot.number}"].reshape(self.cards, toy.units, -1, G)
            if "factor" in bufs:
                x, exists = entries(lot, m - (i == 0), 1 - i)
                states[exists] = times(states[exists], bufs["factor"][0][x[exists]])
            x, exists = entries(lot, m, i)
            np.bitwise_xor.at(bufs["out"], (np.nonzero(exists)[0], x[exists]), states[exists])


model = functools.cache(Model)


def call(name, args, bufs, config):
    model(config["cards"], config["lines"], config["second"]).call(name, args, bufs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cards", type=int, default=2)
    for flag in "balance", "check", "no-lines", "second", "thin":
        parser.add_argument(f"--{flag}", action="store_true")
    parser.add_argument("--kernel", choices=["moves", "plans"])
    options = parser.parse_args()
    F = Toy(
        options.cards,
        not options.no_lines,
        options.second,
        options.kernel,
        options.thin,
        plan=not options.check,
        balance=options.balance,
    ).F
    out = ROOT / "out" / f"chain-moves{options.cards}"
    (out / "w").mkdir(parents=True, exist_ok=True)
    (np.arange(1024, dtype=np.uint16) if options.kernel else np.zeros(1024, np.uint8)).tofile(out / "w/first")
    if options.check:
        sys.exit(not check(F, call, out))

    F.finish(out / "program", setup=out / "setup")
    print(F.report(), flush=True)
    subprocess.run(
        [sys.executable, ROOT / "tests/prove.py", out, out / "out", ROOT / "cpu/prove", "--model", __file__], check=True
    )
    subprocess.run(
        [
            ROOT / "verifier/target/release/verifier",
            "--toy",
            out / "program",
            out / "out/batch.proof",
            "--keep",
            out / "out/keep",
        ],
        check=True,
    )


if __name__ == "__main__":
    main()
