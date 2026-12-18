# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Ticks over tables of noise, with every move of the engine.

    python3 tests/tick.py OUT [--cards 8] [--size toy|wide|small|full] [--layers 2]

writes OUT/program and OUT/setup. A layer has a hashed table x. A prescribed table repeats its bits,
its numbers are tested to be whole, and two commitments must hold the same weights.
"""

import argparse
import json
import sys
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from plan import draws, thin
from plan.binary import Binary
from plan.commitments import LongRows
from plan.engine import Summand, Table
from plan.function import running
from plan.program import Program
from plan.tie import commit_stacks

# The shape and (slots, width) of x; how many times the prescribed table repeats it; a small hashed table's
# shape and (slots, width); the weights' parts as (rows, columns, digits).
SIZES = {
    "toy": ((1, 24, 3), (4, 9), 2, (8, 3, 1), (1, 8), [(48, 40, 1), (2, 96, 2)]),
    "wide": ((1, 24, 3), (4, 33), 2, (8, 3, 1), (1, 8), [(48, 40, 1), (2, 96, 2)]),  # its copies tick in pieces
    "chunks": (
        (1, 4104, 4),
        (4, 9),
        2,
        (8, 3, 3),
        (1, 8),
        [(48, 40, 1), (2, 96, 2)],
    ),  # long enough for the GPU's Gram matrices to follow the numbers
    "small": ((1, 1024, 20), (8, 30), 8, (16, 64, 1), (2, 50), [(6, 4096, 1), (3, 16384, 2)]),
    "full": ((1, 114688, 16), (8, 32), 8, (112, 1024, 1), (1, 200), [(96, 5242880, 1), (8, 409600, 2)]),
}


def noise(p, out, seed, **args):
    p.call("noise", {"seed": seed, **args}, writes={"out": out})
    return out


def weight_parts(p, parts, layer):
    return [
        noise(p, p.ints("W", digits, row=rows, col=cols), 100 * layer + i, width=8 * digits - 1)
        for i, (rows, cols, digits) in enumerate(parts)
    ]


class Test:
    def __init__(self, p, size, **settings):
        self.p, self.size, self.makers = p, size, {}
        self.e = Binary(p, widest_rider=72 if size == SIZES["wide"] else 384, **settings)

    def tick(self, name, tables, join=lambda: None):
        with self.p.tag(name):
            for copy in self.e.begin_tick(tables):
                self.copy_equals_x(copy, copy.source.x)
            join()
            self.e.end_tick()

    def repeats_x(self, t, x):
        """Joins that t is x, once for each j1."""
        p, e = self.p, self.e
        theta = [e.coins(each=True), e.coins(j1=t.shape[0]), e.coins(j2=x.shape[2], row=x.R)]
        wa, wl = e.coins(a=x.shape[1]), e.coins(lane=32)
        e.claim(t, theta, wa, wl)
        e.claim(x, p.sum("j2 row", *theta, scale=-1), wa, wl)

    def copy_equals_x(self, copy, x):
        """The same rule at the drawn places. A sum-check over the places turns it into a claim on x."""
        p, e, (_, A, J2) = self.p, self.e, x.shape
        on_card, w1, wa = e.coins(each=True), e.coins(j1=copy.shape[0]), e.coins(a=copy.shape[1])
        on_slot, wl = e.coins(slot=x.slots), e.coins(lane=32)
        powers = p.const([2**b * (b < x.width) for b in range(copy.width)], plane=copy.width)
        e.claim(copy, [on_card, w1, on_slot, powers], wa, wl)
        sparse = p.zero(p.field("sparse", copy.drawn.per_card, place=x.places))
        drawn = p.index("place", terms=[(copy.drawn, 1, x.places, 1)]).reshape(j1=copy.shape[0], a=copy.shape[1])
        p.sum(sparse.take("place", drawn), w1, wa, scale=-1, add=True)
        sparse, fold = sparse.reshape(a=A, j2=J2), p.sum("a j2", x.numbers, p.sum("slot lane", on_slot, wl))
        e.sumcheck([s := Summand([on_card], [fold, sparse])])
        weights = [
            s.coefs[1],
            p.const(-1),
            w1.rename(j1="run"),
            wa.rename(a="draw"),
            s.eq("a"),
            s.eq("j2"),
            *[s.eq_card] * sparse.per_card,
        ]
        e.on_draws.add(
            lambda: [copy.draws[0].use(weights, dict(run=w1.size, draw=wa.size), copy.source.chunks, dict(a=A))]
        )
        e.claim(x, [s.coefs[0], s.eq_card, s.eq("j2"), on_slot, x.powers], s.eq("a"), wl)

    def numbers_are_whole(self, x):
        """Section 4 on the numbers in x, and a sum-check that brings its column weights to product form."""
        p, e = self.p, self.e
        matrix = x.numbers.reshape(row=x.shape[1], col=x.numbers.size // x.shape[1])
        on_card, [(high, low, on_col)] = e.whole_by_ring(
            [(matrix, 8, 2**x.width, x.width + (matrix.size << 17).bit_length())]
        )
        on_row, on_col = p.sum("run i", high.rename(i="run"), low).reshape(row=x.shape[1]), p.sum(
            "i", on_card.by_card("card"), on_col
        )
        axes = x.numbers.at(a=0).axes
        s = Summand([on_col.reshape(**axes)], [p.sum("col", matrix, on_row).reshape(**axes)])
        e.sumcheck([s])
        e.claim(x, [s.coefs[0], s.eq_card, s.eq("j2"), s.eq("slot"), x.powers], on_row, s.eq("lane"))

    def weights(self, name, *made_of):
        def rows(p):
            return LongRows(p, weight_parts(p, *made_of), 1, self.e.settings, across=True)

        own = rows(self.p)
        c = self.e.weights(name, [own.dealt()])
        c.long_rows, c.fetch = own, lambda: rows(self.p).fill()
        self.makers[c] = lambda p: [p.deal((new := rows(p)).dealt(), new.fill())]
        return c

    def weights_agree(self, first, second):
        p, e = self.p, self.e
        for i, (rows, cols, _) in enumerate(self.size[-1]):
            a, b = e.coins(each=True, row=rows), e.coins(col=cols)
            e.claim_rows(first, i, a, b)
            e.claim_rows(second, i, p.sum("row", a, scale=-1), b)
        e.open_weights(first)
        e.open_weights(second)

    def layer(self, layer):
        p, e = self.p, self.e
        shape, (slots, width), repeats, small_shape, small_rows, parts = self.size
        weights = [self.weights(f"layer{layer}-{i}", parts, layer) for i in range(2)]

        # Plane 1 of x repeats plane 0, so that there are entry rules to keep.
        rules = [({0: 1, 1: -1},) * 2, ({0: 1}, {None: 1, 1: -1})]
        x = Table(p, "x", shape, slots, width, rules)
        by_slot = x.by_slot(noise(p, x.planes, layer))
        p.copy(by_slot.at(plane=1), p.copy("place slot", by_slot.at(plane=0)))
        if layer == 0 and self.size != SIZES["wide"]:  # Its words hold these two planes once.
            coefs = [[(b == k) + k % 2 * ((b == 0) - (b == 1)) for b in range(width)] for k in range(1, width)]
            x.coded = SimpleNamespace(coefs=coefs, planes=p.planes("codes", x.places, slots * (width - 1)))
        small = Table(p, "small", small_shape, *small_rows)
        noise(p, small.planes, 50 + layer)
        e.hash([x, small])

        x.powers = p.const([2**b for b in range(width)], plane=width)
        x.numbers = p.ints("numbers", (width + 9) // 8, a=shape[1], j2=shape[2], slot=slots, lane=32)
        p.values(x.numbers, x.planes, slots, [2**b for b in range(width)])
        t = Table(p, "repeats", (repeats, *shape[1:]), slots, width, rules)
        t.x = x
        p.copy(t.planes.split("place", j1=repeats, place=x.places), x.planes)
        self.tick("tick1", [t], lambda: (self.repeats_x(t, x), self.numbers_are_whole(x)))
        self.tick("tick2", [x, small], lambda: self.weights_agree(*weights))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out")
    parser.add_argument("--cards", type=int, default=8)
    parser.add_argument("--size", choices=SIZES, default="toy")
    parser.add_argument("--layers", type=int, default=2)
    parser.add_argument("--sides", type=int, default=1)
    parser.add_argument("--woven", action="store_true", help="dear bytes and short codes")
    parser.add_argument("--set", type=json.loads, default={}, help="other settings")
    parser.add_argument("--draw", type=int, nargs=2, help="a group's size and its draws")
    args = parser.parse_args()
    if args.draw:
        draws.pattern = lambda *_: args.draw
    size, toy = SIZES[args.size], args.size != "full"

    test = Test(
        Program("tick", args.cards, toy),
        size,
        sides=args.sides,
        **args.set,
        **dict(byte_price=10**6, code_bits=13) if args.woven else {},
    )
    for layer in range(args.layers):
        with test.p.tag(f"layer{layer}"):
            test.layer(layer)
    test.e.finish()
    setup = Program("tick setup", args.cards, toy)
    setup.header["running"] = running(test.e.settings)
    setup.header |= test.e.index.header | {"safeguard": test.p.header["safeguard"], "guarded": False}
    commit_stacks(setup, test.makers | test.e.index.makers)
    Path(args.out).mkdir(parents=True, exist_ok=True)
    setup.write(f"{args.out}/setup")
    test.p.write(f"{args.out}/program")
    thin.write(f"{args.out}/program")
    print(test.e.report())


if __name__ == "__main__":
    main()
