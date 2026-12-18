# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""tests/ops.py for the lines of spec/MACHINE.md, section 14, with the same options."""

import sys

import ops
from ops import (
    P,
    at,
    test_eq,
    test_fold,
    test_grids,
    test_large,
    test_large_fold,
    test_lazy,
    test_product,
    test_routed_fold,
)
from ops import test_spread, test_sum, test_sumcheck, test_vectors, test_wide


class Program(ops.Program):
    """Every line that can be late is, and its elements are residues."""

    def __init__(self, *args):
        self.prime = None
        super().__init__(*args)
        self.draw_prime()

    def draw_prime(self):
        self.prime = self.buffer("field", 4097, public=True)
        self.op("work", bits=0)
        self.op("prime", out=self.prime, first=self.getrandbits(40))

    def op(self, op, who=None, **fields):
        if self.prime and op in ("sum", "eq", "spread", "coins", "sumcheck", "spell"):
            fields["prime"] = self.prime
            if isinstance(fields.get("scale"), str):
                fields["scale"] = 1 - 2**53
        super().op(op, who, **fields)

    def filled(self, kind, n, each=False, public=False, digits=0, **args):
        if kind != "field" or not self.prime:
            return super().filled(kind, n, each, public, digits, **args)
        coins, out = (dict(b=self.buffer(kind, n, each, public), s=[1]) for _ in range(2))
        self.op("work", bits=0)
        self.op("coins", out=coins["b"], first=0)
        self.sum([n], out, coins, coins, add=False)
        return out["b"]

    def rescaled(self, terms, factor):
        self.sum([], out := self.zeros(1), terms, factor)
        return out if self.prime else terms

    def constants(self, data):
        self.op("const", out=(b := self.buffer("field", len(data), public=True)), data=[str(x) for x in data])
        return dict(b=b)


def test_prime(p):
    """Many primes. Under each, the products of residues at the edges, and a sum-check in both fields."""
    for _ in range(20):
        p.draw_prime()
        edges, powers = p.zeros(4 * 128), dict(b=p.prime)
        p.sum([4, 128], at(edges, 0, 128, 1), at(powers, 2047, 0, 1))
        p.sum([2, 128], at(edges, 0, 128, 1), at(powers, 2047, 0, 1), scale=-2)
        p.sum([2, 128], at(edges, 0, 256, 1), scale=-1)
        p.sum([512, 512], at(p.zeros(512**2), 0, 512, 1), at(edges, 0, 1, 0), at(edges, 0, 0, 1))
        for p.prime in p.prime, None:
            ops.sumcheck(p, 11, [([(2000, 0)], [("public", [0], False, 1), ("field", [0], True, 2)])])
        p.agree(powers)


def test_spell(p):
    edges = [0, 1, 2**126 - 1] + [2**k - d for k in (7, 8, 15, 31, 63, 64, 95, 119) for d in (0, 1)]
    inputs = [(p.constants(edges), len(edges), False), (p.spot("field", 1001, True, True), 1001, True)]
    for p.prime in p.prime, None:
        for x, n, each in inputs:
            p.op("tobits", out=p.buffer("bits", n // 32 * 32 + 64, each), in_=x, n=n)
            p.op("random", out=p.buffer("planes", n, each), label=p.fresh(), key="proof")
            for width, signed in ((width, signed) for width in (8, 16, 32, 64) for signed in (False, True)):
                out, w = p.spot("field", n, each, True), p.spot("field", 128 // width, public=True)
                p.op("spell", out=out, in_=x, w=w, n=n, width=width, signed=signed)
                p.agree(out)


def test_advice(p):
    edges = [0, 1, 2**125 - 1, 2**125, 2**126 - 1, P - 1, 2**128 - 2**112 - 1, 2**64]
    for A, chunks in (64, 3), (1024, 2):
        numbers = [p.filled("field", 32 * A * chunks, True) for _ in range(2)]
        p.op("copy", dims=[4 * A, 8], out=dict(b=numbers[0], s=[8, 1]), in_=ops.at(p.constants(edges), 0, 0, 1))
        sections = [{"in": name, "signed": signed} for name, signed in zip(numbers, (False, True))]
        p.op("advice", out=p.buffer("planes", 2 * 256 * A * chunks, True), q=dict(b=p.prime, o=4096), sections=sections)
        for s in sections:
            p.op(
                "digitsum",
                out=p.spot("field", 22 * chunks, True),
                in_=dict(b=s["in"]),
                wa=p.spot("field", A),
                wl=p.spot("field", 32),
                chunks=chunks,
                A=A,
                signed=s["signed"],
            )


def test_divide(p):
    divisors, p.prime = [dict(b=p.prime, o=4096), *(p.constants([x]) for x in (1, 3, 2**126 - 1))], None
    for by in divisors:
        for n, width in (1, 8), (5, 33), (64, 500), (128, 1024):
            for x in p.spot("field", 5 * n), p.constants([x for x in (0, 1, -1, P // 2, P // 2 + 1) for _ in range(n)]):
                p.op(
                    "divide",
                    out=p.spot("field", 5 * width),
                    rest=p.spot("field", 5),
                    in_=x,
                    by=by,
                    count=5,
                    n=n,
                    width=width,
                )


if __name__ == "__main__":
    sys.exit(ops.main(Program, globals()))
