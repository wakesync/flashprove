# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Small programs that try each instruction on awkward sizes.

    python3 tests/ops.py [NAME ...] [--cards 1 2 8] [--dir DIR] [--prover COMMAND] [--verifier COMMAND]

writes DIR/NAME.CARDS/{program, cpu.trace, cpu.proof}. --prover runs a second prover there and compares the two.
A test uses little but "noise" and its own instruction. With --closed or --verifier it becomes a whole proof: public
inputs are coins, the verifier compares its results with the prover's, and every sum-check's equation is checked.
"""

import argparse
import hashlib
import json
import math
import random
import re
import shlex
import struct
import subprocess
import sys
from itertools import accumulate, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "cpu"))
sys.path.append(str(ROOT))
import own
from diff import differences

P = 2**128 - 9 * 2**32 + 1


def log2(n):
    return (n - 1).bit_length()


def at(spot, offset=0, *strides):
    return {**spot, "o": spot.get("o", 0) + offset, **({"s": list(strides)} if strides else {})}


class Program(random.Random):
    """A program under construction. The verifier knows the buffers named v..., and runs the lines that use no others."""

    def __init__(self, name, cards, closed=False, seed=0):
        super().__init__(f"{name} {cards} {seed}")
        self.cards, self.closed, self.count, self.setup, self.files = cards, closed, 0, None, {}
        self.lines = [dict(format=4, name=name, cards=cards, toy=True, config={})]
        if closed and name != "seals":
            self.op("batch", count=1, salt=2**40, stacks=[])

    def text(self):
        return "".join(json.dumps(line) + "\n" for line in self.lines)

    def save(self, path):
        Path(path).write_text(self.text())

    def fresh(self):
        self.count += 1
        return self.count

    def flip(self, chance=0.5):
        return self.random() < chance

    def op(self, op, who=None, **fields):
        fields = {key.rstrip("_"): value for key, value in fields.items()}
        who = who or ("p" if re.search(r'"p\d+"', json.dumps(fields)) else "pv")
        self.lines.append(dict(op=op, who=who, tag=op, **fields))

    def buffer(self, kind, n=None, each=False, public=False, digits=0):
        name = ("v" if public and self.closed else "p") + str(self.fresh())
        self.lines.append(
            dict(op="buf", name=name, kind=kind, each=each)
            | ({"n": n} if n else {})
            | ({"digits": digits} if digits else {})
        )
        return name

    def filled(self, kind, n, each=False, public=False, digits=0, **args):
        b = self.buffer(kind, n, each, public, digits)
        if not (public and self.closed):
            args = dict(seed=self.fresh(), width=min(63, 8 * digits)) | args
            self.op("call", name="noise", args=args, bufs={"out": b}, writes=["out"])
            return b
        self.op("work", bits=0)
        if kind == "list":
            drawn = self.buffer("list", n * self.cards, public=True)
            self.op("const", out=drawn, data=[self.getrandbits(31) for _ in range(n * self.cards)])
            term = dict(view=dict(b=drawn, c=n * each, s=[1]), div=1, mod=args["bound"], mul=1)
            self.op("index", dims=[n], out=dict(b=b, s=[1]), o=0, s=[0], in_=[term])
        else:
            self.op("coins" if kind == "field" else "coinbits", out=b, first=self.fresh() << 32)
        return b

    def spot(self, kind, n, each=False, public=False, **more):
        """n entries inside a larger buffer of noise, so that a stray read or write shows."""
        step = dict(bits=32, planes=4, int=16).get(kind, 1)
        o = step * self.randrange(3)
        return dict(b=self.filled(kind, o + (n // step + 1) * step, each, public, **more), o=o)

    def view(self, kind, dims, each, public, uses=None, odd=True, depth=2, **more):
        """A view with strides on the dims that it uses. Odd ones are permuted, gapped, reversed or go through lists."""
        uses = [d for d in range(len(dims)) if self.flip(0.7)] if uses is None else uses
        v, size = dict(o=odd * self.randrange(3), s=[0] * len(dims)), 1
        for d in self.sample(uses, len(uses)) if odd else reversed(uses):
            v["s"][d] = size
            if odd and self.flip(0.15):
                v["s"][d], v["o"] = -size, v["o"] + size * (dims[d] - 1)
            size = size * dims[d] + (odd and self.flip(0.2))
        if odd and depth and self.flip(0.25):
            v["l"], v["ls"] = (
                self.view("list", dims, each is True and self.flip(), public, depth=depth - 1, bound=3),
                size,
            )
            size *= 3
        if each == "strided":
            v["c"], size = size, size * self.cards
        return dict(b=self.filled(kind, size + 2 * odd, each is True, public, **more), **v)

    def where(self):
        return self.choice([False, True, True, "strided"])

    def dims(self, most=5, volume=30000):
        while (
            math.prod(dims := self.choices([1, 2, 3, 5, 8, 17, 32, 33, 128, 1000, 4099], k=self.randint(0, most)))
            > volume
        ):
            pass
        return dims

    def sum(self, dims, out, *inputs, scale=1, add=True, who=None):
        self.op("sum", who, dims=dims, out=out, in_=list(inputs), scale=scale, add=add)

    def zeros(self, n, each=False, who="p"):
        b = self.buffer("field", n, each)
        self.op("zero", who, out=b)
        return dict(b=b)

    def rescaled(self, terms, factor):
        """The other open terms after a sum-check."""
        return terms

    def tell(self, spot, n, each=False):
        """Sends some of the prover's entries to a buffer of the verifier's."""
        sent, heard = self.zeros(n, each), self.zeros(n, each, "v")
        self.sum([n], at(sent, 0, 1), at(spot, 0, 1))
        self.op("send", "pv", in_=sent, n=n)
        self.sum([n], at(heard, 0, 1), at(sent, 0, 1), who="v")
        return heard

    def equal(self, provers, verifiers, n, each=False):
        heard = self.tell(provers, n, each)
        self.sum([n], at(heard, 0, 1), at(verifiers, 0, 1), scale=-1, who="v")
        self.op("check", "v", in_=heard, n=n)

    def agree(self, view):
        """In a closed program, checks that both sides hold the same in a public buffer."""
        if view["b"][0] == "v":
            b = next(line for line in reversed(self.lines) if line.get("name") == view["b"])
            whole = dict(b=b["name"])
            if b["kind"] == "list":
                low = dict(b=self.buffer("list", b["n"], b["each"], True), s=[1])
                self.op(
                    "index", dims=[b["n"]], out=low, o=0, s=[0], in_=[dict(view=at(whole, 0, 1), div=1, mod=251, mul=1)]
                )
                whole = dict(b=self.buffer("field", b["n"], b["each"], True))
                self.op(
                    "copy",
                    dims=[b["n"]],
                    out=at(whole, 0, 1),
                    in_=dict(b=self.filled("field", 251, public=True), s=[0], l=low, ls=1),
                )
            self.equal(whole, whole, b["n"], b["each"])


def test_noise(p):
    for each in False, True:
        for kind in "field", "planes", "raw":
            p.filled(kind, 1001, each)
        p.filled("bits", 96, each)
        p.filled("list", 77, each, bound=1000)
        for digits, width in (1, 1), (1, 8), (2, 10), (2, 16), (3, 24), (5, 37), (8, 63):
            p.filled("int", 333, each, digits=digits, width=width)


def test_const(p):
    for kind, data in ("field", [0, 1, -1, 2**52, str(P - 1), str(P + 5), str(-(2**100)), str(2**200)]), (
        "list",
        [0, 7, 2**32 - 1],
    ):
        p.op("const", out=(b := p.buffer(kind, len(data), public=True)), data=data)
        p.agree(dict(b=b))
    for kind in "field", "int", "planes", "list":
        p.op("zero", out=p.filled(kind, 101, p.flip(), digits=3 * (kind == "int"), bound=9))


def test_words(p):
    words = [sign * (2**bits - 1) for bits in range(1, 63) for sign in (1, -1)]
    p.files["program.words"] = bytes((x + 0x8080808080808080 >> 8 * d ^ 128) % 256 for d in range(8) for x in words)
    for bits in range(1, 63):
        p.op("words", out=p.spot("field", 2 * bits), first=0, n=2 * bits, bits=bits)


def test_coins(p):
    for bits, n, each in (0, 1, False), (1, 3, True), (5, 6, False), (10, 129, True), (17, 5001, False):
        p.op("send", "pv", in_=p.spot("field", n, each), n=n)
        p.op("work", bits=bits)
        p.op("coins", out=(coins := p.buffer("field", n, each, True)), first=n)
        p.op("coinbits", out=p.buffer("bits", 32 * n, each, True), first=2**40 + n)
        p.agree(dict(b=coins))
        for key in "proof", "weights":
            p.op("random", out=p.buffer("field", n, each), label=n, key=key)


def test_sum(p):
    """Sums of field views in every layout."""
    for _ in range(80):
        dims = p.dims()
        out = p.view("field", dims, p.where(), True)
        inputs = [p.view("field", dims, p.where(), True) for _ in range(p.randint(0, 6))]
        p.op(
            "sum",
            dims=dims,
            out=out,
            in_=inputs,
            scale=p.choice([1, 1, -1, 2**40, str(P - 7)]),
            add=p.flip(),
            sparse=p.flip(0.2),
        )
        p.agree(out)


def test_large(p):
    """Sums and copies that are large enough for a GPU's tiles and split totals."""
    for _ in range(120):
        while math.prod(dims := p.dims(4, 3 * 10**6)) < 300000:
            pass
        out, *inputs = [
            p.view("field", dims, p.where(), False, odd=p.flip()) for _ in range(p.choice([2, 3, 3, 3, 4, 5]))
        ]
        p.op("sum", dims=dims, out=out, in_=inputs, scale=p.choice([1, 1, -5]), add=p.flip())
        kind, axes = p.choice(["field", "int", "planes"]), range(len(dims))
        more = dict(odd=p.flip(0.3), digits=2 * (kind == "int"))
        p.op(
            "copy",
            dims=dims,
            out=p.view(kind, dims, True, False, axes, depth=0, **more),
            in_=p.view(kind, dims, True, False, **more),
        )


def test_fold(p):
    """Sums that read ints: first dense tensors under weights on some axes, then odd layouts."""
    shapes = [
        ([300, 640], [0]),
        ([300, 640], [1]),
        ([1, 5120], [0]),
        ([70001, 3], [1]),
        ([333, 131], [0]),
        ([64, 5, 128], [0, 2]),
        ([64, 5, 128], [1]),
        ([3, 256, 5, 128], [0, 1]),
        ([3, 256, 5, 128], [0, 3]),
        ([129, 1024], []),
    ]
    for dims, kept in shapes:
        for digits in 1, 2, 3:
            axes = list(range(len(dims)))
            x = p.view("int", dims, p.where(), False, axes, odd=False, digits=digits)
            weights = [p.view("field", dims, p.flip(), False, [d], odd=False) for d in axes if d not in kept]
            p.sum(dims, p.view("field", dims, p.flip(), False, kept, odd=False), x, *weights, add=p.flip())
    for _ in range(50):
        dims = p.dims()
        inputs = [p.view("int", dims, p.where(), False, digits=p.randint(1, 6)) for _ in range(p.randint(1, 3))]
        inputs += [p.view("field", dims, p.where(), False) for _ in range(p.randint(0, 3))]
        p.shuffle(inputs)
        p.op(
            "sum",
            dims=dims,
            out=p.view("field", dims, p.where(), False),
            in_=inputs,
            scale=p.choice([1, -3]),
            add=p.flip(),
            sparse=p.flip(0.2),
        )


def test_large_fold(p):
    """Sums over rows of ints that are large enough for the fast paths, under any weights."""
    for _ in range(60):
        run = p.choice(
            [[16], [32], [96], [128], [5, 32], [2, 3, 32], [8, 32], [272], [5, 128], [1024], [5120], [3, 70000]]
        )
        while (
            not 1e6
            < math.prod(dims := p.choices([2, 3, 5, 8, 17, 33, 128, 300, 1000, 4099], k=p.randint(1, 4)) + run)
            < 8e6
        ):
            pass
        rows, columns, digits = (
            range(len(dims) - len(run)),
            range(len(dims) - len(run), len(dims)),
            p.choice([1, 1, 2, 3, 12]),
        )

        def some(dims, chance=0.5):
            return [d for d in dims if p.flip(chance)]

        def view(kind, uses, listed, odd=False, **more):
            v = p.view(kind, [7] + dims, True, False, [0] * listed + [d + 1 for d in uses], odd, depth=0, **more)
            picks = (
                dict(l=p.view("list", dims, True, False, some(rows), depth=0, bound=7), ls=v["s"][0]) if listed else {}
            )
            return v | picks | dict(s=v["s"][1:])

        outer = p.flip(0.6)
        inputs = [view("int", some(rows, 0.9) + list(columns), p.flip(0.15) and digits < 4, digits=digits)]
        for kind in p.choices(["field", "field", "int"], k=p.randint(0, 3)):
            uses = some(rows) if p.flip(0.85 if outer else 0.3) else some(rows, 0.15) + some(columns, 0.8)
            inputs.append(view(kind, uses, p.flip(0.15), True, digits=2 * (kind == "int")))
        if sparse := p.flip(0.3):
            uses, step = some(rows, 0.8), p.choice([2, 7, 31])
            inputs.append(view("field", uses, False))
            n = -(-math.prod(dims[d] for d in uses) // step)
            p.op("zero", out=inputs[-1]["b"])
            p.sum([n], at(inputs[-1], 0, step), at(p.spot("field", n, True), 0, 1))
        p.shuffle(inputs)
        out = view("field", some(rows, 0.3) + list(columns) if outer else some(rows, 0.85), p.flip(0.3), p.flip(0.4))
        p.op("sum", dims=dims, out=out, in_=inputs, scale=p.choice([1, -3]), add=p.flip(), sparse=sparse)


def test_vectors(p):
    """Several vectors of weights on one tensor, along either side."""
    for vectors, rows, columns, digits in (
        (1, 1, 2**20, 1),
        (2, 1001, 5120, 3),
        (3, 333, 2064, 1),
        (2, 40000, 2048, 2),
        (5, 9999, 160, 6),
        (2, 17, 2**17, 1),
    ):
        dims = [vectors, rows, columns]
        x = p.view("int", dims, True, False, [1, 2], False, digits=digits)
        for summed in 1, 2:
            p.sum(
                dims,
                p.view("field", dims, True, False, [0, 3 - summed], False),
                x,
                p.view("field", dims, True, False, [0, summed], False),
                add=p.flip(),
            )
        out = at(p.zeros(7 * vectors * columns, True), 0, 7 * columns, 0, 1) | dict(
            l=p.view("list", dims, True, False, [1], False, bound=7), ls=columns
        )
        p.sum(dims, out, x, p.view("field", dims, True, False, [0, 1], False))


def test_routed_fold(p):
    """Each row goes to several listed places, which often repeat. Try it with --padding skip too."""
    for dims, bound in ([999, 18, 512], 3), ([2000, 5, 272], 1), ([300, 9, 1024], 40):
        picks = p.view("list", dims, True, False, [0, 1], False, bound=bound)
        out = at(p.zeros(bound * dims[2], True), 0, 0, 0, 1) | dict(l=picks, ls=dims[2])
        p.sum(
            dims,
            out,
            p.view("int", dims, True, False, [0, 2], False, digits=1),
            *(p.view("field", dims, True, False, [d], False) for d in (0, 1)),
        )


def test_copy(p):
    for kind in ["field", "int", "planes", "list"] * 12:
        dims, each, public = p.dims(), p.where(), kind in ("field", "list")
        more = dict(digits=p.randint(1, 4) * (kind == "int"), bound=2**32 - 1)
        out = p.view(kind, dims, each, public, range(len(dims)), depth=0, **more)
        p.op("copy", dims=dims, out=out, in_=p.view(kind, dims, each and p.where(), public, **more))
        p.agree(out)


def test_index(p):
    for _ in range(30):
        dims, each = p.dims(), p.flip()
        out = p.view("list", dims, each, True, range(len(dims)), depth=0, bound=99)
        terms = [
            dict(
                view=p.view("list", dims, each and p.where(), True, bound=100000),
                div=p.choice([1, 3, 32]),
                mod=p.choice([0, 5, 64]),
                mul=p.choice([1, -2, 1000]),
            )
            for _ in range(p.randint(0, 3))
        ]
        p.op("index", dims=dims, out=out, o=10**6, s=[p.randint(-9, 99) for _ in dims], in_=terms)
        p.agree(out)


def test_eq(p):
    for n in 1, 2, 3, 5, 32, 33, 1000, 1024, 4097, 300001:
        out = p.spot("field", n, each := p.flip(), True)
        p.op("eq", out=out, n=n, r=p.spot("field", log2(n), each and p.flip(), True))
        p.agree(out)


def test_bitweights(p):
    for n in 1, 31, 32, 33, 1000, 40001:
        out = p.spot("field", n, each := p.flip(), True)
        p.op("bitweights", out=out, n=n, bits=p.spot("bits", n, each, True), w=p.spot("field", 128, False, True))
        p.agree(out)


def test_powers(p):
    for length, t in (1, 1), (2, 2), (33, 5), (1000, 2), (4099, 131), (40001, 17), (600001, 19):
        for points in dict(x=p.spot("field", t, False, True)), dict(
            pos=p.spot("list", t, False, True, bound=2**17), n=2**17
        ):
            out = p.spot("field", length, each := p.flip(), True)
            p.op(
                "powers",
                out=out,
                len=length,
                t=t,
                w=p.spot("field", t, each and p.flip(), True),
                add=p.flip(),
                **points,
            )
            p.agree(out)


def test_spread(p):
    for n in 1, 7, 1000, 20001:
        p.op("spread", out=(out := p.spot("field", n, True, True)), in_=p.spot("field", n * p.cards, True, True), n=n)
        p.agree(out)


def test_addresses(p):
    for rows, run, cells, shift, bits in (1, 1, 1, 0, 1), (7, 5, 70, 2, 3), (67, 8, 3, 0, 2), (100, 512, 1000, 3, 7):
        n = rows * run
        raw, addresses = dict(b=p.filled("list", n, bound=cells * p.cards), s=[1]), dict(b=p.buffer("list", n))
        p.op(
            "index",
            dims=[n],
            out=at(addresses, 0, 1),
            o=0,
            s=[0],
            in_=[dict(view=raw, div=1, mod=cells, mul=1), dict(view=raw, div=cells, mod=8, mul=2 ** log2(cells))],
        )
        p.op(
            "scatter",
            out=p.spot("field", cells, True),
            len=cells,
            in_=addresses,
            n=n,
            high=p.spot("field", rows),
            low=p.spot("field", run),
            run=run,
            busy=cells // 2,
        )
        digits = dict(in_=p.spot("list", n, True, bound=2**30), n=n, shift=shift, bits=bits)
        p.op("hot", out=p.spot("int", n + 8 << bits, True, digits=1), stride=n + 8, **digits)
        p.op("pick", out=p.spot("field", n, True), table=p.spot("field", 2**bits), **digits)


def committed_rows(p, shapes, tails):
    parts = []
    for digits, rows, length in shapes:
        stride, each = length + p.choice([0, 0, 16, 3]), p.flip(0.7)
        spot = p.spot("int" if digits else "field", rows * stride * (1 if each else p.cards), each, digits=digits)
        parts.append(dict(spot, c=0 if each else rows * stride, rows=rows, len=length, stride=stride))
    return dict(parts=parts, tail=p.spot("field", tails * sum(part["rows"] for part in parts), True), tails=tails)


def commitment(p, R):
    return dict(tree=p.buffer("tree"), z=p.spot("field", 2, False, True), answers=p.spot("field", 2 * R, True, True))


def salt(p):
    return dict(salt=p.fresh()) if p.flip() else {}


def open_rows(p, rows, held, R, n, t, others=(), skip=0, **more):
    pos, cols = p.buffer("list", t, public=True), dict(b=p.buffer("field", R * t, True))
    p.op("work", bits=3)
    for other in *others, {}:
        p.op("open", "pv", tree=held["tree"], rows=R, n=n, t=t, first=7, pos=pos, cols=cols, **more | other)
    if p.closed:  # one random combination of the positions and the outside points, for each row
        w, weights, ours, theirs = (
            p.spot("field", t + 2, False, True),
            p.zeros(n),
            p.zeros(R, True),
            p.zeros(R, True, "v"),
        )
        p.op("powers", out=weights, len=n, t=t, w=w, add=True, pos=dict(b=pos), n=n)
        p.op("powers", out=weights, len=n, t=2, w=at(w, t), add=True, x=held["z"])
        if skip:
            p.op("powers", out=(ahead := p.zeros(skip)), len=skip, t=2, w=at(w, t), add=True, x=held["z"])
            p.sum([skip], at(weights, 0, 1), at(ahead, 0, 1), scale=-1)
        tails, first = rows["tails"], 0
        p.sum([R, tails], at(ours, 0, 1, 0), at(rows["tail"], 0, tails, 1), at(weights, 0, 0, 1))
        for part in rows["parts"]:
            entries = dict(b=part["b"], o=part["o"], c=part["c"], s=[part["stride"], 1])
            p.sum([part["rows"], part["len"]], at(ours, first, 1, 0), entries, at(weights, tails, 0, 1))
            first += part["rows"]
        p.sum([R, t], at(theirs, 0, 1, 0), at(cols, 0, t, 1), at(w, 0, 0, 1), who="v")
        p.sum([R, 2], at(theirs, 0, 1, 0), at(held["answers"], 0, 2, 1), at(w, t, 0, 1), who="v")
        p.equal(ours, theirs, R, True)


def test_commit(p):
    for n, tails, t, shapes in [
        (8, 1, 9, [(0, 1, 3)]),
        (64, 7, 3, [(0, 7, 25)]),
        (1024, 44, 40, [(0, 3, 468), (0, 5, 1)]),
        (2048, 9, 5, [(0, 70, 1000)]),
        (4096, 124, 120, [(1, 9, 640), (0, 4, 901), (2, 2, 33)]),
        (2**15, 244, 240, [(0, 17, 16000)]),
        (2**17, 244, 240, [(0, 2, 30001), (3, 1, 2**15)]),
    ]:
        rows, R = committed_rows(p, shapes, tails), sum(shape[1] for shape in shapes)
        p.op("commit", "pv", n=n, skip=tails // 2, **rows, **(held := commitment(p, R)), **(salted := salt(p)))
        open_rows(p, rows, held, R, n, t, skip=tails // 2, **salted)


def test_blocks(p):
    """Dropped code words, encoded in blocks that are shorter or longer than the rows."""
    for n, block, tails, t, shapes in [
        (64, 2**18, 4, 9, [(0, 1, 30)]),
        (2**13, 2**18, 7, 300, [(0, 2, 5000), (2, 1, 33)]),
        (2**19, 2**18, 44, 40, [(0, 2, 9001)]),
        (2**21, 2**19, 8, 5, [(0, 3, 2**17), (1, 1, 9)]),
        (2**20, 2**18, 80, 75, [(1, 5, 600001), (0, 2, 2**18)]),
    ]:
        rows, R = committed_rows(p, shapes, tails) | salt(p), sum(shape[1] for shape in shapes)
        p.op("commit", "pv", n=n, drop=True, block=block, **rows, **(held := commitment(p, R)))
        p.op("work", bits=3)
        p.op(
            "open",
            "pv",
            tree=held["tree"],
            rows=R,
            n=n,
            t=t,
            first=p.fresh() << 32,
            pos=p.buffer("list", t, public=True),
            cols=dict(b=p.buffer("field", R * t, True)),
            **rows,
        )


def test_woven(p):
    """Rows across the cards. n is a card's number of points."""
    for n, tails, t, shapes, form in [
        (2, 1, 5, [(0, 1, 1)], {}),
        (1024, 12, 70, [(0, 7, 400)], {}),
        (64, 4, 9, [(0, 8, 30)], dict(drop=True)),
        (2**13, 40, 700, [(0, 14, 5000), (1, 1, 333)], dict(drop=True)),
        (2**19, 8, 40, [(0, 7, 300000), (0, 2, 0), (0, 1, 56)], dict(drop=True)),
        (2**21, 8, 190, [(0, 1, 99), (0, 2, 324000)], dict(drop=True, block=2**20)),
        (2**20, 8, 190, [(0, 1, 99), (0, 2, 648000)], dict(drop=True, block=2**19)),
    ]:
        rows, R = committed_rows(p, shapes, tails) | dict(n=n * p.cards, woven=True) | salt(p), sum(
            shape[1] for shape in shapes
        )
        tree, z, pos = p.buffer("tree"), p.spot("field", 2, False, True), p.buffer("list", t, public=True)
        p.op("commit", "pv", tree=tree, z=z, answers=p.spot("field", 2 * R, False, True), skip=tails - 1, **rows, **form)
        p.op("work", bits=3)
        p.op(
            "open",
            "pv",
            tree=tree,
            rows=R,
            t=t,
            first=p.fresh() << 32,
            pos=pos,
            cols=dict(b=p.buffer("field", R * t, False)),
            **rows,
            **{key: form[key] for key in form if key != "drop"},
        )
        length, w = min(n, 3000), p.spot("field", t, False, True)
        out = p.zeros(length, True)
        p.op("powers", out=out, len=length, t=t, w=w, add=False, pos=dict(b=pos), n=n * p.cards, woven=True)
        p.op("powers", out=out, len=length, t=2, w=w, add=True, x=z, woven=True)


def test_weights(p):
    cases = [
        (64, 8, 3, [(1, 3, 24)]),
        (2048, 256, 21, [(1, 40, 768), (2, 3, 128), (0, 1, 5)]),
        (2**16, 4096, 130, [(1, 9, 20480), (2, 2, 28672)]),
        (2**19, 68, 20, [(1, 2, 300000), (7, 2, 70004), (3, 3, 20001), (0, 1, 99)]),
    ]
    all_rows = [committed_rows(p, shapes, tails) for _, tails, _, shapes in cases]
    p.setup = Program("setup", p.cards)
    p.setup.lines, p.setup.count = p.lines[:], p.count
    for rows, (n, _, t, shapes) in zip(all_rows, cases):
        R, length = sum(shape[1] for shape in shapes), max(shape[2] for shape in shapes)
        members = [
            dict(stack=f"rows{n}", keep=f"rows{n}-{i}", start=i * R, total=3 * R, salt=n, block=2**18) for i in range(3)
        ]
        held, leaves = commitment(p.setup, 3 * R), p.setup.buffer(
            "raw", (64 if p.cards == 8 else 176) * n // p.cards, True
        )
        for member in members:
            p.setup.op("commit", n=n, z=held["z"], leaves=leaves, **member, **rows)
        for i in range(3):
            p.setup.op("evaluate", n=n, z=held["z"], answers=at(held["answers"], 2 * R * i), **rows)
        p.setup.op("save", stack=f"rows{n}", total=3 * R, tails=rows["tails"], in_=held["answers"])
        *others, own = (members[i] | dict(stack=f"master/rows{n}") for i in (2, 0, 1))
        p.op("given", "pv", **own, rows=R, n=n, tails=rows["tails"], len=length, **(held := commitment(p, R)))
        open_rows(p, rows, held, R, n, t, [other | dict(more=True) for other in others], **own, **rows)


def test_foldrows(p):
    for tails, shapes in [
        (5, [(0, 3, 11), (5, 2, 700)]),
        (1024, [(4, 270, 4096), (1, 3, 64), (5, 9, 2048), (8, 2, 512)]),
        (8, [(4, 2, 600_000 * p.cards), (3, 1, 1024)]),
        (4, [(1, 41, 8192), (3, 2, 512), (2, 20, 9216)]),
        (12, [(1, 301, 2500), (2, 19, 2048), (3, 1, 36)]),
    ]:
        rows, R = committed_rows(p, shapes, tails), sum(shape[1] for shape in shapes)
        for part in rows["parts"] * (tails % 4 == 0):
            part.update(stride=part["len"], c=part["c"] // 4 * 4)
        run = -(-(tails + max(shape[2] for shape in shapes)) // (4 * p.cards)) * 4
        p.op(
            "foldrows",
            out=p.spot("field", 2 * run, True),
            w=p.spot("field", 2 * R, True),
            n=run * p.cards,
            add=p.flip(),
            **rows,
        )
        p.op(
            "foldrows",
            out=p.spot("field", 2 * run * p.cards, True),
            w=p.spot("field", 2 * R),
            n=run * p.cards**2,
            add=p.flip(),
            parts=rows["parts"],
            across=True,
        )


def test_padding(p):
    for each, own, room in (
        (True, [3, 20], [4, 32]),
        (False, [300, 5000], [400, 5120]),
        (True, [1000, 5120], [1000, 5120]),
    ):
        blocks = [p.randrange(-1, 2) for _ in range(p.cards - 1)] + [1]
        n = p.cards * room[0] * room[1] // (p.cards if each else 1)
        b, sums = p.buffer("int", n, each, digits=1), p.zeros(n // room[1], True)
        p.files[b] = p.randbytes(2 * own[0] * own[1])
        p.lines[0]["config"].setdefault("padding", {})["padded" + b] = dict(file=b, own=own, room=room, blocks=blocks)
        for name in "fetch", "await":
            p.op("call", name=name, args=dict(file="padded" + b), bufs={"out": b}, writes=["out"])
        p.sum(
            [n // room[1], room[1]],
            at(sums, 0, 1, 0),
            at(dict(b=b), 0, room[1], 1),
            at(p.spot("field", room[1]), 0, 0, 1),
        )
        p.op("send", "pv", in_=sums, n=n // room[1])


def test_fetch(p):
    for kind, digits, n, each in (
        ("int", 1, 4096, True),
        ("int", 2, 1001, True),
        ("int", 3, 77, False),
        ("raw", 0, 50000, False),
    ):
        b = p.buffer(kind, n, each, digits=digits)
        p.files[b] = p.randbytes(n * max(1, digits) * (p.cards if each else 1))
        p.op("call", name="fetch", args=dict(file=b), bufs={"out": b}, writes=["out"])
        p.op("call", name="await", args={}, bufs={"out": b}, writes=["out"])


def run_sumcheck(p, op, total, bare=False, **fields):
    """Returns r, coef, the prover's running total of the open terms (the masks' and a spare one), and phi."""
    masks, maskw, r, coef = p.spot("field", 800), *(p.spot("field", n, False, True) for n in (800, 64, 64))
    terms, phi = None, dict(b=p.buffer("field", 1))
    if p.closed:
        terms = p.spot("field", 1)
        p.sum([], total, terms)
        phi = p.tell(total, 1)
    fields |= {} if bare else dict(masks=masks, maskw=maskw)
    p.op(op, "pv", work=p.choice([0, 4, 10]), phi=phi, r=r, coef=coef, **fields)
    if p.closed:  # the instruction sets only the first entries of maskw
        p.lines.insert(-1, dict(op="zero", who="pv", tag="zero", out=maskw["b"]))
        terms = p.rescaled(
            terms, at(coef, sum(v.get("secret", 0) for S in fields.get("summands", ()) for v in S["in"]))
        )
        p.sum([800], at(terms, 0, 0), at(masks, 0, 1), at(maskw, 0, 1))
        for spot in maskw, r, coef:
            p.agree(spot)
    return r, coef, terms, phi


def sumcheck(p, rounds, summands, bare=False):
    """A summand is ([(n, at)], operands), an operand (kind, the dims that it has, where it lies, pow)."""
    rounds, total, lines, secrets = rounds + log2(p.cards), p.closed and p.zeros(1), [], []
    for dims, operands in summands:
        sizes, views = [n for n, _ in dims], []
        for kind, uses, each, power in operands:
            v = p.view(
                "int" if kind == "int" else "field",
                sizes,
                each,
                kind == "public",
                uses,
                p.flip(0.5 if math.prod(sizes) < 5000 else 0.2),
                0,
                digits=p.randint(1, 4) * (kind == "int"),
            )
            views.append(v)
            secrets += [(dims, uses, each, v)] * (kind != "public")
        marked = [dict(v, secret=x[0] != "public", pow=x[3]) for v, x in zip(views, operands)]
        lines.append({"dims": [dict(n=n, at=a) for n, a in dims], "in": marked})
        if p.closed:
            p.sum(sizes, at(total, 0, *[0] * len(dims)), *[v for v, x in zip(views, operands) for _ in range(x[3])])
    r, coef, terms, phi = run_sumcheck(p, "sumcheck", total, bare, rounds=rounds, summands=lines)
    if p.closed:
        for u, (dims, uses, each, v) in enumerate(secrets):
            none, weights = [0] * len(dims), []
            for d, (n, first) in enumerate(dims + [(p.cards, rounds - log2(p.cards))]):
                if d in uses or (d == len(dims) and each):
                    p.op("eq", out=(w := p.zeros(n)), n=n, r=at(r, first))
                    weights.append(dict(w, c=int(d == len(dims)), s=[int(d == e) for e in range(len(dims))]))
            p.sum(
                [n if d in uses else 1 for d, (n, _) in enumerate(dims)],
                at(terms, 0, *none),
                v,
                at(coef, u, *none),
                *weights,
            )
        p.equal(terms, phi, 1)


def test_bare(p):
    test_sumcheck(p, True)


def test_sumcheck(p, bare=False):
    """A linear term, an inner product, a sheet with squares, then random mixtures."""
    for n in 2, 5, 5120, 70001:
        one = [(n, 0)]
        sumcheck(p, log2(n), [(one, [("public", [0], False, 1), ("field", [0], True, 1)])], bare)
        sumcheck(p, log2(n), [(one, [("field", [0], False, 1), ("field", [0], False, 1)])], bare)
        sumcheck(p, log2(n), [(one, [("public", [0], True, 1), ("field", [0], True, power)]) for power in (1, 2)], bare)
    for _ in range(30):
        summands, rounds = [], 1
        for _ in range(p.randint(1, 4)):
            dims, first = [], 0
            for n in p.dims(3, 5000):
                first += p.choice([0, 0, 2])
                dims.insert(0, (n, first))
                first += log2(n)
            kinds = [p.choice(["field", "field", "int"])] + p.choices(
                ["public", "public", "field", "int"], k=p.randint(0, 3)
            )
            owners = [p.randrange(len(kinds)) for _ in dims]
            operands = [
                (
                    kind,
                    [d for d in range(len(dims)) if owners[d] == i or p.flip()],
                    p.flip(0.6) and p.where(),
                    1 + (i == 0 and p.flip(0.2)),
                )
                for i, kind in enumerate(kinds)
            ]
            summands.append((dims, p.sample(operands, len(operands))))
            rounds = max(rounds, first)
        sumcheck(p, rounds, summands, bare)


def test_grids(p):
    """Sum-checks that are large enough for a thread a cell, then one with many summands and one of high degree."""

    def summand(sizes, *operands):
        dims = [(n, sum(map(log2, sizes[d + 1 :]))) for d, n in enumerate(sizes)]
        return dims, [
            (dict(w="public", x="field", i="int")[x[0]], [int(d) for d in x[1:].rstrip("^")], True, 1 + x.endswith("^"))
            for x in operands
        ]

    for summands in (
        [summand([211, 1301], "w0", "w1", "x01", "x01"), summand([300, 1000], "w1", "w0^", "x01")],
        [summand([70001, 2], "w1", "w0", "x01^"), summand([9001, 32], "w1", "x01", "x01")],
        [summand([7, 8, 5, 1024], "w0", "w12", "x0123", "x013"), summand([500, 600], "x0", "x1")],
        [
            summand([9, 1100, 20], "w", "w0", "w1", "w2", "x012", "x012"),
            summand([3000, 33, 2], "w0", "w1", "w2", "x012", "i012"),
        ],
        [summand([200001], "w0", "w", "i0"), summand([999, 50, 2], "w1^", "w2^", "w0", "w0^", "i012")],
        [summand([130, 777], "w0", "x01", "x01", "x01"), summand([100000], "x0")],
        [summand([30000, 22], "w0", "w1", "x01", "i01", "x01"), summand([9000, 64], "w0", "w1^", "i01", "x01")],
        [summand([9000, 50, 2], "w0", "w1", "x012^", "x012"), summand([9000, 50, 2], "w2", "w12", "x012", "x012")],
        [summand([p.randint(1, 3000)], "w0", "x0", "x0") for _ in range(30)],
        [summand([5, 300], "w01^", "x01^", "x1^", "x01^", "x0^", "x01^", "w1^", "x01^")],
    ):
        sumcheck(p, max(dims[0][1] + log2(dims[0][0]) for dims, _ in summands), summands)


def test_product(p):
    """Sum-checks on entrywise products of int tensors, under one weight an axis."""
    for rows, columns in (1, 64), (37, 128), (300, 640), (1025, 96), (64, 4096):
        dims = [(rows, log2(columns)), (columns, 0)]
        weights, x, square = (
            [("public", [0], "strided", 1), ("public", [1], False, 1)],
            ("int", [0, 1], True, 1),
            ("int", [0, 1], True, 2),
        )
        for products in [[x, x]], [[square]], [[x, x], [x]], [[x, ("int", [0], True, 1), ("int", [1], False, 1)]]:
            sumcheck(p, log2(rows) + log2(columns), [(dims, weights + product) for product in products])


def test_slopes(p):
    test_widths(p, slopes=True)


def test_widths(p, slopes=False):
    """Products of every two widths, on the least and the largest values, under weights on various axes."""

    def extremes(n, digits):
        out, ones = dict(b=p.buffer("int", n, True, digits=digits)), (256**digits - 1) // 255
        p.op(
            "values",
            out=out,
            planes=p.spot("planes", n // 8, True),
            places=n // 32,
            R=4,
            slots=1,
            width=1,
            coefs=[255 * ones],
            c0=-128 * ones,
        )
        return out

    for widths in (
        [(a, b) for a in range(1, 7) for b in range(1, 7)]
        + [(a,) for a in range(1, 8)] * 4
        + [(3,), (5,), (7,), (7,)] * 16
    ):
        sizes = p.choice(
            [[64, 3, 32], [63, 4, 32], [95, 3, 128], [62, 2, 48], [9, 2, 2048], [33, 20, 64], [7, 40, 48], [5, 37, 32]]
        )
        axes = p.choice([[[0], [1], [2]], [[0, 1], [2]], [[0], [1, 2]], [[0, 1], [1, 2]], [[0], [1]], [[0]], []])
        if slopes:
            if len(widths) == 1:
                continue
            widths, sizes = [1 + d % 3 for d in widths], p.choice(
                [[1100, 2, 32], [63, 4, 32], [5, 37, 32], [3, 128, 32]]
            )
            axes = p.choice([[[0], [1], [2]], [[0], [1], [2]], [[0, 1], [2]], [[0], [1]], [[2]], []])
        first = [log2(sizes[1]) + log2(sizes[2]), log2(sizes[2]), 0]
        operands = [p.view("field", sizes, False, True, uses, False, 0) for uses in axes]
        operands += [dict(p.view("field", sizes, True, False, [0], False, 0), secret=True)] * p.flip()
        operands += [
            dict(extremes(math.prod(sizes), d), s=[sizes[1] * sizes[2], sizes[2], 1], secret=True, pow=2 // len(widths))
            for d in widths
        ]
        summand = {"dims": [dict(n=n, at=a) for n, a in zip(sizes, first)], "in": operands}
        run_sumcheck(
            p,
            "sumcheck",
            p.zeros(1),
            rounds=first[0] + log2(sizes[0]) + log2(p.cards),
            **dict(summands=[summand | {"slopes": True}], steep=17) if slopes else dict(summands=[summand]),
        )


def test_wide(p):
    """Any finite bfloat16 numbers, in both kinds of fold, as weights, and in sum-checks."""

    def numbers(dims, uses):
        v = p.view("int", dims, True, False, uses, False, digits=15)
        next(line for line in p.lines if line.get("name") == v["b"])["bf16"] = [133]
        return v

    for dims, kept in (
        ([9, 7], [0]),
        ([3000, 656], [1]),
        ([3000, 1024], [0]),
        ([70001, 32], [0]),
        ([300, 9, 528], [0, 1]),
        ([300, 9, 528], [1, 2]),
    ):
        weights = [p.view("field", dims, False, False, [d], False) for d in range(len(dims)) if d not in kept]
        p.sum(
            dims,
            p.view("field", dims, True, False, kept, False),
            numbers(dims, range(len(dims))),
            numbers(dims, [len(dims) - 2]),
            *weights,
        )
    for dims in [48, 16, 24, 128], [7, 5, 3, 20000]:
        p.sum(
            dims,
            p.view("field", dims, True, False, [0, 2, 3], False),
            numbers(dims, [0, 1]),
            p.view("field", dims, True, False, [2, 1, 3], False),
        )
    for sizes in [3, 2], [700, 96], [600, 1024]:
        weights = [p.view("field", sizes, False, True, [d], False) for d in (0, 1)]
        other = p.view("int", sizes, True, False, [0, 1], False, digits=6)
        for secrets, public in ([numbers(sizes, [0, 1]) | dict(pow=2)], weights[:1]), (
            [numbers(sizes, [0, 1]), other],
            weights,
        ):
            summand = {
                "dims": [dict(n=sizes[0], at=log2(sizes[1])), dict(n=sizes[1], at=0)],
                "in": public + [v | dict(secret=True) for v in secrets],
            }
            run_sumcheck(p, "sumcheck", p.zeros(1), rounds=sum(map(log2, [*sizes, p.cards])), summands=[summand])


def numbered(tables, block=32):
    """Numbers the tables' places, and returns the line's fields."""
    count = 0
    for t in tables:
        t.update({"J1": 1, "A": t.get("places"), "J2": 1} | t, first=count)
        count += t["J1"] * t["J2"] * -(-t["A"] // block) * block
    return dict(tables=tables, block=block, numbers=count)


def by_number(p, shards, count, block=32):
    """A shared array from the cards' runs of every block."""
    run, whole = block // p.cards, p.zeros(count)
    p.sum([count // block, run], dict(whole, c=run, s=[block, 1]), at(shards, 0, run, 1))
    return whole


def test_along(p):
    test_lanes(p, True)


def carried(p, n, k):
    """Samples that go along with k rounds. Returns the line's fields, and a check that first values and slopes lead to the values at r."""
    values, pads = p.spot("field", n << k), p.spot("field", k * n)
    point, told = (p.spot("field", n * k, False, True) for _ in range(2))

    def check(r):
        ours, theirs, eq = p.zeros(n), p.zeros(n, who="v"), p.zeros(1 << k)
        for j in range(n):
            for x, scale in (r, 1), (at(point, j * k), -1):
                p.op("eq", out=eq, n=1 << k, r=x)
                p.sum([1 << k], at(ours, j, 0), at(values, j << k, 1), at(eq, 0, 1), scale=scale)
        for out, slopes, who in (ours, pads, "p"), (theirs, told, "v"):
            p.sum([k, n], at(out, 0, 0, 1), at(slopes, 0, n, 1), at(r, 0, 1, 0), who=who)
            p.sum([k, n], at(out, 0, 0, 1), at(slopes, 0, n, 1), at(point, 0, 1, k), scale=-1, who=who)
        p.equal(ours, theirs, n)

    return dict(along=n, values=values, at=point, pads=pads, told=told), check


def test_lanes(p, along=False):
    for shapes in (
        [(8, 1, 1, 4)],
        [(1, 8, 1, 384), (3, 5, 8, 20)],
        [(2, 33, 4, 252), (1, 1, 24, 132), (1, 1000, 1, 256)],
        [(40, 7, 5, 300), (3, 9, 8, 200), (1, 70, 4, 232), (8, 5, 1, 148), (1, 7, 8, 140)],
    ):
        lam, cardw, total = (
            p.spot("field", 384, False, True),
            p.spot("field", p.cards, False, True),
            p.closed and p.zeros(1),
        )
        tables = [
            dict(
                planes=p.spot("planes", J1 * A * J2 * R, True),
                J1=J1,
                A=A,
                J2=J2,
                R=R,
                k=p.spot("field", 2, False, True),
                omega=p.spot("field", J1 * J2, False, True),
                v=p.spot("field", 32 * A, False, True),
            )
            for J1, A, J2, R in shapes
        ]
        for table in [] if p.closed else tables:
            claims = [
                dict(wa=p.spot("field", table["A"]), wl=p.spot("field", 32)) for _ in range(p.choice([0, 1, 5, 33]))
            ]
            table.update(mix=p.spot("field", 1 + len(claims)), claims=claims, twice=p.flip())
        tables[0]["v"] = max(tables, key=lambda table: table["A"])["v"]

        def add_table(out, table, f, lanes, v, card_weight):
            dims, none, J2 = [table["J1"], table["A"], table["J2"], lanes], [0] * 4, table["J2"]
            out = at(out, 0, *none)
            p.sum(dims, out, at(table["k"], 0, *none), f, f)
            p.sum(dims, out, at(table["k"], 1, *none), f)
            p.sum(dims, out, at(card_weight, 0, *none), at(table["omega"], 0, J2, 0, 1, 0), at(v, 0, 0, lanes, 0, 1), f)

        for table, (J1, A, J2, R) in zip(tables, shapes) if p.closed else []:
            n = 32 * J1 * A * J2
            f, bit = p.zeros(n, True), dict(b=p.buffer("int", n, True, digits=1))
            for row in range(R):
                p.op(
                    "values",
                    out=bit,
                    planes=table["planes"],
                    places=n // 32,
                    R=R,
                    slots=1,
                    width=row + 1,
                    coefs=[0] * row + [1],
                    c0=0,
                )
                p.sum([n], at(f, 0, 1), at(bit, 0, 1), at(lam, row, 0))
            add_table(total, table, at(f, 0, A * J2 * 32, J2 * 32, 32, 1), 32, table["v"], dict(cardw, c=1))
        fields = numbered(tables)
        fields["numbers"] += 32
        out = p.spot("field", fields["numbers"] // p.cards, True)
        more, check = carried(p, p.choice([1, 11, 14]), 5 + log2(p.cards)) if along else ({}, lambda r: None)
        r, coef, terms, phi = run_sumcheck(p, "lanes", total, **fields, **more, lambda_=lam, cardw=cardw, out=out)
        if p.closed:
            check(r)
            eq_lane, eq_card, card_weight, total = p.zeros(32), p.zeros(p.cards), p.zeros(1), p.zeros(1)
            p.op("eq", out=eq_lane, n=32, r=r)
            p.op("eq", out=eq_card, n=p.cards, r=at(r, 5))
            p.sum([p.cards], at(card_weight, 0, 0), at(eq_card, 0, 1), at(cardw, 0, 1))
            u = by_number(p, out, fields["numbers"])
            for table, (J1, A, J2, _) in zip(tables, shapes):
                v, pitch = p.zeros(A), -(-A // 32) * 32
                p.sum([A, 4, 8], at(v, 0, 1, 0, 0), at(table["v"], 0, 32, 8, 1), at(eq_lane, 0, 0, 1, 4))
                add_table(total, table, at(u, table["first"], J2 * pitch, 1, pitch, 0), 1, v, card_weight)
            p.sum([], terms, coef, total)
            p.equal(terms, phi, 1)


def planes_of(p, J1, A, J2, R, *labels):
    """With labels, chunks repeat as they say, and the config tells it."""
    if not labels:
        return p.spot("planes", J1 * A * J2 * R, True)
    stem, first = f"p{p.fresh()}", p.buffer("list", J2)
    planes, n = dict(b=stem + ".0"), J1 * J2 * R
    p.lines.append(dict(op="buf", name=planes["b"], kind="planes", each=True, n=n * A))
    p.lines[0]["config"].setdefault("alike", []).append(dict(buffers=[stem], row=J2, labels=labels))
    p.op("const", out=first, data=[labels.index(x) for x in labels])
    source = dict(b=p.filled("planes", n * A, True), s=[J2 * R, 0, 1], l=dict(b=first, s=[0, 1, 0]), ls=R)
    p.op("copy", dims=[J1 * A, J2, R], out=at(planes, 0, J2 * R, R, 1), in_=source)
    claim = dict(wa=p.spot("field", A), wl=p.spot("field", 32), z=p.spot("field", n, True))
    p.op("gram", planes=planes, J1=J1, A=A, J2=J2, R=R, claims=[claim])
    return planes


def test_alike(p):
    """Real blocks, and chunks that repeat. Try it with --padding skip too."""
    six, ten = (0, 1, 1, 2, 1, 2), (0, 1, 2, 3, 4, 5, 5, 5, 5, 5)
    for shapes, sides, block, slots, dealings, v in (
        ([(2, 1104, 6, 36, *six), (1, 9000, 10, 8, *ten), (2, 600, 1, 20)], 2, 512, 2**17, [(9, 320), (10, 176), (10, 352)], 10),
        ([(2, 40, 6, 36, *six), (1, 96, 10, 260, *ten)], 1, 32, 2048, [(6, 56), (5, 96), (5, 48)], 11),
    ):
        sides, rows, W = min(sides, p.cards), max(shape[3] for shape in shapes) + 4, 20
        tables = [dict(zip(("J1", "A", "J2", "R"), shape), planes=planes_of(p, *shape)) for shape in shapes]
        fields = numbered(tables, block)
        fields["numbers"] += block
        stack = [draw_matrix(p, slots, dealings, 64, W, side) for side in range(sides)]
        out, held = (p.spot("planes", stack[0][1] // 16 // sides * n * rows * W, True) for n in (v, 16 - v))
        listed = [
            t | dict(places=t["J1"] * t["A"] * t["J2"], G=p.spot("field", t["R"] ** 2, True)) for t in fields["tables"]
        ]
        matrices = dict(zip(("matrix", "upper"), (K for K, _ in stack)))
        p.op("sums", **fields | dict(tables=listed), **matrices, rows=rows, out=out, hashed=v, held=held)
        for t in tables:
            sizes = dict(k=2, omega=t["J1"] * t["J2"], v=32 * t["A"])
            t |= {key: p.spot("field", n, False, True) for key, n in sizes.items()} | dict(twice=p.flip())
        for along in 0, 11:
            lam, cardw = (p.spot("field", n, False, True) for n in (rows, p.cards))
            more, check = carried(p, along, 5 + log2(p.cards // sides)) if along else ({}, lambda r: None)
            out = p.spot("field", sides * fields["numbers"] // p.cards, True)
            r, *_ = run_sumcheck(
                p, "lanes", p.zeros(1), **fields, **more, sides=sides, lambda_=lam, cardw=cardw, out=out
            )
            p.closed and check(r)


def test_values(p):
    for places, R, slots, width, digits in (
        (1, 4, 1, 1, 1),
        (7, 20, 3, 6, 1),
        (333, 252, 25, 10, 2),
        (100, 384, 8, 48, 3),
        (1001, 256, 7, 36, 5),
        (9, 64, 1, 62, 8),
    ):
        limit = 2 ** (8 * digits - 2) // width
        for coefs in [p.randint(-limit, limit) * p.flip(0.8) for _ in range(width)], [
            2**i * (i < 8 * digits - 2) for i in range(width)
        ]:
            p.op(
                "values",
                out=p.spot("int", places * slots * 32, True, digits=digits),
                planes=p.spot("planes", places * R, True),
                places=places,
                R=R,
                slots=slots,
                width=width,
                coefs=[c if abs(c) < 2**53 else str(c) for c in coefs],
                c0=p.randint(-32, 32),
            )


def lazy_product(p, rows, columns, width, coarse, fine, slots=8, groups=5, by_group=True, slopes=False):
    """Two lazy forms of one table, their product's folds into groups of rows and along rows, and a sum-check on it."""
    places, low = rows * columns // 32 // slots, width - 2 * coarse
    planes, u = p.spot("planes", places * slots * width, True), [0] * low + [2**i for i in range(coarse)] + [0] * coarse
    d = [0] * (low - fine) + [2**i for i in range(fine)] + [0] * 2 * coarse
    forms = [dict(b=p.buffer("int", rows * columns, True, digits=2), s=[columns, 32, 1]) for _ in range(2)]
    for form, coefs, c0 in zip(forms, (u, [2 ** (fine - 1) * a + b for a, b in zip(u, d)]), (0, -(2 ** (fine - 1)))):
        p.op(
            "values",
            out=dict(b=form["b"]),
            planes=planes,
            places=places,
            R=slots * width,
            slots=slots,
            width=width,
            coefs=coefs,
            c0=c0,
            lazy=True,
        )
    p.shuffle(forms)
    sizes, group = [rows, columns // 32, 32], dict(b=p.filled("list", rows, True, bound=groups), s=[1, 0, 0])
    weights = [p.view("field", sizes, False, True, [k], False) for k in range(3)]
    p.sum(
        sizes,
        at(p.zeros(groups * columns, True), 0, 0, 32, 1) | (dict(l=group, ls=columns) if groups > 1 else {}),
        weights[0],
        *forms,
    )
    p.sum(sizes, at(p.zeros(rows, True), 0, 1, 0, 0), *weights[1:], *forms)
    if groups == 5:
        p.sum(
            sizes,
            at(p.zeros(columns, True), 0, 0, 32, 1),
            weights[0],
            *(dict(form, s=[0, 32, 1], l=group, ls=columns) for form in forms),
        )
    later, factors = p.zeros(rows, True), p.spot("field", rows + groups)
    p.sum(
        [rows],
        at(later, 0, 1),
        at(weights[0], 0, 1),
        at(factors, 0, 0) | dict(l=dict(group, s=[1]), ls=1) if by_group else at(factors, 0, 1),
    )
    operands = [dict(v, secret=v not in weights, pow=1) for v in (*weights[1:], at(later, 0, 1, 0, 0), *forms)]
    summand = {"dims": [dict(n=n, at=a) for n, a in zip(sizes, (log2(columns), 5, 0))], "in": operands}
    run_sumcheck(
        p,
        "sumcheck",
        None,
        rounds=log2(rows) + log2(columns) + log2(p.cards),
        **dict(summands=[summand | {"slopes": True}], steep=17) if slopes else dict(summands=[summand]),
    )


def test_lazy_slopes(p):
    for shape in [(3200, 672, 28, 8, 5, 7), (900, 2560, 31, 8, 6, 4, 2), (1700, 1280, 28, 8, 5, 8, 3, False)] * (
        not p.closed
    ):
        lazy_product(p, *shape, slopes=True)


def test_lazy(p):
    shapes = (
        (8, 32, 29, 8, 5),
        (7, 256, 31, 8, 6),
        (2200, 1280, 29, 8, 5),
        (7100, 2560, 31, 8, 6, 4, 1),
        (904, 3072, 22, 8, 4),
        (72, 512, 30, 11, 4),
    )
    shapes += (3001, 2688, 36, 9, 5, 7), (4099, 1120, 40, 10, 4, 5, 1), (3000, 1536, 30, 9, 4)
    shapes += (6500, 2688, 28, 8, 5, 7, 2), (2200, 1280, 28, 8, 5, 8, 3, False), (3000, 672, 28, 8, 5, 7)
    for shape in shapes * (not p.closed):
        lazy_product(p, *shape)


def test_lanefolds(p):
    for J1, A, J2, R, slots, width in (
        (1, 1, 1, 4, 1, 4),
        (3, 9, 2, 64, 2, 31),
        (1, 17, 256, 224, 4, 56),
        (5, 3, 1, 96, 1, 96),
    ):
        limit = 2**32 // (width + 1)
        p.op(
            "lanefolds",
            out=p.spot("field", 32 * A, True),
            planes=p.spot("planes", J1 * A * J2 * R, True),
            J1=J1,
            A=A,
            J2=J2,
            R=R,
            slots=slots,
            width=width,
            coefs=[-p.randint(0, limit) * p.flip(0.9) for _ in range(width)],
            c0=2**31 - 1,
            w=p.spot("field", J1 * J2 * slots),
        )
    for A, J2, slots, width in (3, 1, 4, 11), (19, 24, 16, 24), (9, 41, 12, 29), (5, 7, 12, 30):
        p.op(
            "lanefolds",
            out=p.spot("field", 128 * A, True),
            planes=p.spot("planes", A * J2 * slots * width, True),
            J1=1,
            A=A,
            J2=J2,
            R=slots * width,
            slots=slots,
            width=width,
            coefs=[2**b for b in range(width)],
            c0=0,
            w=p.spot("field", 4 * J2 * slots),
            folds=4,
        )


def test_binary(p):
    for n, digits, width in (1, 1, 8), (77, 2, 17), (16384, 6, 50), (100, 8, 128):
        x = p.spot("field", n, each := p.flip())
        p.sum([n], at(x, 0, 1), at(p.spot("int", n, each, digits=digits), 0, 1), add=False)
        p.op(
            "binary",
            out=p.spot("field", n * width, each),
            in_=x,
            n=n,
            width=width,
            offset=2 ** (width - 1) if width < 54 else str(2**127),
        )


def test_subsets(p):
    for rows, length, digits in (
        (1, 1, 1),
        (3, 33, 2),
        (129, 640, 1),
        (2100, 128, 3),
        (77, 336, 6),
        (1100, 32, 12),
        (500, 1024, 3),
        (2, 70001, 5),
        (1000, 5, 8),
    ):
        p.op(
            "subsets",
            out=p.spot("field", 128 * 128, True),
            in_=p.spot("int", rows * length, True, digits=digits),
            rows=rows,
            len=length,
            left=p.spot("bits", rows, p.flip()),
            bits=p.spot("bits", length, p.flip()),
        )


def test_bitsum(p):
    for rows, digits, scale in (1, 1, 1), (33, 3, 1), (1000, 8, 2**27), (5001, 5, 1):
        x = p.spot("field", 128 * rows, True)
        p.sum(
            [128 * rows], at(x, 0, 1), at(p.spot("int", 128 * rows, True, digits=digits), 0, 1), scale=scale, add=False
        )
        p.op("bitsum", out=p.spot("field", 128 * 128, True), in_=x, rows=rows, bits=p.spot("bits", rows, p.flip()))
        p.op(
            "bitsum",
            out=p.spot("field", 128 * 128, True),
            in_=p.spot("int", 128 * rows, True, digits=digits),
            rows=rows,
            bits=p.spot("bits", rows),
        )


def test_gram(p):
    for J1, A, J2, R, claims in (
        (1, 1, 1, 4, 0),
        (3, 5, 7, 20, 1),
        (1, 1000, 1, 256, 2),
        (2, 33, 3, 252, 5),
        (5, 128, 1, 300, 3),
        (1, 9, 4, 384, 1),
        (2, 777, 2, 208, 1),
        (9, 17, 11, 280, 1),
        (1, 592, 3, 240, 2),
        (35, 16, 1, 324, 1),
        (3, 512, 1, 312, 1),
        (700, 2, 3, 252, 1),
    ):
        n = J1 * J2 * R
        subsets = (
            dict(psi=p.spot("bits", 32 * A), L=p.spot("int", 128 * n, True, digits=3)) if claims < 3 else {}
        )  # plan/early_rows.py splits reads so
        p.op(
            "gram",
            planes=p.spot("planes", n * A, True),
            J1=J1,
            A=A,
            J2=J2,
            R=R,
            **subsets,
            claims=[
                dict(wa=p.spot("field", A), wl=p.spot("field", 32), z=p.spot("field", n, True)) for _ in range(claims)
            ],
        )


def bitproduct(p, run, shapes):
    def table(J1, A, J2, R, *coded):
        return dict(
            planes=p.filled("planes", J1 * A * J2 * R, True),
            J1=J1,
            A=A,
            J2=J2,
            R=R,
            L=p.buffer("int", J1 * J2 * R * (480 if run < A else 192), True, digits=4),
            **dict(zip(("slots", "forms"), coded)),
        )

    def bits(n):
        return p.filled("bits", -(-n // 32) * 32)

    A = max(shape[1] for shape in shapes)
    on_a = dict(b=bits(run), b2=bits(-(-A // run)), run=run)
    tables = [table(*shape) for shape in shapes]
    on_a["c1"], c, first = bits(p.cards), bits(sum(t["J1"] * t["J2"] for t in tables)), 0
    for t in tables:
        t["c"], t["c0"], first = c, first, first + t["J1"] * t["J2"]
    p.op(
        "bitproduct",
        out=p.buffer("field", 64 * 36, True),
        **on_a,
        d=bits(max(shape[3] for shape in shapes) // 2),
        tables=tables,
    )


def test_bitproduct(p):
    for run in 1, 8, 64, 512:
        bitproduct(
            p,
            run,
            [
                (1, 1, 1, 4),
                (3, 77, 5, 20),
                (1, 700, 1, 132),
                (2, 9, 3, 404),
                (1, 65, 2, 24, 4, [[1, 0, 1, 0, 0], [0, 2, 0, 0, 1], [0, 0, 0, 1, 0]]),
            ],
        )


def test_clear(p):
    def tossed(n, **more):
        p.op("bytes", out=(b := p.buffer("raw", n, public=True)), first=p.fresh() << 32, **more)
        return dict(b=b)

    def bits(n):
        p.op("unroll", out=(out := dict(b=p.buffer("int", n, digits=1))), in_=tossed(n // 8), n=n, width=1)
        return out

    p.op("work", bits=0)
    p.op("unroll", out=p.spot("list", 1001, True, bound=2), in_=tossed(1001 * p.cards) | dict(c=1001), n=1001, width=8)
    p.op("unroll", out=p.spot("list", 1001, bound=2), in_=at(tossed(1280, packed=True), 133), n=1001, width=8)
    for n, size in (1, 1), (77, 16), (1000, 61), (5, 160):
        p.op(
            "weigh", out=p.spot("field", n), in_=at(tossed(n * size + 3), 3), n=n, len=size, w=p.spot("field", 8 * size)
        )
    for J1, A, J2, R, claims, period in (
        (1, 1, 1, 4, 0, 32),
        (3, 77, 7, 20, 1, 32),
        (1, 1000, 1, 256, 2, 256),
        (2, 4500, 1, 132, 1, 2048),
        (90, 40, 3, 384, 1, 64),
    ):
        n, runs, pitch = J1 * J2 * R, -(-A // period), R // 16 * 16 + 16
        p.op("windows", out=(psi := p.buffer("bits", 32 * period)), in_=tossed(2187 * period // 32))
        p.op(
            "gram",
            planes=p.spot("planes", n * A, True),
            J1=J1,
            A=A,
            J2=J2,
            R=R,
            psi=dict(b=psi),
            period=period,
            mix=bits(1280 * runs),
            L=(L := dict(b=p.buffer("int", 160 * J1 * J2 * (R + -R % 16), True, digits=3 + (A > 999)))),
            claims=[
                dict(wa=p.spot("field", A), wl=p.spot("field", 32), z=p.spot("field", n, True)) for _ in range(claims)
            ],
        )
        p.op(
            "raise",
            out=p.spot("field", 192 * J1 * J2, True),
            in_=L,
            chunks=J1 * J2,
            R=R,
            mix=bits(1920 * pitch),
            pitch=pitch,
        )
        p.op(
            "bitweights",
            out=p.spot("field", 32 * A),
            n=32 * A,
            bits=dict(b=psi),
            w=p.spot("field", 128 * runs),
            period=32 * period,
        )
    for n, each in (64, False), (640, False), (64, True), (1088, True):
        p.op(
            "windows",
            out=p.buffer("int", 192 * n, each, digits=1),
            in_=tossed(2187 * -(-n * (p.cards if each else 1) // 512)),
        )
    for rows, length, digits, run in (
        (1, 1, 1, 1),
        (3, 33, 2, 2),
        (2100, 128, 3, 22),
        (77, 336, 6, 64),
        (500, 1024, 3, 500),
        (1000, 5, 8, 704),
    ):
        p.op(
            "ring",
            out=p.spot("field", 864, True),
            in_=p.spot("int", rows * length, True, digits=digits),
            rows=rows,
            len=length,
            run=run,
            b1=tossed(16 * length),
            b2=tossed(31 * run),
            b3=at(tossed(61 * rows + 5), 5),
        )
    p.op(
        "ring",
        out=p.spot("field", 864, True),
        in_=p.spot("int", 1050 * 48, True, digits=2),
        rows=1050,
        len=48,
        run=70,
        inner=5,
        b1=tossed(16 * 48),
        b2=tossed(31 * 70),
        b3=tossed(61 * 15),
    )


MATRICES = [
    (1024, [(6, 112), (5, 192), (5, 196)], 16, 13, [(984, 20), (8, 4)], 20),
    (512, [(5, 40), (7, 12), (9, 4)], 255, 18, [(8, 384), (264, 132), (16, 252)], 384),
    (20480, [(10, 100), (8, 204), (7, 1000)], 256, 20, [(12008, 256), (8, 36), (8000, 260)], 264),
    (4096, [(10, 44), (9, 20), (5, 2100)], 128, 19, [(4000, 380)], 450),
    (7200, [(5, 400)] * 3, 64, 18, [(8 * (R % 97 + 60), R) for R in (160, 208, 240, 280, 300, 312, 324)], 324),
    (2**17, [(9, 400), (10, 256), (10, 260)], 64, 18, [(2**17, 12)], 12),
]


def draw_matrix(p, slots, dealings, A, W, side=0):
    p.op(
        "matrix",
        out=(K := p.buffer("matrix", public=True)),
        fixed=side,
        slots=slots,
        dealings=[dict(k=k, block=c) for k, c in dealings],
        range=A,
        width=W,
    )
    return K, sum(16 * -(-(k + 1) * (slots >> k) // c) for k, c in dealings)


def test_sums(p):
    for slots, dealings, A, W, shapes, rows in MATRICES:
        K, m = draw_matrix(p, slots, dealings, A, W)
        tables = [
            dict(planes=p.spot("planes", places * R, True), places=places, R=R, G=p.spot("field", R * R, True))
            for places, R in shapes
        ]
        p.op(
            "sums", matrix=K, **(fields := numbered(tables)), rows=rows, out=(Y := p.spot("planes", m * rows * W, True))
        )
        if p.closed:  # <Y, zeta> = <bits, K zeta> + <d, zeta> in row 0, summed over the cards
            zeta, shards, constant = transpose(p, K, m, fields["numbers"])
            total, weights = p.zeros(32), by_number(p, shards, fields["numbers"])

            def add_row(weights, coefs, planes, places, R, **_):
                x = dict(b=p.buffer("int", 32 * places, True, digits=4))
                p.op("values", out=x, planes=planes, places=places, R=R, slots=1, width=len(coefs), coefs=coefs, c0=0)
                p.sum([places, 32], at(total, 0, 0, 1), at(x, 0, 32, 1), at(weights, 0, 1, 0))

            add_row(zeta, [-(2**b) for b in range(W)], Y, m, rows * W)
            p.sum([32], at(total, 0, 1), at(constant, 0, 0), scale=p.cards)
            for table in tables:
                add_row(at(weights, table["first"]), [1], **table)
            p.op("check", "v", in_=p.tell(total, 32), n=32)


def transpose(p, K, m, places):
    zeta, out, constant = (
        p.spot("field", m, False, True),
        p.spot("field", places // p.cards, True, True),
        p.spot("field", 1, False, True),
    )
    p.op("transpose", matrix=K, zeta=zeta, places=[places], block=32, out=out, constant=constant)
    return zeta, out, constant


def test_transpose(p):
    for slots, dealings, A, W, *_ in MATRICES:
        for spot in transpose(p, *draw_matrix(p, slots, dealings, A, W), slots - 32):
            p.agree(spot)


def test_upper(p):
    """Two sides. The last matrix has a block so long that the GPU takes its exact path."""
    for slots, dealings, A, W, shapes, rows in MATRICES + [
        (1024, [(6, 60), (5, 100), (5, 2**17)], 16, 14, [(600, 36), (400, 8)], 38)
    ]:
        (K, m), (upper, _) = (draw_matrix(p, slots, dealings, A, W + 1, side) for side in range(2))
        tables = [dict(planes=p.spot("planes", places * R, True), places=places, R=R) for places, R in shapes]
        p.op(
            "sums",
            matrix=K,
            **numbered(tables),
            rows=rows,
            out=p.spot("planes", m * rows * (W + 1), True),
            **{"upper": upper} if p.cards > 1 else {},
        )


def test_held(p):
    """A block's last sums go apart, on one side and on two."""
    for (slots, dealings, A, W, shapes, rows), v, sides in product(
        [
            (1024, [(6, 56), (5, 96), (5, 48)], 16, 14, [(984, 20), (8, 4)], 20),
            (4096, [(10, 24), (9, 20), (5, 400)], 128, 20, [(3000, 260), (1000, 36)], 264),
        ],
        [1, 9, 11, 15],
        range(1, min(p.cards, 2) + 1),
    ):
        stack = [draw_matrix(p, slots, dealings, A, W, side) for side in range(sides)]
        m, blocks = stack[0][1], [-(-(k + 1) * (slots >> k) // c) // sides for k, c in dealings]
        tables = [dict(planes=p.spot("planes", places * R, True), places=places, R=R) for places, R in shapes]
        parts = [(p.spot("planes", sum(blocks) * n * rows * W, True), first, n) for first, n in ((0, v), (v, 16 - v))]
        fields = numbered(tables) | dict(zip(("matrix", "upper"), (K for K, _ in stack)))
        p.op("sums", **fields, rows=rows, out=parts[0][0], hashed=v, held=parts[1][0])
        if not p.closed:
            continue
        count, half, zeta, total = fields["numbers"], p.cards // sides, p.spot("field", m, False, True), p.zeros(32)
        on_place = p.zeros(p.cards * count)

        def add_row(weights, pitch, coefs, planes, places, R, **_):
            x = dict(b=p.buffer("int", 32 * places, True, digits=4))
            p.op("values", out=x, planes=planes, places=places, R=R, slots=1, width=len(coefs), coefs=coefs, c0=0)
            p.sum([places, 32], at(total, 0, 0, 1), at(x, 0, 32, 1), dict(at(weights, 0, 1, 0), c=pitch))

        for side, (K, _) in enumerate(stack):
            shards, constant = p.spot("field", count // p.cards, True, True), p.spot("field", 1, False, True)
            p.op("transpose", matrix=K, zeta=zeta, places=[count], block=32, out=shards, constant=constant)
            p.sum([half, count], at(on_place, side * half * count, count, 1), at(by_number(p, shards, count), 0, 0, 1))
            p.sum([32], at(total, 0, 1), at(constant, 0, 0), scale=half)
        p.sum([m, 32], at(total, 0, 0, 1), at(zeta, 0, 1, 0), scale=(1 - sides) * half << W - 1)
        for table in tables:
            add_row(at(on_place, table["first"]), count, [1], **table)
        for planes, first, n in parts:
            on_sum = p.zeros(p.cards * (size := sum(blocks) * n))
            for before, b in zip(accumulate(blocks, initial=0), blocks):
                p.sum(
                    [sides, half, b, n],
                    at(on_sum, before * n, half * size, size, n, 1),
                    at(zeta, 16 * sides * before + first, 16 * b, 0, 16, 1),
                )
            add_row(on_sum, size, [-(2**b) for b in range(W)], planes, size, rows * W)
        p.op("check", "v", in_=p.tell(total, 32), n=32)


def test_redraw(p):
    """Matrices so small that four places often share all their cubes."""
    for A, slots in enumerate([64] + [512] * 6 + [768] * 6 + [1024] * 3, 16):
        for spot in transpose(p, *draw_matrix(p, slots, [(6, 40)] * 3, A, 13), slots):
            p.agree(spot)


def test_overflow(p):
    """Rows that follow one dealing's flips, more so from lane to lane, so that its first sums leave their bytes but keep nine bits.
    The GPU lists these, and takes its exact path for three such rows or past 256 rows."""
    slots = 2048
    for k, dealing, W, R, odd in (
        *((10, dealing, W, 36, 1) for dealing, W in ((0, 24), (1, 24), (2, 24), (0, 27), (2, 31))),
        *((11, 2, 24, 36, 1), (11, 2, 24, 264, 1), (10, 0, 24, 36, 3), (10, 2, 24, 264, 1)),
    ):
        K, m = draw_matrix(p, slots, dealings := [(10, 12), (9, 40), (k, 24)], 64, W)
        b = p.buffer("planes", slots * R, True)
        p.op("call", name="fetch", args=dict(file=b), bufs={"out": b}, writes=["out"])
        p.op("call", name="await", args={}, bufs={"out": b}, writes=["out"])
        p.op(
            "sums",
            matrix=K,
            **numbered([dict(planes=dict(b=b), places=slots, R=R)]),
            rows=R,
            out=p.spot("planes", m * R * W, True),
        )
        strings = [slots // 4 + 5 * -(-(x + 1) * (slots >> x) // c) * c // 4 for x, c in dealings]
        first = 7 * sum(strings) + sum(strings[:dealing])  # With so few cubes all tries are crowded, so the last one counts.
        name = struct.pack("<8I", slots, 64, *sum(dealings, ()))
        keys = b"".join(
            hashlib.blake2b(name + struct.pack("<QB", first + i, 11)).digest()[:32] for i in range(slots // 4)
        )
        words, lean = [p.getrandbits(32) for _ in range(slots * R)], min(1, 720 / 2 ** dealings[dealing][0])
        for row in p.sample(range(R), odd):
            words[row::R] = [
                sum((key % 2 ^ p.flip(0.5 + lean * (lane / 31 - 0.5))) << lane for lane in range(32)) for key in keys[::8]
            ]
        p.files[b] = p.randbytes(4 * slots * R * (p.cards - 1)) + struct.pack(f"<{slots * R}I", *words)


def test_seals(p):
    requests = [
        dict(
            prompt=p.choices(range(202048), k=n),
            reply=p.choices(range(202048), k=m),
            seed=p.randbytes(32).hex(),
            temperature=p.randint(0, 320),
        )
        for n, m in [(1, 1), (20, 5), (700, 324), (3, 54), (9, 9)]
    ]
    p.files["requests"] = "".join(json.dumps(request) + "\n" for request in requests).encode()
    p.op("batch", "pv", count=7, salt=1, stacks=[], masks=p.spot("field", 7), verdicts=p.spot("field", 7))
    for first, count in (0, 1), (1, 4):
        p.op("receipts", first=first, count=count, in_=p.zeros(3 * count))


def run(folder, command, *arguments):
    """Runs a command in a test's folder, and returns its complaints."""
    words = [
        str(Path(word).resolve()) if "/" in word and Path(word).exists() else word for word in shlex.split(command)
    ]
    done = subprocess.run([*words, *arguments], cwd=folder, capture_output=True, text=True)
    return [f"{command}: {done.stdout[-500:]}{done.stderr[-500:]}"] * (done.returncode != 0)


def prove(p, folder, command, name, record, *more):
    (folder / f"{name}.keep/master").mkdir(parents=True, exist_ok=True)
    options = ["--test-keys", "--keep", f"{name}.keep"] + ["--weights", "."] * bool(p.files)
    options += ["--requests", "requests", "--receipts", f"{name}.receipts"] * ("requests" in p.files)
    found = run(folder, command, "setup", f"{name}.proof", *options, "--keep", f"{name}.keep/master") if p.setup else []
    return found or run(folder, command, "program", f"{name}.proof", *options, f"--{record}", f"{name}.{record}", *more)


def main(Program=Program, names=globals()):
    tests = {name[5:]: test for name, test in names.items() if name.startswith("test_")}
    parser = argparse.ArgumentParser(usage=__doc__, epilog="Names: " + " ".join(tests))
    parser.add_argument("names", nargs="*", default=list(tests))
    parser.add_argument("--cards", nargs="+", type=int, default=[1, 2, 8])
    parser.add_argument("--dir", type=Path, default=ROOT / "build/ops")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--closed", action="store_true")
    parser.add_argument(
        "--junk", action="store_true", help="compare only at the end of a usual run, on memory that starts as junk"
    )
    parser.add_argument("--prover")
    parser.add_argument("--verifier")
    args, failed = parser.parse_args(), False
    for name in args.names:
        for cards in args.cards:
            p, folder = (
                Program(name, cards, args.closed or bool(args.verifier), args.seed),
                args.dir / f"{name}.{cards}",
            )
            tests[name](p)
            p.closed and (p.op("work", bits=0), p.op("check", "v", in_=p.zeros(1, who="v"), n=1))
            folder.mkdir(parents=True, exist_ok=True)
            p.save(folder / "program")
            if p.setup:
                p.setup.save(folder / "setup")
            for file, data in p.files.items():
                (folder / file).write_bytes(data)
            record = "last-sums" if args.junk else "trace"
            found = prove(p, folder, str(ROOT / "cpu/prove"), "cpu", record, *["--check"] * p.closed)
            if args.prover and not found:
                found = prove(p, folder, args.prover, "other", record)
                found = found or differences(
                    *(folder / f"{side}.{kind}" for kind in (record, "proof") for side in ("cpu", "other"))
                )
            if args.verifier and not found and not p.setup:  # It knows a master only from a one-time proof.
                found = run(folder, args.verifier, "--toy", "program", "cpu.proof", "--keep", "cpu.keep")
            print(f"{name}.{cards}:", "\n    ".join(found) or "ok", flush=True)
            failed |= bool(found)
    return failed


if __name__ == "__main__":
    sys.exit(main())
