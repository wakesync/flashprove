# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""As ops.py, and with its options, for the instructions of spec/LONG.md. Most are its own tests over G."""

import sys
from collections import namedtuple

import ops
from ops import at
from plan.program import lay_slices

Piece = namedtuple("Piece", "name n kind")
test_g_noise, test_g_coins, test_g_sum, test_g_large = ops.test_noise, ops.test_coins, ops.test_sum, ops.test_large
test_g_copy, test_g_eq, test_g_spread = ops.test_copy, ops.test_eq, ops.test_spread


class Program(ops.Program):
    """Where a test asks for the kind "field" it gets "g127". It may ask for "prime" instead."""

    kinds = dict(field="g127", prime="field")

    def buffer(self, kind, n=None, each=False, public=False, digits=0):
        kind = self.kinds.get(kind, kind)
        return super().buffer(kind, n, each, public, digits * (kind == "int"))

    def op(self, op, who=None, **fields):
        if "scale" in fields:
            fields["scale"] = x if (x := abs(int(fields["scale"])) % 2**127) < 2**53 else str(x)
        if op == "coinbits" and self.declared(fields["out"])["kind"] == "field":
            op = "coins"
        super().op(op, who, **fields)

    def declared(self, name):
        return next(line for line in reversed(self.lines) if line.get("name") == name)


def test_draw(p):
    for n in 1, 5, 100:
        p.op("work", bits=1)
        p.op("coinbits", out=p.buffer("list", 7 * n, public=True), first=2**41)
        p.op("draw", out=(drawn := p.buffer("list", n, public=True)), n=31 * n - n // 3, first=n << 32)
        p.agree(dict(b=drawn))


def test_g_const(p):
    data = [0, 1, 2, 2**52, str(2**127 - 1), str(2**100 + 5)]
    p.op("const", out=p.buffer("prime", len(data)), data=data)
    p.op("const", out=(b := p.buffer("field", len(data), public=True)), data=data)
    p.agree(dict(b=b))
    p.op("zero", out=p.filled("field", 101, p.flip()))


def test_g_sumcheck(p):
    p.kinds = p.kinds | dict(int="g127")
    ops.test_sumcheck(p)


def test_g_grids(p):
    p.kinds = p.kinds | dict(int="g127")
    ops.test_grids(p)


def test_power(p):
    for _ in range(40):
        dims, each, public = p.dims(4, p.choice([300, 20000])), p.flip(), p.flip()
        out, base = p.view("field", dims, each, public), p.view("field", dims, each and p.where(), public)
        exponent = p.view("prime", dims, each and p.where(), public)
        if p.flip(0.15):
            p.op("zero", out=base["b"])
        if not public and p.flip(0.7):
            width, old = p.choice([1, 7, 30, 62, 100]), p.declared(exponent["b"])
            places, digits = -(-old["n"] // 32), (width + 9) // 8
            exponent["b"] = p.buffer("int", 32 * places, old["each"], digits=digits)
            p.op(
                "values",
                out=dict(b=exponent["b"]),
                planes=p.spot("planes", 100 * places, old["each"]),
                places=places,
                R=100,
                slots=1,
                width=width,
                coefs=[str(2**i) for i in range(width)],
                c0=0,
            )
        p.op("power", dims=dims, out=out, base=base, in_=exponent)
        p.agree(out)


def test_large_power(p):
    for cells, bases, digits in (140001, 4, 13), (140000, 2, 15), (3000, 40, 1):
        places, width = -(-cells * bases // 32), 8 * digits - 2
        exponents = dict(b=p.buffer("int", 32 * places, True, digits=digits))
        p.op(
            "values",
            out=exponents,
            planes=p.spot("planes", 120 * places, True),
            places=places,
            R=120,
            slots=1,
            width=width,
            coefs=[str(2**i) for i in range(width)],
            c0=0,
        )
        p.op(
            "power",
            dims=[bases, cells],
            out=at(p.spot("field", cells, True), 0, 0, 1),
            base=at(p.spot("field", bases), 0, 1, 0),
            in_=at(exponents, 0, cells, 1),
        )


def test_order(p):
    for n in 1, 5, 1000, 23**4:
        p.op("work", bits=0)
        p.op("order", "pv", out=(b := p.buffer("list", n, public=True)), first=p.fresh())
        if p.closed:
            p.op(
                "power",
                dims=[n],
                out=at(out := p.spot("field", 1, False, True), 0, 0),
                base=at(p.spot("field", n, False, True), 0, 1),
                in_=dict(at(p.spot("prime", n, False, True), 0, 0), l=dict(b=b, s=[1]), ls=1),
            )
            p.agree(out)


def levels_of(rows):
    while rows > 1:
        yield rows
        rows = rows // 2 + (rows // 2 % 2 and rows > 2)
    yield 1


def test_trees(p):
    """Trees, and the sum-checks of their levels."""
    for size, pages, lines, rows, width in (
        (1, 1, 1, 1, 1),
        (40, 3, 5, 6, 7),
        (3000, 5, 24, 24, 333),
        (777, 2, 98, 98, 251),
        (90, 7, 64, 192, 32),
        (70000, 3, 2, 2, 40000),
    ):
        levels = [p.spot("field", pages * r * width, True) for r in levels_of(rows)]
        p.op(
            "trees",
            out=levels,
            in_=p.spot("field", pages * size, True),
            size=size,
            pages=pages,
            lines=lines,
            width=width,
            rows=rows,
            wires=p.spot("list", lines * width, bound=size + size // 8 + 1),
        )
        for level, r in list(zip(levels, levels_of(rows)))[-2::-2]:
            sizes = [pages, width, r // 2]
            public = [at(p.spot("field", n, not d), 0, *(int(e == d) for e in range(3))) for d, n in enumerate(sizes)]
            views = public + [dict(at(level, side * width, r * width, 1, 2 * width), secret=True) for side in (0, 1)]
            dims = [dict(n=n, at=sum(map(ops.log2, sizes[d + 1 :]))) for d, n in enumerate(sizes)]
            ops.run_sumcheck(
                p,
                "sumcheck",
                p.closed and p.zeros(1),
                rounds=sum(map(ops.log2, sizes + [p.cards])) + (p.cards == 1),
                summands=[{"dims": dims, "in": views}],
            )


def test_top(p):
    for size, pages, lines, width in (1, 1, 1, 1), (40, 3, 6, 7), (3000, 5, 24, 333), (70000, 2, 10, 40000):
        p.op(
            "trees",
            out=[p.spot("field", pages * width, True)],
            in_=p.spot("field", pages * size, True),
            size=size,
            pages=pages,
            lines=lines,
            width=width,
            rows=lines,
            wires=p.spot("list", lines * width, bound=size + size // 8 + 1),
            top=True,
        )


def test_units(p):
    """All that may read buffers with dead runs."""
    for layers, seats, pages, size, live in (
        (4, 1, 1, 2048, [1]),
        (8, 3, 2, 2048, [0, 1, 2, 12, 13, 14]),
        (5, 2, 3, 4096, [1, 3, 4, 5, 9]),
        (3, 2, 1, 2048, []),
    ):
        key, units, digits = f"key{p.fresh()}", layers * seats, 5
        p.lines[0]["config"].setdefault("live", {})[key] = live

        def buffer(kind, unit, **more):
            b = p.buffer(kind, units * unit, True, **more)
            p.lines[-1]["units"] = [unit, key]
            return dict(b=b)

        u = buffer("int", 2 * pages * size, digits=digits)
        p.op(
            "call",
            name="noise",
            args=dict(seed=p.fresh(), width=8 * digits - 3, unit=2 * pages * size, live=live),
            bufs={"out": u["b"]},
            writes=["out"],
        )
        shape, cell = [layers, seats, 2, pages, size], [
            seats * 2 * pages * size,
            2 * pages * size,
            pages * size,
            size,
            1,
        ]
        for kept in [0, 1, 2, 3], [4], [1, 3], []:
            p.kinds = {}
            weights = [p.view("field", shape, False, False, [d], False) for d in range(5) if d not in kept]
            p.sum(
                shape, out := p.view("field", shape, True, False, kept, False), *weights, at(u, 0, *cell), add=p.flip()
            )
            del p.kinds
        sig = p.buffer("int", 16 * size, digits=1)
        p.op("copy", dims=[16 * size], out=dict(b=sig, s=[1]), in_=at(p.spot("list", 16 * size, bound=3), 0, 1))
        p.sum(
            [units * 2 * pages, 16, size],
            at(p.spot("prime", units * 2 * pages * 16, True), 0, 16, 1, 0),
            dict(b=sig, s=[0, size, 1]),
            at(u, 0, size, 0, 1),
            add=False,
        )

        p.op(
            "subsets",
            out=p.spot("prime", 128 * 128, True),
            in_=u,
            rows=units * 2 * pages,
            len=size,
            left=p.spot("bits", units * 2 * pages, True),
            bits=p.spot("bits", size),
        )
        W, page = buffer("field", pages * size), [seats * pages * size, pages * size, 0, size, 1]
        p.op(
            "power", dims=shape, out=at(W, 0, *page), base=at(p.spot("field", 2), 0, 0, 0, 1, 0, 0), in_=at(u, 0, *cell)
        )
        shape, page = shape[:2] + shape[3:], page[:2] + page[3:]
        for kept in [3], [0, 2], []:
            weights = [p.view("field", shape, p.flip(), False, [d], False) for d in range(4) if d not in kept]
            p.sum(shape, p.view("field", shape, True, False, kept, False), *weights, at(W, 0, *page), add=p.flip())
        p.sum(shape, at(states := buffer("field", pages * size), 0, *page), at(W, 0, *page), at(W, 0, *page), add=False)

        p.op("const", out=(one := p.buffer("field", 1)), data=[1])
        p.op("copy", dims=shape[:3], out=at(states, 5, *page[:3]), in_=dict(b=one))
        rows, width = 6, 700
        tree = dict(
            in_=states,
            size=size,
            pages=units * pages,
            lines=rows,
            width=width,
            rows=rows,
            wires=p.spot("list", rows * width, bound=size + 99),
        )
        p.op("trees", out=[p.spot("field", units * pages * width, True)], top=True, **tree)
        p.op("trees", out=(levels := [buffer("field", pages * r * width) for r in levels_of(rows)]), **tree)
        for level, r in list(zip(levels, levels_of(rows)))[-2::-1]:
            sizes = [layers, seats, pages, width, r // 2]
            public = [at(p.spot("field", n, not d), 0, *(int(e == d) for e in range(5))) for d, n in enumerate(sizes)]
            views = public + [
                dict(
                    at(level, side * width, seats * pages * r * width, pages * r * width, r * width, 1, 2 * width),
                    secret=True,
                )
                for side in (0, 1)
            ]
            dims = [dict(n=n, at=sum(map(ops.log2, sizes[d + 1 :]))) for d, n in enumerate(sizes)]
            ops.run_sumcheck(
                p,
                "sumcheck",
                None,
                rounds=sum(map(ops.log2, sizes + [p.cards])),
                summands=[{"dims": dims, "in": views}],
            )
        switch(p, [(W["b"], units * pages * size // 32, 0, size // 32, False)])


def test_logs(p):
    """Powers of bases whose logarithms are known."""
    for cells, bases, digits in (140004, 4, 14), (3000, 2, 15), (77, 3, 2):
        places, width = -(-cells * bases // 32), 8 * digits - 2
        p.op(
            "values",
            out=(words := dict(b=p.buffer("int", 32, True, digits=9))),
            planes=p.spot("planes", 64, True),
            places=1,
            R=64,
            slots=1,
            width=63,
            coefs=[str(2**i) for i in range(63)],
            c0=0,
        )
        p.op(
            "sum",
            dims=[2 * bases],
            out=at(logs := dict(b=p.buffer("prime", 2 * bases, True)), 0, 1),
            in_=[at(words, 0, 1)],
            add=False,
        )
        p.op("const", out=(T := p.buffer("field", 2)), data=[2, 0])
        p.op("const", out=(two := p.buffer("prime", 1)), data=[str(2**64)])
        p.op("power", dims=[1], out=dict(b=T, o=1, s=[0]), base=dict(b=T, s=[0]), in_=dict(b=two, s=[0]))
        p.op(
            "power",
            dims=[bases, 2],
            out=at(base := dict(b=p.buffer("field", bases, True)), 0, 1, 0),
            base=dict(b=T, s=[0, 1]),
            in_=at(logs, 0, 2, 1),
        )
        exponents = dict(b=p.buffer("int", 32 * places, True, digits=digits))
        p.op(
            "values",
            out=exponents,
            planes=p.spot("planes", 120 * places, True),
            places=places,
            R=120,
            slots=1,
            width=width,
            coefs=[str(2**i) for i in range(width)],
            c0=0,
        )
        p.op(
            "power",
            dims=[bases, cells],
            out=at(p.spot("field", cells, True), 0, 0, 1),
            base=at(base, 0, 1, 0),
            in_=at(exponents, 0, cells, 1),
            logs=logs,
        )


def test_sigsums(p):
    """Products of two int operands."""
    p.kinds = {}
    for pages, items, places, digits in (3, 16, 64, 2), (20, 128, 4096, 14), (7, 128, 2**18, 13):
        sig, u = p.buffer("int", items * places, digits=1), p.filled("int", pages * places, True, digits=digits)
        p.op(
            "copy", dims=[items * places], out=dict(b=sig, s=[1]), in_=at(p.spot("list", items * places, bound=3), 0, 1)
        )
        p.op(
            "sum",
            dims=[pages, items, places],
            out=at(S := p.spot("field", pages * items, True), 0, items, 1, 0),
            in_=[dict(b=sig, s=[0, places, 1]), dict(b=u, s=[places, 0, 1])],
            add=False,
        )
        p.op("recast", out=p.spot("planes", 4 * pages * items, True), in_=S, n=pages * items)


def switch(p, pieces):
    """gather, and its terms in bitfold. A piece is (buffer, its columns, the first that counts, len, dense)."""

    def ext(n, each=False):
        p.op("work", bits=0)
        p.op(
            "zero" if each else "coins",
            out=(b := p.buffer("ext", n, each, True)),
            **({} if each else dict(first=p.fresh())),
        )
        return b

    laid = [(Piece(name, 128 * columns, "planes"), columns, 1, 128) for name, columns, *_ in pieces]
    cuts, length, grain = lay_slices(64, laid, 2)
    cuts, length, grain = lay_slices(max(64, grain), laid, 2)
    cuts = [[laid.index(piece), 64, piece[1], first, end, u, *at] for piece, first, end, u, at in cuts]
    gathered, folded, eta = [], [], dict(b=ext(130), o=2)
    for k, (name, columns, first, size, dense) in enumerate(pieces):
        count = columns - first
        term = dict(count=count, dense=p.spot("field", 32 * count, p.flip(), True))
        if not dense:
            term = dict(
                count=count,
                left=p.spot("field", 32, p.flip(), True),
                right=p.spot("field", size or count, p.flip(), True),
                sums=p.buffer("planes", 128 * 128, True),
            )
            term |= dict(len=size, pages=p.spot("field", count // size, p.flip(), True)) if size else {}
        gathered.append(term | {"in": name, "from": first})
        folded.append(
            term
            | dict(
                at=[x // 64 for x in cuts[[cut[0] for cut in cuts].index(k)][6:]],
                shape=[columns, 1],
                R=128,
                start=first,
                eta=eta,
            )
        )
    message = dict(
        tree=p.buffer("tree"),
        len=length,
        tails=64,
        label=p.fresh(),
        pieces=[piece[0] for piece in pieces],
        cuts=cuts,
        islands=[],
    )
    p.op("bitcommit", "pv", points=4, n=-(-2 * p.cards * length // 256) * 256, **message)
    p.op("gather", out=dict(b=p.buffer("ext", 129), o=1), terms=gathered)
    p.op("random", out=(masks := p.buffer("ext", 54)), label=p.fresh(), key="proof")
    p.op(
        "bitfold",
        "pv",
        work=2,
        masks=dict(b=masks),
        maskw=dict(b=ext(54)),
        phi=dict(b=ext(1)),
        nested=True,
        roots=[
            message
            | dict(
                terms=folded,
                out=p.buffer("ext", length, True),
                weights=(weights := p.buffer("ext", length, True, True)),
            )
        ],
    )
    if p.closed and length < 1000:
        p.op("unpack", out=(bits := dict(b=p.buffer("prime", 128 * length, True, True))), in_=dict(b=weights), n=length)
        p.op(
            "power",
            dims=[128 * length],
            out=at(out := p.spot("field", 1, True, True), 0, 0),
            base=at(p.spot("field", 128 * length, False, True), 0, 1),
            in_=at(bits, 0, 1),
        )
        p.agree(out)


def test_switch(p):
    for pieces in (
        [(1, 0, 0, True)],
        [(24, 3, 7, False), (134, 64, 0, True), (64, 0, 0, False)],
        [(5 * 8192, 0, 8192, False), (300, 1, 0, True)],
    ):
        kinds = p.choices(["field", "planes"], k=len(pieces))
        switch(
            p,
            [
                (p.filled(kind, piece[0] * dict(field=32, planes=128)[kind], True), *piece)
                for kind, piece in zip(kinds, pieces)
            ],
        )


def test_histogram(p):
    p.kinds = {}
    bands, rows, bins, width = 67, 640, 128, 128
    out = dict(
        at(p.spot("field", bands * bins * width, True), 0, bins * width, 0, 1),
        ls=width,
        l=at(p.spot("list", bands * rows * width, True, bound=bins), 0, rows * width, width, 1),
    )
    for add in True, False:
        p.sum([bands, rows, width], out, at(p.spot("field", rows), 0, 0, 1, 0), add=add)
    tiles, blocks, length = 9001, 1000, 1100
    out, x = (
        dict(
            at(p.spot("field", blocks * length, True), 0, *strides),
            ls=length,
            l=at(p.spot("list", tiles, bound=blocks), 0, 0, 0, 1),
        )
        for strides in ([100, 1], [1, 11])
    )
    p.sum([11, 100, tiles], out, at(p.spot("field", tiles), 0, 0, 0, 1), x)


def test_tobits(p):
    for n in 1, 31, 32, 33, 1000, 40001:
        each, size = p.flip(), 32 * (n // 32 + p.choice([1, 3]))
        p.op(
            "tobits",
            out=(bits := p.buffer("bits", size, each, True)),
            in_=p.spot("field", n, each and p.flip(), True),
            n=n,
        )
        if p.closed:
            exponents, out = p.spot("prime", size, each, True), p.spot("field", 1, each, True)
            p.op("bitweights", out=exponents, n=size, bits=dict(b=bits), w=p.spot("prime", 128, False, True))
            p.op(
                "power",
                dims=[size],
                out=at(out, 0, 0),
                base=at(p.spot("field", size, False, True), 0, 1),
                in_=at(exponents, 0, 1),
            )
            p.agree(out)


def test_words(p):
    for n in 1, 3, 64, 40001:
        p.op("recast", out=p.spot("planes", 4 * n, each := p.flip()), in_=p.spot("field", n, each and p.flip()), n=n)


def test_long_work(p):
    for bits in 20, 3, 21, 16, 20:
        p.op("work", bits=bits)


def test_park(p):
    def call(name, role, b, **args):
        p.op("call", name=name, args=args, bufs={role: b}, writes=["out"] * (role == "out"))

    shapes = [("field", 70001, True, 0), ("int", 1001, True, 3), ("planes", 400, False, 0), ("raw", 5, True, 0)]
    for turn in range(3):
        for key, (kind, n, each, digits) in enumerate(shapes):
            call("park", "in", b := p.filled(kind, n, each, digits=digits), key=f"{turn // 2}/{key}")
            if p.flip():
                call("await", "out", b)
        for key, (kind, n, each, digits) in p.choices(list(enumerate(shapes)), k=6):
            call("unpark", "out", b := p.buffer(kind, n, each, digits=digits), key=f"{turn // 2}/{key}")
            call("await", "out", b)
            if kind == "field":
                p.op("send", "pv", in_=dict(b=b, o=n - 5), n=5)


if __name__ == "__main__":
    sys.exit(ops.main(Program, globals()))
