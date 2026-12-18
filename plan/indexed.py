# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Check matrices that are fixed once and committed in public (spec/PROTOCOL.md, section 10). A batch's verifier never draws or applies them."""

import json
import os
from collections import Counter
from dataclasses import astuple
from itertools import accumulate, product
from math import inf
from types import SimpleNamespace

from plan import indexer
from plan.commitments import LongRows, Sheet
from plan.equation import Summand
from plan.matrices import SLOT_PRICE, Matrix, cost, first_sums, fixed_rows, ladder
from plan.named import tagged
from plan.program import PRIME, ceil_div, log2, named_label, round_up

HALF = (PRIME + 1) // 2
SIGNS = named_label("signs")


def digits(n):
    """The bits of at most four digits that spell a number under n, the lowest first."""
    count = min(4, ceil_div(log2(n), 3))
    return [log2(n) // count + (i < log2(n) % count) for i in range(count)]


def starts(sizes):
    return accumulate([0, *sizes])


def matrix_of(fields):
    return Matrix(fields[0], tuple(map(tuple, fields[1])), *fields[2:])


def listed_bits():
    return [row[13] for row in fixed_rows()]


class Gather:
    """A stage of a dealing: each source has so many values, for the entries of one cell. Cells lie in equal parts, such as cards.
    The planes are the values, and the one-hot digits of the cell's number in its part and of the part."""

    def __init__(self, values, cells, parts):
        self.values, self.cells, self.bits = values, cells, digits(cells) + [log2(parts)] * (parts > 1)
        self.planes = values + sum(2**n for n in self.bits)

    def tables(self, p, point, first, part, coef):
        """The weights on each run of planes, for a point on (cell, entry) from round 'first', and on the part from round 'part'."""
        rounds = [first + 4 + i for i in starts(digits(self.cells))][:-1] + [part]
        return [
            p.sum("v", coef, point.eq(first, v=16).slice("v", 0, self.values)),
            *(point.eq(i, v=2**n) for i, n in zip(rounds, self.bits)),
        ]


def rehearsed(toy, settings):
    """Plans up to the last tick in a second process, to learn which matrices pay."""
    if toy or Index.pipe or settings.get("once") or "index_lines" in settings or settings.get("index_list"):
        return settings
    near, far = os.pipe()
    if not os.fork():
        Index.pipe = far
        return settings | {"moves": False}
    os.close(far)
    slots = os.fdopen(near).readline()
    assert not os.wait()[1], "the rehearsal failed"
    return settings | {"index_lines": tuple(json.loads(slots or "[]"))}


class Index:
    pipe = None

    def __init__(self, engine):
        self.e, self.p, self.grain = engine, engine.p, engine.u_grain
        self.run, self.header = engine.u_run, {
            "block": engine.settings.block * (16 if self.p.toy else 1),
            "holds": {"matrices": []},
        }  # for the setup
        self.signs = self.sheet = None
        self.asked, self.wasted = Counter(), Counter()  # ticks and empty slots, by the matrix that fits best
        self.ready = {(kind, matrix_of(x)) for kind, x in engine.settings.index_lines}
        self.listed = [
            x
            for x in ladder("fixed.txt")
            if (x.slots, x.g, x.width, x.sides) in map(tuple, engine.settings.index_list)
        ] * (not self.p.toy)
        self.laid, self.used = {}, Counter()  # the newest matrices, by size and side; the last tick of each
        self.terms, self.owed, self.makers, self.picked = [], 0, {}, set()

    def give(self, name, tensors, lay, grows=False):
        """Declares a commitment that no file fills. tensors(program) makes int arrays on (row, col), and lay(program, these) fills them."""

        def rows(p):
            return LongRows(p, tensors(p), 1, self.e.settings_for(name), across=True, grows=grows)

        def filled(p):
            lay(p, (own := rows(p)).tensors)
            return own

        own = rows(self.p)
        c = self.e.weights(name, [own.dealt()])
        c.long_rows, c.fetch = own, lambda: filled(self.p).fill()
        self.makers[c] = lambda p: [p.deal((new := filled(p)).dealt(), new.fill())]
        if name.startswith("index/"):
            self.frame(c.code)
        return c

    def frame(self, code):
        """Whoever compiles the tape names it, and ends the frame (thin.py)."""
        sizes = [*map(astuple, getattr(self, "sizes", ()))]
        self.header["index"] = self.p.header["index"] = (
            f"taped as none; cards {self.p.cards}, code {code.n}, rows of {code.length}, "
            f"blocks of {self.e.settings.block}, matrices {sizes}"
        )

    # The signs

    @property
    def period(self):
        return self.p.cards * self.grain

    def drawn_signs(self):
        p, places, blocks = self.p, ceil_div(self.period, 128), self.grain // self.run
        bits = p.random(kind="planes", key="master2", label=SIGNS, place=places, row=4)
        signs = p.values(p.ints("all signs", 1, i=128 * places), p.copy(p.planes("bits", places, 4), bits), 4, [-2], 1)
        signs = signs.slice("i", 0, self.period).split("i", block=blocks, card=p.cards, i=self.run)
        own = p.ints("own signs", 1, col=self.grain)
        p.copy(own.split("col", block=blocks, i=self.run), signs.by_card("card"))
        return own

    def commit_signs(self):
        """One for each place of a period, ahead of the first tick."""
        if self.signs:
            return
        e, p, self.sheet = self.e, self.p, Sheet(self.p, "signs")
        with p.tag("signs"):
            self.signs = p.sum(self.sheet.add(col=self.grain), self.drawn_signs())
            e.commit_sheet(self.sheet)
            p.note("signs", self)

    def square_signs(self):
        """All ticks lean on this, so it joins behind the last one."""
        e, p = self.e, self.p
        coins = e.coins(each=True), e.eq_coins(col=self.grain)
        p.note("squared_signs", self, coins=coins)
        e.term(self.signs, *coins, power=2)
        e.constant(*(p.sum("", a) for a in coins), scale=-1)

    def give_blank(self):
        """Without a safeguard its stack holds a row of random bits, which no rule reads."""

        def lay(p, tensors):
            bits = p.random(kind="planes", key="master2", label=named_label("blank"), place=1, row=4)
            p.values(tensors[0].reshape(i=128), p.copy(p.planes("bits", 1, 4), bits), 4, [1])

        if (name := self.e.settings.second_stack) not in self.e.given:
            c = self.give(f"{name}/blank", lambda p: [p.ints("blank", 1, row=1, col=128)], lay)
            lay(self.p, c.long_rows.tensors)
            return c

    # Matrices

    def pick(self, pick, places, rows, toy, *prices):
        """A tick with one side takes the first matrix of a pair."""
        cards, settings = self.p.cards, self.e.settings
        sides = min(settings.sides, cards, 2)
        if toy:
            slots, cubes, g = 4 ** max(ceil_div(log2(places), 2), 4), (6, 5, 5), 4  # Fewer slots give an odd number of blocks.
            if places > 2**16:
                slots, cubes, g, sides = (
                    round_up(places, 5 * 2**16),
                    (9, 9, 9),
                    16,
                    sides if settings.moves else self.e.tick.sides,
                )
            return Matrix(
                slots,
                tuple((k, round_up(first_sums(slots, k), 4 * n) // n) for k, n in zip(cubes, (2, 2, 4))),
                16,
                g,
                0,
                sides,
                pick(places, rows, toy).hashed,
            )
        if places > (pairs := [x for x in ladder("fixed.txt") if x.sides == 2])[-1].slots:
            raise ValueError(f"slots: a stage has {places:,} places, and no listed matrix has as many; write fewer slots")
        if self.listed:
            suits = lambda x: rows <= 256 or x.dealings[1][0] <= 10
            fit = next(filter(None, ([x for x in some if x.slots >= places and x.sides >= sides and suits(x)] for some in (self.listed, pairs))))
            return min(fit, key=lambda x: cost(x, places, *prices, x.sides / sides) + x.slots * SLOT_PRICE)

        def best(least, closed):
            while 2 ** (x := pick(least, rows, toy, *prices, sides, closed=closed)).dealings[0][0] < settings.block:
                least = x.slots + 1
            return x

        x, kind = best(places, False), False
        self.asked[kind, astuple(x)] += 1
        larger = min(
            (
                y
                for other, y in self.ready
                if other == kind and y.slots >= places and (rows <= 256 or y.dealings[1][0] <= 10)
            ),
            key=lambda y: (self.e.tick.last and self.e.advice and cost(y, places, *prices), astuple(y)),
            default=x,
        )
        if self.wasted[x] + larger.slots - x.slots < 2 * x.slots:
            self.wasted[x], x = self.wasted[x] + larger.slots - x.slots, larger
        self.ready.add((kind, x))
        x = x if x.certified or self.pipe else best(x.slots, True)
        self.picked.add(x)
        return x

    def end_rehearsal(self):
        """A slot in the index counts as an empty one in a tick."""
        if not self.pipe:
            return
        asked, lines = Counter(), []
        for _, line, n in self.e.united({(getattr(self.e, "number", 0), *item) for item in self.asked.items()}):
            asked[line] += n
        for kind in {kind for kind, _ in asked}:
            own, best = {x: n for (other, x), n in asked.items() if other == kind}, {0: (0, ())}
            for top in sorted(own, key=lambda x: (x[0], -x[1][1][0], own[x], x)):
                # Wide ticks need small cubes.
                waste = {
                    x: n * (top[0] - x[0]) if self.e.advice or top[1][1][0] <= max(10, x[1][1][0]) else inf
                    for x, n in own.items()
                }
                best[top[0]] = min(
                    (price + top[0] + sum(waste[x] for x in own if low < x[0] <= top[0]), (*taken, top))
                    for low, (price, taken) in best.items()
                    if low < top[0]
                )
            lines += ((kind, x) for x in best[max(best)][1])
        os.write(self.pipe, f"{json.dumps(lines)}\n".encode())
        os._exit(0)

    def rested(self, x):
        """Whether it has waited so long that fetching it again is cheaper than its memory."""
        last, self.used[x] = self.used[x], self.e.ticks_begun
        return self.used[x] - last > 2

    def matrix(self, p, x, side, signed=True):
        out, signs = p.opaque("matrix"), {"key": "master2", "signs": SIGNS, "period": self.period}
        p.emit(
            "matrix",
            {"out": out.name, "fixed": side, **x.fields(), **(signs if signed else {})},
            (),
            [out],
            can="p" if signed else "pv",
        )
        return out

    def stages(self, x):
        """From places to first sums, and from these to check sums, for each dealing."""
        return [
            (Gather(k + 1, (x.slots >> k) // self.p.cards, self.p.cards), Gather(16, n // 32, 2))
            for (k, _), n in zip(x.dealings, x.sums)
        ]

    def bits(self, x):
        return [[stage.bits for stage in stages] for stages in self.stages(x)]

    def tensors(self, p):
        """For each side: by place a row of zeros, dealing 0's signs and the others' planes; by first sum each dealing's planes."""
        shapes = (
            shape
            for x, _ in self.sides
            for stages in [self.stages(x)]
            for shape in [
                (2 + sum(cube.planes for cube, _ in stages[1:]), x.slots // p.cards),
                *((mix.planes, 16 * cube.cells) for cube, mix in stages),
            ]
        )
        return [p.ints("planes", 1, row=rows, col=columns) for rows, columns in shapes]

    def lay(self, p, tensors, keep=False):
        """The first row gets the secret signs. With 'keep' they stay there until clear_signs()."""
        for i, (x, side) in enumerate(self.sides):
            K, outs = self.matrix(p, x, side, p is self.p), tensors[4 * i : 4 * i + 4]
            self.laid[x, side] = K
            p.emit(
                "planes",
                {
                    "matrix": K.name,
                    "out": [a.buffer.name for a in outs],
                    "bits": self.bits(x),
                    "block": self.run * p.cards,
                },
                [K],
                outs,
                can="p",
            )
        keep or self.clear_signs(p, tensors)

    def clear_signs(self, p, tensors):
        zero = p.zero(p.ints("zeros", 1, i=self.grain))
        for planes in tensors[::4]:
            p.copy(planes.at(row=0).split("col", hi=planes.axes["col"] // self.grain, i=self.grain), zero)

    def declare(self, sizes, lay=True):
        self.sizes = [*map(matrix_of, sizes)]
        assert self.p.toy or {*self.sizes} <= {
            x.widened() for x in ladder("fixed.txt")
        }, "a fixed matrix must be a certified line"
        self.sides = [(x, side) for x in self.sizes for side in range(x.sides)]
        self.commitment = self.give("index/matrices", self.tensors, self.lay, True)
        lay and self.lay(self.p, self.commitment.long_rows.tensors, keep=True)

    # A tick

    # Weights on check sums are products of factors on half, j, block and l, perhaps summed over samples. Check sum l of a dealing j's
    # block lies in the first or second half of its blocks, which are the sides' if there are two.

    def flat(self, x, sides, f, room):
        """A product on ([sample,] side, place), for as many of each block's check sums as f.l has."""
        n, more = f.l.axes["l"], {"sample": f.l.axes["sample"]} if "sample" in f.l.axes else {}
        out = self.p.zero(self.p.field("weights", **more, side=sides, place=room))
        for j, first, blocks in zip(range(3), starts(m // 16 * n // sides for m in x.sums), (m // 32 for m in x.sums)):
            own = out.slice("place", first, 2 * blocks * n // sides)
            own = (
                own.rename(side="half").split("place", block=blocks, l=n)
                if sides > 1
                else own.split("place", half=2, block=blocks, l=n)
            )
            self.p.sum(own, f.half, f.j.at(j=j), f.block.slice("block", 0, blocks), f.l)
        return out

    def zeta(self, tick, room, side=None):
        """For the hashed check sums of a side."""
        e, x = side or self.e, tick.matrix
        self.e.work(past=None)
        self.e.fresh[None] = True  # one line for these coins
        half = e.coins(half=2) if tick.sides == 1 else self.p.const([1, 1], half=2)
        tick.zeta = SimpleNamespace(
            half=half,
            halves=half,
            j=e.coins(j=3),
            block=(side.long_coins if side else e.eq_coins)(block=max(x.sums) // 32),
            l=e.coins(l=x.hashed),
            first=0,
        )
        return self.flat(x, tick.sides, tick.zeta, room).at(side=0)

    def forms(self, tick, z):
        """The samples' weights on the held check sums."""
        p, left = self.p, 16 - tick.matrix.hashed
        f = tick.held.factors = SimpleNamespace(
            l=z.slice("l", 0, left), j=z.slice("l", left, 3).rename(l="j"), first=tick.matrix.hashed
        )
        for first, axis, n in (left + 3, "half", 2), (left + 4, "block", max(tick.matrix.sums) // 32):
            setattr(f, axis, out := p.field("eq", sample=z.axes["sample"], **{axis: n}))
            for i in range(z.axes["sample"]):
                p.eq(z.at(sample=i).slice("l", first, log2(n)), out.at(sample=i))
        return self.flat(tick.matrix, tick.sides, f, tick.held.shape[1])

    def join(self, tick, on_side, on_sum):
        """Takes u K on_sum, and the offsets."""
        e, p, x, products = self.e, self.p, tick.wide, [tick.zeta]
        tick.zeta.half = p.sum("half", tick.zeta.half, on_side.rename(side="half") if tick.sides > 1 else on_side)
        products.append(f := tick.held.factors)
        f.half = p.sum("sample half", tick.held.coins, f.half)
        hidden = e.hidden(tick.u, lambda s: self.reduced(tick.u, s, s.coefs[1], x, products, tick.lam))
        for i, K in enumerate(tick.K):
            p.transpose(hidden.at(side=i), K, on_sum, [tick.numbers])
        for f, (j, m) in product(products, enumerate(x.sums)):
            totals = (self.total(a) for a in (f.half, f.block.slice("block", 0, m // 32), f.l, tick.lam))
            e.constant(f.j.at(j=j), *totals, scale=tick.powers[-1])
        self.owed += 1

    def total(self, a, *others):
        """For each sample, if it has any."""
        return self.p.sum("sample" if "sample" in a.axes else "", a, *others)

    def reduced(self, u, s, coef, x, products, lam):
        """Left are a K on_sum, where a is a product on (high, low, card), and -1/2 (the sum of lambda) 1 K on_sum."""
        p, low = self.p, log2(self.grain)
        assert all(n % self.grain == 0 for n in (u.offset, u.axes["place"], s.sizes["col"]))
        high = p.sum("row h", coef, s.eq("row"), s.point.eq(s.at["col"] + low, h=s.sizes["col"] >> low))
        high = (
            high.reshape(i=high.size)
            .slice("i", u.offset >> low, u.size >> low)
            .reshape(side=u.axes["side"], hi=u.axes["place"] >> low)
        )
        card = s.point.eq(s.r.size - log2(p.cards), card=p.cards)
        highs = [high.at(side=side) for side in range(u.axes["side"])]  # one for each matrix
        self.terms.append(
            SimpleNamespace(
                x=x,
                products=products,
                card=card,
                high=high,
                highs=highs,
                low=s.point.eq(s.at["col"], lo=self.grain),
                ones=p.sum("", lam, scale=-HALF),
            )
        )
        p.note("index_term", u, t=self.terms[-1])
        self.owed -= 1

    # The end

    def close(self):
        e, p = self.e, self.p
        assert not self.owed
        self.declare(sizes := sorted(e.united({astuple(t.x) for t in self.terms})))
        blank = self.give_blank()
        self.square_signs()
        self.header["holds"]["matrices"] = sizes
        if not e.settings.tape:
            self.header["index"] = p.header["index"] = indexer.laid(p.header["index"], p.toy)
        e.standing = [
            (0, Counter({"check matrices": 2.0**-bits})) for bits in listed_bits() * 2
        ]  # Sizes may be picked after seeing all.
        model = p.header.get("model", "")
        p.header["safeguard"] = f"{p.header.get('safeguard', 'none')}, for {tagged(model.encode())}"
        tensors, sides = self.commitment.long_rows.tensors, []
        for t in self.terms:
            t.g = p.zero(p.field("a K", half=2, j=3, block=max(t.x.sums) // 32, l=16))
        for i, (x, side) in enumerate(self.sides):
            if terms := [t for t in self.terms if t.x == x and side < len(t.highs)]:
                sides.append(
                    SimpleNamespace(
                        x=x,
                        side=side,
                        terms=terms,
                        first=4 * i,
                        planes=tensors[4 * i : 4 * i + 4],
                        stages=self.stages(x),
                    )
                )
                self.weigh_rows(sides[-1])
        self.over_check_sums()
        self.over_signs(sides)
        self.clear_signs(p, tensors)
        self.over_places(sides, self.over_first_sums(sides))
        self.terms = []
        self.sheet = None
        blank and e.open_weights(blank)
        e.open_weights(self.commitment)
        e.open_due_weights()

    def forward(self, s, high, low):
        """The first sums and check sums of these products on the places, under the signs."""
        p, K, count = self.p, self.laid[s.x, s.side], high.axes["t"]
        g = p.field("a K", True, t=count, **s.terms[0].g.axes)
        Z = [p.field("first sums", True, hi=cube.cells, q=16, t=count) for cube, _ in s.stages]
        p.emit(
            "forward",
            {
                "matrix": K.name,
                "high": high.spot(),
                "low": low.spot(),
                "grain": p.cards * self.grain,
                "count": count,
                "out": [a.buffer.name for a in (*Z, g)],
            },
            [K, high, low],
            [*Z, g],
            can="p",
        )
        return Z, g

    def weigh_rows(self, s):
        """The check sums of each term's weights on the places, and of ones."""
        p, count = self.p, len(s.terms) + 1
        s.high = p.zero(p.field("high", hi=s.x.slots // p.cards // self.grain, t=count))
        s.low = p.field("low", run=self.grain // self.run, card=p.cards, lo=self.run, t=count)
        for i, t in enumerate(s.terms):
            p.copy(s.high.at(t=i).slice("hi", 0, t.highs[s.side].size), t.highs[s.side])
            p.sum(s.low.at(t=i), t.card, t.low.reshape(run=self.grain // self.run, lo=self.run))
        p.sum(s.high.at(t=count - 1)), p.sum(s.low.at(t=count - 1))
        g = self.forward(s, s.high, s.low)[1]
        g = p.sum(g.axes, g, each=False)
        for i, t in enumerate(s.terms):
            p.sum(p.sum(t.g, g.at(t=i), add=True), t.ones, g.at(t=count - 1), add=True)

    def over_check_sums(self):
        """The weights are public, but they are masked and their terms worked out."""
        p, most = self.p, max(log2(t.g.axes["block"]) for t in self.terms)
        for t in self.terms:
            weights = p.zero(p.field("weights", **t.g.axes))
            for f in t.products:
                p.sum(weights.slice("l", f.first, f.l.axes["l"]), f.half, f.j, f.block, f.l)
            t.s = Summand([], [weights, t.g], {"l": 0, "block": 4, "j": 4 + most, "half": 6 + most})
        self.e.sumcheck([t.s for t in p.note("index_sums", self.terms)])
        for t in self.terms:
            t.coef = t.s.coefs[1]
            for f in t.products:
                on_l = t.s.eq("l").slice("l", f.first, f.l.axes["l"])
                self.e.constant(
                    t.s.coefs[0],
                    self.total(f.l, on_l),
                    *(self.total(getattr(f, axis), t.s.eq(axis)) for axis in ("half", "j", "block")),
                )

    def on_place(self, s, S, axis="col"):
        """eq at a summand's point on a side's places, as factors on the card, the period and the place in it."""
        point, at = S.point, S.at[axis]
        return (
            point.eq(point.r.size - log2(self.p.cards), card=self.p.cards),
            point.eq(at + log2(self.grain), hi=s.high.axes["hi"]),
            point.eq(at, lo=self.grain),
        )

    def over_signs(self, sides):
        """Parts the terms' weights, the signs and the matrix. Of each matrix one value is left, at a point on places and check sums."""
        e, p = self.e, self.p
        for s in sides:
            coefs, n, last = p.zero(p.field("coef", t=len(s.terms) + 1)), s.x.slots // p.cards, s.terms[0].s
            for i, t in enumerate(s.terms):
                p.sum(coefs.at(t=i), t.coef), p.sum(coefs.at(t=len(s.terms)), t.coef, t.ones, add=True)
            A = p.sum("hi run lo", s.high, p.sum("run lo t", s.low.by_card("card"), coefs)).reshape(col=n)
            on_sum = SimpleNamespace(**{axis: last.eq(axis) for axis in ("half", "j", "block", "l")})
            signed, signs = p.field("signed column", True, col=n), s.planes[0].at(row=0)
            p.transpose(signed, self.laid[s.x, s.side], self.flat(s.x, 1, on_sum, s.x.m).at(side=0), [s.x.slots])
            s.ones, s.parted = coefs.at(t=len(s.terms)), Summand([], [A, signs, p.sum("col", signed, signs)])
        p.note("index_signs", self.terms, sides=sides)
        e.sumcheck([s.parted for s in sides])
        for s in sides:
            (on_A, on_s, _), (card, high, low) = s.parted.coefs, self.on_place(s, s.parted)
            for t in s.terms:  # A is public.
                own = t.highs[s.side]
                e.constant(
                    on_A,
                    t.coef,
                    p.sum("", t.card, card),
                    p.sum("", own, high.slice("hi", 0, own.size)),
                    p.sum("", t.low, low),
                )
            e.constant(on_A, s.ones, total := p.sum("", high))
            e.term(self.signs, on_s, total, s.parted.eq_card, low.rename(lo="col"))
            runs = dict(run=self.grain // self.run, lo=self.run)
            signs = s.planes[0].at(row=0).slice("col", 0, self.grain).reshape(**runs)
            undone = p.field("signed low", run=runs["run"], card=p.cards, lo=self.run, t=1)
            p.sum(undone.at(t=0).by_card("card"), s.parted.eq_card, low.reshape(**runs), signs)
            s.Z = self.forward(s, p.copy(p.field("high", **high.axes, t=1).at(t=0), high).reshape(**high.axes, t=1), undone)[0]

    def spelled(self, planes, tables, more, **axes):
        """The product of what tables give on their runs of planes, and of some more secrets."""
        runs = [planes.rename(row="v").slice("v", i, t.size) for i, t in zip(starts(t.size for t in tables), tables)]
        s = Summand([], [*more, *(self.p.sum("col", t, run).reshape(**axes) for t, run in zip(tables, runs))])
        s.tables = tables
        return s

    def on_planes(self, out, s):
        for i, coef, table in zip(starts(t.size for t in s.tables), s.coefs[-len(s.tables) :], s.tables):
            self.p.sum(out.slice("v", i, table.size), coef, table)
        return out

    def over_first_sums(self, sides):
        e, p, summands, last = self.e, self.p, {}, self.terms[-1].s
        for s in sides:
            most = log2(max(s.x.sums) // 32)
            for j, (cube, mix) in enumerate(s.stages):
                fewer = last.point.eq(4 + log2(mix.cells), i=2 ** (most - log2(mix.cells))).at(i=0)
                tables = mix.tables(p, last.point, 0, last.at["half"], p.sum("", fewer, last.eq("j").at(j=j), s.parted.coefs[2]))
                summands[s.first, j] = self.spelled(
                    s.planes[1 + j], tables, [s.Z[j].at(t=0)], hi=cube.cells, q=16
                )
        p.note("first_sums", self.terms, sides=sides, summands=summands)
        e.sumcheck([*summands.values()], bare=True)
        for s, j in product(sides, range(3)):
            S, (rows, columns) = summands[s.first, j], s.planes[1 + j].axes.values()
            a = p.sum("v", self.on_planes(p.field("weights", v=rows), S), S.eq_card)
            e.claim_rows(self.commitment, s.first + 1 + j, a.rename(v="row"), S.point.eq(S.at["q"], col=columns))
        return summands

    def over_places(self, sides, before):
        e, p = self.e, self.p
        for s in sides:
            planes, k, n, row = s.planes[0], s.x.dealings[0][0], s.x.slots // p.cards, 2
            _, high, low = self.on_place(s, s.parted)
            more, S = [p.sum("hi lo", high, p.sum("lo", s.parted.eq_card, low)).reshape(col=n)], before[s.first, 0]
            halves = p.const(
                [int(a >> q & 1 if q < k else a % 2 == 0) for q in range(k + 1) for a in range(2**k)], v=k + 1, lo=2**k
            )
            on_address = p.sum(
                "lo", s.stages[0][0].tables(p, S.point, S.at["q"], S.r.size - log2(p.cards), S.coefs[0])[0], halves
            )
            on_address = on_address.reshape(run=2**k // p.cards // self.run, card=p.cards, lo=self.run).by_card("card")
            public = [
                S.eq("hi"),
                S.point.eq(S.r.size - log2(p.cards), owner=p.cards),
                on_address,
            ]  # Cube c lies on card c mod cards.
            s.summands = [
                Summand(
                    public,
                    [a.split("col", hi=n >> k, owner=p.cards, **on_address.axes) for a in (*more, planes.at(row=1))],
                )
            ]
            for j, (cube, _) in enumerate(s.stages[1:], 1):
                S = before[s.first, j]
                s.summands.append(
                    self.spelled(
                        planes.slice("row", row, cube.planes),
                        cube.tables(p, S.point, S.at["q"], S.r.size - log2(p.cards), S.coefs[0]),
                        more,
                        col=n,
                    )
                )
                row += cube.planes
        p.note("index_places", self.terms, sides=sides)
        e.sumcheck([S for s in sides for S in s.summands], bare=True)

        for s in sides:
            on_plane, on_eq, row, (first, *others) = (
                p.zero(p.field("weights", v=s.planes[0].axes["row"])),
                p.zero(p.field("weights")),
                2,
                s.summands,
            )
            for S in s.summands:
                p.sum(on_eq, S.coefs[0], add=True)
            p.copy(on_plane.at(v=1), first.coefs[-1])
            for S, (cube, _) in zip(others, s.stages[1:]):
                self.on_planes(on_plane.slice("v", row, cube.planes), S)
                row += cube.planes
            _, high, on_low = new = self.on_place(s, first, "lo")
            e.constant(on_eq, *(p.sum("", *pair) for pair in zip(self.on_place(s, s.parted), new)))
            a = p.sum("v hi", on_plane, high, first.eq_card)
            e.claim_rows(self.commitment, s.first, a.reshape(row=a.size), on_low.rename(lo="col"))
