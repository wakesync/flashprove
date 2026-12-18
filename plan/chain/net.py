# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Nets and the power rule (spec/LONG.md, section 4)."""

from types import SimpleNamespace

from plan.equation import Summand
from plan.function import axes
from plan.chain.g127 import ORDER
from plan.program import ceil_div, log2, round_up
from plan.tensors import Axis

PLACE = 64  # numbers in a place of a table of sums


def levels_of(rows):
    """The rows of a tree's levels."""
    out = [rows]
    while out[-1] > 1:
        out.append(round_up(out[-1] // 2, 2) if out[-1] > 2 else 1)
    return out


class Net:
    def __init__(self, F, n):
        """Draws it, for pages of n places."""
        self.F, self.p, self.n, s = F, F.program, n, F.chain
        p, engine = self.p, F.engine
        self.trials, self.items, self.q, self.slots = s.trials, s.items, s.buckets, s.slots
        self.lines = 2 * s.slots**3 if s.slots else n
        self.rows = ceil_div(self.lines, self.q - 1)
        if P := s.slots:
            assert n <= P**4
            engine.work(s.order_work)
            engine.risk("nets", 2**-101.4)
            ranks = p.new("list", "ranks", place=P**4)
            p.emit("order", {"out": ranks.buffer.name, "first": p.first()}, (), [ranks])
            edge, times = ranks.slice("place", 0, n), p.const([a * b % P for a in range(P) for b in range(P)], "list")
            a, b, c, d = ((edge, P**i, P) for i in range(4))
            ab, ac = (times.take("i", p.index("place", terms=[(*a, P), (*x, 1)])) for x in (b, c))
            c, d = (p.index("place", terms=[(*x, 1), (y, 1, 0, 1)]) for x, y in ((c, ab), (d, ac)))
            self.line, self.slot = (p.new("list", name, side=2, place=n) for name in ("lines", "slots"))
            p.index(self.line.at(side=0), terms=[(edge, P, 0, 1)])
            p.index(self.line.at(side=1), P**3, terms=[(*a, 1), (c, 1, P, P), (d, 1, P, P * P)])
            for side, x in enumerate((a, b)):
                p.index(self.slot.at(side=side), terms=[(*x, 1)])
        engine.work(s.shift_work)
        engine.risk("nets", (1 / self.q + 2.0**-s.items) ** s.trials)
        shifts = p.draw(self.q * s.trials * self.rows, trial=s.trials, row=self.rows)
        self.picks = p.flips(bucket=self.q, trial=s.trials, i=s.items)
        p.note("net", self, shifts=shifts)
        moved = p.index(
            p.new("list", "moved", trial=s.trials, row=self.rows, j=self.q - 1),
            steps={"j": 1},
            terms=[(shifts, 1, self.q, 1)],
        )
        self.bucket = p.index("trial row j", terms=[(moved, 1, self.q, 1)])
        self.make_wires()

    def by_line(self, array):
        """From (row, j)."""
        others = {a: n for a, n in array.axes.items() if a not in ("row", "j")}
        return array.reshape(**others, line=self.rows * (self.q - 1)).slice("line", 0, self.lines)

    def make_wires(self):
        """For the prover: what each tree's leaves read, and sig."""
        p, q, trials = self.p, self.q, self.trials

        def absent(name, size, **axes):
            return p.index(p.new("list", name, **axes), size)

        self.wires = []
        if self.slots:
            wires, where = absent("wires", self.n, i=self.slots * self.lines), p.index(
                "side place", terms=[(self.slot, 1, 0, self.lines), (self.line, 1, 0, 1)]
            )
            p.index(wires.take("i", where), steps={"place": 1})
            self.wires.append((wires, self.n, self.slots, self.lines))
        wires = absent("wires", self.lines, row=self.rows, trial=trials, bucket=q)
        p.index(wires.take("bucket", self.bucket), steps={"row": q - 1, "j": 1})
        self.wires.append((wires, self.lines, self.rows, trials * q))
        both = absent("wires", trials * q, bucket=q, trial=trials, pick=2)
        p.index(both.at(pick=1), steps={"trial": q, "bucket": 1})
        self.wires.append((p.copy("bucket trial i", both.take("pick", self.picks)), trials * q, q, trials * self.items))

        bucket = self.by_line(self.bucket)
        sides = (
            [p.copy("trial place", bucket.take("line", self.line.at(side=i))) for i in range(2)]
            if self.slots
            else [bucket.rename(line="place")]
        )
        sig = p.index("trial i place", terms=[(self.picks.take("bucket", x), 1, 0, 1) for x in sides])
        self.sig = p.copy(p.ints("sig", 1, False, **sig.axes), sig).reshape(item=trials * self.items, place=self.n)

    def on_buckets(self, p, on_item, *more):
        return p.sum(
            "trial bucket",
            on_item.reshape(trial=self.trials, i=self.items),
            p.const([0, 1], pick=2).take("pick", self.picks),
            *more,
        )

    def on_lines(self, p, on_bucket, *more):
        return self.by_line(p.sum("row j", on_bucket.take("bucket", self.bucket), *more))

    def on_places(self, p, on_line, on_slot=None):
        if not self.slots:
            return on_line.rename(line="place")
        return p.sum("place", on_line.take("line", self.line), *[on_slot.take("row", self.slot)] if on_slot else [])

    def weights(self, on_item):
        """Those of the places in the sum of on_item x sig."""
        return self.on_places(self.p, self.on_lines(self.p, self.on_buckets(self.p, on_item)))


class Sums:
    """The table of sums under a net, of int arrays on (unit, k, page, place), one a lot."""

    def __init__(self, F, net, arrays, bits, in_turn):
        self.F, self.net, self.bits, p = F, net, bits, F.program
        counts, items = [x.size // net.n for x in arrays], net.sig.axes["item"]
        self.firsts = [sum(counts[:i]) for i in range(len(arrays) + 1)]
        self.wide = wide = PLACE if items % PLACE == 0 else PLACE // 2
        assert items % wide == 0
        J1 = round_up(round((self.firsts[-1] / 400) ** 0.5) or 1, p.cards)
        j1, a, lane = axes(j1=J1, a=ceil_div(self.firsts[-1], J1), lane=32)
        j2 = Axis("j2", items // wide, kept=True)
        self.table = F.table("bucket sums", (j1, a, j2), (), lane, {"row": 4 * wide}, (j1, j2), hashed=True)
        self.table.aside = True  # It follows coins that came after the check matrices.
        self.values = p.zero(p.field("bucket sums", True, row=J1 * a.size, item=items))
        self.shapes = [{axis: n for axis, n in x.axes.items() if axis != "place"} for x in arrays]
        for i, x in enumerate(in_turn(arrays)):
            p.sum(self.of_lot(self.values, i), net.sig, x)
        F.G.recast(self.table.planes, self.values)

    def of_lot(self, array, i):
        return array.slice("row", self.firsts[i], self.firsts[i + 1] - self.firsts[i]).split("row", **self.shapes[i])

    def join(self, on_rows, coins=()):
        """Half of the rule that the sums are right under these weights, one array or some factors a lot.
        Returns the weights on places, which complete the caller's term."""
        engine, p, t = self.F.engine, self.F.program, self.table.handle
        on_item = p.sum("item", *(own := (engine.coins(), engine.coins(apart=True, item=self.values.axes["item"]))))
        weights = p.zero(p.field("weights", True, row=self.values.axes["row"]))
        for i, factors in enumerate(on_rows):
            p.sum(self.of_lot(weights, i), *factors, scale=-1)
        shape = dict(j1=t.shape[0], a=t.shape[1])
        s, taken = Summand([weights.reshape(**shape)], [p.sum("row", self.values, on_item).reshape(**shape)]), []
        engine.sumcheck([p.note("sums", self, s=s, coins=[*own, *coins], taken=taken) and s])
        for first, quarters, lanes in (0, self.bits // 32, 32), (self.bits // 32, 1, self.bits % 32):
            if lanes:
                on_quarter = p.const([2 ** (32 * i) * (first <= i < first + quarters) for i in range(4)], quarter=4)
                on_row = p.sum(
                    "j2 i quarter", s.coefs[0], on_item.reshape(j2=t.shape[2], i=self.wide), on_quarter
                ).reshape(j2=t.shape[2], row=t.R)
                taken.append(
                    engine.claim(
                        t, [s.eq_card, s.eq("j1"), on_row], s.eq("a"), p.const([2**i * (i < lanes) for i in range(32)])
                    )
                )
        self.on_place = self.net.weights(on_item)
        return self.on_place

    def power_rule(self, E, lot, W, bases):
        """Joins it for a lot's values, which lie on (unit, page, place), part by part. Returns the terms that are left on the sums' bits,
        and for each of the lot's parts the weights of those on its values."""
        net, p, (units, ks, pages), i = self.net, E.p, self.shapes[lot.number].values(), lot.number
        planes = self.table.planes.slice(
            "place", self.firsts[i] * self.table.shape[2], units * ks * pages * self.table.shape[2]
        )
        bits = p.values(
            lot.ints("bits", 1, k=ks, page=pages, col=self.values.axes["item"], bit=128), planes, 4 * self.wide, [1]
        ).slice("bit", 0, self.bits)
        inverses = p.power(
            "k bit", bases, self.F.program.const([ORDER - 2**b for b in range(self.bits)], bit=self.bits)
        )

        def tree(source, stage, more=0, part=None, top=None):
            (wires, size, lines, width), used = stage, stage[2] + more
            rows = levels_of(round_up(used, 2) if used > 1 else 1)
            levels = [top] if top else [lot.elements("level", part, page=pages, row=n, col=width) for n in rows]
            if more:
                p.power(levels[0].slice("row", lines, more).split("row", k=ks, bit=self.bits), inverses, bits)
            if used < rows[0] and not top:
                p.copy(levels[0].at(row=used), p.const(1))
            p.emit(
                "trees",
                {
                    "in": source.spot(),
                    "size": size,
                    "pages": source.size // size,
                    "wires": wires.spot(),
                    "lines": lines,
                    "width": width,
                    "rows": rows[0],
                    "out": [level.spot() for level in levels],
                }
                | ({"top": True} if top else {}),
                [source, wires, *levels[: not top]],
                levels,
                can="p",
            )
            return levels

        # The trees over the first stage are large. If there are several parts, they are made in full only when their turn comes.
        first, *middle, last = net.wires
        whole = len(lot.parts) == 1 and tree(W[lot.parts[0]], first, part=lot.parts[0])
        trees = [whole[-1:] if whole else [lot.elements("level", page=pages, row=1, col=first[-1])]]
        for part in lot.parts * (not whole):
            tree(W[part], first, top=trees[0][0].slice("unit", *part))
        for stage in middle:
            trees.append(tree(trees[-1][-1], stage))
        on_page, on_col = [E.coins(each=True), E.coins(unit=units), E.coins(page=pages)], E.coins(col=last[-1])
        p.note("power_rule", self, lot=lot, coins=[*on_page, on_col])
        E.constant(*on_page, on_col)  # Every root is 1.
        on_page, on_row, on_col, s = descend(E, tree(trees[-1][-1], last, ks * self.bits), on_page, on_col)

        E.constant(*on_page, on_row, on_col)  # A leaf is 1 plus something.
        on_bit, fold = (p.zero(p.field(name, k=ks, bit=128)) for name in ("weights", "fold"))
        p.sum(
            on_bit.slice("bit", 0, self.bits),
            on_row.slice("row", net.q, ks * self.bits).split("row", k=ks, bit=self.bits),
            p.plus_one(inverses),
        )
        on_all = p.sum("unit page col", *on_page, on_col)
        p.sum(
            fold.slice("bit", 0, self.bits), on_all, p.power("unit k page col bit", p.const(0), bits)
        )  # 0^bit = 1 + bit
        p.sum(fold.slice("bit", 0, self.bits), p.sum("", on_all, each=False), add=True)
        on_bits = SimpleNamespace(
            sums=self,
            lot=i,
            weights=on_bit,
            fold=fold,
            on_page=on_page,
            left=s.point.eq(s.at["col"], i=32),
            right=s.point.eq(s.at["col"] + 5, i=last[-1] // 32),
        )
        on_col = net.on_buckets(p, on_col, on_row.slice("row", 0, net.q).rename(row="bucket"))
        E.constant(*on_page, on_col)
        on_col = on_col.reshape(col=on_col.size)

        def leaves(levels, on_page, on_col, lines):
            on_page, on_row, on_col, _ = descend(E, levels, on_page, on_col)
            if lines:
                on_leaf = net.on_lines(
                    p, on_col.reshape(trial=net.trials, bucket=net.q), on_row.slice("row", 0, net.rows)
                )
            else:
                on_leaf = net.on_places(p, on_col.rename(col="line"), on_row)
            E.constant(*on_page, on_row, on_col)  # An absent leaf is 1.
            E.constant(*on_page, on_leaf)
            return on_page, on_leaf.rename(**{next(iter(on_leaf.axes)): "col"})

        if middle:
            on_page, on_col = leaves(trees.pop(), on_page, on_col, True)
        weights = []
        for part in lot.parts:
            own = [a.slice("unit", *part) if "unit" in a.axes else a for a in on_page]
            own, on_place = leaves(whole or tree(W[part], first, part=part), own, on_col, not middle)
            weights.append((part, own, on_place.rename(col="place")))
        return on_bits, weights


def descend(E, levels, on_page, on_col):
    """Moves a term from a tree's roots to its leaves, one sum-check a level."""
    p, on_row, s = E.p, E.p.const([1], row=1), None
    for level in reversed(levels[:-1]):
        rows, width = level.axes["row"] // 2, level.axes["col"]
        if rows < on_row.size:  # The row beyond holds ones.
            E.constant(*on_page, on_row.at(row=rows), on_col)
        level = level.split("row", row=rows, side=2)
        at = {"row": 0, "col": log2(rows), "page": log2(rows) + log2(width)}
        p.note(
            "tree_level",
            E,
            s=(
                s := Summand([*on_page, on_row.slice("row", 0, rows), on_col], [level.at(side=0), level.at(side=1)], at)
            ),
        )
        E.sumcheck([s])
        on_side = s.coefs[0].but(axes={"side": 2}, strides={"side": 1})
        on_row = p.sum("row side", s.eq("row"), on_side).reshape(row=2 * rows)
        on_page, on_col = [s.eq_card, s.eq("unit"), s.eq("page")], s.eq("col")
    return on_page, on_row, on_col, s
