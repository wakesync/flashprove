# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's total program (FUNCTION.md, section 5)."""

from fractions import Fraction
from functools import cache
from types import SimpleNamespace

import numpy as np

from functions.exact.sites import two
from functions.far.format import *
from functions.far.link import Link, Product, Reading
from functions.far.rules import Far
from functions.far.run import Pairs
from functions.far.tokens import hashed_bits
from plan.chain import Push, tied
from plan.function import axes
from plan.equation import Summand
from plan.function import new_array
from plan.tensors import Virtual


class Stepped(Reading):
    """Its weights, on (i, state), also depend on the position i in a strip."""

    def __init__(self, F, t, side, weights):
        def take(on_chunk, on_place, on_lane):
            n, states = on_place.size, weights.axes["state"]
            on_chunk, on_lane = (p.copy(tuple(a.axes), a) for a in (on_chunk, on_lane))
            F.call(
                "far_tally",
                {"side": side},
                {"looks": t.looks, "on_chunk": on_chunk, "on_lane": on_lane},
                {"out": (tally := p.field("tally", True, place=n, state=states))},
            )
            public = p.sum(
                "strip i state", on_place.reshape(strip=n // weights.axes["i"], i=weights.axes["i"]), weights
            ).reshape(place=n, state=states)
            F.engine.sumcheck([s := p.note("stepped", Summand([public], [tally]), reading=self)])
            p.note("after_steps", self, inner=(inner := Reading(F, t, "rank", s.eq("state").rename(state="i"))))
            inner.take(p.sum(tuple(on_chunk.axes), on_chunk, s.eq_card, s.coefs[0]), s.eq("place"), on_lane)

        p = F.program
        super().__init__(F, t, "rank", None)
        self.take = take


class TotalLink(Link):
    def __init__(self, *args):
        super().__init__(*args)
        self.sizes = {"a": 4 * UPPER["q"], "b": 4 * UPPER["k"]}

    def public(self, s):
        """The table at the point of s, by b and B. It is exact from the shift WHOLE on."""
        p, (a, b) = self.p, np.ogrid[: self.sizes["a"], : self.sizes["b"]]
        rounded = [
            [[(x * y >> WHOLE - 1 - shift) + 1 >> 1 for y in range(128, 256)] for x in range(128, 256)]
            for shift in range(WHOLE - 16, WHOLE)
        ]
        rows = self.fold(p.const([*np.ravel(rounded), *[0] * 128**2], shift=17, A=128, B=128), s)
        n, ranks = self.sizes["a"], WHOLE - 16 + np.arange(16) - b.T  # For each b and shift, the one a, or else a 0.
        on_a = p.zero(p.field("weights", a=n + 1))
        p.copy(on_a.slice("a", 0, n), s.eq("a"))
        near = p.const(np.where((0 <= ranks) & (ranks < n), ranks, n).ravel(), "list", b=b.size, shift=16)
        powers = p.const(
            [0, *(2**i for i in range(sum(self.sizes.values()) - WHOLE))], i=sum(self.sizes.values()) - WHOLE + 1
        )
        exact = p.sum(
            "b", powers.take("i", p.const((a + b + 1 - WHOLE).clip(0).ravel(), "list", **self.sizes)), s.eq("a")
        )
        out = p.sum("b B", rows.slice("shift", 0, 16), near := p.copy("b shift", on_a.take("a", near)), s.coefs[1])
        last = p.sum("B", rows.at(shift=16), s.coefs[1])  # It is 0, but whole_table has it for all other a.
        p.sum(out, p.sum("", on_a).repeat(b=b.size), last, add=True)
        p.sum(out, p.sum("b", near), last, scale=-1, add=True)
        return p.sum(
            out,
            exact,
            p.const(range(128, 256), B=128),
            p.sum("", p.const(range(128, 256), A=128), s.eq("A"), s.coefs[1]),
            add=True,
        )

    @cache
    def whole_table(self):
        F, a, b, (A, B) = self.F, axes(up_a=UPPER["q"], down_a=4), axes(up_b=UPPER["k"], down_b=4), self.mantissas()
        (i, j), most = np.ogrid[: self.sizes["a"], : self.sizes["b"]], sum(self.sizes.values()) - WHOLE
        shift, power = axes(shift=17, whole_shift=most + 1)
        rounded = [
            [[(x * y >> WHOLE - 1 - s) + 1 >> 1 for y in range(128, 256)] for x in range(128, 256)]
            for s in range(WHOLE - 16, WHOLE)
        ]
        near = F.map(
            (a, b), shift, np.where((WHOLE - 16 <= i + j) & (i + j < WHOLE), i + j + 16 - WHOLE, 16)
        ) * F.public((shift, A, B), [*np.ravel(rounded), *[0] * 128**2])
        whole = F.map((a, b), power, (i + j + 1 - WHOLE).clip(0)) * F.public(power, [0, *(2**n for n in range(most))])
        return a, b, near.sum(shift) + whole.sum(power) * F.public(A, range(128, 256)) * F.public(B, range(128, 256))

    def both_sides(self, held):
        F, (a, b, table), (A, B), (rung, other) = (
            self.F,
            self.whole_table(),
            self.mantissas(),
            axes(rung=RUNGS + 1, other_down=4),
        )
        q, k = self.states(held.q, A, 1), self.states(held.k, B, 1)
        for x, t, (_, down) in (q, held.q, a), (k, held.k, b):
            x.below = Virtual(
                f"{t}/below",
                (F.map(x.power.state, down, np.arange(13) % 4) * x.power).sum(x.power.state),
                (*t.axes, down),
            )
        (up, down), state = a, q.rank.state
        q.stepped = Virtual(
            f"{held.q}/stepped", (tied((rung, up), state, added=True) * q.rank).sum(state), (*held.q.axes, rung, up)
        )
        q.coarse = Virtual(f"{held.q}/coarse", q.stepped * q.below, (*held.q.axes, rung, *a))
        above = [(tied(state, up, more) * q.rank).sum(state) for more in (1, 2)]
        fine = above[0] * q.below.at({down: 0}) * F.map((), down, 3) + above[1] * (
            tied(down, other, 1) * q.below.at({down: other})
        ).sum(other)
        q.fine = Virtual(f"{held.q}/fine", fine, (*held.q.axes, *a))
        k.ranks = Virtual(f"{held.k}/ranks", k.rank.at({state: b[0]}) * k.below, (*held.k.axes, *b))
        k.looked = self.look(k, held.k, held.k.axes)
        both = [
            getattr(x, name) for x in (q, k) for name in ("high", "low", "rank", "power", "signed", "mantissa", "below")
        ]
        return q, k, [*both, q.stepped, q.coarse, q.fine, k.ranks, k.looked]

    def looked(self, t, side, s, rank, mantissa, **by_row):
        def made(a, part, **reads):
            a.make = lambda: F.call(
                "far_look", {"side": side, "part": part}, reads | {"looks": t.looks}, {"out": a.array}
            )
            self.made.append(a)
            return a

        def listed(array, places):
            """With a 0 at place -1."""
            wide = p.zero(p.field("weights", i=array.size + 1))
            p.copy(wide.slice("i", 0, array.size), array)
            return p.copy(
                "i", wide.rename(i="j").take("j", p.const(np.array(places) % wide.size, "list", i=len(places)))
            )

        def form(field, weights):
            part = {"rank": "above", "power": "below"}[field]
            return made(
                Reading(F, t, field, weights), part, **{part: weights if field == "rank" else listed(weights, range(4))}
            )

        def product(name, a, **reads):
            return made(Product(f"{t}/{name}", a, t.axes, new_array(p, "field", f"{t}/{name}", t.axes)), name, **reads)

        F, p, states, powers = self.F, self.p, np.arange(UPPER["k"]), np.arange(13)
        low, high = s.point.eq(s.at[mantissa], i=16), s.point.eq(s.at[mantissa] + 4, i=8)
        down, up = s.point.eq(s.at[rank], i=4), s.point.eq(s.at[rank] + 2, i=UPPER[side])
        signed = listed(p.sum("sign i", p.const([1, -1], sign=2), high).reshape(i=16), range(-1, 16))
        readings = [
            (made(Reading(F, t, "high", signed), "high", high=high), "signed", 1),
            (made(Reading(F, t, "low", low), "low", low=low), "low", 0),
        ]
        both = product("mantissa", readings[0][0] * readings[1][0], high=high, low=low)
        p.note("looked", t, s=s, readings=readings)
        if not by_row:
            readings += (form("rank", up), "up", 0), (form("power", listed(down, powers % 4)), "down", None)
            return product("rank", readings[2][0] * readings[3][0], up=up, down=down) * both
        behind = listed(up, (states - np.c_[: RUNGS + 1]).clip(-1).ravel()).reshape(rung=RUNGS + 1, state=len(states))
        weights = p.zero(p.field("weights", i=by_row["coarse"].axes["i"], state=len(states)))
        for rung in range(RUNGS + 1):  # Outer products cost a tape little.
            p.sum(weights, by_row["coarse"].at(rung=rung), behind.at(rung=rung), add=True)
        readings += (made(Stepped(F, t, side, weights), "stepped", stepped=weights), "stepped", 0), (
            form("power", listed(down, powers % 4)),
            "down",
            None,
        )
        for more in range(2):
            readings += (form("rank", listed(up, states + 1 + more)), "up", 1 + more), (
                form("power", listed(down, np.where((powers % 4 > 0) == more, (powers + 3) % 4, -1))),
                "down",
                more,
            )
        coarse, *fine = (a * b for (a, *_), (b, *_) in zip(readings[2::2], readings[3::2]))
        return product("rank", coarse + self.by_position(by_row["fine"]) * sum(fine), up=up, down=down, **by_row) * both


class TotalPairs(Pairs):
    more, top_words = [2 ** (STEP - 1 - j) for j in range(STEP)], 9

    def all_pushes(self, c):
        first, second, *rungs = c["pushes"]
        pushes = [
            Push(first["labels"], first["lift"], first["labels"][1] + first["lift"], 2),
            Push(n := second["labels"], 1, n + 1, 1, [(x + WIDE_CELL - 1) // WIDE_CELL for x in range(n)]),
        ]
        for (middle, top), x in zip(STEPS, rungs):
            pushes.append(
                Push(
                    n := x["labels"],
                    1,
                    n + 1,
                    1,
                    (16 * (top - (np.arange(n) - middle).clip(BOTTOM, top))).tolist(),
                    x["back"],
                )
            )
        return pushes

    def on_scores(self, first, second, *rungs):
        p, coarse = self.p, self.p.field("weights", rung=RUNGS + 1, i=first.size)
        p.sum(p.sum(coarse.at(rung=0), first, scale=-1), second, scale=-WIDE_CELL, add=True)
        for i, (a, below) in enumerate(zip(rungs, [first, *rungs]), 1):
            p.sum(p.sum(coarse.at(rung=i), a, scale=-1), below, scale=16, add=True)
        return {"coarse": coarse, "fine": second}

    def weigh_rows(self, first, second, *rungs):
        p, middle, self.rungs = self.p, self.model.config["mid"], [first, *rungs]
        self.on_row = p.sum("i", second, scale=middle + 1)
        for a, own, above in zip(
            self.rungs,
            [middle // WIDE_CELL + self.pushes[0].lift, *(x + 1 for x, _ in STEPS)],
            [*(16 * x for _, x in STEPS), -(2**12)],
        ):
            p.sum(self.on_row, a, scale=own + above, add=True)

    def base(self, rows):
        place = self.model.link.by_position
        return sum(place(a) * digit for a, digit in zip(self.rungs[2:], self.digits(rows))) + place(self.on_row)

    def digits(self, rows):
        """Bit i of R is bit i + 11 of 2,048 R."""
        return [
            rows.top[max(4 * rung - 11, 0) : 4 * rung - 7 if rung < RUNGS else TOP_BITS] * 2 ** max(11 - 4 * rung, 0)
            for rung in range(2, RUNGS + 1)
        ]

    tops = digits

    def distances(self, tops, c, s, later):
        config, c = self.model.config, [c.at({c.axes[-1]: rung}) for rung in range(RUNGS + 1)]
        above = [16 * c[rung] + 16 * top for rung, (_, top) in enumerate(STEPS, 1)] + [-(2**12)]
        rungs = [
            -c[rung] + digit + above[rung] + middle
            for rung, (digit, (middle, _)) in enumerate(zip([0, *tops], STEPS), 1)
        ]
        return [
            above[0] - c[0] + config["mid"] // WIDE_CELL + config["offset"] * later,
            s - WIDE_CELL * c[0] + config["mid"],
            *rungs,
        ]


class Total(Far):
    link_kind, pairs_kind = TotalLink, TotalPairs

    def codes(self, x, side, heads):
        def make(**more):
            F.call(
                "far_codes",
                {"side": side, "abreast": t.abreast} | more,
                {"in": x, "carries": x.carries},
                tied | {"bits": t.coded.planes},
            )

        F, outer = self.F, (heads, self.C[:2])
        t = self.hold(side + "_codes", (self.T[1:], outer), (), self.C[2:], TOTAL_CODE, outer)
        forms = SimpleNamespace(**read_total(t))
        F.code_bits(t, hashed_total(t))
        tied = {name: F.stored(f"{t}/{name}", getattr(forms, name), t.axes, 2) for name in ("mantissa", "power")}
        t.looks = F.buffer(f"{t}/looks", "raw", 4 * x.site.n)
        if F.plan:
            t.coded.make = make
        t.lay = lambda: F.call(
            "far_lay", {"side": side, "abreast": t.abreast}, {"bits": t.coded.planes}, {"table": t, "looks": t.looks}
        )
        size, level = (Virtual("cell", x.site.forms[name], t.axes) for name in ("size", "level"))
        size.role = level.role = "cell"
        F.rule(tied["mantissa"] * tied["power"] - 64 * size)
        F.rule(forms.level - level)
        F.settle(*tied.values())
        return t

    def reach(self, q, k, tops, picks):
        F, H, source, (card, slot, span, pos) = self.F, self.H, self.source, self.T
        rows = self.hold("rows", (slot, span, H), (), pos, {"top": TOP_BITS}, H)
        copies = self.hold("copies", H, source, self.spare, {"on": 1, "far": 1})
        F.exact(copies.on - self.word("heard"), by=q.site.table)
        F.exact(copies.far - self.is_far(), by=q.site.table)
        call = (
            "far_reach",
            {"abreast": {"rows": rows.abreast}},
            {"tops": tops, "sources": self.word("heard"), "far": self.word("far")},
            {"rows": rows, "copies": copies},
        )
        queries, others, picked = self.codes(q, "q", H), self.codes(k, "k", source), copies.on.at({self.spare: 0})
        F.rule(one := (live := picked.sum(source)) * (live - 1))
        self.same_copies(copies)
        return (
            SimpleNamespace(
                tables=[queries, others, rows, copies],
                bounding=[one],
                same=[a for a, _ in F.waiting[-2:]],
                parked=[*map(hashed_bits, (queries, others, rows, copies))],
                q=queries,
                k=others,
                rows=rows,
                copies=copies,
                picked=picked,
                live=live,
                picks=picks,
                far=copies.far.at({(H, source, self.spare): 0}),
            ),
            call,
        )

    def least(self, t, total, pairs):
        """With r one less, the total would pass 1."""
        pairs.revived = a = pairs.other(Fraction(2) ** WEIGHT_GRID, self.config["length"].bit_length() + STEP + 12)
        a.grid, a.make = WEIGHT_GRID, lambda: self.F.call(
            "far_sums", {"part": "revived"}, pairs.reads, {"out": a.array}
        )
        self.F.exact((2**STEP * total + a - 1) * two(-WEIGHT_GRID) - 1 - t.margin)
