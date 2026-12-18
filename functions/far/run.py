# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The chain's run for the far function (plan/chain/CHAIN.md), and the first steps of its link."""

from fractions import Fraction
from types import SimpleNamespace

import numpy as np

from functions.far.format import *
from functions.far.tokens import parts
from plan.chain import Lot, Push, Region, Run, digits_for
from plan.program import log2
from plan.tensors import Tensor


def stated(r, x, earlier, live, far, picked, q, looked, tops):
    """What the kernel's statement has on pairs, from the rows' side and the keys'."""
    M = r.model
    strip = np.arange(x.square[0].size) // (M.link.length // r.g)
    x.wide = r.F.public(x.square, 1 * (strip <= strip[:, None]))  # The link counts whole squares of strips.
    gate, x.wide_gate = (
        x.same * (x.both * near).sum(x.square) * live + earlier * live * far for near in (x.below, x.wide)
    )
    c, s = M.link.scores(r, x.keys, picked, q, looked)
    return SimpleNamespace(
        **vars(x), gate=gate, earlier=earlier, d=r.run.distances(tops, c, s, x.later), c=c, s=s, tops=tops
    )


class Layer(Region):
    def __init__(self, model, held, v):
        M, F, keys = model, model.F, model.config["length"].bit_length()
        super().__init__(
            F, M.prefix + "pairs", [*M.held[-1]], M.config["g"], M.T, M.H, M.C, v, Fraction(2) ** GRID, [v.site.table]
        )
        self.copied, self.model, self.own = [held.copies], model, held
        self.sums = self.total(Fraction(2) ** WEIGHT_GRID, keys - WEIGHT_GRID), self.mix(
            Fraction(2) ** WEIGHT_GRID, keys - WEIGHT_GRID + TOP - GRID
        )
        for a, part, grid in zip(self.sums, ("total", "mix"), (WEIGHT_GRID, WEIGHT_GRID + GRID)):
            a.grid, a.make = grid, lambda a=a, part=part: F.call(
                "far_sums", {"part": part}, self.reads, {"out": a.array}
            )
        self.sums[1].fold = lambda c, out: F.call("far_sums", {"part": "fold"}, self.reads | {"c": c}, {"out": out})

    def statement(self):
        M, held, x = self.model, self.own, self.squares(2)
        earlier = self.F.public((self.tokens[:2], x.keys[:2]), M.link.earlier)
        q, k, named = M.link.sides(held)
        s = stated(self, x, earlier, held.live, held.far, held.picked, q, k.looked, self.run.tops(held.rows))
        held.c, held.s = s.c, s.s
        return SimpleNamespace(
            **vars(s),
            tables=held.tables,
            bounding=held.bounding,
            seen=self.seen,
            follows=[held.picked * held.live - held.picked],
            named=[*named, s.c, s.s],
        )

    @property
    def seen(self):
        return (self.own.picked * self.v).sum(self.model.source)

    def write_fold(self, a, c0, c, out):
        self.F.call("far_fold", {"g": self.g}, self.reads | {"a": a, "c0": c0, "c": c}, {"out": out})


class Pairs(Run):
    waiting, more, top_words = [], (), 1

    def __init__(self, model):
        c, g = model.config, model.config["g"]
        (request, part), band = (x.repeat(c["positions"] // g) for x in parts(c)), np.arange(
            c["cards"] * c["slots"] * c["positions"] // g
        )
        same, strip = request == request[:, None], band // (model.link.length // g)
        near, far = same & (part == part[:, None]) & (band <= band[:, None]), same & (part < part[:, None])
        self.helpers = np.nonzero((strip == strip[:, None]) & (band > band[:, None]))
        groups = [(key, *np.nonzero(x), *c["lots"][key]) for key, x in (("near", near), ("far", far)) if x.any()]
        super().__init__(
            model.F,
            [2 ** (OCTAVES - 1 - j) for j in range(OCTAVES)],
            CURVE,
            self.all_pushes(c),
            groups,
            c["layers"],
            **{"second": (self.more, CURVE)} if self.more else {},
        )
        self.takes_at_once = c.get("takes_at_once", False)
        self.model, (self.store, self.kept, self.rings) = model, (
            {name: self.F.buffer(name, "raw", 16)} for name in ("store", "cells", "rings")
        )

    def all_pushes(self, c):
        first, second = c["pushes"]
        return [
            Push(first["labels"], first["lift"], 2 * first["lift"] + c["offset"], 2),
            Push(
                second["labels"],
                second["lift"],
                max(HEAD * WIDE_CELL + 1, second["labels"] + second["lift"]),
                1,
                [(x + WIDE_CELL - 1) // WIDE_CELL for x in range(second["labels"])],
            ),
        ]

    def tops(self, rows):
        return [rows.plus - rows.minus]

    def distances(self, tops, c, s, later):
        """Each push's d, for the kernel's statement."""
        config = self.model.config
        assert len(self.pushes) == 2, "the kernel's statement has no rung"
        return [
            Tensor.__mul__(tops[0], STEP << CELL) - c + config["mid"] // WIDE_CELL + config["offset"] * later,
            s - WIDE_CELL * c + config["mid"],
        ]

    def hold(self, number, held):
        F, rows = self.F, self.seats * self.tokens
        by_head = {
            "q": F.buffer("q", "raw", 2 * HEAD * rows),
            "k": F.buffer("k", "raw", 2 * HEAD * rows),
            "tops": F.buffer("tops", "list", rows * self.top_words),
            "picks": F.buffer("picks", "list", self.seats),
            "far": F.buffer("far", "list", 1),
        }
        F.call(
            "far_heads",
            {"abreast": {"q": held.q.abreast, "k": held.k.abreast, "rows": held.rows.abreast}},
            {"q_bits": held.q.coded.planes, "k_bits": held.k.coded.planes, "rows": held.rows, "copies": held.copies},
            by_head,
        )
        F.call("far_hold", {"layer": number, "g": self.g}, by_head, self.store)

    def tiles(self, lot):
        own = slice(lot.first * self.per_page, (lot.first + lot.pages) * self.per_page)
        return {"key": lot.key} | {
            key: np.where(self.exists, x, -1)[own].tolist()
            for key, x in (("bands", self.band_of), ("blocks", self.block_of))
        }

    def write_u(self, lot, limbs, out):
        self.F.call("far_u", self.tiles(lot), self.store | {"limbs": limbs}, {"out": out})

    def take(self, lot, states):
        self.F.call("far_take", self.tiles(lot), self.store | {"states": states}, self.kept)

    def push(self, m, i, factor, out):
        reads = (
            self.store
            | {"z": self.z, "undo": self.undo}
            | ({"factor": factor} if factor and (self.p.toy or len(self.pushes) > 2) else {})
        )
        self.F.call("far_push", {"m": m, "i": i}, reads, self.kept | self.rings | {"out": out})

    def held(self):
        return self.model.layers[: self.layers]

    def hash_ends(self):
        out = super().hash_ends()
        self.model.bring_held()
        return out

    def write_e(self, lot, t, out):
        self.F.call("far_e", self.tiles(lot), self.store | {"t": t}, {"out": out})

    def link(self, on_unit, on_half, on_page, on_place):
        """Two sum-checks leave one weight on bands, one on blocks and one on the place in a block. Here e counts on whole squares of strips."""
        F, p, g, c, bands = self.F, self.p, self.g, self.model.config, self.tokens // self.g

        def helpers(values, on_key):
            e = self.helper_lot().ints("e", digits_for(self.e_most), k=2, tile=count, key=g)
            F.call(
                "far_e",
                {"key": "near", "bands": self.helpers[0].tolist(), "blocks": self.helpers[1].tolist()},
                self.store | {"t": self.t},
                {"out": e},
            )
            squares = p.const(self.helpers[0] * bands + self.helpers[1], "list", tile=count)
            p.sum(
                values.take("square", squares),
                p.sum("tile", p.sum("unit k", on_unit, on_half), e, on_key, each=False),
                add=True,
            )

        s, on_key = self.to_squares(on_unit, on_half, on_page, on_place, (count := len(self.helpers[0])) and helpers)
        within, shape = log2(self.model.link.length // g), dict(
            card=p.cards, slot=c["slots"], strip=self.model.link.strips
        )
        (on_block, on_key_strip), (on_band, on_strip) = (
            (s.point.eq(at, b=2**within), s.point.eq(at + within, i=bands >> within).reshape(**shape))
            for at in (0, log2(bands))
        )
        t = p.sum("push which m", self.t, on_half.rename(k="h"))
        by_push = [p.sum("b m", on_band, t.at(push=i, which=0)).reshape(i=g << within) for i in range(len(self.pushes))]
        self.weights = self.on_scores(*by_push) | dict(
            on_strip=on_strip, on_key_strip=on_key_strip, on_key=p.sum("b key", on_block, on_key).reshape(i=g << within)
        )
        self.weigh_rows(*by_push)
        later = p.sum("m", p.const(np.triu(np.ones((g, g), int), 1).ravel(), m=g, key=g), on_key)
        masked = p.sum(p.sum("m", t.at(push=0, which=0), scale=c["offset"]), t.at(push=0, which=1), add=True)
        masked = p.sum("", later, masked)
        diagonal = p.sum("", on_band, on_block), p.sum("", on_strip, on_key_strip)
        self.on_later = p.sum("", masked, *diagonal)
        self.on_head = p.field("weights", layer=self.layers, seat=self.seats, card=p.cards)
        p.sum(self.on_head.by_card("card"), on_unit.reshape(seat=self.seats, layer=self.layers), s.coefs[0])
        p.note("link_weights", self)

    def on_scores(self, first, second):
        """By the position in a strip."""
        p = self.p
        return dict(coarse=p.sum(p.sum("i", first, scale=-1), second, scale=-WIDE_CELL, add=True), fine=second)

    def weigh_rows(self, first, second):
        """The weights on r and on 1."""
        p, c = self.p, self.model.config
        self.on_top = p.sum("i", first, scale=STEP << CELL)
        self.on_row = p.sum(
            p.sum("i", first, scale=c["mid"] // WIDE_CELL + self.pushes[0].lift),
            second,
            scale=c["mid"] + self.pushes[1].lift,
            add=True,
        )

    def base(self, rows):
        return self.model.link.by_position(self.on_top) * (rows.plus - rows.minus) + self.model.link.by_position(
            self.on_row
        )

    def helper_lot(self):
        return Lot(self.p, 0, 0, 0, self.units, "near", ())

    def join_soon(self, layer, held):
        """Some layers share their sum-checks. The look-ups of a whole tick don't fit beside one another."""
        c, self.waiting = self.model.config, self.waiting + [self.join_layer(layer, held)]
        last = (layer + 1) % c.get("together", 8) == 0 or layer + 1 == self.layers
        if last or len(self.waiting) >= c.get("settled", 4):
            while summands := sum((next(step, []) for step in self.waiting), []):
                self.F.engine.sumcheck(summands)
            if not last:
                self.F.terms.settle([], [], [], [], list(dict.fromkeys(self.model.link.made)))
            self.waiting, self.model.link.made = [], []

    def join_layer(self, layer, held):
        """The rest of the term on e."""
        M, F, p = self.model, self.F, self.p
        on_head = p.copy("seat card", self.on_head.at(layer=layer))
        p.note("join_layer", self, layer=layer, on_head=on_head)
        seen = yield from M.link.join(held, on_head, **self.weights)
        base = self.base(held.rows)
        for kind, a in ("base", M.link.spread(self.weights["on_strip"].by_card("card"), held) * seen * base), (
            "later",
            F.given((), self.on_later) * F.map((), F.card, 0),
        ):
            a = a * held.live * F.given(M.H, on_head)
            p.note("link_term", held, kind=kind)
            F.terms.add(a.sum(a.axes).terms)
