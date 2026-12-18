# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""An attention block's rules. See FUNCTION.md."""

import numpy as np

from functions.super.format import *
from functions.super.gadgets import Pieces
from functions.super.recipes import split
from plan.function import axes


class Falling:
    """A key's weight from its gap under the row's top, as the product of two forms. The coarse one goes by the step.
    The fine one reads the highest bits within the step, and gates: the upper bits of forms that stay in 0..3."""

    OUT = 1 + (len(FALL["coarse"]) << FALL_STEP)  # From here on the weight is 0.
    steps = Pieces([0, *range(1, OUT + 1, 2**FALL_STEP), OUT + 2**GAP])
    fields, coarse = {"gap": steps, "gates": len(FALL["gates"])}, [FALL["coarse"][0], *FALL["coarse"], 0]

    @staticmethod
    def form(coefs, planes):
        return sum(c * plane for c, plane in zip(coefs, [1, *planes]) if c)

    def within(self, gap):
        gap = np.maximum(gap.astype(np.int64) - 1, 0)
        planes = [gap >> i & 1 for i in range(FALL_STEP - FALL_READ, FALL_STEP)]
        for gate in FALL["gates"]:
            planes.append(self.form(gate, planes) >> 1)
        return planes

    def fill(self, gap):
        return {"gap": gap, "gates": sum(gate << i for i, gate in enumerate(self.within(gap)[FALL_READ:]))}

    def weight(self, gap):
        step = np.searchsorted(self.steps.starts, gap.astype(np.int64), "right") - 1
        return np.array(self.coarse)[step] * (self.form(FALL["fine"], self.within(gap)) + np.array(FALL["lifts"])[step])

    def apply(self, t):
        """Returns the gap, whether it is 0, and the weight."""
        gap, pick = t.gap()
        planes = t.gap.planes("offset")[FALL_STEP - FALL_READ : FALL_STEP] + t.planes("gates")
        for coefs, gate in zip(FALL["gates"], t.planes("gates")):
            t.bit(self.form(coefs, planes) - 2 * gate)
        at_top = pick([start == 0 for start in self.steps.starts])
        weight = t.store("coarse", pick(self.coarse), 15) * t.store(
            "fine", self.form(FALL["fine"], planes) + pick(FALL["lifts"]), 7
        )
        return gap, at_top, t.store("weights", weight, FALL_BITS)


class Triangle:
    """The tiles of the causal triangle."""

    def __init__(self, m):
        F, spans = m.F, m.span.size
        rows, columns = np.tril_indices(spans)
        self.tile = axes(tile=len(rows))
        self.tiles, self.rows = F.map(self.tile, (m.span, m.keyspan), rows * spans + columns), F.map(
            self.tile, m.span, rows
        )
        self.later = F.public(self.tile, 1 * (rows == columns)) * F.public(
            (m.pos, m.key), np.triu(np.ones((32, 32), int), 1)
        )
        if m.layout:
            self.later += m.layout.foreign(self.tiles)


class Attention:
    def attention_axes(self):
        """Returns the axes of the block's weights."""
        c = self.config
        self.key_head = axes(key_head=c["key_heads"])
        self.queries, self.C = (*split("query", c["queries"] // c["key_heads"], 5), self.key_head), split("c", HEAD, 32)
        self.triangle = Triangle(self)
        Q, K = (self.queries, self.C), (self.key_head, self.C)
        return dict(q=(Q, self.W), k=(K, self.D), v=(K, self.D), o=(self.D, Q))

    def score_place(self):
        """And its chunk."""
        return (self.slot, self.triangle.tile, self.key_head, self.pos, self.queries[0]), (
            (self.slot, self.queries[0]) if is_long(self.config) else self.slot
        )

    def attention(self, stream, w):
        F, heads, C, key, falling, whole = self.F, self.queries, self.C, self.key, Falling(), self.triangle
        with self.calling("project", None, w, "q k v", stream=stream.x, features=stream.features):
            t = self.wide("queries", (heads, C), QUERY)
            q = t.store("q", t(self.times(stream.features, w, "q")), QUERY.bits)
            t = self.wide("keys", (self.key_head, C), {"k": KEY, "v": VALUE})
            k, v = (
                t.store(name, part(self.times(stream.x, w, name)), part.gadget.bits)
                for name, part in (("k", t.k), ("v", t.v))
            )

        assert HEAD << QUERY.bits + KEY.bits <= 2 ** (GAP - 1)
        # Scores are counted from their lower bound. Later keys lie under a ceiling that none comes near.
        scores, floor, ceiling = (q * self.earlier(k)).sum(C), 1 - 2 ** (GAP - 1), 2**GAP - 1 + falling.OUT

        def gaps(top):
            top = (whole.rows * (top - ceiling)).sum(self.span)
            return ceiling + floor + top - whole.later * top - (whole.tiles * scores).sum(self.span, self.keyspan)

        with self.calling("tops", q=q, k=k, **self.listed):
            tops = F.note(
                "tops",
                (self.T, heads),
                scores - floor,
                (whole.tiles * (1 - whole.later)).sum(whole.tile),
                over=self.keys,
                fill=lambda score, seen: (score * seen).max((-2, -1)),
            )
        with self.calling("scores", late=True, q=q, k=k, tops=tops, **self.listed):
            place, chunk = self.score_place()
            table = F.part("table", falling, place, heads[1], key, chunk)
            table.lay(falling.fill, gaps(tops))
            gap, at_top, weights = table()

        def mixed(weights, values):
            return (whole.tiles * weights * values).sum(whole.tile, self.keys)

        with self.calling("attend", q=q, k=k, v=v, tops=tops, **self.listed):
            on, bits = (F.card, place, heads[1], key), position_bits(self.config)
            early = F.note("weights", on, gaps(tops), fill=falling.weight, bits=FALL_BITS)
            t = self.words(
                "words",
                heads,
                {"top": GAP, "ties": bits, "factor": AVERAGE - FALL_BITS + 1}
                | dict.fromkeys(("rest", "room"), FALL_BITS + bits),
            )
            t.lay(
                lambda top, n: {
                    "top": top,
                    "factor": 2**AVERAGE // n,
                    "rest": 2**AVERAGE % n,
                    "room": n - 1 - 2**AVERAGE % n,
                },
                tops,
                mixed(early, 1),
            )
            t.lay(
                lambda gap: {"ties": (gap == 1).sum((-2, -1)) - 1},
                (whole.tiles * (1 - whole.later) * (gaps(tops) + 1)).sum(whole.tile),
                over=self.keys,
            )
            table.rule(gaps(t.top) - gap)
            t.rule((whole.rows * at_top).sum(whole.tile, key) - 1 - t.ties)
            total = t.rest + t.room + 1
            t.rule(mixed(weights, 1) - total)
            t.rule(t.factor * total + t.rest - 2**AVERAGE)
            factors = F.note("factors", (self.T, heads), t.factor)
            sums = F.store(
                "sums",
                mixed(weights, self.earlier(v)),
                q.axes,
                FALL_BITS + bits + VALUE.bits,
                mixed(early, self.earlier(v)),
            )

        with self.calling("average", late=True, sums=sums, factors=factors):
            rounded = self.wide("table", (heads, C), MIXED)
            o = rounded.store("o", rounded(t.factor * sums), VALUE.bits)
        return self.add(w, o=o)
