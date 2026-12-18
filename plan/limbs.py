# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Weights that are any bfloat16 numbers, committed as four limbs each (spec/PROTOCOL.md, section 8)."""

from functools import partial

from plan.equation import Summand
from plan.program import LIMBS, log2
from plan.running import Running

USUAL_LIMB = 1


def limbs(word):
    """The sum of 2^(64 l) x limb l is 2^133 times the number with these 16 bits."""
    shift = max(word >> 7 & 255, 1) - 1
    mantissa = (-1) ** (word >> 15) * (word % 2**15 - 128 * shift)
    return [mantissa << shift % 64 if limb == shift // 64 else 0 for limb in range(LIMBS)]


class LimbedFold(Running):
    """A card's run is on (limb, place, word), and on_word is on (limb, word). Until it is laid, the fold is the sum of
    a sparse rest and some dense limbs: the body is the usual one, and integer weights have limb 0."""

    def start(self, c):
        super().start(c)
        self.count = {}
        self.dense, self.rest = {USUAL_LIMB: self.body}, self.p.zero(
            self.p.new("raw", "rest", True, i=LIMBS * self.body.size // 16)
        )

    def add_runs(self, body, mix, parts):
        self.mix = parts[0].buffer.exact and mix  # for the next "early"
        if not self.mix:
            self.dense[0] = self.dense.get(0) or self.p.zero(self.p.field("running integers", True, **self.body.axes))
            super().add_runs(self.dense[0].reshape(**body.axes), mix, parts)

    def early(self, fields, *reads):
        if not self.mix:
            return super().early(fields, *reads)
        folding = {"out": self.body.spot(), "rest": self.rest.spot(), "w": self.mix.spot()} | self.count
        super().early(fields | folding, *reads, self.mix, writes=[self.body, self.rest])

    def read(self, new, keep, w=None):
        """The fold under weights on two of its axes, or all of it."""
        axes = {"fold": 2, "limb": LIMBS} | self.body.axes
        out = new(**{axis: n for axis, n in axes.items() if not w or axis not in w.axes})
        fields = (
            {"out": out.spot(), "rest": self.rest.spot(), "width": axes["word"], "by": keep}
            | self.count
            | ({"w": w.spot()} if w else {})
        )
        self.p.emit("restsums", fields, [self.rest, w or self.rest], [out], can="p")
        for limb, body in self.dense.items():
            self.p.sum(out.substitute("limb", limb), *([w.substitute("limb", limb)] if w else []), body, add=True)
        return out

    def by_word(self):
        return self.read(
            partial(self.p.field, "by word", True), "word", self.p.sum("fold place", self.on_fold, self.own_places)
        )

    def by_place(self):
        return self.read(partial(self.p.field, "by place", True), "place", self.on_word)

    def laid(self, sheet):
        return self.read(sheet.add, "entry")

    def column_summands(self, closing):
        def whole_places(c, *factors):
            n = factors[0].axes["col"]
            out = p.zero(p.field("padded", factors[0].per_card, limb=LIMBS, col=c.long_rows.pitch(factors[0])))
            p.sum(out.slice("col", 0, n), *factors)
            return out

        def summand(c, k, i, a, b):
            x, first = c.long_rows.tensors[i].reshape(row=a.size, col=b.size), p.const([1, 0, 0, 0], limb=LIMBS)
            by_column = c.by_column.get(k) or (p.limbsums(x, a) if x.buffer.exact else p.sum("col", a, x))
            return Summand(
                [whole_places(c, b, c.on_limb.pop(k, first))],
                [whole_places(c, by_column, *[first] * (not x.buffer.exact))],
                at,
            )

        p = self.p
        at = {
            "col": 0,
            "word": 0,
            "limb": max(log2(c.long_rows.pitch(b)) for c in closing for _, _, b in self.e.claims_on(c)),
        }
        old = [Summand([self.on_word], [self.by_word()], at)] if self.folded else []
        return old, [[summand(c, k, *claim) for k, claim in enumerate(c.claims)] for c in closing]

    def word_weights(self, summand):
        return self.p.sum("limb word", summand.eq("limb"), super().word_weights(summand))
