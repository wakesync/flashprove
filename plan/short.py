# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A tick's roots B and C, and the sum-checks that give its row weights (spec/PROTOCOL.md, sections 6 and 7)."""

from itertools import product
from math import inf

from plan.commitments import Sheet
from plan.engine import Engine, diagonal, fold_error
from plan.equation import Summand
from plan.program import PRIME, log2
from plan.wholes import Wholes

HALF = (PRIME + 1) // 2


class Short(Wholes, Engine):
    sheet_C = None
    unbounded = ()  # subset sums that are committed as words, and wait for their bits
    held = ()  # sheets whose numbers a later tick reads

    # Roots B and C

    def awaits_terms(self, sheet):
        return super().awaits_terms(sheet) or sheet in self.held or any(Z.sheet is sheet for Z in self.unbounded)

    def open_length(self):
        return inf if self.unbounded else super().open_length()

    def add_folds(self, sheet):
        for Z in (Z for Z in self.unbounded if not hasattr(Z, "bits")):
            Z.bits = self.lay_bits(sheet, Z.words, Z.width)
            self.p.note("bits", Z.words, bits=Z.bits)
        super().add_folds(sheet)

    def open_folded(self):
        super().open_folded()
        for Z in (Z for Z in self.unbounded if hasattr(Z, "bits")):
            g, g2 = self.minus_numbers(Z.bits)
            self.term(Z.words, g.share("left", self.cards), g2)
        self.unbounded = tuple(Z for Z in self.unbounded if not hasattr(Z, "bits"))

    def read_tables(self, tick):
        self.fill_sheet_C(tick)
        super().read_tables(tick)

    def fill_sheet_C(self, tick):
        """Root C also takes the rows' values of earlier commitments, and new masks."""
        self.sheet_C = Sheet(self.p, "subset sums")
        with self.p.tag("open"):
            (self.advice or self).reduce(self.sheet_C)
        self.add_pool(self.sheet_C)

    # Steps 5 and 6

    def fix_readings(self, sheet, grams):
        """G and z take terms as if they were committed. They stand for those of the near matrix."""
        self.dense |= {sheet.buffer: (True, {}), grams.buffer: (False, {})}

    def row_weights(self, tick):
        p, tables = self.p, tick.tables
        on_G, on_totals, on_z = self.reduce_readings(tables, tick.rows)

        # The terms are now a Q b and a l.
        on_square, on_total = (p.sum("table", s.coefs[0], s.eq("table")) for s in (on_G, on_totals))
        linear = p.zero(p.field("linear", True, row=tick.rows))
        for t, s in zip(tables, on_z):
            t.omega, t.on_claim = p.sum("j1 j2", s.coefs[0], s.eq("j1"), s.eq("j2")), s.eq("claim")
            p.sum(linear.slice("row", 0, t.R), t.omega, t.on_claim, t.z, add=True)
        self.add_own(tick, linear, on_z)
        linear = p.sum(p.sum("row", on_G.eq_card, linear, each=False), on_total, on_totals.secret[0], add=True)
        Q = p.sum("row col", on_square, on_G.secret[0])
        lam, of_Q, of_l = self.one_row(tick, on_G.eq("col").rename(col="row"), on_G.eq("row"), Q, linear)

        k = p.field("k", table=len(tables := self.kinds(tick)), i=2)
        p.sum(k.at(i=0), of_Q, on_square)
        p.sum(k.at(i=1), of_l, on_total)
        for i, t in enumerate(tables):
            t.k = k.at(table=i)
        return lam, p.sum("card", of_l, on_G.point.eq(on_G.r.size - log2(self.cards), card=self.cards))

    def reduce_readings(self, tables, R):
        """Joins that each row's total is G's diagonal. One sum-check then gives all terms the same weights on the rows."""
        p, count = self.p, len(kinds := self.kinds(self.tick))
        G, W = (p.zero(p.field(name, table=count, row=R, col=R)) for name in ("G", "weights"))
        all_grams = kinds[0].G.but(axes={"cell": sum(t.G.size for t in kinds)}, strides={"cell": 1}, offset=0)
        total, on_z = p.sum("cell", all_grams, each=False), []
        for i, t in enumerate(kinds if kinds is not tables else ()):
            self.lay_gram(G.at(table=i), W.at(table=i), t, total)
        for i, t in enumerate(tables):
            if kinds is tables:
                self.lay_gram(G.at(table=i), W.at(table=i), t, total)
            weights, z = (with_rounds(p, a, log2(R)) for a in (self.weight(t.z), t.z))
            on_z.append(Summand([weights], [z]))
        self.close(kinds[0].G)
        self.close(t.z)

        factors = [self.coins(table=count), self.eq_coins(row=R)]
        coins = p.sum("table row", *factors)
        p.sum(diagonal(W), coins, scale=-1, add=True)
        on_G, on_totals = Summand([W], [G]), Summand([coins], [p.copy("table row", diagonal(G))])
        p.note("readings", self.tick, coins=factors, on_G=on_G, on_totals=on_totals, on_z=on_z)
        self.sumcheck([on_G, on_totals, *on_z, *self.own_claims(self.tick)])
        return on_G, on_totals, on_z

    def lay_gram(self, G, W, t, total):
        for out, array in (G, t.G.but(buffer=total.buffer)), (W, self.weight(t.G)):
            self.p.copy(out.slice("row", 0, array.axes["row"]).slice("col", 0, array.axes["col"]), array)

    def own_claims(self, tick):
        """Further summands on row values (pages.py)."""
        return []

    def add_own(self, tick, linear, on_z):
        pass

    def one_row(self, tick, a, b, Q, linear):
        """Takes a Q b + a l. Returns lambda, and the factors of the terms lambda Q lambda and lambda l.
        The sum-check runs over the corners a + b, a - b, c and c', with samples of the held check sums."""
        p, held, cards = self.p, tick.held, self.cards // tick.sides
        k, blocks, left = 5 + log2(cards), [m // 16 for m in tick.matrix.sums], 16 - tick.matrix.hashed
        n, bits = k + 6, log2(max(blocks))
        (masks, held.on_masks), (pads, held.on_pads) = self.masks(sample=n, i=4), self.masks(round=k, sample=n)
        self.work()
        self.risk("lanes", 1.001 / PRIME + (bits + k + 6) ** n / PRIME**2)
        c, point, held.at = (
            self.coins(i=2, **a.axes),
            self.coins(apart=True, sample=n, l=log2(left) + 2 + bits),
            self.coins(apart=True, sample=n, round=k),
        )
        p.note("singles", point), p.note("singles", held.at)
        z = p.field(
            "z", sample=n, l=left + 3 + bits
        )  # eq on a block's sums and on the dealings, and the point on the blocks
        for j in range(n):
            p.eq(point.at(sample=j), z.at(sample=j).slice("l", 0, left))
            p.eq(point.at(sample=j).slice("l", log2(left), 2), z.at(sample=j).slice("l", left, 3))
        p.copy(z.slice("l", left + 3, bits), point.slice("l", log2(left) + 2, bits))
        M = p.field("four rows", i=4, **a.axes)
        for i, sign in enumerate([1, -1]):
            p.sum(p.copy(M.at(i=i), a), b, scale=sign, add=True)
        p.copy(M.slice("i", 2, 2), c)
        H, h = p.sum("i j", p.sum("i col", M, Q), M.rename(i="j", row="col")), p.sum("i", M, linear)

        on_x = p.field("eq", sample=n, card=cards, low=8, high=4)
        for j in range(n):
            p.eq(held.at.at(sample=j), on_x.at(sample=j))
        held.forms = self.index.forms(tick, z)
        folds = p.field("held folds", True, i=4, place=held.shape[1], high=4, low=8)
        p.lanefolds(folds, held.planes, held.shape, held.slots, tick.powers, 0, M, folds=4)
        values = p.field("samples", card=self.cards, sample=n, i=4, high=4, low=8)
        p.copy(values.by_card("card"), p.sum("sample i high low", self.own_side(held.forms), folds))
        values = values.split("card", side=tick.sides, card=cards)
        self.bytes["rounds"] += 16 * masks.size
        p.note("first_samples", tick, n=masks.size)
        held.first = p.send(p.sum(p.sum("sample i", masks), values, on_x, add=True))

        mixes, quarter = (
            p.const([int(i == j) for i, j in product(range(4), repeat=2)], i=4, corner=4),
            HALF * HALF % PRIME,
        )
        on_H, on_h = p.const([quarter, -quarter, 0, 0], corner=4), p.const([HALF, HALF, 0, 0], corner=4)
        squares = [
            Summand([on_H, mixes.at(i=i), mixes.at(i=j)], [H.at(i=i, j=j)]) for i, j in product(range(4), repeat=2)
        ]
        lines = [Summand([on_h, mixes.at(i=i)], [h.at(i=i)]) for i in range(4)]
        factors = [Summand([weights], [p.const(0)]) for weights in (on_H, on_h)]
        p.note("four_rows", tick, coins=c, point=point, masks=masks, summands=squares + lines + factors)
        self.sumcheck(squares + lines + factors, self.settings.lanes_work, fold_error(tick))
        held.on_corner = factors[0].eq("corner").rename(corner="i")
        held.along = (
            p.sum("sample card low high", held.on_corner, values),
            held.at,
            pads,
            p.field("told", round=k, sample=n),
        )
        return p.sum("row", held.on_corner, M), *(s.coefs[0] for s in factors)

    def join_samples(self, held, r):
        """Takes minus the samples at the point of the fold. Returns the weights on the held check sums of u."""
        p, coins = self.p, self.coins(apart=True, sample=held.at.axes["sample"])
        steps = p.sum(p.sum("round sample", coins, r), coins, held.at, scale=-1, add=True)
        for sent, on_masks, factors in (held.first, held.on_masks, [coins, held.on_corner]), (
            held.along[3],
            held.on_pads,
            [steps],
        ):
            self.constant(sent, *factors, scale=-1)
            p.sum(on_masks, *factors, add=True)
        held.coins = coins
        return p.sum("side place", coins, held.forms)


def with_rounds(p, array, rounds):
    """Adds rows of zeros, so that a sum-check takes so many rounds for the rows."""
    if log2(array.axes["row"]) == rounds:
        return array
    padded = p.zero(p.field("padded", True, **array.axes | {"row": 2 ** (rounds - 1) + 4}))
    p.copy(padded.slice("row", 0, array.axes["row"]), array)
    return padded
