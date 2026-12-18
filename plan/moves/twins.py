# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Batches without requests, which show that both stacks have the same rows (spec/PROTOCOL.md, section 13)."""

from functools import cached_property

from plan.moves.folding import FOLD, test_columns
from plan.moves.syntax import ONE, Claim, Leaf, Var, define, equal, tie, vec


class Twins:
    def on_one_slot(self, zeros):
        """Its verdict is 0."""
        self.own += [
            *(Leaf("unused", shape) for shape in ([1], [], [], [1], [1], [1], [1], [1, 1])),
            told := Leaf("told", []),
        ]
        self.goals[nothing := Claim([told()])] = None
        self.add("steps", nothing, [], [], nothing)

    def on_twin_mixes(self, pairs, body):
        """By commitment, the root's or nothing."""
        x, y, col = self.given, self.guard, self.given.weights.claim.free[0]
        for c, other in pairs.items():
            x.fold.add(x.first[c], n := self.cards * c.rows, k := self.coin_name(c.coins))
            if other:
                y.fold.add(y.first[other], n, k)
                self.goals[
                    same := equal(x.weights(col, x.first[c] + (j := Var("j", n))), y.weights(col, y.first[other] + j))
                ] = None
                fine = equal(x.V(x.tails + col, x.first[c] + j), y.V(y.tails + col, y.first[other] + j))
                self.honest_rows += self.holds(fine, [(x.weights.claim, 1), (y.weights.claim, 1), same])
                weighed = self.weigh(same, vec(k, j), keep=[col])
                self.unequal = self.merge(self.unequal, weighed, k) if self.unequal else weighed
        if not other:
            yield "laid", body.buffer
            self.rest = self.whole_row("rest", col, (0, body))
            self.honest_rows += self.fills_from(x, x.tails, body)
            self.unequal = equal(x.fold.sums[-1](x.tails + col, 0), self.rest(col, 0))
            self.holds(self.unequal, [self.rest, *self.honest_rows])

    unequal = rest = None

    @cached_property
    def honest_rows(self):
        return []

    def fills_from(self, x, first, a):
        card, i = Var("card", self.cards), Var("i", a.axes["col"])
        return self.fills(a, dict(card=card, fold=FOLD, col=i), x.fold.sums[-1](first + i.size * card + i, FOLD))

    def whole_row(self, name, col, *runs):
        card = Var("card", self.cards)
        return define(
            name,
            [col, FOLD],
            *(
                (tie(col, first + v.size * card + v) * self.array(a, card=card, fold=FOLD, col=v)).sum(card, v)
                for first, a in runs
                for v in [Var("i", a.axes["col"])]
            ),
        )

    def on_twin_folds(self, tails, bodies):
        yield "laid", tails[0].buffer
        words = self.given, self.guard
        rows = [
            self.whole_row("folded weights", x.fold.col, (0, tail), *((x.tails, a) for a in own))
            for x, tail, own in zip(words, tails, bodies)
        ]
        true, col = [x.fold.commit(w) for x, w in zip(words, rows)], words[0].weights.claim.free[0]
        by = self.fills_from(words[1], words[1].tails, *bodies[1])
        for x, w, tail, claim, more in zip(
            words, rows, tails, true, ([*self.honest_rows, *words[0].fold.sums, *words[1].fold.sums], [])
        ):
            self.holds(
                claim,
                [w, *by, *self.fills_from(x, 0, tail), *more],
                by and [(self.in_ranges(x.fold.col, [x.tails, col.size]), -claim.terms[1])],
            )
        self.show(
            self.unequal,
            [*rows, *[self.rest] * bool(self.rest), *(leaf for x in words for leaf in (x.weights, *x.fold.sums))],
            [
                (x.fold.true, sign, {x.fold.past: x.tails - x.fold.skip + col, FOLD: 0})
                for x, sign in zip(words, (ONE, -ONE))
            ],
        )
        for x, tail in zip(words, tails):
            yield "weight_positions", tail
            test_columns(self, {x.fold: x.query})
            note = yield "weight_test", tail
            x.fold.test(note["inside"], note["outside"], self.array(note["rho"], fold=FOLD), x.tails)
