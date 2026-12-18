# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Terms that wait for a large constant or the layout (spec/PROTOCOL.md, section 10). Such data is veiled."""

from functools import cache

from plan.moves.syntax import ONE, Var, aff, clear, define, equal, tie, variables, veil
from plan.moves.tensors import flat_index
from plan.tensors import Told


class Large:
    def data_of(self, leaf):
        x = self.told_words(leaf.name, leaf.data, leaf.range) if isinstance(leaf, Told) else super().data_of(leaf)
        if 0 < self.F.terms.large.at_first <= leaf.bulk:
            veil(x).large = True
        return x

    def on_large(self, term, waiting):
        by = [veil(self.leaf(a)) for a, _ in term.factors]
        self.trade(list(map(self.term, waiting)), [self.term(term)], by=by)
        self.waiting_terms[term] += 1

    def on_large_again(self, claim, term):
        self.trade([self.take_term(claim)], [self.term(term)], by=[self.leaf(claim.factors[0][0])])

    def on_large_claim(self, claim, leaf):
        self.expect(
            [self.take_term(claim)],
            [
                self.leaf(claim.factors[0][0]),
                *([self.leaf(leaf)] if leaf.made_of else self.in_two_digits(leaf) if leaf.one_hot else []),
            ],
        )

    def on_large_end(self, _):
        for cell in [
            cell
            for cell in self.cells
            if not cell.term.shown and all(x.shown or hasattr(x, "large") for x in cell.term.leaves)
        ]:
            self.pack("large constant at a point", [cell]).shown = True

    # The layout

    def on_span_digits(self, through, digits):
        M = self.lists[through.buffer]
        (s, e), vs = variables(span=M.shape[0], entry=M.shape[1]), [
            Var(x.axes[-1].base, x.axes[-1].size) for x in digits
        ]
        M.digits = self.shared(
            (M, "digits"),
            lambda: [
                clear("digit of the layout", [s, v], (tie(e, vs) * M(s, e)).sum(e, other))
                for v, other in (vs, vs[::-1])
            ],
        )
        for x, leaf in zip(digits, M.digits):
            self.meanings[x] = lambda *index, x=x, leaf=self.feeds(x.array.buffer, leaf): leaf(
                flat_index(x.axes[:-1], index), index[-1]
            )

    def on_spells(self, spells, present=None):
        """Only their product counts."""

        def entry(*index):
            first, *less = index[:-2]
            return tie(first, sum(less, flat_index(spells.target, index[-2:])))

        self.meanings[spells] = entry
        self.meanings[present] = lambda *_: ONE

    @cache
    def in_two_digits(self, leaf):
        M = self.data_of(leaf)
        first = M if hasattr(M, "digits") else next(iter(self.lists.values()))
        (high, low), (d, p, q) = first.digits, variables(d=M.shape[0], p=M.shape[1], q=M.shape[1])
        (s, a), b, [twice] = (
            high.claim.free,
            low.claim.free[1],
            self.law([], [equal(first(d, p) * first(d, q), tie(p, q) * first(d, p))]),
        )
        by = [high, low, twice]
        if a.size * b.size > p.size:  # The digits spell more entries than there are.
            x, y = variables(spelled=a.size * b.size, other_spelled=a.size * b.size)
            W = define("layout", [s, x], (tie(x, p) * first(s, p)).sum(p))
            by = [
                *(
                    self.show(equal(own(s, v), W(s, (a, b)).sum(w)), [own, W])
                    for own, v, w in ((high, a, b), (low, b, a))
                ),
                self.show(equal(W(s, x) * W(s, y), tie(x, y) * W(s, x)), [W, twice]),
            ]
            by = [self.show(equal(high(s, a) * low(s, b), W(s, (a, b))), by), W]
        by = [self.show(equal(high(s, a) * low(s, b), (tie(p, (a, b)) * first(s, p)).sum(p)), by)]
        slot, span = variables(slot=d.size // p.size, span=p.size)
        return (
            by + self.law([], [equal(M((slot, span), p), (tie(span, p + aff(q)) * first((slot, span), q)).sum(q))])
            if M is not first
            else by
        )
