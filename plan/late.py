# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The terms of a function's exact rules (spec/PROTOCOL.md, section 8)."""

from collections import Counter
from functools import cache
from math import inf

from plan import cuts
from plan.cuts import secrets_of, weights_of
from plan.exact import UNIT, Late
from plan.folds import Folder, live, local_size
from plan.rationals import rational
from plan.rooms import masks_of
from plan.tensors import Form, Map, Term, Virtual, Weight, size
from plan.terms import Terms, public


class LateTerms(Terms):
    """None of these outlasts its tick, but as a carried number."""

    def __init__(self, function, balance):
        super().__init__(function.program, None, balance)
        self.F, self.carried = (
            function,
            [],
        )  # (tensor, how many of its axes are rows, weights on them, weights on the others, words, their sheet)
        self.sized = {}  # the sizes of weights that closings leaned on

    def returning(self, closing):
        return [claim for claim in self.carried if claim[0].reads & closing]

    due, equation, folder_kind, least_bits = returning, Late, Folder, 0

    def tick(self, masks, tables, commitments, rules):
        """Steps 2 and 3. Returns the late equation."""
        self.closing = {*tables, *commitments}
        returning = self.returning(self.closing)
        self.carried = [claim for claim in self.carried if claim not in returning]
        bits = [sum(self.length(rule)) for rule in rules] + [
            sum(self.length(x * (2**256 - 1) * size(x.axes))) + 64 for x, *_ in returning
        ]
        late = self.engine = self.equation(self.F.engine, masks, max(bits + [self.least_bits]))
        self.folder, self.fresh, self.points, self.ages = self.folder_kind(self.p), set(), {}, {}
        self.alike = {}  # With advice, claims share their weights where they can: the verifier lists these.
        self.at_hand = {buffer for line in self.p.lines[self.F.terms.last_call :] for buffer in line.reads["p"]}
        with self.p.late():
            late.begin()
            self.p.note("late", late, rules=rules, returning=returning)
            for x, k, a, b, words, sheet in returning:
                coins = [(self.coins(*axes), axes) for axes in [(), x.axes[:1]][: 1 + bool(late.e.advice)]]
                term = Term(
                    1, ((x, x.axes), *coins, self.returned(a, x.axes[not a.per_card : k]), self.returned(b, x.axes[k:]))
                )
                self.add([self.p.note("back", term, words=words)])
                late.take_back(words, sheet, *(self.laid(coin, coin[1]) for coin in coins))
            self.move_down(self.F.lead(self, tables, rules), needed=bool)
            if not self.met.issuperset(rules):
                raise ValueError("an exact rule didn't join")
            if late.on_draws.steps:
                late.on_draws.close(self.F.engine.tosses[-1:])
            late.fix_points()
        late.read_tables()
        with self.p.late():
            late.end()
        self.p.note("late_end", late)
        self.F.engine.held = [sheet for *_, sheet in self.carried]
        return late

    def sumcheck(self, moves, *more, **named):
        """A term that waits gets a further factor. So none but the moves may be taken out of self.terms meanwhile."""
        waiting, self.terms, now = self.terms, {}, self.engine.age
        super().sumcheck(moves, *more, **named)

        @cache
        def since(age):
            factor = public(self.engine.since.at(age=age))
            self.ages[factor] = age
            return factor

        def aged(term):
            age = next((self.ages[f] for f in term.factors if f in self.ages), now)
            return self.p.note(
                "aged",
                Term(term.coef, (*(f for f in term.factors if f not in self.ages), since(age))),
                old=term,
                age=age,
                before=now,
            )

        self.terms = {key: [*map(aged, waiting.get(key, ())), *self.terms.get(key, ())] for key in waiting | self.terms}

    # Claims on weights and carried tensors

    def shared(self, key, make):
        if key not in self.alike or not self.F.engine.advice:
            self.alike[key] = make()
        return self.alike[key]

    def returned(self, array, axes):
        return self.shared((array.buffer, array.offset, axes), lambda: public(self.engine.reduced(array), *axes))

    def waits(self, leaf):
        return leaf.carried and not leaf.reads & self.closing

    def parting(self, claim):
        """How many of a carried tensor's axes count as rows, so that no weight has both rows and columns; or None."""
        axes, weights = claim.factors[0][1], weights_of(claim)
        lengths = {k: local_size(axes[:k]) + size(axes[k:]) for k in range(1, len(axes))}
        fits = [
            k
            for k in lengths
            if lengths[k] <= 16 * min(lengths.values())
            and all(has <= {*axes[:k]} or has <= {*axes[k:]} for has, _ in weights)
        ]
        return min(fits, key=lengths.get, default=None)

    def advance(self, terms):
        (leaf, axes), *others = secrets_of(terms[0].factors)
        if others or not self.waits(leaf):
            return super().advance(terms)
        k, moves = self.parting(leaf.terms[0]), []
        for claim in self.add_alike(self.add_alike(terms, live(axes[:k])), live(axes[k:])):
            if self.parting(claim) and self.hidden(claim.factors):
                moves.append((claim, cuts.drawn_cut(claim, self.hidden)))
            elif self.parting(claim):
                self.hand_on(claim)
            else:
                tied = {v for has, _ in weights_of(claim) if has & {*axes[:k]} and has & {*axes[k:]} for v in has}
                moves.append((claim, tuple(v for v in axes if v in tied or v == leaf.card)))
        return moves

    def hand_on(self, claim):
        leaf, axes = claim.factors[0]
        if not (isinstance(leaf, Weight) or self.waits(leaf)):
            return super().hand_on(claim)
        assert not self.hidden(claim.factors), f"a claim on {leaf} holds drawn places"
        k, weights = self.parting(claim) if leaf.carried else len(axes) - len(leaf.line), weights_of(claim)
        assert not (
            k is None if leaf.carried else cuts.awkward(claim)
        ), f"a claim on {leaf} ties its rows to its columns"
        on_rows, on_columns = (
            sum((factors for has, factors in weights if has.isdisjoint(axes[k:]) == rows), ()) for rows in (True, False)
        )
        parts, on = (Term(claim.coef, on_rows), Term(1, on_columns)), (axes[:k], axes[k:])
        if leaf.carried and self.F.engine.advice:
            on_card = sum((factors for has, factors in weights if has <= {axes[0]}), ())
            parts = Term(1, tuple(f for f in on_rows if f not in on_card)), parts[1], Term(claim.coef, on_card)
            on = axes[axes[0] not in parts[0].variables : k], axes[k:], axes[:1]
        a, b, *c = (
            self.shared((rational(x.coef), frozenset(Counter(x.factors).items()), own), lambda: self.array([x], own))
            for x, own in zip(parts, on)
        )
        if masks_of(a.size * b.size):
            raise ValueError(f"an exact claim on {leaf} has a mask")
        matrix, a, b = leaf.array.reshape(row=a.size, col=b.size), a.reshape(row=a.size), b.reshape(col=b.size)
        if leaf.carried:
            self.carried.append((leaf, k, a, b, taken := self.engine.carry(matrix, a, b, *c), self.engine.sheet))
        else:
            most = self.sized[leaf] = not matrix.buffer.exact and min(
                self.sized.get(leaf, inf), self.F.weight_size(leaf)
            )
            taken = self.engine.claim_weights(
                leaf, most, *(x if leaf.card else x.share("row", self.p.cards) for x in (matrix, a)), b
            )
        self.p.note("matrix_claim", claim, parts=parts, k=k, taken=taken)

    # How many primes can divide a false rule

    def length(self, a):
        """Bits enough before and behind the point for any entry, whatever bits the tables hold."""

        def of_term(term):
            return map(
                sum,
                zip(
                    length([term.coef], size({*term.variables} - {*a.axes})),
                    *(self.leaf_length(leaf) for leaf, _ in term.factors),
                ),
            )

        before, behind = map(max, zip((0, 0), *map(of_term, a.terms)))
        return before + len(a.terms).bit_length(), behind

    @cache
    def leaf_length(self, x):
        if isinstance(x, Virtual):
            return self.length(x.definition)
        if isinstance(x, Form):
            assert not x.varying, f"an exact rule reads a varying form of {x.table}"
            return length([x.c0, *x.coefs.values()], len(x.coefs) + 1)
        if isinstance(x, Weight):
            return length([2**128, UNIT] if x.array.buffer.exact else [self.F.weight_size(x)])
        if isinstance(x, Map) or x.of_bits:
            return 0, 0
        assert x.data is not None, "an exact rule reads a field array"
        return length(x.data.flat)


def length(numbers, count=1):
    """Bits enough before and behind the point for a sum of so many of these numbers."""
    pairs = [(abs(x.numerator), x.denominator.bit_length() - 1) for x in map(rational, numbers) if x] or [(1, 0)]
    return max((n * count).bit_length() - point for n, point in pairs), max(
        point + 1 - (n & -n).bit_length() for n, point in pairs
    )
