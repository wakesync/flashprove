# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Numbered places (plan/places.py). The near matrix and u run over (side, number)."""

from functools import cache
from types import SimpleNamespace

from plan.moves.syntax import ONE, Aff, Claim, Var, aff, define, equal, product, tie, variables, veil
from plan.moves.weights import eq_at


class Numbers:
    def number_of(self, t, a, first=0):
        v, pitch = self.axes(t, True), t.blocks * self.p.block
        return Aff(t.first + first, ((self.tick_of[t].numbers, v.side), (v.j2.size * pitch, v.j1), (pitch, v.j2))) + a

    @cache
    def placing(self, t):
        """The digits .vs of a place, its .number in the tick and its .sign. at_place(term) has the place p in their stead."""
        v, tick = self.axes(t, True), self.tick_of[t]
        x, sign = self.number_of(t, v.a), self.signs(tick)
        return SimpleNamespace(
            vs=v.digits,
            number=x,
            sign=sign(x),
            squared=sign.squared,
            at_place=lambda term: (tie(v.p, v.digits) * term).sum(*v.digits),
        )

    # u

    def in_block(self):
        return variables(card=self.cards, i=self.p.block // self.cards)

    def with_all_u(self, tick, weights):
        """The sum of weights(side and number) x u, on the words of root E."""
        (side, block), (card, i) = variables(side=tick.sides, block=tick.numbers // self.p.block), self.in_block()
        return (weights(aff((side, block, card, i))) * self.array(tick.u, side=side, place=(block, i), card=card)).sum(
            side, block, card, i
        )

    def word_of_u(self, t):
        """The digits of a, which run on to whole blocks, and the word."""
        v, digits = self.axes(t, True), (Var("block", t.blocks), *self.in_block())
        return digits, self.array(t.u, dict(zip(("block", "card", "i"), digits)), side=v.side, j1=v.j1, j2=v.j2)

    def with_u(self, t, weights):
        v, (digits, word) = self.axes(t, True), self.word_of_u(t)
        return (tie(v.a, digits) * weights(aff(v.digits)) * word).sum(*v.digits, *digits)

    def read_u(self, tick):
        """s.us[t] is a table's part, which s.laid[t] unfolds to words. s.u has the signs, and s.all_u has absent words too; s.present equates them."""
        s, P = tick.state, tick.state.variables[0]
        s.U = define("u by number", [P], self.with_all_u(tick, lambda x: tie(P, x)))
        s.us = {
            t: define(f"u of {t.name}", [self.axes(t, True).p], x.at_place(s.U(x.number)))
            for t in tick.tables
            for x in [self.placing(t)]
        }
        s.u = define(
            "u",
            [P],
            *((tie(P, x.number) * x.sign * s.us[t](x.vs)).sum(*x.vs) for t in tick.tables for x in [self.placing(t)]),
        )
        s.all_u, s.laid, s.words, s.absent, sizes, cover = (
            define("all of u", [P], self.signs(tick)(P) * s.U(P)),
            {},
            {},
            {},
            [],
            [],
        )
        x = s.side, Var("number", tick.numbers)
        for t in sorted(tick.tables, key=lambda t: t.first):
            v, (digits, word), a = self.axes(t, True), self.word_of_u(t), Var("any a", t.blocks * self.p.block)
            s.words[t] = self.show(equal(s.U(self.number_of(t, aff(digits))), word), [s.U])
            s.laid[t] = self.show(
                equal(s.us[t](v.digits), (tie(v.a, digits) * word).sum(*digits)),
                [s.us[t]],
                [(s.words[t], -tie(v.a, digits).sum(*digits))],
            )
            sizes.append(v.j1.size * v.j2.size * a.size)
            if n := a.size - v.a.size:
                s.absent[t] = equal(s.U(self.number_of(t, Var("absent", n), v.a.size)))
                cover.append(
                    (self.in_ranges(a, [v.a.size, n]), -(tie(x, self.number_of(t, a)) * s.all_u(x)).sum(v.j1, v.j2, a))
                )
        s.used = sum(sizes)
        if n := tick.numbers - s.used:
            s.absent[None] = equal(s.U(Aff(s.used, ((tick.numbers, s.side),)) + Var("absent", n)))
        cover.append((self.in_ranges(x[1], sizes + [n] * bool(n)), -s.all_u(x)))
        s.present = [
            self.show_by_parts(
                equal(s.all_u(P), s.u(P)), {P: x}, by=[s.all_u, s.u, *s.us.values(), *s.absent.values()], adding=cover
            )
        ]

    def at_u(self, tick, part):
        """What hidden weights on (side, number) are left with. By .apart it is .high on (side, block) times .low on a block's places."""
        if hasattr(part, "of_u"):
            return part.of_u
        (card, row, col), (_, i), P = part.at, self.in_block(), tick.state.variables[0]
        side, block, j, upper = variables(
            side=tick.sides, block=tick.numbers // self.p.block, in_block=self.p.block, upper=col.size // i.size
        )
        vs, ks, m = (side, block, card, i), part.coins(col), i.top.bit_length()
        leaf = part.of_u = veil(
            define(
                "point of u",
                [P],
                (
                    tie(P, vs)
                    * tie((row, col), tick.u.offset + aff((side, block, i)))
                    * part.coefs[1]
                    * part.eq(*part.at)
                ).sum(*vs, row, col),
            )
        )
        eqs = [eq_at(ks, i), eq_at(ks[m:], upper)]
        leaf.low = define("low point", [j], (tie(j, (card, i)) * part.coefs[1] * part.eq(card) * eqs[0]).sum(card, i))
        leaf.high = define(
            "high point",
            [side, block],
            (tie((row, upper), tick.u.offset // i.size + aff((side, block))) * part.eq(row) * eqs[1]).sum(row, upper),
        )
        leaf.apart = self.show_by_parts(
            equal(leaf((side, block, j)), leaf.high(side, block) * leaf.low(j)),
            {j: (card, i)},
            by=[leaf, leaf.low, leaf.high, *product([part.eq(col), *eqs]).leaves],
        )
        return leaf

    def weigh_all_of_u(self, t, k, old):
        """Absent words get the same weights."""
        s, v = self.tick_of[t].state, self.axes(t, True)
        (digits, word), a = self.word_of_u(t), Var("any a", t.blocks * self.p.block)
        full = [product([w, *[s.U(self.number_of(t, a))] * n]).sum(v.side, v.j1, v.j2, a) for w, n in zip(k, (2, 1))]
        cover = [(self.in_ranges(a, [t.shape[1], a.size - t.shape[1]]), term) for term in full if t in s.absent]
        old = self.trade(old, full, by=[s.us[t], *[s.absent[t] for _ in cover[:1]]], adding=cover)
        self.trade(
            old,
            [product([w, *[word] * n]).sum(v.side, v.j1, v.j2, *digits) for w, n in zip(k, (2, 1))],
            by=[s.words[t]],
        )

    def on_absent(self, tick, on_side, on_block, on_a):
        """One claim on (side, block, a) lists the blocks that have absent numbers."""
        s, G, first, terms = tick.state, self.p.block, 0, []
        k, a = variables(k=on_block.size, a=G)
        for t, zero in ((t, s.absent[t]) for t in (None, *tick.tables) if t in s.absent):
            [entry], h = zero.terms, zero.free[-1]
            if t in tick.tables:
                chunk = self.axes(t, True).j1, self.axes(t, True).j2
                terms.append((zero, zero, (first + aff(chunk), G - h.size + h), (*chunk, h)))
            else:
                terms.append(
                    (
                        zero,
                        equal(entry.at({h: (vs := variables(spare=h.size // G, rest=G))})),
                        (first + vs[0], vs[1]),
                        vs,
                    )
                )
            first = aff(terms[-1][2][0]).most + 1
        if not terms:
            return
        claim = Claim((tie(k, at[0]) * tie(a, at[1]) * fine.terms[0]).sum(*vs) for _, fine, at, vs in terms)
        for zero, fine, at, vs in terms:
            self.show(fine, adding=[(claim, -ONE, dict(zip((k, a), at)))])
            self.show(zero, adding=[(fine, -tie(zero.free[-1], vs).sum(*vs))])
            self.holds(zero, lambda: s.folds)
        self.holds(claim, lambda: s.folds)
        self.unfold(
            self.join(claim, self.array(on_side, side=s.side), self.array(on_block, block=k), self.array(on_a, a=a)),
            s.U,
        )
