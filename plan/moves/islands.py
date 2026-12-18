# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The weights of all binary roots at one point (spec/MACHINE.md, section 11)."""

from functools import cache
from math import gcd
from types import SimpleNamespace

from plan.moves.extension import Plain, eq
from plan.moves.roots import ROW, Roots, placed, total
from plan.moves.syntax import ONE, Term, Var, aff, equal, tie, variables, volume
from plan.program import ceil_div, log2, round_up


class Islands(Roots):
    @cache
    def eq_in_E(self, *ks):
        return self.E.define("eq", [v := Var("i", 2 ** len(ks))], eq(ks, v))

    @cache
    def parted(self, ks, *bits):
        """eq as a product over digits, of which the low ones have so many bits. Returns the claim, and the factors' leaves."""
        ends = [len(ks), *(sum(bits[n:]) for n in range(len(bits) + 1))]
        leaves = [self.eq_in_E(*ks[low:high]) for high, low in zip(ends, ends[1:])]
        if self.eq_in_E(*ks) in leaves:  # The others are 1.
            return self.eq_in_E(), *leaves
        vs = [Var(f"digit {n}", *x.shape) for n, x in enumerate(leaves)]
        claim = equal(self.eq_in_E(*ks)(vs), Term(fs=tuple(x(v).fs[0] for x, v in zip(leaves, vs))))
        return self.E.show(claim, {self.eq_in_E(*ks): None, **dict.fromkeys(leaves)}), *leaves

    def on_bitend(self, root, masks, work):
        E, x, row, n = (
            self.E,
            self.roots[root],
            self.elements[root.folded.buffer].leaf,
            Var("entry", 8 ** (masks.size // 27)),
        )
        (card, i, _), K = x.vs, log2(root.length)
        W, F = (E.define("padded", [n], placed([n], [2**K * card + i], leaf(card, i))) for leaf in (x.weights, row))
        ks, scale = self.binary_sumcheck(E.trade(E.held(row), [total(W(n) * F(n))], by=[W, F]), n, masks, work)
        whole, (apart, rest, self.on_card, _) = self.eq_in_E(*ks), self.parted(tuple(ks), log2(self.cards), K)
        value, is_value = self.value_at(root, tuple(ks[:K]))
        w = E.define("value of all weights", [], scale * rest(0) * value())
        is_w = E.show(equal(scale * total(whole(n) * W(n)), w()), [W, apart, w], [(is_value, -scale * rest(0))])
        [old] = E.trade(E.held(F), [scale * total(whole(n) * W(n)) * total(whole(n) * F(n))], by=[whole])
        E.trade(
            [old],
            [w() * total(whole(2**K * card + i) * row(card, i))],
            by=[F],
            adding=[(is_w, -total(whole(n) * F(n)))],
        )
        E.absorb()

    def value_at(self, root, point):
        """Returns a leaf, and the claim that it is the sum of the root's weights under eq at the point, and on the cards."""
        E, x, P = self.E, self.roots[root], self.eq_in_E(*point)
        (card, i, _), on_card = x.vs, self.on_card(self.card)
        sums = [total(on_card * P(at) * w) for at, w in x.parts]
        opening = E.define("value of an opening", [], *((on_card * eq(point, i) * t).sum(card, i) for t in x.opening))
        found = [E.show(equal(opening(), *((on_card * P(i) * t).sum(card, i) for t in x.opening)), [opening, P])]
        if x.weighed:
            found.append(self.value_of_tables(x, point, sums[: len(x.runs)]))
        for (other, at, w), old in zip(x.islands[::-1], sums[::-1]):
            bits, y = log2(other.vs[1].size) - 6, Term(fs=w.fs[:1])
            own, is_own = self.value_at(other.root, (*x.ks, *point[:bits]))
            apart, high, _ = self.parted(point, bits)
            factor = E.define(
                "factor of an island",
                [],
                total(x.scale * y * high(aff(at.c >> bits) + (at.ms[0][0] >> bits) * y.free[0])),
            )
            found.append(
                E.show(
                    equal(factor() * own(), old), [apart, self.with_rows(x, point[:bits]), factor], [(is_own, factor())]
                )
            )
        value = E.define("value of a root", [], *(claim.terms[0] for claim in found))
        return value, E.show(
            equal(total(on_card * P(i) * x.weights(card, i)), value()),
            [x.weights, value],
            [(claim,) for claim in found],
        )

    def with_rows(self, x, point):
        whole, on_column, on_row = self.parted((*x.ks, *point), 6)
        return self.E.show(
            equal(
                on_column(u := Var("u", *on_column.shape)) * x.mix(ROW), x.scale * self.eq_in_E(*x.ks, *point)((u, ROW))
            ),
            [x.mix, whole, on_row],
        )

    def value_of_tables(self, x, point, sums):
        E, (card, own), unit, r = (
            self.E,
            x.stream.vs,
            gcd(2**18, *(n for first, at, _ in x.runs for n in (first, 64 * at))),
            (*x.ks, *point),
        )
        (apart, high, low), runs = self.parted(r, log2(unit)), [
            (first, 64 * at, Var("u", round_up(64 * u.size, unit))) for first, at, u in x.runs
        ]
        word, u, w = variables(word=round_up(own.size, unit), unit=ceil_div(own.size, unit), within=unit)
        on_word = E.define(
            "eq on the stream",
            [word],
            *(placed([word], [first + t], self.eq_in_E(*r)(at + t)) for first, at, t in runs),
        )
        on_unit = E.define(
            "eq on units",
            [u],
            *(
                placed([u], [first // unit + s], high(at // unit + s))
                for first, at, t in runs
                for s in [Var("s", t.size // unit)]
            ),
        )
        by_unit = E.show(equal(on_word((u, w)), on_unit(u) * low(w)), [on_word, on_unit, apart])

        @cache
        def by_block(lo, k):
            finer, middle, on_lo, on_k = self.parted(r[: log2(unit)], log2(lo.size), log2(k.size))
            n, j = variables(block=word.size // volume([lo, k]), j=unit // volume([lo, k]))
            share = (tie(n, (u, j)) * on_unit(u) * middle(j)).sum(u, j)
            fine = E.show(equal(on_word((u, j, lo, k)), on_unit(u) * middle(j) * on_lo(lo) * on_k(k)), [by_unit, finer])
            return (
                E.show(
                    equal(on_word((n, lo, k)), share * on_lo(lo) * on_k(k)), adding=[(fine, -tie(n, (u, j)).sum(u, j))]
                ),
                share,
                on_lo(lo),
                on_k(k),
                n,
            )

        terms, by, adding = [], [x.on_stream], []
        for piece in x.weighed:
            (_, j1, a, _), by = piece.vs, by + [piece.weights]
            plain = [term for term in piece.terms if hasattr(term, "plain")]
            piece = SimpleNamespace(terms=[term for term in piece.terms if term not in plain], cuts=piece.cuts)
            for term in piece.terms:
                term.on_place, *more = term.over_cards()
                by += more
            for number, m, k, blocks in piece.cuts:
                on_slices = {}
                for place, hi, lo, at in blocks:
                    claim, share, on_lo, on_k, n = by_block(lo, k)
                    block = at.c // volume([lo, k]) + aff((j1, m, hi))
                    on_block = E.define("eq on blocks", [j1, m, hi], share.at({n: block}))
                    by.append(
                        E.show(
                            equal(on_word(at), on_block(j1, m, hi) * on_lo * on_k),
                            [on_block],
                            [(claim, -ONE, {n: block})],
                            kind=Plain,
                        )
                    )
                    for term in plain:
                        adding.append(
                            (
                                claim := term.under(
                                    self.on_card(card) * on_block(j1, m, hi) * x.scale,
                                    place,
                                    lo,
                                    number,
                                    *on_lo.leaves,
                                    *on_k.leaves,
                                    r,
                                ),
                                -ONE,
                            )
                        )
                        terms.append(claim.terms[0])
                    for n, term in enumerate(piece.terms):
                        j2, pair = term.at[3]
                        on_slices[n] = on_slices.get(n) or E.define(
                            "on slices", [j2, m], (tie(number, (j2, pair)) * on_k * term.on_pair * x.scale).sum(k, pair)
                        )
                        by.append(
                            share := E.define(
                                "share of a block", [j1, hi, j2], (on_block(j1, m, hi) * on_slices[n](j2, m)).sum(m)
                            )
                        )
                        terms.append(total(term.on_place.at({a: place}) * share(j1, hi, j2) * on_lo))
                by += on_slices.values()
        value, whole = E.define("value of tables", [], *terms), total(
            x.on_stream(card, own) * self.on_card(card) * on_word(own) * x.scale
        )
        return E.show(
            equal(value(), *sums),
            [on_word, self.with_rows(x, point)],
            [(E.show(equal(value(), whole), dict.fromkeys([value, *by]), adding, kind=Plain), -ONE)],
        )
