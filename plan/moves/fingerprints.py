# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Fingerprints, which hold tables to binary roots, and the end of the binary equation (spec/PROTOCOL.md, section 5)."""

import re
from functools import cache, partial
from math import prod
from types import SimpleNamespace

from plan.binary import forms_of, is_binary, reduction
from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.extension import (
    COLUMN,
    Even,
    H,
    I,
    J,
    X,
    apart,
    byPoint,
    claims,
    column,
    indices,
    modulus,
    monomial,
    parities,
    two,
    view,
)
from plan.moves.islands import Islands
from plan.moves.roots import placed, total
from plan.moves.rules import is_bit
from plan.moves.sieves import fed, shared
from plan.moves.statement import word as one_word
from plan.moves.syntax import ONE, Claim, Var, aff, clear, constants, define, equal, product, tie, variables, volume
from plan.moves.tables import all_of, own_variables
from plan.program import round_up

HALF, LANE, H2, I2 = variables(half=2, lane=32, other_word=2, other_bit=64)
COIN_BITS = [variables(**{f"word_of_{name}": 2, f"bit_of_{name}": 64}) for name in "abcde"]


def at_point(point, h, i):
    return point.power(h, 0) * point.power(i, 1)


def words_a_place(t):
    return t.words.planes.size // t.places // 2


class Fingerprints(Islands):
    def __init__(self, *args):
        super().__init__(*args)
        self.lifts = {}
        self.products = []  # (bits, their weights in E), which wait for the end

    # Tables

    @cache
    def hashed_bits(self, t):
        v, (pair, row), piece = self.axes(t), variables(pair=words_a_place(t), row=2 * words_a_place(t)), self.piece(t)
        entry = piece.bits((v.side, v.c), v.j1, v.a, (v.j2, pair), (HALF, LANE))
        bits = define(t.name, vs := [v.p, v.c, row, LANE], placed(vs, [v.digits, v.c, (pair, HALF)], entry))
        self.show(is_bit(bits(*own_variables(bits))), by=[bits, piece.bits.bits])
        return bits

    @cache
    def printed(self, t):
        """What a fingerprint shows: the .claim that the near matrix's .entry is that of the leaf .bits, .at these indices."""
        v, (q, pair) = self.axes(t), variables(q=t.places, pair=self.printed_rows(t).shape[2] // 2)
        side, c = (w := self.axes(t.draws[0].table) if t.pieces.whole else v).side, w.c
        x = SimpleNamespace(card=(side, c), place=v.digits[1:], pair=pair, draws=[])
        if t.pieces.whole:
            for draw in t.draws:
                (d, place, pick), own = self.picking(w := self.axes(draw.table), draw), Var(
                    "own", words_a_place(draw.table)
                )
                x.draws.append(
                    (
                        draw.first + d,
                        own,
                        pick.at({place: w.digits[1:]}),
                        self.piece(draw.table),
                        (x.card, w.j1, w.a, (w.j2, own)),
                    )
                )
            vs = side, c, q, pair
            x.bits, x.at = define(
                "drawn bits",
                [*vs, J],
                *(
                    placed(vs, [side, c, at, own], pick * piece.bits(*word, J))
                    for at, own, pick, piece, word in x.draws
                ),
            ), (side, c, x.place, pair)
            self.E.has_bits(
                x.bits,
                [
                    x.bits,
                    *(y for _, _, pick, piece, _ in x.draws for y in (self.one_hot(*pick.leaves)[0], piece.bits.bits)),
                ],
            )
        else:
            x.bits, x.at = self.piece(t).bits, (x.card, v.j1, v.a, (v.j2, pair))
        x.entry = self.entry(self.printed_rows(t), side, c, aff(x.place), (pair, HALF), LANE)
        x.claim = equal(tie(H, 0) * x.entry, x.bits(*x.at, (H, HALF, LANE)))
        if t.coded:
            rows, words = self.printed_rows(t), self.hashed_bits(t)
            same = self.show_by_parts(
                rules.same(words, rows, vs := own_variables(rows)),
                {v.p: v.digits, vs[2]: (pair, HALF)},
                by=[words],
                adding=[(x.claim, ONE, {H: 0})],
            )
            spelled = self.show(
                self.spelling(t, partial(self.near(t), v.p, v.c), partial(words, v.p, v.c)), [same, *rows.layers]
            )
            self.show(self.same(t), [self.coded_setting(t, None, self.near(t), spelled)])
        elif not x.draws:
            self.show_by_parts(
                self.same(t),
                {v.p: v.digits, v.row: (pair, HALF)},
                by=[self.reference(t), self.hashed_bits(t)],
                adding=[(x.claim, ONE, {H: 0})],
            )
        return x

    def on_no_link(self, t, on_chunk, wa):
        v = self.axes(t)
        self.link = self.array(on_chunk, j1=v.j1, j2=v.j2), self.array(wa, a=v.a)

    def agreement_by_fingerprint(self, x):
        own, near = self.printed(x.copy), self.printed_rows(x.copy)
        same = equal(
            self.entry(near, x.side, x.c, x.q.aff, (own.pair, HALF), LANE),
            own.bits(x.side, x.c, x.q, own.pair, (HALF, LANE)),
        )
        self.show(same, adding=[(own.claim, -tie(x.q, own.place).sum(*own.place), {H: 0})])
        for number, draw in enumerate(x.copy.draws):
            M, words = self.pick(t := draw.table), self.hashed_bits(t) if t.coded else self.compared(t)
            d, n, row, pair, place = variables(
                d=M.shape[0], draw=draw.places.size, row=words.shape[2], pair=words.shape[2] // 2, source=M.shape[1]
            )
            C = define(
                f"copy of {t.name}", [p := Var("p", d.size), x.c, row, LANE], self.from_copy(draw, near, row, LANE)
            )
            picked = self.show_by_parts(
                self.is_picked(t, C, words),
                {d: (x.side, n), row: (pair, HALF)},
                adding=[(same, -ONE, {x.q: draw.first + n, own.pair: pair})],
                by=[C, own.bits, words, self.hashed_bits(t), self.within_sides(t)],
            )
            if t.coded:
                codes, C = C, self.as_source(x.copy, number)
                spelled = self.spelling(
                    t, partial(C, p, x.c), lambda *at: (M(p, place) * words(place, x.c, *at)).sum(place)
                )
                self.coded_setting(t, M, C, self.show(spelled, [(picked, 1), codes, C, *near.layers]))
            self.agreement(x, draw, C, [C])

    # Tables that are coded bit by bit

    def code_forms(self, t):
        """The variables slot, form and plane, and a committed form's coefficient."""
        slot, form, plane = variables(slot=t.slots, form=len(forms_of(t)), plane=t.width)
        return slot, form, plane, self.numbers(sum(forms_of(t), []), (form.size, plane.size))(form, plane)

    def spelling(self, t, x, word):
        slot, form, plane, coef = self.code_forms(t)
        return equal((coef * x((slot, plane), LANE)).sum(plane), word((slot, form), LANE))

    @cache
    def printed_rows(self, t, X=None):
        """What a fingerprint reads of X, by default the near matrix. That the entry rules make the committed forms 0 or 1 is the function's debt."""
        X = X or self.near(t)
        if not forms_of(t):
            return X
        (slot, form, plane, coef), v, row = (
            self.code_forms(t),
            self.axes(t),
            Var("row", round_up(t.slots * len(forms_of(t)), 4)),
        )
        forms = define(
            f"codes of {X}", vs := [v.p, v.c, form, slot, LANE], (coef * X(v.p, v.c, (slot, plane), LANE)).sum(plane)
        )
        rows = define(forms.name, [v.p, v.c, row, LANE], (tie(row, (slot, form)) * forms(*vs)).sum(slot, form))
        self.show(
            is_bit(rows(*own_variables(rows))),
            [rows, *self.law([*all_of(self.entry_claims(t, X)), forms.claim], [is_bit(forms(*vs))])],
        )
        rows.layers = rows, forms
        return rows

    def named(self):
        yield from super().named()
        for t in (t for t in self.tick_of if t.coded and is_binary(t)):
            v, T, key = self.axes(t), self.reference(t), re.sub(r"^layer\d+/", "", one_word(t.name))
            for name, leaf, plane in ("laid", T, v.plane), ("laid/codes", T.words, self.code_forms(t)[1]):
                axes = dict(plane=plane, p=v.p, c=v.c, slot=v.slot, lane=LANE)
                yield self.side, ("some", T), "table", f"{key}/{name}", leaf, list(axes.items()), list(
                    map(aff, (v.p, v.c, (v.slot, plane), LANE))
                )

    # A tick's fingerprint

    def on_lifted(self, array, of):
        self.lifts[of] = array.buffer

    def polynomials(self, array, point):
        """Coin bits: their .bits, their name .k and their .leaf in E, and their .values at the point."""
        E, (h, i), j = self.E, COIN_BITS[0], Var("j", array.buffer.n * self.copies_of(array.buffer))
        bits = self.made("coin bits", (128, j.size), self.strings(array), ("lanes", j.size))
        k, leaf = (E.now, view(bits, COLUMN)), E.define("coin bits", [j], view(bits, COLUMN)(j))
        cards, n = [self.card] * array.buffer.each, Var("n", (out := self.lifts[array.buffer]).n)
        values = self.feeds(
            out,
            fed(
                "coin bits at the point",
                (*cards, n),
                (bits((h, i), array.buffer.n * aff(cards) + n) * point.monomials(h, i)).sum(h, i),
            ),
        )
        return SimpleNamespace(
            n=array.buffer.n,
            bits=bits,
            k=k,
            leaf=leaf,
            values=values,
            to_leaf=E.as_leaf(k, leaf),
            to_bits=[leaf, *E.infer(column(bits, h, i, j))],
        )

    def on_fingerprint(self, f, coin, take=None):
        """take(weights on card, chunk and a, weights on rows and lanes, the old terms, the indices) stands in for a claim on a table."""
        E, (N, point), xs = self.E, self.stated_polynomial(f.N, f.point), list(map(self.printed, f.tables))
        bs, (d, *cs) = (
            [self.polynomials(array, point) for array in arrays]
            for arrays in (f.b, (f.d, *([f.c1, f.pool] if f.c1 else f.c)))
        )
        coins, (low, *high), bits = (
            [*bs, d, *cs],
            [Var(f"digit {n} of a", b.size) for n, b in enumerate(f.b)],
            COIN_BITS[: len(bs) + 2 + bool(f.c1)],
        )
        for x in xs:  # a lies in a whole run or in the last, and has a number within it and that of the run.
            n, rest = divmod(x.place[1].size, low.size) if high else (0, x.place[1].size)
            x.runs = [(aff(own := (Var("its run", n), low)), own[::-1]) for _ in range(n > 0)] + [
                (n * low.size + (i := Var("within", rest)), (i, n)) for _ in range(rest > 0)
            ]
        on_a = [(b.k, [v]) for b, v in zip(bs, [low, *high])]
        for n, (t, x, c) in enumerate(zip(f.tables, xs, f.c)):
            self.in_E(t, Var("chunk", c.size if f.c1 else cs[n].n), [low, *high])
            x.coins = (
                [*zip(cs, (x.card, c.offset + aff(x.place[::2])))]
                if f.c1
                else [(cs[n], cs[n].n * aff(x.card) + aff(x.place[::2]))]
            )
            x.on_chunk = product(k.values(at) for k, at in x.coins) if f.c1 else cs[n].values(x.card, x.place[::2])
            x.coins.append((d, x.pair))
        if f.c1:
            whole = E.weigh(
                self.pooled(f, xs, vs := variables(card=self.cards, in_pool=f.pool.size, any_pair=f.d.size)),
                *((k.k, [v]) for k, v in zip([*cs, d], vs)),
                *on_a,
            )
        else:
            whole, *others = (
                E.weigh(x.padded, (c.k, (*x.card, x.chunk)), *on_a, (d.k, (x.pair,))) for x, c in zip(xs, cs)
            )
            for other, c in zip(others, cs[1:]):
                whole = E.merge(whole, other, c.k)
        E.settle(whole, d.k)

        # Over the integers the near matrix gives N. That becomes a claim on each table.
        sums, exponents = [], [sum(vs, aff(first)) for vs, first in zip(zip(*bits), (0, (HALF, LANE)))]
        for x in xs:
            a = x.place[1]
            sums += [
                (
                    *exponents,
                    product(k.bits(vs, at) for (k, at), vs in zip([*zip(bs, own), *x.coins], bits))
                    * x.entry.at({a: place}),
                )
                for place, own in x.runs
            ]
            x.wa, x.on_a = (
                make(
                    "on a",
                    [a],
                    *(
                        placed([a], [place], product(getattr(b, kind)(i) for b, i in zip(bs, own)))
                        for place, own in x.runs
                    ),
                )
                for make, kind in ((define, "values"), (E.define, "leaf"))
            )
        is_sum, terms = self.test_polynomial(N, point, coin, sums)
        for t, x in zip(f.tables, xs):
            old, terms = terms[: len(x.runs)], terms[len(x.runs) :]
            row, wa, on_chunk, on_pair = Var("row", 2 * x.pair.size), x.wa(x.place[1]), x.on_chunk, d.values(x.pair)
            on_row = define(
                "on rows",
                [row],
                (tie(row, (x.pair, HALF)) * self.array(coin) * on_pair * point.monomials(0, 32 * HALF)).sum(
                    x.pair, HALF
                ),
            )
            rows, by = self.printed_rows(t), []
            new = (
                on_chunk
                * on_row(row)
                * wa
                * point.monomials(0, LANE)
                * self.entry(rows, *x.card, aff(x.place), row, LANE)
            )
            old = self.trade(old, [total(new)], by=[on_row, x.wa, point.monomials, *(k.values for k in coins)])
            if forms_of(t):
                (slot, form, plane, coef), row = self.code_forms(t), self.axes(t).row
                on_row = define(
                    "on planes", [row], (tie(row, (slot, plane)) * on_row((slot, form)) * coef).sum(slot, form, plane)
                )
                by = [on_row, *rows.layers]
            if take:
                take(on_chunk * wa, on_row(row) * point.monomials(0, LANE), old, (x.card, x.place, (row, LANE)))
            else:
                self.claim(
                    t,
                    t.pieces.claims["fingerprint"],
                    on_chunk * on_row(row),
                    wa,
                    point.monomials(0, LANE),
                    old,
                    by,
                    x.card,
                )

        # So in E the words give the parities of N's reduction.
        (R, reduces), (card, n, only) = self.reduced(N), variables(card=self.cards, i=J.size // self.cards, k=1)
        odd, half = self.array(f.digits, card=card, i=n, bit=0), self.array(f.halves, card=card, i=n)
        F, halves = (
            define(name, [J], placed([J], [(card, n)], entry)) for name, entry in (("parities", odd), ("halves", half))
        )
        E.bounds[halves] = rules.within(halves, -(most := 2 ** (f.unbounded.width - 1)), most)
        on_R, *old = self.join(split := Claim([-R(J), F(J), 2 * halves(J)]), self.array(f.on_number, i=J))
        self.unfold(old, E.has_bits(F, [F, is_bit(odd)]), halves)
        self.to_coefficients(R, on_R)
        even = *E.infer(two()), (E.units(J) * view(halves)(J)).sum(J)
        same = E.show(equal(E.element(F)(), E.element(R)()), [E.element(F), E.element(R), E.lift(split)], [even])
        on_words = [
            total(x.on_a(x.place[1]) * product(k.leaf(at) for k, at in x.coins) * E.element(x.bits)(*x.at)) for x in xs
        ]
        by = [same, reduces, E.lift(is_sum), *(x.on_a for x in xs), *(y for k in coins for y in k.to_leaf + k.to_bits)]
        claim = E.restate(whole, whole.terms, equal(E.element(F)(), *on_words).terms, by=by)

        k = E.coins("scale", 1, self.strings(f.scale))
        [old], scale = E.join((claim, (k, []))), E.define("scale", [], k[1](0))
        _, *old = E.trade(old, [scale() * E.element(F)(), *(-scale() * t for t in on_words)], by=[scale, *E.as_leaf(k)])
        for t, x, term in zip(f.tables, xs, old):
            self.hand_to_roots(t, x, -scale(), term)
        self.products.append((F, scale))
        self.true_words(f)
        left = Var("left", n.size)
        self.parities_of(
            f,
            R,
            split,
            *(yield from self.has_width(f.unbounded.words, f.unbounded.width, halves, only, [[card, left]])),
        )

    def pooled(self, f, xs, vs):
        """All tables' claims as one, whose chunks lie in a row."""
        f.parts = [
            (x.padded, placed(vs, at := [x.card, c.offset + x.chunk, x.pair], ONE), dict(zip(vs, at)))
            for x, c in zip(xs, f.c)
        ]
        f.whole = Claim(around.inside(term) for claim, around, _ in f.parts for term in claim.terms)
        for claim, _, at in f.parts:
            self.E.show(claim, [], [(f.whole, -ONE, at)])
        return f.whole

    def in_E(self, t, chunk, digits):
        """The table's claim in E, on these variables for its chunk and its a, which may run further."""
        E, x = self.E, self.printed(t)
        self.infer(rules.bitWithin(rows := self.printed_rows(t), own_variables(rows)))
        self.infer(rule := apart(x.claim, E.bounds_in(x.claim.terms), [H], [HALF, LANE]))
        x.pairs = equal((monomial(0, (HALF, LANE)) * parities(x.entry)).sum(HALF, LANE), E.element(x.bits)(*x.at))
        (j1, a, j2), vs, x.chunk = x.place, [chunk, *digits], chunk
        x.spread = [(placed(vs, [(j1, j2), *own], ONE), {a: place}) for place, own in x.runs]
        x.padded = Claim(around.inside(term.at(place)) for around, place in x.spread for term in x.pairs.terms)
        parts = [(x.padded, -placed([a], [place], ONE), dict(zip(vs, [(j1, j2), *own]))) for place, own in x.runs]
        cover = x.runs[1:] and [
            (E.lift(self.in_ranges(a, [place.most + 1 - place.c for place, *_ in x.runs])), -term)
            for term in x.pairs.terms
        ]
        E.show(*claims(rule.needs[:1]), [E.element(x.bits), E.units], [(E.show(x.pairs, [], parts + cover), -ONE)])

    def hand_to_roots(self, t, x, scale, old):
        """A term on a table's words has factors on the pair of rows and on the place. over_cards() gives the latter under eq on the cards, and equations."""

        def term(piece, at, on_pair, on_place, over_cards):
            piece.terms.append(
                SimpleNamespace(at=at, weight=on_place * on_pair, on_pair=on_pair, over_cards=over_cards)
            )
            return total(on_place * on_pair * piece.words(*at))

        def over(*kept):
            return E.define("over the cards", kept, placed(kept, kept, scale * self.on_card(card) * on_chunk))

        E, card, (*on_chunk, on_pair), on_a, chunk = (
            self.E,
            x.card,
            (k.leaf(at) for k, at in x.coins),
            x.on_a(x.place[1]),
            x.place[::2],
        )
        on_chunk = product(on_chunk)
        if not x.draws:
            return E.trade(
                [old],
                [
                    term(
                        self.piece(t),
                        x.at,
                        on_pair,
                        scale * on_chunk * on_a,
                        lambda: ((leaf := over(*chunk))(*chunk) * on_a, leaf),
                    )
                ],
            )
        vs, words = (side, _, q, _), _ = x.bits.claim.free[:4], E.element(x.bits)
        drawn = [
            placed(vs, [*card, at, own], parities(pick) * piece.words(*word)) for at, own, pick, piece, word in x.draws
        ]
        x.drawn = E.show(equal(words(*vs), *drawn), [words, E.lift(x.bits.claim), *(draw[3].words for draw in x.draws)])
        weights = E.define("on a copy's places", vs[:3], placed(vs[:3], [*card, x.place], scale * on_chunk * on_a))
        by_side = cache(
            lambda: (
                E.define(
                    "on a side's places",
                    [side, q],
                    placed([side, q], [side, x.place], (leaf := over(side, *chunk))(side, *chunk) * on_a),
                ),
                leaf,
                weights,
            )
        )
        old = E.trade([old], [total(weights(*vs[:3]) * on_pair * words(*vs))], by=[weights])
        E.trade(
            old,
            [
                term(
                    piece,
                    word,
                    on_pair.at({x.pair: own}),
                    weights(*card, at) * parities(pick),
                    lambda at=at, pick=pick: (by_side()[0](side, at) * parities(pick), *by_side()),
                )
                for at, own, pick, piece, word in x.draws
            ],
            by=[x.drawn],
        )

    # Polynomials over the integers

    def stated_polynomial(self, array, coins):
        """Returns a leaf for one in a sheet, and the point at which it is tested."""
        (h, i), point = variables(**array.axes), self.made("point", [2], self.strings(coins), ("points",))
        point.monomials = shared("monomials", (h, i), at_point(point, h, i))
        N = define("polynomial", [h, i], self.array(array, y=h, x=i))
        N.array = array
        return N, point

    def test_polynomial(self, N, point, coin, sums):
        """Joins that N is these sums of (y's exponent, x's, a term). Returns that claim, and the sums' terms in the equation."""
        h, i = N.claim.free
        N.is_sum = equal(N(h, i), *((tie(h, of_y) * tie(i, of_x) * t).sum(*t.free) for of_y, of_x, t in sums))
        N.gap = define("gap", [h, i], *(-t for t in N.is_sum.terms))
        self.watch(point.round, "luck", "point", N.gap, point, h.top, i.top)
        self.show(N.is_sum, [N.gap], [tuple(self.infer(rule := byPoint(N.gap, point, h, i)))])
        [N.test], coin = rule.needs, self.array(coin)
        new = [(coin * at_point(point, of_y, of_x) * t).sum(*t.free) for of_y, of_x, t in sums]
        self.trade(
            self.join(N.test, coin),
            [(coin * point.monomials(h, i) * N.claim.terms[1]).sum(h, i), *new],
            by=[N.gap, N, point.monomials],
        )
        return N.is_sum, new

    def natural_bound(self, claim):
        """The rule that bounds a leaf, by the claim that it is a sum of products of natural numbers."""
        terms, E = [-t for t in claim.terms[1:]], self.E
        most = sum(t.coef * volume(t.bound) * prod(bound[-1] for bound in E.bounds_in([t])) for t in terms)
        return rules.withinBy(*claim.terms[0].leaves, claim.free, terms, E.bounds_in(terms), 0, most)

    def bounded(self, claim):
        [self.E.bounds[claim.terms[0].leaves[0]]] = self.infer(self.natural_bound(claim))

    @cache
    def power_of_x(self, k):
        """The claim that gives x^(64 k)."""
        if k == 1:
            return self.E.infer(two()) and self.E.infer(modulus())[0]
        top, *low = (half := self.power_of_x(k // 2)).terms
        return self.E.show(
            equal(X.power(64 * k), *(X.power(e * k) for e in (4, 3, 1)), ONE),
            [],
            [(half, -top), *((half, t) for t in low)],
            kind=Even,
        )

    def reduced(self, P):
        """Returns the reduction of a stated polynomial, with its .steps, and the claim that its parities are the polynomial in E."""

        def whole(a):
            return total(monomial(*a.claim.free) * view(a)(*a.claim.free))

        E, steps, N, by = self.E, [], P, []
        self.bounded(P.is_sum)
        for sizes, parts in reduction(*P.shape):
            parts = [
                ((a + g, b + t), (c + g, d + t))
                for (a, b), (c, d), (m, n) in parts
                for g, t in [(Var("y", m) if m > 1 else 0, Var("t", n))]
            ]
            (h, i), (high, _), (_, low), axis = map(Var, "yx", sizes), parts[1], parts[-1], int(sizes[0] == P.shape[0])
            Q = define("reduced", [h, i], *(terms := [placed([i, h], new[::-1], P(*old)) for old, new in parts]))
            [E.bounds[Q]] = self.infer(rules.withinBy(Q, [h, i], terms, [E.bounds[P]], 0, len(parts) * E.bounds[P][-1]))
            power = self.power_of_x((high[1].c - low[1].c) // 64) if axis else E.infer(modulus())[1]
            cover, v = (
                E.lift(self.in_ranges(P.claim.free[axis], [sizes[axis], P.shape[axis] - sizes[axis]])),
                P.claim.free,
            )
            more = (cover, total(monomial(*v) * view(P)(*v))), (
                power,
                total(monomial(low[0], low[1] if axis else high[1]) * view(P)(*high)),
            )
            by.append(E.show(equal(whole(Q), whole(P)), [E.lift(Q.claim)], more))
            steps.append((P, parts, Q))
            P = Q
        R = define("reduction", [J], placed([J], [(H, I)], P(H, I)))
        [E.bounds[R]] = self.infer(rules.withinFlat(R, [[H, I]], [P(H, I)], [E.bounds[P]], *E.bounds[P][-2:]), by=[R])
        R.steps = [*steps, (P, [((H, I), [(H, I)])], R)]
        return R, E.show(
            equal(E.element(R)(), whole(N)), [E.element(R), E.lift(R.claim), E.units], [(claim, -ONE) for claim in by]
        )

    def to_coefficients(self, R, held):
        """Moves a term, weights x the reduction, to the polynomial."""
        weights, old = define("weights", [J], held._replace(bound=(), fs=held.fs[:-1])), [held]
        for P, parts, Q in R.steps[::-1]:
            weights, above = (
                define(
                    "weights on coefficients", vs := P.claim.free, *(placed(vs, at, weights(*new)) for at, new in parts)
                ),
                weights,
            )
            old = self.trade(old, [total(weights(*vs) * P(*vs))], by=[Q, weights, *[above] * (Q is R)])
        self.unfold(old, P)

    # The end

    def on_binary_end(self, array, point, coin, digits, on_number, on_lowest, lifts):
        E, (T, point), sums = self.E, self.stated_polynomial(array, point), []
        for x in (x for x in self.elements.values() if not x.root):
            E.trade(old := E.held(x.flat), Work(old, [x.flat]).run(), by=[x.flat])
            self.products.append((x.bits, self.gather_in_E(x.leaf, indices(x.leaf.shape))))
        for F, weights in self.products:
            sums.append(
                (H.aff + H2, I.aff + I2, F(*(vs := indices(weights.shape)), (H, I)) * E.bits_of(weights)(*vs, (H2, I2)))
            )

        # T is the sum of the products.
        is_sum, terms = self.test_polynomial(T, point, coin, sums)
        V, reduces = self.reduced(T)
        E.trade(
            [t for t in E.equation.terms if not t.shown],
            [E.element(V)()],
            by=[
                reduces,
                E.lift(is_sum),
                E.units,
                *(y for F, weights in self.products for y in (E.bits_of(weights).spells, E.element(F))),
            ],
        )
        on_bit = define("on bits", [J], (tie(J, (H, I)) * point.monomials(H, I)).sum(H, I))
        lifted = [
            define("weights at the point", vs := indices(w.shape), (on_bit(J) * E.bits_of(w)(*vs, J)).sum(J))
            for _, w in self.products
        ]
        scales = self.feeds(
            lifts[0].buffer,
            clear(
                "scales at the point",
                [n := Var("n", lifts[0].size)],
                *(tie(n, m) * x() for m, x in enumerate(lifted[: n.size])),
            ),
        )
        for array, x in zip(lifts[2:], lifted[n.size :], strict=True):
            self.feeds(array.buffer, x).fed = True
        for m, ((F, _), x, term) in enumerate(zip(self.products, lifted, terms)):
            weight = x(*vs) if (vs := indices(x.shape)) else scales(m)
            self.unfold(
                self.trade(
                    [term],
                    [total(self.array(coin) * weight * on_bit(J) * F(*vs, J))],
                    by=[scales, *lifted, on_bit, point.monomials],
                ),
                F,
            )

        # The digits spell its reduction, and the lowest are phi's.
        card, n, k = variables(card=self.cards, **digits.axes)
        entry, public, powers = (
            self.array(digits, card=card, i=n, bit=k),
            E.absorb(),
            constants(*(2**b for b in range(k.size))),
        )
        digit, phi = define("digits", [J, k], (tie(J, (card, n)) * entry).sum(card, n)), E.bits_of(public)
        spelled, lowest = equal((powers(k) * digit(J, k)).sum(k), V(J)), equal(digit(J, 0), phi(J))
        on_digits, on_T = self.join(spelled, self.array(on_number, i=J))
        on_lowest, of_phi = self.join(lowest, self.array(on_lowest, i=J))
        self.trade(
            [of_phi],
            [-(of_phi := self.feeds(lifts[1].buffer, fed("phi under coins", (Var("n", 1),), -of_phi)))(0)],
            by=[of_phi],
        )
        self.unfold([on_digits, on_lowest], E.has_bits(digit, [digit, is_bit(entry)]))
        self.to_coefficients(V, on_T)
        self.bounded((half := define("half", [J], *(2**b * digit(J, b + 1) for b in range(k.top)))).claim)
        split = self.show(equal(V(J), digit(J, 0), 2 * half(J)), [half, powers], [(spelled, ONE, {})])
        even = [(*E.infer(two()), -(E.units(J) * view(x)(J)).sum(J)) for x in (half, phi)]
        self.binary_digits(
            V, digits, entry, digit, spelled, lowest, by := [E.element(V), E.lift(split), phi.spells], even
        )
        E.conclude([*by, E.lift(lowest)], even)

    def on_squares(self, bits, coins):
        index = dict(zip(("card", "i", "bit"), variables(card=self.cards, **bits.axes))) | (
            {"bit": J} if bits.axes["bit"] == J.size else {"bit": 0} if bits.axes["bit"] == 1 else {}
        )
        self.join(is_bit(self.array(bits, index)), *(self.array(x, index) for x in coins))
