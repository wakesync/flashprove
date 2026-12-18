# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The prime of a tick, and the rule of the first equation that closes its late one (spec/PROTOCOL.md, section 8)."""

from functools import cache, cached_property, partial
from math import prod

from plan.exact import DEGREE, WORD_BYTES
from plan.moves import fields, rules
from plan.moves.advice import Advice
from plan.moves.extension import byPoint
from plan.moves.fields import half, halves, ints, most, two
from plan.moves.syntax import (
    EXACT,
    ONE,
    Claim,
    Leaf,
    List,
    Var,
    View,
    clear,
    define,
    equal,
    given,
    in_field,
    of_field,
    tie,
    variables,
    volume,
)
from plan.moves.tables import own_variables
from plan.moves.tensors import LIMB
from plan.program import Array

ONLY, J = variables(only=1, power=DEGREE + 1)


def carried(left, carries, i):
    return Claim([left, (tie(J, 1 + i) * carries(i)).sum(i), -256 * (tie(J, i) * carries(i)).sum(i)])


class Closing(Advice):
    @cached_property
    def carried_sums(self):
        return {}

    def on_late(self, late, rules, returning):
        q = self.made("prime", [1], self.strings(late.q), ("prime",))
        if self.F.engine.advice:
            self.prime_debts(q)
        q.residue, claims = partial(fields.residue, q), [self.exact_rule(a) for a in rules]
        for x in (self.carried_sums[words] for *_, words, _ in returning):
            with in_field(EXACT):
                claims.append(
                    back := equal((x.a * x.b * self.exact_tensor(x.leaf)[0]).sum(*x.term.bound), -x.said.terms[1])
                )
            x.back = back
            self.show(x.said, self.exact_to_near(x.leaf), [(back, -ONE)])
        claims += self.further_claims()
        bits = max(most(c.terms, max(map(halves, c.terms))).bit_length() for c in claims)
        for words in (List(claims), bits), ([], 0):
            self.watch(q.round, "luck", "prime", q, [], [], *words)
        with in_field(q):
            self.infer(fields.byPrime([], [], claims, bits))
            late.moves = self.late = self.late_moves(late, q, claims)

    def further_claims(self):
        return []

    def late_moves(self, late, q, claims):
        from plan.moves.late import Late

        return Late(self, late, q)

    def exact_rule(self, a):
        return self.exact_claim(a)

    def outside_hot(self, link):
        return self.hot(link)

    @cache
    def are_bits(self, leaf):
        bound = rules.within(leaf, 0, 1)
        if leaf in self.data:
            self.law([], [bound])
        else:
            self.infer(rules.bitWithin(leaf, own_variables(leaf)))
        return bound

    @cache
    def committed_number(self, words):
        card, left, i = variables(card=self.cards, left=words.size, i=self.cards * words.size)
        return define(
            "number",
            [ONLY, i],
            (tie(i, (card, left)) * self.array(words, dict.fromkeys(words.axes, left), card=card)).sum(card, left),
        )

    def in_limbs(self, w):
        """A weight's integers, the unit in which they count, and the claims of the current field that lead to them."""
        from plan.moves.late import UNIT

        index, x = self.naming(w.axes).values(), self.long(w)
        with in_field(None):
            leaf = self.leaf(w)
        if not w.array.buffer.exact:
            return leaf(*index), ONE, []
        bits = [] if x.of is leaf else [self.definition(x)]
        number = bits[0].terms[1].leaves[0] if bits else x
        return leaf(*index, LIMB), half(UNIT), [*bits, number.in_limbs(LIMB, *leaf.claim.free[:-1])]

    def weights_bound(self, w):
        return (
            self.small_limbs(w)
            if w.array.buffer.exact
            else self.from_format(w, [rules.within(self.leaf(w), -(n := self.F.weight_size(w)), n)])[0]
        )

    @cache
    def digits(self, x, width, plain=False):
        """Of a residue, on a last index. Bytes are signed, unless they are plain."""
        if hasattr(x, "digits"):
            return x.digits
        vs, d, signed = List(x.claim.free), Var("digit", 128 // width), width == 8 and not plain
        leaf, body = Leaf(f"digits of {x}", (v.size for v in (*vs, d)), True), List(x.claim.terms[:1])
        leaf.words, leaf.bound, leaf.needs = (
            (vs, body, 0, width, d, signed),
            rules.within(leaf, -128 * signed, 2**width - 1 - 128 * signed),
            [x.bound][x.kind :],
        )
        return self.ghost(leaf, ("is", leaf, "digits", vs, body, 0, width, d.size, signed), [x.of])

    def spells(self, leaf):
        """The claim of the current field that the digits spell their number."""
        if hasattr(leaf, "spells"):
            return leaf.spells()
        (vs, body, _, width, d, _), bounds = leaf.words, List(b[1:] for b in leaf.needs)
        claim = equal((ints(leaf)(*vs, d) * two(width * d)).sum(d), *body)
        given(
            ("digitsAre", leaf, *leaf.words, bounds),
            under := (*claim.debt()[:2], (bounds, 0, claim)) if bounds else claim,
            leaf.bound,
        )
        return self.because([under, *leaf.needs], [claim], of_field("shared", "assume", claim.over(), bounds, 0))[0]

    def number_bits(self, Z, number):
        self.number_fits(number, Z, *(yield from self.has_width(Z.words, Z.width, number, ONLY)))

    def on_closing(self, late, X, coin, unbounded, page, ws):
        from plan.moves.late import WORD

        def digit(x, d, *plain):
            [f] = x.fs
            bounds[leaf] = (leaf := self.digits(f.leaf, 128 // d.size, *(plain or [True] * (f.leaf in unsigned)))).bound
            return leaf(*f.args[f.leaf.kind :], d)

        def bounded(name, vs, terms):
            """A tie in front fixes the last variable."""
            most = sum(
                volume(t.bound[:-1] if t.fs[0].kind == "tie" else t.bound)
                * prod(max(map(abs, bounds[x][-2:])) for x in t.leaves)
                for t in terms
            )
            sums.append(leaf := define(name, vs, *terms))
            [bounds[leaf]] = self.infer(
                rules.withinBy(leaf, vs, terms, [bounds[x] for x in Claim(terms).leaves], -most, most)
            )
            return leaf(*vs)

        def total(name, vs, claims):
            terms = (digit(a, vs[-1]) * (digit(b, vs[-2]) if b.fs else b) * x for a, b, x, _ in claims)
            return bounded(name, vs, [t.sum(*(v for v in t.free if v not in vs)) for t in terms])

        @cache
        def weighed(x, powers, d, *plain):
            if page:
                return by.append(x.spelled.said) or x.spelled
            leaf = define("spelled", vs := x.claim.free, (powers(16 // d.size * d) * digit(x(*vs), d, *plain)).sum(d))
            by.append(leaf)
            return leaf

        def spelled(x, *how):
            return weighed(*x.leaves, *how)(*x.fs[0].args) if x.fs else x

        q, point, now = late.moves.field, self.made("point", [2], self.coin_name(X), ("points",)), self.now
        self.now, coin = point.round, self.array(coin)
        on_a, on_b = define("powers", [J], coin * point.power(0, 0) * point.power(J, 1)), define(
            "powers", [J], point.power(J, 1)
        )
        with in_field(q):
            equation, tables, weights, numbers = late.moves.end()
            phi, modulus = define("phi", [], -equation.terms[0]), View(q, 1, [1])
            modulus.claim, modulus.bound = given(("vanishes",), Claim([modulus(0)])), None
            is_phi, rest = [phi.claim] * (not page), phi()
            if page:
                equation, rest, tables, weights, numbers = self.advise(
                    late, page, ws, (on_a, on_b), equation, phi, tables, weights, numbers
                )
            phi = rest
        self.now, bounds, sums, cells = (
            now,
            {},
            [],
            [x for c in [late.moves.cells_left] if c for x in (c.claims if hasattr(c, "lots") else [c.claim])],
        )
        unsigned = {x.leaves[0] for a, b, *_ in cells for x in (a, b)}
        for Z, words in zip(unbounded, [*(words for _, words in late.returned), late.k, late.carries]):
            self.resume(self.number_bits(Z, self.committed_number(words)))
        k, carries = map(self.committed_number, (late.k, late.carries))
        bounds |= {
            x: rules.within(x, -(2 ** (n - 1)), 2 ** (n - 1))
            for x, n in [(k, 73), (carries, late.width), *((x.leaves[0], 73) for *_, x, _ in numbers)]
        }
        bounds |= {z.X: self.are_bits(z.X) for *_, z in tables} | {
            x.leaves[0]: self.weights_bound(c.leaf) for *_, x, c in weights
        }
        d, e, byte, other, high, low, both, i = variables(
            d=4, e=4, byte=16, other=16, high=2, low=8, both=32, carry=DEGREE
        )
        limbed, plain = ([c for c in weights if (LIMB in c[2].free) == has] for has in (True, False))
        of_q, by_bytes = digit(modulus(0), d), total("by bytes", [LIMB, other, byte], limbed).at({other: (high, low)})
        sums.append(
            flat := define("by bytes", [byte, high, both], (tie(both, (LIMB, low)) * by_bytes).sum(LIMB, low))
        )  # A power then has 32 entries.
        [bounds[flat]] = self.infer(
            rules.withinFlat(flat, [[byte], [high], [LIMB, low]], [by_bytes], [small := bounds[sums[0]]], *small[-2:]),
            by=[flat],
        )
        terms = [
            (4 * d + 4 * e, total("by words", [e, d], tables + plain)),
            (8 * high + byte + both, flat(byte, high, both)),
            (4 * d, total("numbers", [d], numbers)),
            (4 * d, -digit(phi, d)),
            (4 * d + WORD_BYTES * WORD, -k(0, WORD) * of_q),
        ]
        bounds |= {x.leaves[0]: c.bound for *_, x, c in cells}
        terms += [(other + byte, total("cells by bytes", [other, byte], cells))] if cells else []
        left = bounded("left", [J], [(tie(J, at) * t).sum(*t.free) for at, t in terms])
        D = define("gap", [ONLY, J], *(gap := carried(left, partial(carries, 0), i)).terms)
        self.watch(point.round, "luck", "point", D, point, 0, J.top)

        def equations():
            """Those that unfold the sums and the residues to digits, in the current field."""
            return [
                *((self.spells(x), 1) for x in bounds if hasattr(x, "needs")),
                *(self.infer(fields.lift(x.claim, list(map(bounds.get, x.claim.leaves))))[0] for x in sums),
            ]

        with in_field(q):
            by = equations()
            self.show(
                equation,
                [*((x, 1) for x in is_phi), *by],
                [
                    (*self.infer(fields.lift(gap, list(map(bounds.get, gap.leaves)))), -two(8 * J).sum(J)),
                    (modulus.claim, -(ints(k)(0, WORD) * two(8 * WORD_BYTES * WORD)).sum(WORD)),
                ],
            )
        self.show(gap, [D], [(*self.infer(rule := byPoint(D, point, ONLY, J)), -ONE, {ONLY: 0})])
        self.closes(late, equation, phi, is_phi, modulus, bounds, equations, D, i, *rule.needs)

        by, claims = [D, *sums, on_a, on_b], []
        for a, b, x, how in tables + weights + numbers + cells:
            step, on_limb = (
                (byte, on_b(8 * LIMB)) if LIMB in x.free else (byte if how is late.moves.cells_left else d, ONE)
            )
            claims.append(
                (
                    a := spelled(a, on_a, step),
                    b := spelled(b, on_b, step),
                    on_limb,
                    (t := a * b * on_limb * x).sum(*t.free),
                    how,
                )
            )
        by.append(at_X := self.feeds(late.spelled_q.buffer, clear("spelled q", [], (on_a(4 * d) * of_q).sum(d))))
        rest = [
            -(at_X() * on_b(WORD_BYTES * WORD) * k(0, WORD)).sum(WORD),
            (on_a(1 + i) * carries(0, i)).sum(i),
            -256 * (on_a(i) * carries(0, i)).sum(i),
        ]
        self.trade(self.join(*rule.needs, coin), [-spelled(phi, on_a, d), *rest, *(c[3] for c in claims)], by=by)
        for a, b, _, term, z in claims[: len(tables)]:
            if isinstance(taken := z.point.taken[z.table], Array):
                self.resume(self.ride_table(taken, z, a, b, term))
            else:
                self.claim_early(z.table, taken, a, b, ONE, [term], [])
        for a, b, on_limb, term, x in claims[len(tables) :][: len(weights)]:
            self.claim_weights(x.leaf, a, b, [term], [], on_limb.fs and on_limb, page and x.taken.rides)
        for a, b, _, term, c in claims[len(tables + weights + numbers) :]:
            self.close_cells(a, b, term, c)
        words = [c[3] for c in claims[len(tables + weights) :][: len(numbers)]]
        if page and words:
            self.resume(self.ride_words(late, page, ws[0], words))
        words = rest + words * (not page)
        self.unfold(words, *{t.leaves[-1]: None for t in words})
