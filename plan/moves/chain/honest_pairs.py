# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's side of pairs.py and carry.py. The witness's one-hots are promised to add up to 1, and its sums to have their sizes."""

from math import ceil
from types import SimpleNamespace

from plan.moves import fields, rules
from plan.moves.algebra import without
from plan.moves.charts import with_own_limbs
from plan.moves.fields import ranged, reached, two
from plan.moves.honest import fresh, placed
from plan.moves.longs import reading
from plan.moves.chain.pairs import hotAlike, hot_ghost, isHot
from plan.moves.rules import is_bit
from plan.moves.syntax import EXACT, ONE, Claim, List, Var, define, equal, in_field, product, tie, variables
from plan.moves.tables import own_variables
from plan.moves.tensors import leaves_of
from plan.tensors import Form


class HonestPairs:
    def by_parts(self, claim, parts, by, adding):
        fine = self.holds(Claim(t.at(parts) for t in claim.terms), by, adding)[0]
        return self.holds(
            claim, adding=[(fine, -product(tie(*pair) for pair in parts.items()).sum(*sum(parts.values(), ())))]
        )[0]

    def alike_layers(self, f, x, n, at, rule):
        """The witness's one-hot is that of its label."""
        H, y, vs, b = x.H[n], x.y[n], x.vs, x.b[n]
        H.spoken, H.index, K = True, self.counting(y.size), hot_ghost(b, y.size)
        self.promised[one := equal(H(*vs, y).sum(y), ONE)] = None
        self.by_rule(rules.withinBits(H, [*vs, y]))
        self.holds((same := isHot(H, K, vs, y)).needs[2], adding=[(x.hot[n][0], -ONE.sum(y)), (one, b(*vs))])
        self.holds(*rule.gives, [*self.by_rule(hotAlike(f.H[n], at, K, vs, ONE, y)), (*self.by_rule(same), 1)])

    def tables_back(self, x, parts, picked):
        f, c = x.flat, x.tiling
        cover = self.in_ranges(f.layer, [1] * f.layer.size) if f.layer.top else None
        for n, claim in enumerate(f.on_table):
            slices = [
                self.by_parts(
                    Claim(t.at({f.layer: i}) for t in claim.terms), y.parts, y.is_flat, [(y.on_table[n], -ONE)]
                )
                for i, y in enumerate(f.layers)
            ]
            self.holds(
                claim,
                adding=(
                    [(s, -tie(f.layer, i)) for i, s in enumerate(slices)] + [(cover, -t) for t in claim.terms]
                    if cover
                    else [(slices[0], -ONE)]
                ),
            )
            self.by_parts(
                x.on_table[n], parts, [*picked, *x.by], [(claim, -c.pick.sum(c.band, c.block), dict(zip(f.vs, c.flat)))]
            )

    # The carry

    def aside_rule(self, a):
        """The folded values are the digits of their sums."""
        super().aside_rule(a)
        if isinstance(a.terms[0].factors[0][0], Form):
            return self.signed_keys(a)
        [(total, axes)], (shift, *folded) = a.terms[0].factors, [-t for t in a.claim.terms[1:]]
        form, *powers = leaves_of(total.definition.terms)
        t, ([c, v],) = form.table, (term.leaves for term in folded)
        (slot, lane), vs = self.vars(t.slots + t.lanes), List(self.vars(axes))
        used, bit = variables(its_word=shift.coef.bit_length() // 32 + 1, its_bit=32)
        j, whole = variables(used_bit=32 * used.size, any_bit=32 * slot.size)
        units, most = reading(v.of, 0), 2 ** (128 + v.g)
        self.promised[promise := ranged([2**v.g * v(*v.let.params)], -most, most)] = None
        with in_field(EXACT):
            whole_v = self.holds(
                equal(units(*v.let.params), 2**v.g * v(*v.let.params)),
                [y.in_limbs(Var("its limb", v.n), *v.let.params) for y in (units, v)],
            )
            self.restate(promise, units(*v.let.params), whole_v)
            folded = [
                with_own_limbs(rules.renamed(term, {v: units}))._replace(coef=term.coef >> v.g) for term in folded
            ]
            self.by_rule(
                reached([shift, *folded], 0, 2**j.size - 1, [c.bound], [(units, v.let.params, -most, most)], [])
            )
            bits, spelling = fields.digits(
                "bits of folded values", vs, ranged([shift, *folded], 0, 2**j.size - 1), 0, 1, j
            )
            spelled, small = self.by_rule(spelling)
        padded = define("padded bits", [*vs, whole], (tie(whole, j) * bits(*vs, j)).sum(j))
        N = self.natural(t, self.reference(t.handle))
        names = self.naming(t.axes, {t.card: self.halves(N)})
        entry, value = self.bit_of_table(t, names, 0, False), padded(
            *(names[x] for x in axes if x.size > 1), (slot, lane)
        )
        made = self.makes(N, index := fresh(*N.shape), *placed(index, entry.fs[0].args, value))
        are_bits = self.holds(is_bit(padded(*vs, whole)), [padded, *self.by_rule(rules.withinBits(bits, [*vs, j]))])
        self.holds(is_bit(N(*own_variables(N))), [*made, *are_bits])
        [laid], bounds = self.holds(equal(entry, value), made), [
            small,
            *self.by_rule(rules.bitWithin(padded, [*vs, whole])),
        ]
        with in_field(EXACT):
            (words,), (lanes,) = map(self.exact_tensor, powers)
            by = [*self.law([], [equal(words.at({slot: used}), two(32 * used)), equal(lanes, two(lane))])]
            by += (
                self.long(total, False),
                self.long(form, False),
                *self.by_rule(fields.alike(laid)),
                *self.by_rule(fields.lift(padded.claim, bounds)),
                *whole_v,
            )
            self.holds(a.claim, by, [(spelled, -ONE)])

    def signed_keys(self, a):
        """Two fields in two's complement, the second counting 2^64. The first takes the low word."""
        [(form, axes)], [folded] = a.terms[0].factors, [-t for t in a.claim.terms[1:]]
        t, (c, v), vs, n = form.table, folded.leaves, List(self.vars(axes)), form.table.width // 2
        j, low, high, plane = variables(used_bit=64 + n, low_bit=64, high_bit=n - 1, any_plane=t.width)
        coefs, held = (x.of for x in v.let.body[0].leaves)
        values, shift = self.data[coefs][1], 2 ** (j.size - 1) * ONE
        bounds, [term] = [c.bound, *self.by_rule(rules.bitWithin(held, own_variables(held)))], v.let.body
        k, rest = term.fs[0].args[0].alone, term.fs[1:]
        with in_field(EXACT):  # Plane by plane, the kernel sees the true size.
            planes = [
                term._replace(coef=term.coef * x, bound=tuple(u for u in term.bound if u is not k), fs=rest).at({k: i})
                for i, x in enumerate(values)
                if x
            ]
            entries = self.law([], [equal(fields.ints(coefs)(k), *[x * ONE] * bool(x)) for k, x in enumerate(values)])
            [claim] = self.holds(equal(v(*v.let.params), *planes), [v, *entries], expand=len(values))
            self.by_rule(
                reached(
                    [shift, folded],
                    0,
                    2**j.size - 1,
                    bounds,
                    [],
                    [SimpleNamespace(claim=claim, let=v.let._replace(body=List(planes)))],
                )
            )
            bits, spelling = fields.digits(
                "bits of folded values", vs, ranged([shift, folded], 0, 2**j.size - 1), 0, 1, j
            )
            spelled, small = self.by_rule(spelling)
        top = tie(plane, t.width - 1)
        padded = define(
            "padded bits",
            [*vs, plane],
            (tie(plane, low) * bits(*vs, low)).sum(low),
            (tie(plane, n + high) * bits(*vs, 64 + high)).sum(high),
            top,
            -top * bits(*vs, j.top),
        )
        N, names = self.natural(t, self.reference(t.handle)), self.naming(
            t.axes, {t.card: self.halves(self.reference(t.handle))}
        )
        entry, value = self.bit_of_table(t, names, plane, False), padded(*(names[x] for x in axes if x.size > 1), plane)
        made = self.makes(N, index := fresh(*N.shape), *placed(index, entry.fs[0].args, value))
        are_bits = self.holds(is_bit(padded(*vs, plane)), [padded, *self.by_rule(rules.withinBits(bits, [*vs, j]))])
        self.holds(is_bit(N(*own_variables(N))), [*made, *are_bits])
        [laid], bounds, cover = (
            self.holds(equal(entry, value), made),
            [small, *self.by_rule(rules.bitWithin(padded, [*vs, plane]))],
            self.in_ranges(j, [64, n - 1, 1]),
        )
        with in_field(EXACT):
            K = self.long(form, False)
            [term] = K.let.body
            weights, even = term.leaves[0], term.coef
            by = self.law(
                [],
                [
                    equal(even * weights(low), two(low)),
                    equal(even * weights(n + high), two(64 + high)),
                    equal(even * weights(t.width - 1), -two(j.top)),
                ],
            )
            by = [K, *self.by_rule(fields.alike(laid)), *self.by_rule(fields.lift(padded.claim, bounds)), *by]
            self.holds(
                a.claim,
                by,
                [(spelled, -ONE), (*self.by_rule(fields.lift(cover, [])), (fields.ints(bits)(*vs, j) * two(j)).sum(j))],
            )

    def closes(self, late, *more):
        for x in late.moves.carried_folds:
            self.commits_fold(x)
        super().closes(late, *more)

    def commits_fold(self, x):
        """The first number has the low 64 bytes."""
        from plan.moves.late import WORD

        ranges, (b, low, own) = [], variables(byte_of_fold=136, low_byte=64, padded_byte=72)
        terms, wholes = [], []
        for leaf, term in zip(x.sums.values(), x.terms):  # The kernel sees by the form that a sum is whole.
            long = self.long(leaf, False)
            units, vs, most = reading(long.of, 0), long.let.params, 2 ** (leaf.bits + long.g) * leaf.unit
            self.promised[promise := ranged([2**long.g * long(*vs)], -ceil(most), ceil(most))] = None
            with in_field(EXACT):
                limbs = [y.in_limbs(Var("its limb", long.n), *vs) for y in (units, long)]
                wholes += self.holds(equal(units(*vs), 2**long.g * long(*vs)), limbs)
                self.restate(promise, units(*vs), wholes[-1:])
            ranges.append((units, vs, -ceil(most), ceil(most)))
            terms.append(with_own_limbs(rules.renamed(term, {long: units}))._replace(coef=term.coef >> long.g))
        if self.F.engine.advice:
            return self.commits_by_card(x, terms, ranges, wholes)
        with in_field(EXACT):
            [small] = self.by_rule(
                reached(
                    [*terms, 2**1087 * ONE], 0, 2**1088 - 1, [a.bound for a in (x.on_m, x.a, x.c0, x.c)], ranges, []
                )
            )
            D, rule = fields.digits("bytes", [], small, 0, 8, b)
            spells, bound = self.by_rule(rule)
        first = define("low bytes", [own], term := (tie(own, low) * D(low)).sum(low))
        [padded] = self.by_rule(rules.withinBy(first, [own], [term], [bound], 0, 255))
        words, by = x.region.carried.numbers, []
        for number, small, terms in (
            (words[0], padded, [256**k * first(9 * WORD + k) for k in range(9)]),
            (words[1], bound, [*(256**k * D(9 * WORD + (64 + k)) for k in range(9)), -(2**71) * tie(WORD, WORD.top)]),
        ):
            made = self.commits(number, WORD, small, *terms)
            fits = self.within(leaf := made.terms[0].leaves[0], rules.within(leaf, -(2**72), 2**72))
            with in_field(EXACT):
                by += self.by_rule(fields.lift(made, [small, *fits]))
        with in_field(EXACT):
            by += self.by_rule(fields.lift(first.claim, [bound, padded]))
            [both] = self.holds(equal(spells.terms[0], *x.numbers, 2**1087 * ONE), by, expand=136)
            self.holds(x.said, wholes, [(spells, ONE), (both, -ONE)])

    def commits_by_card(self, x, terms, ranges, wholes):
        """With advice each card commits the numbers of its own part of the sums."""
        from plan.moves.late import WORD

        (b, low, own, i), [card], by = (
            variables(byte_of_fold=136, low_byte=64, padded_byte=72, any_word=self.cards * WORD.size),
            self.vars([self.F.card]),
            [],
        )
        terms, numbers = [t._replace(bound=without(t.bound, [card])) for t in terms], [
            t._replace(bound=t.bound[1:]).at({t.bound[0]: card}) for t in x.numbers
        ]
        with in_field(EXACT):
            [small] = self.by_rule(
                reached(
                    [*terms, 2**1087 * ONE], 0, 2**1088 - 1, [a.bound for a in (x.on_m, x.a, x.c0, x.c)], ranges, []
                )
            )
            D, rule = fields.digits("bytes", [card], small, 0, 8, b)
            spells, bound = self.by_rule(rule)
        first = define("low bytes", [card, own], term := (tie(own, low) * D(card, low)).sum(low))
        [padded] = self.by_rule(rules.withinBy(first, [card, own], [term], [bound], 0, 255))
        for number, small, terms in zip(
            x.region.carried.numbers,
            (padded, bound),
            (
                [256**k * first(card, 9 * WORD + k) for k in range(9)],
                [*(256**k * D(card, 9 * WORD + (64 + k)) for k in range(9)), -(2**71) * tie(WORD, WORD.top)],
            ),
        ):
            flat = define("words", [i], *map(tie(i, (card, WORD)).sum(card, WORD).inside, terms))
            made = self.commits(
                number,
                i,
                *self.by_rule(rules.withinFlat(flat, [(card, WORD)], terms, [small], -(2**71), 2**72 - 1), by=[flat]),
                flat(i),
            )
            fits = self.within(leaf := made.terms[0].leaves[0], rules.within(leaf, -(2**72), 2**72))
            made = self.holds(equal(leaf(made.free[0], (card, WORD)), *terms), [made, flat])
            with in_field(EXACT):
                by += self.by_rule(fields.lift(*made, [small, *fits]))
        with in_field(EXACT):
            by += self.by_rule(fields.lift(first.claim, [bound, padded]))
            [both] = self.holds(equal(spells.terms[0], *numbers, 2**1087 * ONE), by, expand=136)
            self.holds(x.said, wholes, [(spells, ONE.sum(card)), (both, -ONE.sum(card))])

    def folded_u(self, run, S):
        (card, _, _, place, _), i = S.vs, Var("i", run.U.size)
        value = (-S.U_is.terms[1]).clear_of([card, i]).at({place: (card, i)})
        filled = self.fills(run.U, dict(card=card, place=i), value)
        if self.F.engine.advice:  # Its sheet also holds the masks that hide it.
            self.holds(S.U.claim, self.makes(S.U, [place], -S.U_is.terms[1]) + filled)
        else:
            self.holds(S.U_is, [S.U, *filled])
        super().folded_u(run, S)
