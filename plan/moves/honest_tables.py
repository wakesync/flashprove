# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's tables, check sums and copies. The near matrix is the references. See spec/PROTOCOL.md, section 7."""

from functools import cache, cached_property

from plan.copies import Copy
from plan.moves import rules
from plan.moves.honest import Honest, fresh, placed
from plan.moves.indexed import fitsSigns
from plan.moves.plans import How
from plan.moves.rules import is_bit
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import LEVEL, ONE, Claim, Leaf, Var, aff, bit, coin, define, equal, product, tie, variables
from plan.moves.tables import own_variables, pairs_of, with_rows
from plan.moves.tensors import flat_index, leaves_of
from plan.tensors import Form, size


class HonestTables(Honest):
    @cached_property
    def sums_of(self):
        return {tick.Y: tick for tick in self.tick_of.values()}

    def version(self, leaf, ticking):
        own = super().version(leaf, ticking)
        if ticking and not any(isinstance(t, Copy) for t in leaf.reads):
            self.origins[own] = super().version(leaf, frozenset())
        return own

    def congruence(self, leaf, ticking):
        claim = super().congruence(leaf, ticking)
        if all(vs := [a.alone for a in claim.terms[0].fs[0].args]):
            self.twins[claim] = vs
        return claim

    # References and words

    def fill_words(self, words, args, *terms):
        leaf = self.words(words)
        return self.makes(leaf, vs := fresh(*leaf.shape), *placed(vs, args, *terms))

    @cache
    def widened(self, t):
        """Equations that unfold compared(t) to the reference."""
        T, by = self.reference(t), []
        if t.words and not t.coded:
            bits, (p, c, row, lane) = self.hashed_bits(t), self.axes(t).all
            by = [
                self.compared(t),
                *self.makes(bits, vs := fresh(*bits.shape), *placed(vs[2:3], [row], T(*vs[:2], row, vs[3]))),
            ]
        return [*by, *(self.in_columns(t, x) for x in (T, self.compared(t)) * self.one_sided(t))] * (
            self.compared(t) is not T
        )

    def lays(self, t):
        """Whether the plan makes this table's reference, since the witness has it in another layout."""
        N, twin = (self.natural(t, X) for X in (self.reference(t.handle), self.near(t.handle)))
        if N is (T := self.reference(t.handle)):
            return False
        (p, c, _, lane), v, r, vs = N.claim.free, self.axes(t.handle), Var("r", t.abreast * t.width), fresh(*T.shape)
        made, place = self.makes(T, vs, *placed(vs, [(p, v.j2), c, r, lane], N(p, c, (v.j2, r), lane))), (
            Var("its p", p.size),
            v.j2,
        )
        own, given = self.entry_claims(t.handle, T), self.entry_claims(self.relaid(t.handle, v.j2.size * t.abreast), N)
        for claim in N.claim, own.bits, *own.zeros:
            self.holds(claim, [*made, given.bits])
        alike = [
            self.holds(equal(f(place, c, k, v.slot, lane), g(place[0], c, k, (v.j2, v.slot), lane)), [f, g, *made])[0]
            for f, g in zip(own.forms, given.forms)
            for k in f.claim.free[2:3]
        ]
        for claim, known in zip(own.rules, given.rules):
            self.holds(
                claim,
                adding=[
                    (
                        *self.holds(Claim(x.at({v.p: place}) for x in claim.terms), [*alike, known]),
                        -tie(v.p, place).sum(*place),
                    )
                ],
            )
        T.natural, self.origins[twin], self.twins[same := rules.same(twin, N, N.claim.free)] = N, N, list(N.claim.free)
        return self.holds(twin.claim, [same, N, self.same(t.handle)])

    def is_reference(self, t, by):
        """The near matrix is made from its own table alone, since another may hold the masks that hide it."""
        near, vs = self.near(t), self.axes(t).all
        self.holds(near.claim, [*(made := self.makes(near, vs, self.reference(t)(*vs))), *by])
        return self.holds(self.same(t), made)

    def is_twin(self, t, by):
        near, T = self.near(t), self.reference(t)
        self.origins |= {near: T} | dict(zip(*(self.entry_claims(t, X).forms for X in (near, T))))
        self.twins[self.same(t)] = list(self.axes(t).all)
        self.holds(near.claim, [*by, (self.same(t), 1)])

    def is_true(self, t, to_T):
        if not all(self.lays(own) for own in self.F.tables if own.handle is t):
            return self.is_twin(t, to_T)
        old, new, same = (
            self.entry_claims(t, self.reference(t)),
            self.entry_claims(t, self.near(t)),
            (*self.is_reference(t, to_T), 1),
        )
        alike = [self.holds(rules.same(g, f, f.claim.free), [f, g, same])[0] for f, g in zip(old.forms, new.forms)]
        for known, claim in zip(*([x.bits, *x.zeros, *x.rules] for x in (old, new))):
            self.holds(claim, [same, *alike], [(known, -ONE)])

    def on_root_A(self, tick):
        super().on_root_A(tick)
        s, Y, (P, o, row, c, lane) = tick.state, tick.Y, tick.state.variables
        s.exact = self.makes(s.X, [P, row, c, lane], s.r(P, row, c, lane))
        for t, wide in s.wide.items():
            v, T, near = self.axes(t, True), self.in_columns(t, self.reference(t)), self.near(t)
            padded = with_rows(T, row.size)
            to_T = [
                *self.holds(
                    equal(wide(v.p, c, row, lane), padded(v.p, c, row, lane)),
                    [wide, *s.exact, s.r, *self.placing(t).squared, *self.widened(t), padded],
                ),
                padded,
            ]
            wide.bits = self.holds(is_bit(wide(v.p, c, row, lane)), [*to_T, is_bit(T(*v.all))])
            if self.one_sided(t):
                self.holds(s.near[t].claim, [*(made := self.makes(s.near[t], v.all, T(*v.all))), *to_T])
                bits = self.holds(is_bit(T(*v.all)), [T, is_bit(self.reference(t)(*self.axes(t).all))])
                [self.sizes[s.near[t]]], to_T = self.by_rule(rules.bitWithin(s.near[t], v.all), by=made + bits), [
                    *made,
                    T,
                ]
            v, T = self.axes(t), self.reference(t)
            if t.whole or t in self.sums_of:
                self.is_reference(t, to_T)
                self.holds(is_bit(near(*v.all)), [(self.same(t), 1), is_bit(T(*v.all))])
            else:
                self.is_true(t, to_T)
            if t.whole:
                self.copy_in_pieces(t)
            self.true_pieces(tick, t, to_T)
            [self.sizes[near]] = self.by_rule(rules.bitWithin(near, v.all))

        def dealt(by_side, whole, r):
            return equal(
                by_side(s.side, s.q, r, c, lane),
                *((tie(s.q, own) * whole(index, r, c, lane)).sum(i) for index, own, i in s.dealings),
            )

        s.all_Y = self.true_sums(tick)
        s.Y, fits = self.hashed(
            tick.matrix, "true sums", o, [row, c, lane], lambda x: s.all_Y(x, row, c, lane)
        ), rules.within(s.all_Y, 0, 2 ** len(tick.powers) - 1)
        self.by_rule(
            rules.withinFlat(
                s.Y,
                [s.Y.digits, [row], [c], [lane]],
                [s.all_Y(16 * s.Y.digits[0] + s.Y.digits[1], row, c, lane)],
                [fits],
                *fits[-2:],
            ),
            by=[s.Y],
        )
        s.of_references.append(s.Y)
        if tick.last:
            by = self.fill_words(Y.words, [c, o, (row, lane)], s.Y(o, row, c, lane))
            s.stated = self.holds(
                dealt(s.numbers, s.Y, row),
                [s.numbers, *by],
                [
                    (
                        self.in_ranges(o, s.counts),
                        -(tie(s.q, o.moved(LEVEL)) * s.Y(o.moved(LEVEL), row, c, lane)).sum(o.moved(LEVEL)),
                        {o: o.moved(LEVEL)},
                    )
                ],
            )
            find = self.truths[s.stated[0]]  # The reason also needs that the sums fit.
            self.truths[s.stated[0]] = lambda: find()._replace(
                needs=[*find().needs, rules.within(s.Y, 0, 2**Y.width - 1)]
            )
            return
        (bits, are_bits, spells), v, T = self.binary(s.Y, s.b.size), self.axes(Y), self.reference(Y)
        digits = define("true digits", [o, s.k, c, lane], *placed([s.k], [(row, s.b)], bits(s.b, o, row, c, lane)))
        card = (v.side, v.c) if v.c.size < c.size else (s.side, c)
        made = self.makes(
            T,
            vs := fresh(*T.shape),
            *(
                term
                for index, own, _ in s.dealings
                for term in placed(
                    vs,
                    self.entry(T, *card, own * v.j2.size + v.j2, v.row, lane).fs[0].args,
                    digits(index, (v.j2, v.row), card[c in card :], lane).at({} if c in card else {s.side: 0}),
                )
            ),
        )
        self.holds(is_bit(T(*v.all)), [*made, *self.holds(is_bit(digits(o, s.k, c, lane)), [digits, are_bits])])
        s.stated = self.holds(
            dealt(s.numbers, s.Y, row),
            [s.numbers, *self.holds(dealt(s.digits, digits, s.k), [s.digits, *made]), digits, spells],
        )

    def true_sums(self, tick):
        s, (P, _, *rows), K, o, parts, by = (
            tick.state,
            tick.state.variables,
            tick.state.whole_K,
            tick.state.every,
            [],
            [],
        )
        for t in tick.tables:
            p, padded = self.axes(t, True).p, with_rows(T := self.in_columns(t, self.reference(t)), rows[0].size)
            parts.append(u := define("rows first", [p, *rows], padded(p, rows[1], rows[0], rows[2])))
            self.holds(is_bit(u(p, *rows)), [u, padded, is_bit(T(*self.axes(t, True).all))])
            by += [u, padded, *self.widened(t)]
        U = define(
            "all bits",
            [P, *rows],
            *((tie(P, y.number) * u(y.vs, *rows)).sum(*y.vs) for u, y in zip(parts, map(self.placing, s.firsts))),
        )
        Y = define("true sums", [o, *rows], 0 * ONE, s.d(0, o), (self.signs(tick)(P) * U(P, *rows) * K(P, o)).sum(P))
        s.of_references = self.holds(
            equal(Y(o, *rows), s.offsets(o), (s.r(P, *rows) * K(P, o)).sum(P)), [Y, U, s.offsets, s.r, *by]
        )
        self.by_rule(rules.bitWithin(U, [P, *rows]), by=[U, *(is_bit(u.claim.terms[0]) for u in parts)])
        return self.fits_by_signs(tick, Y, U)

    def on_signs(self, index):
        """They come from the lowest bits of a table of the witness, of which nothing is promised."""
        (card, col), bit = variables(card=self.cards, col=index.grain), Var("its bit", 1)
        table, own, b = (Leaf(name, (*more, card.size, col.size)) for name, *more in (["signs"], ["own signs"], ["bits", 1]))
        self.hows |= {own: lambda: How(("witness", table)), b: lambda: How(("binary", own, own.tops, 1), [own])}
        self.sign_bits, entry = table, self.array(index.signs, card=card, col=col)
        laid = self.fills(index.signs, dict(card=card, col=col), ONE, -2 * b(bit, card, col))
        self.holds(equal(entry * entry, ONE), [*laid, *self.by_rule(rules.binaryBits(b, own, bit, [card, col]))])
        super().on_signs(index)

    def fits_by_signs(self, tick, Y, U):
        s, half, (o, *rows), full = tick.state, tick.powers[-1], Y.claim.free, self.matrices[tick.wide].signs
        (K, slots, side, i), X = s.whole_K.fixed, Var("slot", len(tick.K) * tick.wide.slots)
        bits = define("bits in slots", [X, *rows], (tie(X, slots * side + i) * U((side, i), *rows)).sum(side, i))
        v, y = define("signs of bits", [X, *rows], 2 * full(X) * bits(X, *rows), -full(X)), define(
            "centred sums", [o, *rows], Y(o, *rows), -half * ONE
        )
        rule = fitsSigns(v, K, y, X, o, rows, K.shape[0], K.bound // 2)
        self.holds(
            rule.needs[0], [v, *full.squared, *self.holds(is_bit(bits(X, *rows)), [bits, is_bit(U.claim.terms[0])])]
        )
        self.holds(rule.needs[1], [y, Y, s.d, v, bits, self.signs(tick), s.whole_K])
        self.by_rule(
            rules.withinBy(Y, [o, *rows], [y(o, *rows), half * ONE], self.by_rule(rule), 0, 2 * half - 1), by=[y]
        )
        return Y

    # Readings

    def on_subsets_of_planes(self, tick):
        super().on_subsets_of_planes(tick)
        s = tick.state
        self.holds(
            s.diagonal,
            [
                s.totals,
                s.grams,
                *s.G.values(),
                *s.T.values(),
                *(claim for wide in s.kinds.values() for claim in wide.bits),
            ],
        )

    def fold_near_matrix(self, tick, ks):
        (fold, same), s = super().fold_near_matrix(tick, ks), tick.state
        s.folds = self.fill_numbers(tick)
        s.to_r = [
            *self.holds(
                same,
                [
                    s.u,
                    *s.us.values(),
                    *s.folds,
                    fold,
                    *s.exact,
                    s.r,
                    *(x for t in tick.tables for x in self.widened(t)),
                ],
            ),
            fold,
            *s.exact,
        ]
        return fold, same

    def fill_numbers(self, tick):
        s, (P, _, row, c, lane), terms = tick.state, tick.state.variables, []
        for t, x, r in ((t, self.placing(t), Var("r", t.R)) for t in tick.tables):
            terms.append(
                (
                    tie(P, x.number) * s.weights.at({row: r}) * self.in_columns(t, self.reference(t))(x.vs, c, r, lane)
                ).sum(*x.vs, r, c, lane)
            )
        true, (card, i), (side, block) = (
            define("true u", [P], *terms),
            self.in_block(),
            variables(side=tick.sides, block=tick.numbers // self.p.block),
        )
        [filled] = self.fills(tick.u, dict(side=side, place=(block, i), card=card), true(vs := (side, block, card, i)))
        return [*self.holds(equal(s.U(P), true(P)), [s.U], [(filled, -tie(P, vs).sum(*vs))]), true]

    def sums_of_u(self, s, claim, by):
        s.to_sums = [*by, *s.to_r, *s.of_references]
        self.holds(claim, [*s.to_sums, *s.stated])

    # Samples

    def sends_samples(self, told, true):
        """Returns the claim that they are the true ones."""
        (message, first), pads, vs, k = told.sent, told.pads, told.claim.free, told.pads.claim.free[0]
        self.holds(
            pads.claim,
            [
                self.in_pool(
                    told.masks,
                    self.random(pads, tape=lambda u: [self.stream(told.masks.buffer)(0, told.masks.offset + u)]),
                )
            ],
        )
        flat = define("true samples", [k], *placed([k], [vs], true))
        said = [(self.entry_is(message(first + n), pads(n), flat(n)), -tie(k, n)) for n in range(k.size)]
        sent = equal(message(first + k), pads(k), flat(k))
        self.holds(sent, adding=[*said, *((self.in_ranges(k, [1] * k.size), -t) for t in sent.terms)])
        return self.holds(equal(told(*vs), true), [told, flat], [(sent, -ONE, {k: vs})])[0]

    def true_samples(self, tick):
        s, x, row, b = tick.state, tick.state.held, tick.state.variables[2], Var("its bit", 2)
        x.lines = [
            define("line", [x.n, b], tie(b, 0), -tie(b, 0) * x.at(a), tie(b, 1) * x.at(a)) for a in range(len(x.bits))
        ]
        x.true = define(
            "held sums of corners",
            [x.n, x.i, *x.bits],
            *x.on(lambda at: (s.corners(x.i, row) * s.all_Y(at, row, *x.index)).sum(row)),
        )
        at_first = define(
            "true samples",
            [x.n, x.i],
            (product(line(x.n, v) for line, v in zip(x.lines, x.bits)) * x.true(x.n, x.i, *x.bits)).sum(*x.bits),
        )
        x.begin = [self.sends_samples(x.first, at_first(x.n, x.i)), at_first]

    def samples_hold(self, s, sums):
        """Each round moves a sample from its own point to the round's coin."""
        x, eq, adding = s.held, eq_leaf(s.corner_coins, 4), []
        W = define("held sums of the fold", [x.n, *x.bits], (eq(x.i) * x.true(x.n, x.i, *x.bits)).sum(x.i))
        before, by = (eq(x.i) * x.first(x.n, x.i)).sum(x.i), [*x.begin, W]
        for a, (k, told, line, b) in enumerate(zip(x.ks, x.told, x.lines, x.bits)):
            others = [
                bit(r, 0, v) if n < a else y(x.n, v) for n, (r, y, v) in enumerate(zip(x.ks, x.lines, x.bits)) if n != a
            ]
            G = define(
                "held sums of a round",
                [x.n, b],
                (product(others) * W(x.n, *x.bits)).sum(*(v for v in x.bits if v is not b)),
            )
            slope, old, new = define("true slope", [x.n], G(x.n, 1), -G(x.n, 0)), *(
                (w * G(x.n, b)).sum(b) for w in (line(x.n, b), bit(k, 0, b))
            )
            adding += self.holds(equal(old, before), [G, *by]) + self.holds(
                equal(new, old, coin(k) * told(x.n), -x.at(a) * told(x.n)),
                [line, self.sends_samples(told, slope(x.n)), slope],
                (),
                2,
            )
            before, by = new, [G]
        adding += self.holds(Claim([*x.on(sums), -before]), [G, W, x.true, *s.to_sums, s.lam, s.eq_card, s.eq_lane])
        self.holds(x.claim, adding=[(claim, -ONE) for claim in adding])

    # Copies

    def at_draws(self, copy, leaf, vs, value):
        """Terms on vs, of which the first two are a place of the copy and a card. value(table, place, card) gives (indices, term)."""
        terms, v = [], self.axes(copy.draws[0].table)
        for draw in copy.draws:
            d, p = Var("draw", draw.places.size), Var("source", self.pick(draw.table).shape[1])
            rest, term = value(draw.table, p, v.c)
            args = self.entry(leaf, v.side, v.c, draw.first + d, *[0] * (len(leaf.shape) - 2)).fs[0].args[:2]
            terms += placed(vs, [*args, *rest], (self.pick(draw.table)((v.side, d), p) * term).sum(p))
        return terms

    @cache
    def gathered_copy(self, copy):
        def value(t, p, c):
            _, theirs, own = self.common_rows(copy) if copy.source else (0, *[Var("r", min(t.R, copy.R))] * 2)
            return (own, lane := Var("lane", 32)), self.reference(t)(p, c, theirs, lane)

        C = define(copy.name, vs := fresh(*self.near(copy).shape), *self.at_draws(copy, self.near(copy), vs, value))
        C.twice = [self.one_hot(self.pick(draw.table))[0] for draw in copy.draws]
        self.holds(
            is_bit(C(*own_variables(C))),
            [C, *C.twice, *(is_bit(self.reference(d.table)(*self.axes(d.table).all)) for d in copy.draws)],
        )
        return C

    def is_gathered(self, copy):
        return [rules.same(self.near(copy), C := self.gathered_copy(copy), own_variables(C)), C]

    def copy_in_pieces(self, t):
        copy, v, w, T, C = t.whole, self.axes(t), self.axes(t.whole), self.reference(t), self.gathered_copy(t.whole)
        made = self.makes(
            T, vs := fresh(*T.shape), *placed(vs, [(w.p, v.j2), v.c, v.row, v.lane], C(w.p, v.c, (v.j2, v.row), v.lane))
        )
        t.unfolding = [*made, C]
        t.to_draws = t.unfolding + [x for d in copy.draws for x in [self.pick(d.table)] * self.one_sided(d.table)]
        self.holds(is_bit(T(*v.all)), [*made, is_bit(C(*own_variables(C)))])
        self.holds(self.is_gathered(copy)[0], [*[self.near(copy)] * (copy is not t), (self.same(t), 1), *made])
        self.keeps_rules(copy, C)

    def keeps_rules(self, copy, C, live=()):
        own, theirs = self.entry_claims(copy, self.near(copy)), {
            d.table: self.entry_claims(d.table, self.reference(d.table)) for d in copy.draws
        }
        for claim in own.zeros:
            self.holds(claim, [*self.is_gathered(copy), *(zero for x in theirs.values() for zero in x.zeros)])
        alike, n = [], len(pairs_of(copy.draws[0].table))
        for side, f in enumerate(own.forms):
            (p, c, rule, slot, lane), r = f.claim.free, Var("its rule", max(n, 1))
            terms = (
                self.at_draws(copy, f, [p, c, rule], lambda u, *at: ([r], theirs[u].forms[side](*at, r, slot, lane)))
                if n
                else []
            )
            more = [
                pair[side][None] * tie(rule, k)
                for k, pair in enumerate(pairs_of(copy))
                if k >= n and None in pair[side]
            ]
            by = [
                f,
                *(x for x in (f.coefs, f.c0) if x.claim),
                *self.is_gathered(copy),
                *(x.forms[side] for x in theirs.values() if n),
            ]
            constant = (tie(rule, r) * self.stack(copy.draws[0].table, side)[1](r)).sum(r) if n else 0 * ONE
            alike += self.holds(equal(f.claim.terms[0], *terms, *more), by, [(self.all_draws(copy, f, p, c), constant)])
        for claim in own.rules:
            self.holds(claim, [*alike, *live, *C.twice, *(rule for x in theirs.values() for rule in x.rules)])
        return own

    def all_draws(self, copy, leaf, p, c):
        """Each place of the copy has one source."""
        side, q = variables(its_side=p.size // copy.places, q=copy.places)
        cover = self.in_ranges(q, [draw.places.size for draw in copy.draws])
        return self.holds(
            Claim([-ONE, *self.at_draws(copy, leaf, [p, c], lambda *_: ([], ONE))]),
            [self.one_hot(self.pick(draw.table))[1] for draw in copy.draws],
            [(cover, tie(p, (side, q)).sum(side, q))],
        )[0]

    def copy_claim(self, x, claim, *by):
        """A rule that ties the copy to u."""

        def equations():
            tables, pieces = [draw.table for draw in x.copy.draws], x.copy.pieces
            own = pieces.unfolding if pieces.words else []
            return [
                *by,
                *self.is_gathered(x.copy),
                *map(self.within_sides, tables),
                x.u,
                x.on_row,
                *x.state.us.values(),
                *x.state.folds,
                *own,
                *self.trimmed(tables[0]),
                *(self.in_columns(t, self.reference(t)) for t in tables if self.one_sided(t)),
            ]

        self.holds(claim, equations)

    @cache
    def trimmed(self, t):
        """Its unused rows are 0."""
        T, (p, c, row, lane), r = self.reference(t), self.axes(t).all, Var("r", t.slots * t.width)
        return [
            (
                *self.holds(
                    equal(T(p, c, row, lane), (tie(row, r) * T(p, c, r, lane)).sum(r)),
                    [zero],
                    [(self.in_ranges(row, [r.size, t.R - r.size]), -T(p, c, row, lane))],
                ),
                0,
                lambda values: values[row].most > r.top,
            )
            for zero in self.entry_claims(t, T).zeros * (not t.words)
        ]

    def last_copy(self, x, words, squares):
        C, (p, c, row, lane) = self.gathered_copy(x.copy), own_variables(self.near(x.copy))
        made = self.fill_words(words, [c, p, (row, lane)], C(p, c, row, lane))
        self.holds(self.is_gathered(x.copy)[0], [self.near(x.copy), *made])
        self.holds(squares, self.holds(is_bit(made[0].terms[0]), [*made, is_bit(C(p, c, row, lane))]))
        self.copy_claim(x, x.folds)

    # A function's rules on copies

    def gathering(self, copy):
        """A copy's tensors are its source's at the drawn places, so its rules hold."""
        by, t, done = super().gathering(copy), copy.source, {}
        from_planes = [
            self.leaf(a)
            for a, place in self.book(t)[1]
            if isinstance(copy.leaf(a, place), Form) and not isinstance(a, Form)
        ]

        def at_draws(a, place):
            return [
                self.term(term, self.naming(copy.axes_of(a.axes, place))) for term in copy.through_link(a, place).terms
            ]

        def below(terms):
            return [
                done[x] if x in done else gathered(t.form(x.coefs, x.c0), t.place, x)
                for x in leaves_of(terms)
                if copy in x.reads
            ] + from_planes

        def gathered(leaf, place, own):
            more = self.is_gathered(copy.handle) if isinstance(leaf, Form) else below(own.definition.terms)
            [done[own]] = self.holds(
                equal(self.bare(own), *at_draws(leaf, place)), [self.leaf(own), self.leaf(leaf), *more, *by]
            )
            return done[own]

        for (leaf, place), own in copy.leaves.items():
            if t in leaf.reads:
                gathered(leaf, place, own)
        names = self.naming(copy.link.axes)
        pick = self.factor(copy.link, list(names.values())).sum(*self.vars(copy.link.target))
        for a, mine in zip(*(map(self.where_it_holds, x.rules) for x in (t, copy))):
            self.holds(Claim(self.tensor(mine)), [*below(mine.terms), *by], [(Claim(self.tensor(a)), -pick)])
        for (a, _), (mine, _) in zip(t.wholes, copy.wholes):
            self.picked_size(copy, a, mine, [done[mine], *by, *self.absorbs(a)])
        return by

    def honest_size(self, a):
        [bits] = {bits for x, bits in [*self.F.joined, *(w for t in self.F.tables for w in t.wholes)] if x is a}
        self.promised[rules.within(self.leaf(a, False), -(2**bits), 2**bits)] = None
        return self.sizes.setdefault(self.leaf(a), rules.within(self.leaf(a), -(2**bits), 2**bits))

    def within_picks(self, C, M, a, d, p, *more):
        return self.by_rule(
            self.is_hot(rules.withinAt(C, M, a, d, p, Var("q", p.size), *more), M)
            if M.claim
            else rules.withinPick(C, M, a, d, p, *more)
        )

    def picked_size(self, copy, a, mine, by):
        t, M, small = copy.source, self.drawn(copy.handle), self.honest_size(a)
        (side, c), (d, p) = self.halves(self.reference(t.handle)), variables(its_draw=M.shape[0], its_place=M.shape[1])
        names, own = (self.naming(x.axes, {t.card: (side, c)}) for x in (a, mine))
        rest = [c, *self.vars(axis for axis in a.axes if axis not in (t.card, *t.place))]
        entry, places = self.leaf(a)(*map(names.get, a.axes)), [side, *self.vars(t.place)]
        flat = define("by place", [p, *rest], *placed([p], [places], entry))
        self.by_rule(rules.withinFlat(flat, [places, *([v] for v in rest)], [entry], [small], *small[-2:]), by=[flat])
        picked = define("picked", [d, *rest], (M(d, p) * flat(p, *rest)).sum(p))
        bounds = self.within_picks(picked, M, flat, d, p, rest, *small[-2:])
        at = aff(side) * size(copy.place) + flat_index(copy.place, map(own.get, copy.place))
        groups = [[side, c], *(list(self.vars([axis])) for axis in mine.axes[1:])]
        [self.sizes[self.leaf(mine)]] = self.by_rule(
            rules.withinFlat(self.leaf(mine), groups, [picked(at, *rest)], bounds, *small[-2:]), by=[picked, flat, *by]
        )
