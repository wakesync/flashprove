# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables that share their places (spec/MIXED.md, section 2). S on (bit, side) says which of them are there."""

from functools import cache, cached_property
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.longs import ONE_IN_LIMBS
from plan.moves.lots import wrapping
from plan.moves.rules import is_bit
from plan.moves.syntax import ONE, Claim, Term, Var, aff, constants, define, equal, tie, variables, volume
from plan.moves.tables import own_variables, with_rows
from plan.moves.tensors import LIMB
from plan.program import LIMBS, PRIME
from plan.tenants import UNIT, House

ON_LIMBS = [(UNIT << 64 * limb) % PRIME for limb in range(LIMBS)]


def is_tenant(t):
    return hasattr(t, "house")


class Tenants:
    def __init__(self, *args):
        super().__init__(*args)
        self.tick_of |= {x: tick for t, tick in self.tick_of.items() if isinstance(t, House) for x in t.tenants}

    @cached_property
    def tenancy(self):
        """Its .facts say that just one side of a bit is there."""
        limbs = self.leaf(w := self.F.engine.bits)
        (i, *rest, _), side = limbs.claim.free, Var("side of a bit", 2)
        *zeros, either = self.from_format(
            w,
            [
                *(equal(limbs(i, *rest, n)) for n in (0, 2, 3)),
                equal(limbs(i, *rest, 1) * limbs(i, *rest, 1), ONE_IN_LIMBS * limbs(i, *rest, 1)),
            ],
        )
        b = define("bits of tenants", [i], (constants(*ON_LIMBS)(LIMB) * limbs(i, 0, LIMB)).sum(LIMB))
        S = define("tenants", [i, side], tie(side, 0) * b(i), tie(side, 1), -tie(side, 1) * b(i))
        S.b, S.plain = b, self.show(equal(b(i), ON_LIMBS[1] * limbs(i, 0, 1)), [b, constants(*ON_LIMBS), *zeros])
        bits = self.show(is_bit(b(i)), [S.plain, either])
        S.facts = [self.show(claim, [S, bits]) for claim in (is_bit(S(i, side)), equal(S(i, 0) * S(i, 1)))]
        S.cover = self.show(equal(ONE, S(i, 0), S(i, 1)), [S])
        return S

    def there(self, x, live=True):
        return self.tenancy(x.tenancy.bit, x.tenancy.side if live else 1 - x.tenancy.side)

    @cache
    def idle_planes(self, idle):
        leaf, i = constants(*idle), Var("i", len(idle))
        self.infer(
            rules.withinCases(leaf, [i], i, [(n, ONE) for n, bit in enumerate(idle) if bit], [], 0, 1), by=[leaf]
        )
        return leaf, *self.infer(rules.withinBits(leaf, [i]))

    @cache
    def idle_rows(self, x, n):
        (planes, bits), v, row = self.idle_planes(x.tenancy.idle), self.axes(x), Var("row", n)
        leaf = define("idle rows", [row], (tie(row, (v.slot, v.plane)) * planes(v.plane)).sum(v.slot, v.plane))
        leaf.bits = self.show(is_bit(leaf(row)), [leaf, bits])
        leaf.count = self.show(equal(leaf(row).sum(row), x.slots * sum(x.tenancy.idle) * ONE), [leaf, planes])
        return leaf

    @cache
    def lodging(self, x):
        """The digits .vs of a tenant's place, with its .page, .a and .place in the house."""
        t, side = x.house, self.axes(x).side
        assert not (self.one_sided(t) or self.tick_of[t].last)
        j1, outer, i, j2 = variables(its_j1=x.shape[0], outer=t.outer, inner=x.shape[1] // t.outer, its_j2=x.shape[2])
        page, a = x.page + aff((j1, j2)), t.shape[1] // t.outer * outer + i
        return SimpleNamespace(
            vs=(side, j1, outer, i, j2),
            chunk=(j1, j2),
            along=(outer, i),
            page=page,
            a=a,
            place=t.places * side + t.shape[1] * page + a,
        )

    def virtual(self, x, X, n, name):
        e, (p, c, _, lane), row = self.lodging(x), self.axes(x).all, Var("row", n)
        return define(
            name,
            [p, c, row, lane],
            (tie(p, e.vs) * self.there(x) * X(e.place, c, row, lane)).sum(*e.vs),
            self.there(x, False) * self.idle_rows(x, n)(row),
        )

    def virtual_bits(self, x, T, n, bits):
        (p, c, _, lane), e = own_variables(T), self.lodging(x)
        return self.show_by_parts(
            is_bit(T(p, c, Var("row", n), lane)),
            {p: e.vs},
            by=[T, bits, self.idle_rows(x, T.shape[2]).bits, *self.tenancy.facts],
        )

    def housed(self, t, vs):
        """The terms that lay the tenants' references."""
        p, c, row, lane = vs
        return [
            (tie(p, e.place) * tie(row, r) * self.there(x) * self.reference(x)(e.vs, c, r, lane)).sum(*e.vs, r)
            for x in t.tenants
            for e, r in [(self.lodging(x), Var("r", x.R))]
        ]

    def bits_of_tenants(self, t):
        return [*self.tenancy.facts, *(is_bit(self.reference(x)(*self.axes(x).all)) for x in t.tenants)]

    def reference(self, t):
        if t not in self.references and isinstance(t, House) and not t.real:
            T = self.references[t] = define(t.name, vs := self.axes(t).all, *self.housed(t, vs))
            self.show(is_bit(T(*vs)), [T, *self.bits_of_tenants(t)])
        elif t not in self.references and is_tenant(t) and t.house.real:
            T = self.references[t] = self.virtual(t, X := self.reference(t.house), t.R, t.name)
            self.virtual_bits(t, T, t.R, is_bit(X(*own_variables(X))))
        return super().reference(t)

    # A tick

    def lay_pieces(self, tick, t):
        super().lay_pieces(tick, t)
        s = tick.state
        for x in getattr(t, "tenants", ()):
            wide = s.kinds[x] = self.virtual(x, s.wide[t], tick.rows, f"near {x.name}")
            near = self.nears[x] = s.near[x] = with_rows(wide, x.R)
            for *claim, by, card in self.early.pop(x, ()):
                self.claim(x, *claim, [*by, self.same(x)], card)
            if t.real and not t.whole:
                self.show(
                    self.same(x),
                    [
                        self.reference(x),
                        near,
                        wide,
                        self.same(t),
                        self.near(t),
                        self.idle_rows(x, x.R),
                        self.idle_rows(x, tick.rows),
                    ],
                )

    def has_bits(self, tick, t):
        """Also states the tenants' G and totals on the house."""
        super().has_bits(tick, t)
        s, (*_, row, c, lane) = tick.state, tick.state.variables
        for x in getattr(t, "tenants", ()):
            wide, e, idle, n = s.kinds[x], self.lodging(x), self.idle_rows(x, tick.rows), 32 * self.cards * x.places
            s.bits[x] = self.virtual_bits(x, wide, t.R, s.bits[t])
            self.show(is_bit(self.near(x)(*self.axes(x).all)), [self.near(x), s.bits[x]])
            for leaf, rows in (s.G[x], (row, s.col)), (s.T[x], (row,)):
                own = rules.product([self.there(x), *(s.wide[t](e.place, c, r, lane) for r in rows)]).sum(
                    *e.vs, c, lane
                )
                s.opened[leaf] = self.show(
                    equal(leaf(*rows), own, n * rules.product([self.there(x, False), *map(idle, rows)])),
                    [leaf, wide, *self.tenancy.facts],
                )

    def on_blank(self, t, coin):
        s, vs = self.tick_of[t].state, self.axes(t).all
        traces = [s.G[x](r, r).sum(r) for x in (t, *t.tenants) for r in [Var("r", x.G.axes["row"])]]
        self.join(
            claim := equal(
                *traces,
                *(
                    -32 * self.cards * x.places * x.slots * sum(x.tenancy.idle) * self.there(x, False)
                    for x in t.tenants
                ),
            ),
            self.array(coin),
        )
        counts = [
            self.show(
                equal((idle(r) * idle(r)).sum(r), x.slots * sum(x.tenancy.idle) * ONE), [idle.bits, idle, idle.reads[0]]
            )
            for x in t.tenants
            for idle, r in [(self.idle_rows(x, self.tick_of[t].rows), Var("r", x.G.axes["row"]))]
        ]
        (p, c, row, lane), by = vs, [s.G[t], *(s.opened[s.G[x]] for x in t.tenants), *counts, s.bits[t]]
        taken = define(
            "taken",
            [p, row],
            *(
                (tie(p, e.place) * tie(row, r) * self.there(x)).sum(*e.vs, r)
                for x in t.tenants
                for e, r in [(self.lodging(x), Var("r", x.G.axes["row"]))]
            ),
        )
        B = define("blank", vs, s.wide[t](*vs), -taken(p, row) * s.wide[t](*vs))
        self.infer(
            rules.bitWithin(B, vs), by=[B, s.bits[t], self.show(is_bit(taken(p, row)), [taken, *self.tenancy.facts])]
        )
        self.infer(rules.tallyWithin(B, B.tops, 1, volume(vs)))
        [zero] = self.infer(rule := rules.zeroBySum(B, vs, volume(vs)), by=[B, taken, *by], adding=[(claim, -ONE)])
        self.show(self.only_tenants(t), [B, taken], [(zero, -ONE)])
        self.is_blank(t, B, taken, rule.needs[0])

    def is_blank(self, *known):
        pass

    @cache
    def only_tenants(self, t):
        (p, c, row, lane), X = self.axes(t).all, self.tick_of[t].state.wide[t]
        return equal(
            X(p, c, row, lane),
            *(
                (tie(p, e.place) * tie(row, r) * self.there(x) * X(e.place, c, r, lane)).sum(*e.vs, r)
                for x in t.tenants
                for e, r in [(self.lodging(x), Var("r", x.G.axes["row"]))]
            ),
        )

    @cache
    def past(self, x):
        """That the rows up to the end of G are 0."""
        (p, c, _, lane), used = self.axes(x).all, x.slots * x.width
        return [
            equal(self.tick_of[x].state.kinds[x](p, c, used + Var("unused", n), lane))
            for n in [x.G.axes["row"] - used]
            if n
        ]

    def on_unused_rows(self, t, coins):
        if not is_tenant(t):
            return super().on_unused_rows(t, coins)
        s, [past], near = self.tick_of[t].state, self.past(t), self.near(t)
        at, u = past.terms[0].fs[0].args[2], Var("unused", coins.size)
        self.join(total := equal(s.G[t](at, at)), self.array(coins, row=u))
        self.holds(total, [s.G[t], past])
        rows = define("unused rows", [*own_variables(near)[:2], u, own_variables(near)[3]], *past.terms)
        self.show(past, [rows], [(self.are_zero(s, t, rows, total), -ONE)])
        for zero in self.entry_claims(t, near).zeros:
            self.show(zero, [near, past])

    # Row values

    def readings_of(self, x):
        return [
            (n, self.readings[id(taken)])
            for n, taken in enumerate((*x.claims.values(), *x.dense_claims), x.claimed[1] + 1)
        ]

    def values_of_tenants(self, t, vs):
        (card, claim, page, _, row), s = vs, self.tick_of[t].state
        for x in getattr(t, "tenants", ()):
            v, e = self.axes(x), self.lodging(x)
            x.V = define(
                "weights of claims", [claim, v.a, v.lane], *(tie(claim, i) * z.weights for i, z in self.readings_of(x))
            )
            yield (
                tie(card, (v.side, v.c))
                * tie(page, e.page)
                * x.V(claim, e.along, v.lane)
                * s.kinds[x](e.vs, v.c, row, v.lane)
            ).sum(*e.vs, v.c, v.lane)

    def claims_of_tenants(self, t, all_z, V):
        thetas, terms, alike, others = [], [], [], [x.V for x in getattr(t, "tenants", ())]
        for x in getattr(t, "tenants", ()):
            (card, claim, page, *_, row), e, r = all_z.move[2], self.lodging(x), Var("r", x.R)
            for n, z in self.readings_of(x):
                theta, term = self.gathered(z, z.claim.free)
                alike.append(
                    self.show(
                        equal(z(card, *e.chunk, r), all_z(card, n, e.page, 0, r)), [z, all_z, V, *others, self.near(x)]
                    )
                )
                thetas.append(
                    (tie(claim, n) * tie(page, e.page) * tie(row, r) * theta(card, *e.chunk, r)).sum(*e.chunk, r)
                )
                terms.append(term)
        return thetas, terms, alike, others

    # Step 6

    def own_lanes(self, tick, lanes):
        """The idle entries' terms leave here."""
        (products, by), s = super().own_lanes(tick, lanes), tick.state
        s.idle, row = [], s.variables[2]
        for t, x in ((t, x) for t in tick.tables for x in getattr(t, "tenants", ())):
            v, e, z, n = self.axes(x), self.lodging(x), s.on_z[t], 32 * self.cards * x.places
            x.k, x.at = self.on_kinds(tick, x)[:2], 3 * len(s.on_z) + len(products)
            x.v = define("v", [v.a, v.lane], (z.part.eq(z.claim) * x.V(z.claim, v.a, v.lane)).sum(z.claim))
            f, idle, x.omega = (
                s.f[t](e.place, v.c, lanes),
                define("f of idle rows", [], (s.lam(row) * self.idle_rows(x, row.size)(row)).sum(row)),
                z.omega.at({self.axes(t).j1: e.page}),
            )
            products += [
                ([self.there(x) * x.k[0]], [f] * 2, e.vs),
                ([self.there(x) * x.k[1]], [f], e.vs),
                ([z.on_card, self.there(x) * x.omega, x.v(e.along, lanes)], [f], e.vs),
            ]
            away = self.there(x, False) * idle()
            s.idle += [
                n * away * x.k[0] * idle(),
                n * away * x.k[1],
                (away * z.on_card * x.omega * x.v(v.a, v.lane)).sum(v.side, v.c, *e.chunk, v.a, v.lane),
            ]
            by += x.v, idle, s.kinds[x]
        return products, by

    def tenants_on_u(self, t, parts, is_u, over_lanes):
        s, v, a = self.tick_of[t].state, self.axes(t), Var("any a", t.blocks * self.p.block)
        for x in getattr(t, "tenants", ()):
            (digits, word), e, z, (square, total, part) = (
                self.word_of_u(t),
                self.lodging(x),
                s.on_z[t],
                parts[x.at : x.at + 3],
            )
            on_a = define(
                "weights on a",
                [own := self.axes(x).a],
                *(z.part.eq(z.claim).at({z.claim: n}) * over_lanes(y) for n, y in self.readings_of(x)),
            )
            pages, omega = (define("on pages", [v.j1], (tie(v.j1, e.page) * w).sum(*e.chunk)) for w in (ONE, x.omega))
            mask, wa = (define("on a", [a], (tie(a, e.a) * w).sum(*e.along)) for w in (ONE, on_a(e.along)))
            weights = [(y.coefs[0] * k * pages(v.j1), mask, n) for y, k, n in zip((square, total), x.k, (2, 1))] + [
                (part.coefs[0] * part.at_point(z.on_card) * omega(v.j1), wa, 1)
            ]
            for y, (w, along, n) in zip((square, total, part), weights):
                old = self.trade(
                    y.terms,
                    [
                        rules.product([self.there(x), w, along(a), *[s.U(self.number_of(t, a))] * n]).sum(
                            v.side, v.j1, v.j2, a
                        )
                    ],
                    by=[is_u, s.us[t], pages, omega, mask, wa, on_a, x.v, x.V],
                )
                self.trade(
                    old,
                    [rules.product([self.there(x), w, along(digits), *[word] * n]).sum(v.side, v.j1, v.j2, *digits)],
                    by=[s.words[t]],
                )

    def on_owed(self, summand, owed, first):
        S, (i, side) = self.tenancy, variables(owed_bit=summand.sizes["bit"], owed_side=2)
        old, body = [t for t in self.held(S) if all(x is S or x.shown or x.veiled for x in t.leaves)], []
        for t in old:
            [f] = (f for f in t.fs if f.leaf is S)
            body.append(
                Term(
                    t.coef,
                    t.bound,
                    (*(g for g in t.fs if g is not f), *(tie(i, f.args[0].c - first) * tie(side, f.args[1])).fs),
                )
            )
        y = define("owed", [i, side], *body)
        part = self.summand(summand, dict(bit=i, side=side), [y(i, side)], [S(first + i, side)], old=old, by=[y])
        yield summand
        self.unfold(part.terms[:1], S)

    def on_tenants(self, c, weights):
        w, b = self.F.engine.bits, self.tenancy.b
        on_bits, term = self.gathered(b, b.claim.free)
        self.claim_weights(w, on_bits(*b.claim.free), ONE, [term], [b], constants(*ON_LIMBS)(LIMB))

    # Step 7

    def on_toss(self, toss):
        super().on_toss(toss)
        for t, x in ((t, x) for t in toss.tick.tables if not t.words for x in getattr(t, "tenants", ())):
            self.lot_of(toss, x)

    @cache
    def own_draws(self, x):
        """The house's draws that fall on the tenant's places."""
        M, own, e = self.picks[x.house], self.picks[x], self.lodging(x)
        (g, A), n = (own.lot.g, own.lot.A), own.shape[0] // volume(e.vs[:1] + e.chunk) // own.lot.j
        side, page, k, i, c, j = variables(
            drawn_side=e.vs[0].size,
            page=M.lot.J1,
            again=M.lot.j,
            group=-(-M.lot.A // g),
            chunk=volume(e.chunk),
            own_group=n,
        )
        claim = equal(
            M((side, page, k, i), e.place), (tie(page, x.page + c) * tie(i, j) * own((side, c, k, j), e.vs)).sum(c, j)
        )
        by = [self.by_bytes(M)[0], self.by_bytes(own)[0]]
        if A == M.lot.A:
            return self.show(claim, by)
        return self.show_by_parts(
            claim,
            {e.along[1]: variables(its_group=n, offset_in_group=g)},
            by=[*by, wrapping(M.lot.A, g), wrapping(A, g)],
        )

    def agreement(self, x, draw, C, by):
        if isinstance(copy := x.copy, House):
            self.is_copy_of_house(copy, draw.table, C)
        if not is_tenant(copy):
            super().agreement(x, draw, C, by)

    def agreement_by_fingerprint(self, x):
        if not isinstance(x.copy, House):
            return super().agreement_by_fingerprint(x)
        for y in (self.start_copy(y, None) for y in x.copy.tenants):
            super().agreement_by_fingerprint(y)
        self.agreement(x, x.copy.draws[0], C := self.as_source(x.copy), [C])

    def is_copy_of_house(self, copy, t, C):
        s, (_, c, row, lane), adding = self.tick_of[copy].state, self.axes(copy).all, []
        for y, x in zip(copy.tenants, t.tenants):
            e, wide, r, (p, *_) = self.lodging(y), s.kinds[y], Var("r", x.R), self.axes(x).all
            entry, own = wide(e.vs, c, row, lane), self.as_source(y)
            cover = [(self.in_ranges(row, [r.size, row.size - r.size]), -entry)] if r.size < row.size else []
            short = self.show(
                equal(entry, (tie(row, r) * own(e.vs[:-1], c, r, lane)).sum(r)),
                [own, self.near(y), *self.past(y)],
                cover,
            )
            back = self.show(
                equal(self.there(y) * s.wide[copy](e.place, c, row, lane), self.there(y) * entry),
                [wide, *self.tenancy.facts],
            )
            picked = tie(row, r) * self.there(y) * self.picks[x](e.vs[:-1], p) * self.reference(x)(p, c, r, lane)
            claim = self.show(equal(back.terms[0], picked.sum(p, r)), [short, self.is_picked(x, own)], [(back, -ONE)])
            adding.append((claim, -tie(q := Var("d", C.shape[0]), e.place).sum(*e.vs)))
        laid = self.show(
            equal(C(q, c, row, lane), *(-around.inside(-claim.terms[1]) for claim, around in adding)),
            [C, self.near(copy)],
            [(self.only_tenants(copy), -ONE, {self.axes(copy).p: q}), *adding],
        )
        self.show(self.is_picked(t, C), [laid, self.reference(t), *sum(map(self.own_picks, copy.tenants), [])])

    @cache
    def own_picks(self, y):
        """What the house's draws take from a tenant lies at its copy's places."""
        x, copy = y.draws[0].table, y.house
        M, T, (e, f) = self.picks[x.house], self.reference(x), map(self.lodging, (x, y))
        if M is self.picks[x]:
            return []
        (p, c, row, lane), by = own_variables(T), [self.own_draws(x)]
        q, digits = Var("d", M.shape[0]), variables(
            drawn_side=e.vs[0].size,
            run=copy.shape[0],
            in_run=copy.outer // M.lot.j,
            again=M.lot.j,
            group=copy.shape[1] // copy.outer,
        )
        claim = equal(
            (M(q, e.place) * T(e.vs, c, row, lane)).sum(*e.vs),
            (tie(q, f.place) * self.picks[x](f.vs, p) * T(p, c, row, lane)).sum(*f.vs, p),
        )
        return [self.show_by_parts(claim, {q: digits}, by=by)]

    # The one-time proof

    def on_vacancies(self, summand, vacancies, claims, on_limb, coins):
        bits, i, on_limb, folds, vacant, old, found = (
            vacancies[0][1],
            Var("vacancy", len(vacancies)),
            self.array(on_limb, limb=LIMB),
            [],
            [],
            [],
            [],
        )
        [j] = self.vars(bits.axes)
        b = define("bits of tenants", [j], (constants(*ON_LIMBS)(LIMB) * self.leaf(bits)(j, 0, LIMB)).sum(LIMB))
        for n, ((w, _, bit, side), (_, on_col, _, (on_card, on_row))) in enumerate(zip(vacancies, claims)):
            leaf, names = self.weight(w.commitment.handle, w.part), self.naming(w.axes)
            (card, row, col, _), (same, at), empty = (
                (vs := leaf.claim.free),
                self.in_commitment(w, names),
                [b(bit)] if side else [ONE, -b(bit)],
            )
            spelled = [ONE] * (not side) + [
                (2 * side - 1) * x * self.leaf(bits)(bit, 0, limb) for limb, x in enumerate(ON_LIMBS)
            ]
            claim, goal = Claim(u * leaf(*vs) for u in empty), Claim(
                u * self.leaf(w)(*names.values(), LIMB) for u in spelled
            )
            self.goals[
                self.show(
                    goal,
                    [self.leaf(w), b, constants(*ON_LIMBS)],
                    [(claim, -same.sum(*at[:2] * (not w.card)), dict(zip(vs, at)))],
                )
            ] = None
            self.is_vacant(w, leaf, claim, goal, b)
            on_card, on_row, on_col = (
                self.array(on_card, card=card),
                self.array(on_row, row=row),
                self.array(on_col, col=col),
            )
            old += self.join(claim, on_card, on_row, on_col, on_limb, self.array(coins, i=n), fresh=on_card)
            found.append(
                (w, on_card * on_row, on_col, fold := (on_card * on_row * on_col * on_limb * leaf(*vs)).sum(*vs))
            )
            folds.append(tie(i, n) * fold)
            vacant += (tie(i, n) * u for u in empty)
        values, vacant = define("folds", [i], *folds), define("vacant", [i], *vacant)
        part = self.summand(
            summand, dict(i=i), [self.array(coins, i=i)], [values(i), vacant(i)], old=old, by=[values, vacant]
        )
        yield summand
        at = [part.coefs[0] * part.eq(i).at({i: n}) for n in range(i.size)]
        for (w, a, on_col, _), coef, term in zip(
            found, at, self.trade(part.terms[:1], [coef * x[-1] for coef, x in zip(at, found)], by=[values])
        ):
            self.claim_rows(w.commitment.handle, w.part, a, coef * on_col, [term], on_limb=on_limb)
        self.unfold(part.terms[1:], vacant)
        on_bits, term = self.gathered(b, [j])
        self.claim_weights(bits, on_bits(j), ONE, [term], [b], constants(*ON_LIMBS)(LIMB))

    def is_vacant(self, *known):
        pass
