# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A tick (spec/PROTOCOL.md, section 7), from root A to the check sums.

The near matrix lies on (place, row, card of a side, lane), and its places are numbered (numbers.py).
"""

from itertools import accumulate
from types import SimpleNamespace

from plan import matrices
from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.draws import Draws
from plan.moves.lots import Lots
from plan.moves.numbers import Numbers
from plan.moves.rules import is_bit
from plan.moves.samples import Samples, uniqueBy
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    LEVEL,
    ONE,
    Claim,
    Leaf,
    Term,
    Var,
    aff,
    constants,
    define,
    equal,
    product,
    tie,
    variables,
    volume,
)
from plan.moves.tables import Tables, rule_groups, with_rows
from plan.program import log2


class Ticks(Samples, Lots, Numbers, Draws, Tables):
    def __init__(self, *args):
        super().__init__(*args)
        self.readings, self.early = {}, {}

    def on_root_A(self, tick):
        tables, sides = tick.tables, tick.sides
        s = tick.state = SimpleNamespace(
            e=matrices.errors(tick.matrix.g),
            firsts=dict(zip(tables, accumulate((sides * t.places for t in tables), initial=0))),
        )
        P, o, row, c, lane = s.variables = variables(
            P=sides * tick.numbers,
            o=tick.matrix.m // 16 * tick.matrix.hashed,
            row=tick.rows,
            c=self.cards // sides,
            lane=32,
        )
        s.whole_K, s.d = self.check_matrix(tuple(tick.K), tick.matrix, sides, (tick.numbers,), len(tick.powers))
        s.K, s.every, s.counts = (
            self.halve(s.whole_K, tick.matrix),
            Var("o", tick.matrix.m),
            [n // 16 * tick.matrix.hashed for n in tick.matrix.sums],
        )
        s.side, s.q = side, q = variables(side=sides, q=tick.Y.shape[1])
        s.dealings = [
            (
                first + aff((side, i := Var("i", n // sides))),
                first // sides + i,
                i,
            )  # a check sum's number, and its number on its side
            for first, n in zip(accumulate(s.counts, initial=0), s.counts)
        ]
        s.numbers = define("numbers", [side, q, row, c, lane], self.stated_sum(tick))

        references = []
        for t in tables:
            x, own = self.placing(t), Var("r", self.compared(t).shape[2])
            references.append(
                (
                    tie(P, x.number) * tie(row, own) * x.sign * self.in_columns(t, self.compared(t))(x.vs, c, own, lane)
                ).sum(*x.vs, own)
            )
        s.r, s.offsets = define("references", [P, row, c, lane], *references), define(
            "offsets", [s.every], s.d(0, s.every)
        )
        s.own_offsets = self.hashed(tick.matrix, "offsets", o, [], s.offsets)
        s.y = define(
            "check sums",
            [o, row, c, lane],
            -s.own_offsets(o),
            *((tie(o, index) * s.numbers(side, own, row, c, lane)).sum(side, i) for index, own, i in s.dealings),
        )
        s.X, s.sums, s.close = self.near_matrix(s, s.r, s.y, [row, c, lane])

        s.wide, s.near, s.kinds, s.own = {}, {}, {}, {}
        for t in tables:
            v, x = self.axes(t, True), self.placing(t)
            s.wide[t] = define(f"near {t.name}", [v.p, c, row, lane], x.at_place(x.sign * s.X(x.number, row, c, lane)))
            near, T, image = (
                self.nears.setdefault(t, self.by_sides(t, with_rows(s.wide[t], t.R))),
                self.reference(t),
                [([v.row.aff, c.aff, lane.aff], x.sign)],
            )
            s.near[t], both = with_rows(s.wide[t], t.R) if self.one_sided(t) else near, [T, self.compared(t)] * (
                T is not self.compared(t)
            )
            self.infer(
                rules.closeAlong(s.close, s.near[t], self.in_columns(t, T), x.vs, x.number, v.all[1:], image),
                by=[
                    s.near[t],
                    s.wide[t],
                    s.r,
                    *x.squared,
                    *both,
                    *(self.in_columns(t, y) for y in both * self.one_sided(t)),
                ],
            )
            if t.whole and t.whole is not t:
                w = self.axes(t.whole)
                self.nears[t.whole] = define(
                    near.name, w.all, (tie(w.row, (v.j2, v.row)) * near((w.p, v.j2), w.c, v.row, lane)).sum(v.j2, v.row)
                )
            self.lay_pieces(tick, t)
            for *claim, by, card in self.early.pop(t, ()):
                self.claim(t, *claim, [*by, self.same(t)], card)

    def lay_pieces(self, tick, t):
        """Each kind has a G."""
        tick.state.kinds[t] = tick.state.wide[t]

    def stated_sum(self, tick):
        s, Y, (_, _, row, c, lane) = tick.state, tick.Y, tick.state.variables
        if tick.last:
            return self.words(Y.words)(c, s.q, (row, lane))
        v, (s.b, s.k) = self.axes(Y), variables(digit=len(tick.powers), all_digits=row.size * len(tick.powers))
        entry = self.entry(self.reference(Y), s.side, c, aff((s.q, v.j2)), v.row, lane)
        s.digits = define(
            "digits", [s.side, s.q, s.k, c, lane], (tie(s.k, (v.j2, v.row)) * entry).sum(v.j2, v.row)
        )  # A place may end inside a number.
        return (constants(*tick.powers)(s.b) * s.digits(s.side, s.q, (row, s.b), c, lane)).sum(s.b)

    def near_matrix(self, s, r, y, rows):
        """Returns it, the claim that it has the sums y, and how close it is to r."""
        (P, o, *_), X = s.variables, Leaf("near matrix", r.shape)
        self.ghost(X, ("isNear", X, rules.near_at(r, y, s.K, P, o, rows, s.e)), [r, y, s.K])
        sums, (_, close) = self.infer(rules.nearIs(X, r, y, s.K, P, o, rows, s.e))
        return X, sums, close

    # Steps 3 to 5, and step 6 up to lambda

    def row_values(self, t, taken, wa, wl):
        """z of a claim that the engine has taken, on (card, j1, j2, row). wa and wl are Terms on a and lane of self.axes(t)."""
        if id(taken) not in self.readings:
            v = self.axes(t)
            term = tie(v.card, (v.side, v.c)) * wa * wl * self.near(t)(v.digits, v.c, v.row, v.lane)
            z = self.readings[id(taken)] = define(
                f"z of {t.name}", [v.card, v.j1, v.j2, v.row], term.sum(v.side, v.c, v.a, v.lane)
            )
            z.weights = wa * wl
        return self.readings[id(taken)]

    def claim(self, t, taken, theta, wa, wl, old, by, card=None):
        v, z = self.axes(t), self.row_values(t, taken, wa, wl)
        card = card or (v.side, v.c)
        self.trade(old, [(theta * z(card, v.j1, v.j2, v.row)).sum(*card, v.j1, v.j2, v.row)], by=[z, *by])

    def on_subsets_of_planes(self, tick):
        """The near matrix has small integers, so it has bits if each row's total is G's diagonal."""
        s, (_, _, row, c, lane) = tick.state, tick.state.variables
        table, col = s.table, s.col = variables(table=len(s.kinds), col=tick.rows)
        s.G, s.T, s.opened, totals = {}, {}, {}, []
        for i, (t, wide) in enumerate(s.kinds.items()):
            p = Var("p", wide.shape[0])
            s.G[t] = define(f"G of {wide}", [row, col], (wide(p, c, row, lane) * wide(p, c, col, lane)).sum(p, c, lane))
            total = wide(p, c, row, lane).sum(p, c, lane)
            totals.append(
                tie(table, i) * (total if t in s.wide else s.T.setdefault(t, define("totals", [row], total))(row))
            )
        s.grams = define("G", [table, row, col], *(tie(table, i) * G(row, col) for i, G in enumerate(s.G.values())))
        s.totals = define("totals", [table, row], *totals)
        s.diagonal, s.bits = equal(s.totals(table, row), s.grams(table, row, row)), {}

        for t, (term, on_row, on_column, leaf, small) in zip(tick.tables, s.chained):
            v, near, R, T = self.axes(t, True), s.near[t], small[-1], self.in_columns(t, self.reference(t))
            self.claim(t, t.left, on_row, on_column, ONE, [term], [self.near(t)] * self.one_sided(t), (v.side, c))
            self.show(is_bit(T(*v.all)), by=[T, is_bit(self.reference(t)(*self.axes(t).all))])
            self.infer(
                rules.withinFlat(near, [v.digits, [c], [v.row], [lane]], [leaf.claim.terms[0]], [small], -R, R),
                by=[leaf],
            )
            [bits] = self.infer(rule := rules.bitsBySum(near, T, v.p, v.all[1:], [c, lane], s.e, R))
            by, adding = self.diagonal_of(tick, t)
            self.show(rule.needs[1], [near, s.totals, s.grams, *by], adding)
            s.bits[t] = self.show(is_bit(s.wide[t](*v.all)), by=[near], adding=[(bits, -ONE)])
            bits = self.show(is_bit(self.near(t)(*self.axes(t).all)), by=[self.near(t), bits])
            self.has_bits(tick, t)
            if t.whole:
                self.show(is_bit(self.near(t.whole)(*self.axes(t.whole).all)), by=[self.near(t.whole), bits])

    def diagonal_of(self, tick, t):
        s = tick.state
        return [s.G[t]], [(s.diagonal, ONE, {s.table: [*s.kinds].index(t), s.variables[2]: self.axes(t).row})]

    def on_unused_rows(self, t, coins):
        s, v, near, used = self.tick_of[t].state, self.axes(t), self.near(t), t.slots * t.width
        if t.R < (R := t.G.axes["row"]):  # The rest of a page follows.
            self.join(total := equal(s.G[t](used + (u := Var("unused", R - used)), used + u)), self.array(coins, row=u))
            return self.page_ends(t, total, u)
        vs = v.p, v.c, (u := Var("unused", t.R - used)), v.lane
        self.join(total := equal(s.G[t](used + u, used + u)), self.array(coins, row=u))
        rows, by = define("unused rows", vs, near(v.p, v.c, used + u, v.lane)), [near, s.near[t], s.G[t], s.bits[t]]
        back = (
            self.holds(
                equal(s.near[t](v.place, (v.side, v.c), v.row, v.lane), near((v.side, v.place), *v.all[1:])), [near]
            )
            if self.one_sided(t)
            else []
        )
        self.holds(total, [s.G[t], (s.near[t].claim, 1), *back, *self.entry_claims(t, near).zeros])
        self.infer(rules.bitWithin(rows, vs), by=[rows, *by])
        self.infer(rules.tallyWithin(rows, rows.tops, 1, volume(vs)))
        [zero] = self.infer(rules.zeroBySum(rows, vs, volume(vs)), by=[rows, *by], adding=[(total, -ONE.sum(u))])
        self.show(*self.entry_claims(t, near).zeros, by=[rows], adding=[(zero, -ONE)])

    def on_entry_rules(self, t, coins):
        """Twice each rule's total, in cells of G. That such totals make each entry 0 is the function's debt."""
        s, whole, (rule, slot, i, j) = (
            self.tick_of[t].state,
            t.whole or t,
            variables(rule=len(t.rules), slot=t.slots, i=t.width, j=t.width),
        )
        own, cell, coin = (
            self.entry_claims(whole, self.near(whole)),
            s.G[t]((slot, i), (slot, j)),
            self.array(coins, rule=rule),
        )
        (f, g), groups, (p, c, k, *rest) = own.forms, rule_groups(t), own.forms[0].claim.free
        places = [ONE if n is rule else tie(rule, n).sum(*aff(n).weights()) for n, _ in groups]

        def by_rule(*terms):
            return [
                place.inside(term.at({k: pair}))
                for place, (_, ks) in zip(places, groups)
                for pair in ks
                for term in terms
            ]

        count, live = (
            (-own.live.count.terms[1], [own.live.count, (self.show(*(x := own.dead), [self.near(t)], [(*x, -ONE)]), 1)])
            if own.live
            else (p.size * ONE, [])
        )
        weights = by_rule(
            *(
                w
                for x, y in ((f, g), (g, f))
                for w in (x.coefs(k, i) * y.coefs(k, j), 2 * tie(i, j) * x.coefs(k, i) * y.c0(k))
            )
        )
        claim = Claim(
            [
                *((w * cell).sum(slot, i, j) for w in weights),
                *by_rule(2 * volume([c, *rest]) * count * f.c0(k) * g.c0(k)),
            ]
        )
        cells = define("weights on cells", [i, j], *((coin * w).sum(rule) for w in weights))
        self.trade(self.join(claim, coin)[: len(weights)], [(cells(i, j) * cell).sum(slot, i, j)], by=[cells])
        totals, by = [Claim(2 * term.sum(p, c, *rest) for term in x.terms) for x in own.rules], [
            *own.forms,
            *live,
            self.near(whole),
            self.near(t),
            s.near[t],
            s.G[t],
            s.bits[t],
        ]
        for total, (n, _) in zip(totals, groups):
            self.holds(self.show(total, by, [(claim, -ONE, {} if n is rule else {rule: n})]), own.rules)
        self.holds(claim, by, [(total, -place) for total, place in zip(totals, places)])
        numbers = [
            x.claim for form in own.forms for x in (form.coefs, form.c0) if x.claim
        ]  # A copy with more planes defines its own.
        self.law(
            [own.bits, *(form.claim for form in own.forms), *numbers, *[own.live.bit for _ in own.dead], *totals],
            own.rules,
        )

    def gathered(self, leaf, vs, old=None):
        """All terms on the leaf, which lie within these variables, get one array of weights. Returns it and the new term."""

        def scattered(t):
            t = t.clear_of(vs)
            [f] = (f for f in t.fs if f.leaf is leaf)
            return Term(
                t.coef, t.bound, (*(g for g in t.fs if g is not f), *(tie(v, a).fs[0] for v, a in zip(vs, f.args)))
            )

        weights = define(f"weights on {leaf}", vs, *Work(map(scattered, old := old or self.held(leaf))).run())
        return weights, *self.trade(old, [(weights(*vs) * leaf(*vs)).sum(*vs)], by=[weights])

    def on_readings(self, tick, coins, on_G, on_totals, on_z):
        s, (_, _, row, c, lane), card = tick.state, tick.state.variables, Var("card", self.cards)
        table, col = s.table, s.col
        total, diagonal = self.join(s.diagonal, *(coins := [self.array(x, table=table, row=row) for x in coins]))
        coin = product(coins)
        weights, old, s.on_z = [-tie(row, col) * coin], [diagonal], {}
        for t, summand in zip(tick.tables, on_z):
            v, (r, r2, claim) = self.axes(t, True), variables(
                r=t.R,
                r2=t.R,
                claim=t.z.axes["claim"] if hasattr(t, "tenants") else 1 + len(t.claims) + len(t.dense_claims),
            )
            for kind in (
                kind
                for kind in ([t, *getattr(t, "tenants", ())] if t in s.G else [*t.members, t.blank])
                if self.held(s.G[kind])
            ):
                W, term = self.gathered(s.G[kind], [r, r2])
                weights.append((tie(table, [*s.G].index(kind)) * tie(row, r) * tie(col, r2) * W(r, r2)).sum(r, r2))
                old.append(term)

            zs, vs = [self.readings[id(taken)] for taken in (t.left, *t.claims.values(), *t.dense_claims)], [
                card,
                claim,
                v.j1,
                v.j2,
                row,
            ]
            V = define("weights of claims", [claim, v.a, lane], *(tie(claim, n) * z.weights for n, z in enumerate(zs)))
            all_z = define(
                "z",
                vs,
                (tie(card, (v.side, c)) * V(claim, v.a, lane) * s.wide[t](v.digits, c, row, lane)).sum(
                    v.side, c, v.a, lane
                ),
                *self.values_of_tenants(t, vs),  # hybrid
            )
            thetas, terms, alike, others = [], [], [], []
            thetas, terms, alike, others = self.claims_of_tenants(t, all_z, V)  # hybrid
            for n, z in enumerate(zs):
                theta, term = self.gathered(z, z.claim.free)
                at = card, v.j1, *((v.j2, r) if z.shape[3] == t.R else (0, (v.j2, r)))
                alike.append(
                    self.show(
                        equal(z(*at), all_z(card, n, v.j1, v.j2, r)),
                        by=[z, all_z, V, self.near(t.whole or t), self.near(t), s.near[t], *others],
                    )
                )
                thetas.append((tie(claim, n) * tie(row, r) * theta(*at)).sum(r))
                terms.append(term)
            theta = define("weights on z", vs, *thetas)
            part = self.summand(
                summand,
                dict(zip(("card", "claim", "j1", "j2", "row"), vs)),
                [theta(*vs)],
                [all_z(*vs)],
                old=terms,
                by=[theta, *alike],
            )
            s.on_z[t] = SimpleNamespace(part=part, claim=claim, zs=zs, V=V, all_z=all_z)
        W, dims = define("weights on G", [table, row, col], *weights), {"table": table, "row": row}
        s.on_G = self.summand(
            on_G, dims | {"col": col}, [W(table, row, col)], [s.grams(table, row, col)], old=old, by=[W, s.grams]
        )
        s.on_totals = self.summand(on_totals, dims, [coin], [s.totals(table, row)], old=[total])
        self.claims_of_pages(tick)

    def two_rows(self, tick):
        """Returns l, Q and the terms that they make."""
        s, row, card = tick.state, tick.state.variables[2], Var("card", self.cards)
        table, col = s.table, s.col
        s.on_square, s.on_total = (part.coefs[0] * part.eq(table) for part in (s.on_G, s.on_totals))
        linear = [(s.on_total * s.totals(table, row)).sum(table)]
        for t, x in s.on_z.items():
            vs = card, x.claim, self.axes(t).j1, self.axes(t).j2
            linear.append((x.part.coefs[0] * x.part.eq(*vs) * x.all_z(*vs, row)).sum(*vs))
        linear += [(x.part.coefs[1] * x.part.eq(*x.vs[:3]) * x.Z(*x.vs)).sum(*x.vs[:3]) for x in s.own.values()]
        linear, Q = define("l", [row], *linear), define(
            "Q", [row, col], (s.on_square * s.grams(table, row, col)).sum(table)
        )
        return (
            linear,
            Q,
            [term for part in (s.on_G, s.on_totals, *(x.part for x in s.on_z.values())) for term in part.terms]
            + [x.part.terms[1] for x in s.own.values()],
        )

    def fold_corners(self, s, parts, Q, linear, by, expand=0):
        (row, col), corner = Q.claim.free, Var("corner", 4)
        s.corner_coins, eq = parts[0].point, parts[0].eq(corner)
        s.lam = define("lambda", [row], (eq * s.corners(corner, row)).sum(corner))
        s.of_Q, s.of_l = (part.coefs[0] for part in parts[-2:])
        new = [
            s.of_Q * (s.lam(row) * s.lam(col) * Q(row, col)).sum(row, col),
            s.of_l * (s.lam(row) * linear(row)).sum(row),
        ]
        coefs = [leaf for part in parts for leaf in (part.coef, part.missing, *part.folds.values())]
        s.terms = self.trade(
            [term for part in parts[:-2] for term in part.terms],
            new,
            by=[s.lam, *eq.leaves, *by, *coefs],
            expand=expand,
        )
        s.by_terms = [
            Q,
            linear,
            s.grams,
            s.totals,
            *(s.opened.get(x, x) for x in (*s.G.values(), *s.T.values())),
            *(x.all_z for x in s.on_z.values()),
        ]

    # Step 6

    def on_lanes(self, tick, masks, work):
        s, (P, _, row, c, lane), (high, low) = tick.state, tick.state.variables, variables(high=4, low=8)
        at, rounds, products, s.f = {high: 0, low: 2, c: 5}, 5 + log2(c.size), [], {}
        for t, x in s.on_z.items():
            v, (on_squares, on_entries, x.kept, by) = self.axes(t, True), self.on_kinds(tick, t)
            s.by_terms += by
            f = s.f[t] = define(f"f of {t.name}", [v.p, c, lane], (s.lam(row) * s.wide[t](v.p, c, row, lane)).sum(row))
            x.v = define("v", [v.a, lane], (x.part.eq(x.claim) * x.V(x.claim, v.a, lane)).sum(x.claim))
            x.on_card, x.omega = s.of_l * x.part.eq(v.card).at({v.card: (v.side, c)}), x.part.coefs[0] * x.part.eq(
                v.j1, v.j2
            )
            products += [
                ([on_squares], [f(x.kept, c, (high, low))] * 2, x.kept),
                ([on_entries], [f(x.kept, c, (high, low))], x.kept),
                ([x.on_card, x.omega, x.v(v.a, (high, low))], [f(v.digits, c, (high, low))], v.digits),
            ]
        more, by = self.own_lanes(tick, (high, low))
        products += more
        self.trade(
            s.terms,
            [product([*public, *secret]).sum(*kept, *at) for public, secret, kept in products] + getattr(s, "idle", []),
            by=[*s.by_terms, *by, *s.f.values(), *(x.v for x in s.on_z.values())],
        )
        parts = [self.part(rounds, at, public, secret, kept=kept) for public, secret, kept in products]
        ks = self.sumcheck(parts, masks, rounds, 2, work, along=self.along_lanes(tick))
        s.eq_card, s.eq_lane = eq_leaf(ks[5:], c.size), eq_leaf(ks[2:5] + ks[:2], 32)
        s.weights = s.lam(row) * s.eq_card(c) * s.eq_lane(lane)
        yield "root_E", tick
        self.read_u(tick)
        fold, same = self.fold_near_matrix(tick, ks)

        def over_lanes(z):
            return (parts[0].eq(high, low) * z.weights.at({lane: (high, low)})).sum(high, low)

        longest = max(tick.tables, key=lambda t: t.shape[1])  # All tables' subset sums have the first of its weights.
        a, apart = self.axes(longest).a, {}
        on_subsets = define(
            "weights of subsets", [wide := s.v.claim.free[0]], over_lanes(s.on_z[longest].zs[0]).at({a: wide})
        )
        for i, (t, x) in enumerate(s.on_z.items()):
            v, y, (square, total, part) = self.axes(t, True), self.placing(t), parts[3 * i : 3 * i + 3]
            is_u = self.show(
                equal(part.at_point(s.f[t](v.p, c, (high, low))), s.us[t](v.p)),
                adding=[(same, y.at_place(y.sign), {P: y.number})],
                by=[s.f[t], s.wide[t], s.u, fold, *y.squared, s.eq_card, s.eq_lane, *part.eq(*at).leaves],
            )
            on_a = [
                x.part.eq(x.claim).at({x.claim: n}) * (over_lanes(z) if n else on_subsets(v.a))
                for n, z in enumerate(x.zs)
            ]
            end = 1 + len(t.claims) if t in self.hurried else len(on_a)
            wa, early = (define("weights on a", [v.a], *some) for some in (on_a[1:end], on_a[end:]))
            weights = define(
                "weights on u",
                [v.p],
                (tie(v.p, v.digits) * (on_chunk := part.coefs[0] * part.at_point(x.on_card) * x.omega) * wa(v.a)).sum(
                    *v.digits
                ),
            )
            apart[t] = on_chunk * x.part.eq(x.claim).at({x.claim: 0})
            more = [(apart[t] * on_subsets(v.a) * s.us[t](v.digits)).sum(*v.digits)]
            more += [(on_chunk * early(v.a) * s.us[t](v.digits)).sum(*v.digits)] * (t in self.hurried)
            old = self.trade(
                part.terms,
                [(weights(v.p) * s.us[t](v.p)).sum(v.p), *more],
                by=[is_u, weights, wa, early, on_subsets, x.v, x.V],
            )[:1]
            if t in self.hurried:
                self.resume(self.ride_u(t, on_chunk, early, more[-1:], s.laid[t]))
            k = [part.coefs[0] * part.operands[0].term for part in (square, total)]
            self.trade(old, [self.with_u(t, weights)], by=[s.laid[t]])
            self.weigh_all_of_u(
                t,
                k,
                self.trade(
                    square.terms + total.terms,
                    [(k[0] * s.us[t](x.kept) * s.us[t](x.kept)).sum(*x.kept), (k[1] * s.us[t](x.kept)).sum(*x.kept)],
                    by=[is_u],
                ),
            )
            self.tenants_on_u(t, parts, is_u, over_lanes)  # hybrid
            if t in s.own:
                self.resume(
                    self.own_on_u(tick, t, parts[[*s.own].index(t) - len(s.own)], (square, total), is_u, over_lanes)
                )
        self.resume(self.subsets_on_u(tick, on_subsets, apart, self.held(on_subsets)))

    def on_kinds(self, tick, t):
        """The weights of squares and of entries, the variables of a place, and equations."""
        s, i = tick.state, [*tick.state.kinds].index(t)
        return s.of_Q * s.on_square.at({s.table: i}), s.of_l * s.on_total.at({s.table: i}), (self.axes(t, True).p,), []

    def fold_near_matrix(self, tick, ks):
        """The near matrix exists if u has the last fold's sums and is close to its references. Returns its fold, and that this is u."""
        s, (P, o, row, c, lane) = tick.state, tick.state.variables
        r, y = self.sampled_fold(tick, ks)
        fold = define("fold of the near matrix", [P], (s.weights * s.X(P, row, c, lane)).sum(row, c, lane))
        self.infer(
            rules.closeImage(s.close, fold, r, 0, P, [], [([row.aff, c.aff, lane.aff], s.weights.sum(row, c, lane))]),
            by=[fold, s.last_r],
        )
        self.show(rules.sums(fold, s.K, y, P, o, []), by=[s.last_y, s.sums, fold])
        both = s.u, fold, r, y, s.K, P, o, [], s.e
        return fold, *self.infer(uniqueBy(*both))

    def on_check_sums(self, tick, zeta, on_side, taken):
        s, Y, (P, o, row, c, lane) = tick.state, tick.Y, tick.state.variables
        side, q, total = s.side, s.q, define("total weight", [], s.weights.sum(row, c, lane))
        every = define(
            "sums of u", [s.every], (s.all_u(P) * s.whole_K(P, s.every)).sum(P), total() * s.offsets(s.every)
        )
        halves = [sums := self.hashed(tick.matrix, "sums of u", o, [], every), s.own_offsets, s.K]
        claim = Claim(
            [
                *((tie(q, own) * sums(index)).sum(i) for index, own, i in s.dealings),
                -(s.weights * s.numbers(side, q, row, c, lane)).sum(row, c, lane),
            ]
        )
        self.sums_of_u(s, claim, [every, total, *s.present, *halves[:1]])
        gap, pieces = define("gap", [o], *s.u_has_sums.terms), [
            Claim([sums(index), claim.terms[-1].at({q: own})]) for index, own, _ in s.dealings
        ]
        self.show(
            s.u_has_sums,
            by=[gap, s.last_y, s.y, every, total, *s.present, *halves],
            adding=[
                (self.in_ranges(o, s.counts), -gap(o)),
                *((piece, tie(o, index).sum(side, i)) for piece, (index, _, i) in zip(pieces, s.dealings)),
            ],
        )

        on_side = self.array(on_side, side=side) if on_side.buffer in self.piles else ONE
        zeta, (*old, stated) = self.join_sums(tick, claim, pieces, zeta, on_side)
        on_sum = define(
            "weights on sums",
            [o],
            *((tie(o, index) * on_side * zeta.at({q: own})).sum(side, i) for index, own, i in s.dealings),
        )
        old = self.trade(old, [(on_sum(o) * sums(o)).sum(o)], by=[on_sum])
        (more, on_held), (b, l), o = self.join_samples(tick, every, total), sums.digits, s.every
        on_sum = define("weights on sums", [o], (tie(o, 16 * b + l) * on_sum((b, l))).sum(b, l), *on_held)
        old = self.trade(old + more, [(on_sum(o) * every(o)).sum(o)], by=[on_sum, sums])
        on_place, new = define("K zeta", [P], (s.whole_K(P, o) * on_sum(o)).sum(o)), [
            total() * (s.d(0, o) * on_sum(o)).sum(o)
        ]
        new.append(self.with_all_u(tick, lambda x: self.signs(tick)(x) * on_place(x)))
        self.leave_on_K(tick, on_place, total, self.trade(old, new, by=[every, s.all_u, s.U, s.offsets, on_place])[0])

        if tick.last:
            return self.word_term(
                Y.words,
                taken,
                -zeta,
                s.eq_card(c),
                on_side * s.lam(row) * s.eq_lane(lane),
                [stated],
                (c, q, (row, lane)),
                by=[s.numbers],
            )
        on_digit = define(
            "on digits", [s.k], (tie(s.k, (row, s.b)) * s.lam(row) * constants(*tick.powers)(s.b)).sum(row, s.b)
        )
        v, vs, theta = self.axes(Y), (side, q, s.k, c, lane), -on_side * s.eq_card(c) * on_digit(s.k)
        old = self.trade(
            [stated], [(theta * zeta * s.eq_lane(lane) * s.digits(*vs)).sum(*vs)], by=[s.numbers, on_digit]
        )
        self.early[Y] = [
            (taken, theta.at({s.k: (v.j2, v.row)}), zeta.at({q: v.a}), s.eq_lane(lane), old, [s.digits], (side, c))
        ]

    def in_ranges(self, v, sizes):
        """That the variable lies in just one of the ranges of these sizes."""
        claim = equal(
            ONE,
            *(
                tie(v, first + (i := Var("i" if n < v.size else "any i", n))).sum(i)
                for first, n in zip(accumulate(sizes, initial=0), sizes)
            ),
        )
        work = Work(claim.terms)
        work.copy(cell := work.cells[0], v.aff, v.moved(LEVEL), ())
        for n in sizes[:-1]:
            work.cut(cell, *cell.term.bound, n)
            cell = work.cells[1]
        return self.because([], [claim], steps=work.finish().steps)[0]
