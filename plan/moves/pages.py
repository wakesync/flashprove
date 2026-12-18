# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables in pages (spec/HIDING.md, section 6). L on (page, address) is the one-hot of a page's label. It is veiled until the end."""

from functools import cache
from math import gcd, prod
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.classed import fewOnes
from plan.moves.rules import is_bit
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    LEVEL,
    ONE,
    Aff,
    Claim,
    Var,
    aff,
    bit,
    define,
    equal,
    product,
    tie,
    variables,
    veil,
    volume,
)
from plan.moves.tables import own_variables, with_rows
from plan.moves.tensors import flat_index, live
from plan.moves.waiting import address, named
from plan.moves.weights import eq_at
from plan.pages import ROWS, Region
from plan.program import log2
from plan.rooms import Mask


def twice(M, d, p):
    return equal(M(d, p) * M(d, q := p.moved(LEVEL)), tie(p, q) * M(d, p))


def once_each(M, d, *vs):
    return equal(M(d, *vs) * M(e := d.moved(LEVEL), *vs), tie(d, e) * M(d, *vs))


@rules.rule
def settingAt(t, M, C, d, quotients, inner):
    old = rules.setting(t, M, C, d, quotients, inner)
    _, _, _, _, _, p, *more = old.words
    return [*old.needs, twice(M, d, p), equal(M(d, p).sum(p), ONE)], old.gives, t, M, C, d, p, p.moved(LEVEL), *more


class Pages:
    def __init__(self, *args):
        super().__init__(*args)
        self.tick_of |= {x: tick for t, tick in self.tick_of.items() if isinstance(t, Region) for x in t.members}
        self.addressed = {}
        for t in (t for t in self.tick_of if hasattr(t, "region")):
            t.places = prod(map(int, t.shape))
            if t.region.whole:
                t.draws = [SimpleNamespace(table=t.source, first=0, places=SimpleNamespace(size=t.places))]

    # Labels

    def bundle_labels(self, words, count, n, form):
        """L on bundles, and what the format says of it."""
        (d, y, b, side), xs = variables(bundle=count, label=2**n, bit_of_label=n, of_bit=2), [
            Var(f"digit {i}", 2) for i in range(n)
        ]
        E = define("labels", [d, b, side], words((d, b, side)))
        x = SimpleNamespace(
            E=E,
            L=veil(define("L", [d, y], (tie(y, xs[::-1]) * product(E(d, i, v) for i, v in enumerate(xs))).sum(*xs))),
            pieces=[],
            blank=form[-1][0],
        )
        for base, axes, switches in form[:-1]:
            cs = [Var(f"chunk {i}", room) for i, (room, *_) in enumerate(axes)]
            masks = [(mask, c) for c, (*_, own) in zip(cs, axes) for mask in own] + [(mask, 0) for mask in switches]
            [alive] = Work([product(self.leaf_of_mask(Mask.of(self.p.told, *mask))(c) for mask, c in masks)]).run()
            x.pieces.append(
                SimpleNamespace(
                    cs=cs, live=alive, at=Aff(base, tuple((2**first, c) for c, (_, first, _) in zip(cs, axes)))
                )
            )
        x.used, blank = define("live labels", [y], *((tie(y, w.at) * w.live).sum(*w.cs) for w in x.pieces)), tie(
            y, x.blank
        )
        i, j = (Var("entry of a mask", words.shape[0] // k) for k in (1, 2))
        x.bits, x.sides, x.columns = self.tidy(
            is_bit(words(i)),
            Claim([words(2 * j), words(1 + 2 * j), -ONE]),
            equal(x.L(d, y).sum(d), x.used(y), count * blank, -blank * x.used(y.moved(LEVEL)).sum(y.moved(LEVEL))),
        )
        return x

    def are_one_to_one(self, x):
        E, L, used, (d, b, side), y = x.E, x.L, x.used, x.E.claim.free, x.L.claim.free[1]
        one = self.show(equal(E(d, b, side).sum(side), ONE), [E], [(x.sides, -ONE, {x.sides.free[0]: (d, b)})], 2)
        apart = [
            self.show(
                equal(E(d, b, e) * E(d, b, 1 - e)), [E, x.bits], [(x.sides, -E(d, b, e), {x.sides.free[0]: (d, b)})]
            )
            for e in range(2)
        ]
        hot, sides = twice(lambda _, e: E(d, b, e), d, side), self.in_ranges(side, [1, 1])
        halves = [
            self.show(
                c := Claim(t.at({side.moved(LEVEL): e}) for t in hot.terms),
                [*apart, E, x.bits],
                [(sides, -t) for t in c.terms],
            )
            for e in range(2)
        ]
        self.show(
            hot,
            adding=[
                *((c, -tie(side.moved(LEVEL), e)) for e, c in enumerate(halves)),
                *((sides, -t, {side: side.moved(LEVEL)}) for t in hot.terms),
            ],
        )
        x.twice, rows = self.show(twice(L, d, y), [L, hot]), self.show(equal(L(d, y).sum(y), ONE), [L, one])
        M = define("L of pieces", [d, y], L(d, y), -tie(y, x.blank) * L(d, y))
        self.bits_within(M, x.twice), self.bits_within(used)
        rule = fewOnes(M, used, d, d.moved(LEVEL), [y])
        total = self.show(rule.needs[0], [M, x.columns], [(self.show(equal(tie(y, x.blank) * used(y)), [used]), -ONE)])
        [once] = self.infer(rule)
        for w in x.pieces:
            w.L, at = define("L of a piece", [d, *w.cs], w.live * L(d, w.at)), {y: w.at}
            w.facts = (
                self.show(once_each(w.L, d, *w.cs), [w.L, M], [(once, -w.live, at)]),
                self.show(
                    equal(w.L(d, *w.cs).sum(d), w.live),
                    [w.L, M, self.show(equal(used(w.at), w.live), [used])],
                    [(total, w.live, at)],
                ),
            )
        inside = self.show(equal(M(d, y) * used(y), M(d, y)), [total, once])
        x.cover = self.show(
            equal(ONE, L(d, x.blank), *(w.L(d, *w.cs).sum(*w.cs) for w in x.pieces)),
            [M, used, *(w.L for w in x.pieces)],
            [(rows,), (inside, ONE.sum(y))],
        )
        return x

    @cache
    def labels(self, labels):
        """L on pages. kind is the one-hot of a page's piece, with blank as the last."""
        for mask in labels.masks:
            self.leaf_of_mask(mask)
        z = self.are_one_to_one(
            self.bundle_labels(
                self.run_of_words(*labels.bit.buffer.words), len(labels.rows), labels.bits - labels.low, labels.form
            )
        )
        (d, y), (page, a, sub, k) = z.L.claim.free, variables(
            page=labels.pages, address=2**labels.bits, in_bundle=labels.bundle, kind=labels.count + 1
        )
        L = define("L", [page, a], (tie(page, (d, sub)) * tie(a, (y, sub)) * z.L(d, y)).sum(d, y, sub))
        x = SimpleNamespace(
            z=z,
            L=L,
            twice=self.show(twice(L, page, a), [L, z.twice]),
            page=page,
            a=a,
            k=k,
            pieces=[],
            parts={page: (d, sub)},
        )
        x.K = define(
            "kinds",
            [a, k],
            *(
                (tie(k, i) * tie(a, sub.size * at + sub) * alive).sum(*cs, sub)
                for i, (cs, at, alive) in enumerate(
                    [*((w.cs, w.at, w.live) for w in z.pieces), ((), aff(z.blank), ONE)]
                )
            ),
        )
        x.kind = define("kind", [page, k], (L(page, a) * x.K(a, k)).sum(a))
        for i, w in enumerate(z.pieces):
            j, vs = Var("chunk", volume(w.cs) * sub.size), (*w.cs, sub)
            y = SimpleNamespace(
                j=j,
                vs=vs,
                masks=w.live,
                at=sub.size * w.at + sub,
                live=define("live", [j], (tie(j, vs) * w.live).sum(*vs)),
            )
            y.L = define("L of a piece", [page, j], (tie(j, vs) * w.live * L(page, y.at)).sum(*vs))
            bundled = self.show(
                equal(y.L(page, j), (tie(page, (d, sub)) * tie(j, vs) * w.L(d, *w.cs)).sum(d, *vs)), [y.L, L, w.L]
            )
            y.once, y.total = self.show(once_each(y.L, page, j), [bundled, w.facts[0]]), self.show(
                equal(y.L(page, j).sum(page), y.live(j)), [bundled, y.live, w.facts[1]]
            )
            y.alive, y.bit = (self.show(equal(f * y.live(j), f), [y.L, y.live]) for f in (y.L(page, j), y.live(j)))
            y.kind = self.show(
                equal(y.L(page, j) * x.kind(page, k), tie(k, i) * y.L(page, j)),
                [y.L, x.kind, x.twice, self.show(equal(x.K(y.at, k), tie(k, i) * w.live), [x.K])],
            )
            y.on = self.show(equal(x.kind(page, i), y.L(page, j).sum(j)), [y.L, x.kind, x.K])
            x.pieces.append(y)
        x.blank = x.kind(page, k.top)
        x.is_blank = self.show(equal(x.blank, L(page, sub.size * z.blank + sub).sum(sub)), [x.kind, x.K])
        x.bit = self.show(is_bit(x.blank), [x.is_blank, x.twice])
        x.cover = self.show_by_parts(
            equal(ONE, *(x.kind(page, i) for i in range(k.size))),
            x.parts,
            by=[*(y.on for y in x.pieces), *(y.L for y in x.pieces), x.is_blank, L, *(w.L for w in z.pieces)],
            adding=[(z.cover, -ONE)],
        )
        return x

    def piece_of(self, t):
        return self.labels(t.region.labels).pieces[t.region.members.index(t)]

    # A piece's leaves

    def of_piece(self, t, X, rows, name):
        """The piece's part of a leaf on its region."""
        v, page = self.axes(t), self.labels(t.region.labels).page
        entry = self.piece_of(t).L(page, (v.j1, v.j2)) * X((v.side, page, v.a), v.c, rows, v.lane)
        return define(name, [v.p, v.c, rows, v.lane], (tie(v.p, v.digits) * entry).sum(*v.digits, page))

    def reference(self, t):
        if t in self.references or not (hasattr(t, "region") or isinstance(t, Region) and not t.real):
            return super().reference(t)
        v = self.axes(t)
        if not isinstance(t, Region):
            T = self.references[t] = self.of_piece(t, X := self.reference(t.region), v.row, t.name)
            self.show(is_bit(T(*v.all)), [T, self.piece_of(t).once, is_bit(X(*own_variables(X)))])
            return T
        x, (every, bits, body, laid) = self.labels(t.labels), self.by_address(t)
        T = self.references[t] = define(t.name, v.all, body)
        self.show(is_bit(T(*v.all)), [T, x.twice, bits])
        T.laid = self.show(
            equal(T((v.side, x.page, v.a), *v.all[1:]), *((label * own).sum(*label.free[1:]) for label, own in laid)),
            [T, every, *(y.L for y in x.pieces)],
        )
        return T

    @cache
    def by_address(self, t):
        """The pieces' references: a leaf by address, that it has bits, its entry on the region, and each piece's label and entry."""
        v, x, terms, laid = self.axes(t), self.labels(t.labels), [], []
        for piece, y in zip(t.members, x.pieces):
            w, r = self.axes(piece), Var("r", piece.R)
            laid.append(
                (
                    y.L(x.page, (w.j1, w.j2)),
                    entry := (tie(v.row, r) * self.reference(piece)(w.digits, v.c, r, v.lane)).sum(r),
                )
            )
            terms.append((tie(x.a, y.at) * tie(y.vs, (w.j1, w.j2)) * y.masks * entry).sum(*y.vs, w.j1, w.j2))
        every = define("pieces by address", vs := [x.a, v.side, v.a, *v.all[1:]], *terms)
        bits = self.show(
            is_bit(every(*vs)), [every, *(is_bit(self.reference(piece)(*self.axes(piece).all)) for piece in t.members)]
        )
        return (
            every,
            bits,
            (tie(v.p, (v.side, x.page, v.a)) * x.L(x.page, x.a) * every(*vs)).sum(v.side, x.page, v.a, x.a),
            laid,
        )

    @cache
    def alive_at(self, t, places):
        """On the places of the table, or of its copy."""
        v, y, p = self.axes(t), self.piece_of(t), Var("p", places)
        vs, j = (
            (v.digits, (v.j1, v.j2))
            if places == v.p.size
            else ((v.side, y.j, Var("q", places // v.side.size // y.j.size)), y.j)
        )
        leaf = define("live", [p], (tie(p, vs) * y.live(j)).sum(*vs))
        leaf.digits = vs, j
        leaf.bit, leaf.count = self.show(is_bit(leaf(p)), [leaf, y.bit]), self.show(
            equal(leaf(p).sum(p), places // y.j.size * y.live(y.j).sum(y.j)), [leaf]
        )
        return leaf

    @cache
    def entry_claims(self, t, leaf):
        x = super().entry_claims(t, leaf)
        if hasattr(t, "region"):
            entry, x.live = leaf(*(vs := own_variables(leaf))), self.alive_at(t, leaf.shape[0])
            x.rules, x.dead = [Claim(map(x.live(vs[0]).inside, claim.terms)) for claim in x.rules], [
                equal(entry, entry * x.live(vs[0]))
            ]
        return x

    def only_where_live(self, t, level=0):
        """For each mask on the places of a function's table, that the table is 0 outside it."""
        if not hasattr(t.handle, "region"):
            return []
        T, index = self.reference(t.handle), [v and v.moved(level) for v in self.naming(t.place).values()]
        entry = T(live(self.halves(T)[0].moved(level), *index), *own_variables(T)[1:])
        return [equal(entry, entry * mask) for mask in self.masks_on([a.size for a in t.place], index)]

    @cache
    def dead_entries(self, t, X):
        """The same as equations, for its near matrix or that of its copy."""
        own, y = self.entry_claims(t, X), self.piece_of(t)
        (p, *rest), (vs, j) = own_variables(X), own.live.digits
        at = tie(p, vs) * tie(j, y.vs)
        [place] = Work([(at * X(p, *rest)).sum(p, *aff(j).weights())]).run()
        return [
            self.show(
                equal(place * mask, place),
                [own.live, y.live],
                [(*own.dead, sign, {p: place.fs[0].args[0]}) for sign in (ONE, -mask)],
            )
            for mask in (ONE._replace(fs=(f,)) for f in y.masks.fs)
        ]

    # A tick

    def lay_pieces(self, tick, t):
        s, (p, c, row, lane) = tick.state, own_variables(tick.state.wide[t])
        if not isinstance(t, Region):
            return super().lay_pieces(tick, t)
        v, x = self.axes(t), self.labels(t.labels)
        for piece, y in zip(t.members, x.pieces):
            wide = s.kinds[piece] = self.of_piece(piece, s.wide[t], row, f"near {piece.name}")
            near = self.nears[piece] = s.near[piece] = with_rows(wide, piece.R)
            if t.whole:
                self.drawn(piece)
            self.show(*(own := self.entry_claims(piece, near)).dead, [near, wide, own.live, y.alive])
            if t.real and not t.whole:
                self.show(self.same(piece), [self.reference(piece), self.same(t), self.near(t), near, wide])
        s.kinds[t.blank] = define(
            "blank pages",
            [p, c, row, lane],
            (tie(p, (v.side, x.page, v.a)) * x.blank * s.wide[t](p, c, row, lane)).sum(v.side, x.page, v.a),
        )

    def diagonal_of(self, tick, t):
        """Also states each kind's G and totals on the region."""
        if not isinstance(t, Region):
            return super().diagonal_of(tick, t)
        s, v, x, row = tick.state, self.axes(t), self.labels(t.labels), tick.state.variables[2]
        vs, by = (v.side, x.page, v.a), []
        for i, (kind, more) in enumerate([*zip(t.members, ([y.once, y.on] for y in x.pieces)), (t.blank, [x.bit])]):
            on = x.kind(x.page, i) * s.wide[t](vs, v.c, row, v.lane)
            for leaf, term in (s.G[kind], on * s.wide[t](vs, v.c, s.col, v.lane)), (s.T[kind], on):
                by.append(
                    self.show(equal(leaf.claim.terms[0], term.sum(*vs, v.c, v.lane)), [leaf, s.kinds[kind], *more])
                )
                s.opened[leaf] = by[-1]
        squares = [term.at({v.p: vs}).sum(*vs, v.c, v.lane) for term in is_bit(s.wide[t](*v.all)).terms]
        numbers = [[*s.kinds].index(kind) for kind in (*t.members, t.blank)]
        return by, [
            *((s.diagonal, ONE, {s.table: i, row: v.row}) for i in numbers),
            *((x.cover, -term) for term in squares),
        ]

    def has_bits(self, tick, t):
        s = tick.state
        for kind, fact in (
            [*((piece, self.piece_of(piece).once) for piece in t.members), (t.blank, self.labels(t.labels).bit)]
            if isinstance(t, Region)
            else ()
        ):
            p, c, _, lane = own_variables(wide := s.kinds[kind])
            s.bits[kind] = self.show(is_bit(wide(p, c, Var("row", ROWS), lane)), [wide, fact, s.bits[t]])
            if kind is not t.blank:
                self.show(is_bit(self.near(kind)(*self.axes(kind).all)), [self.near(kind), s.bits[kind]])

    def on_blank_pages(self, t, coins, on_kind, on_row):
        s, (k, row) = self.tick_of[t].state, variables(piece=len(t.members), row=ROWS)
        self.join(total := equal(s.G[t.blank](row, row)), self.array(coins, row=row))
        self.are_zero(s, t.blank, with_rows(s.kinds[t.blank], ROWS), total)
        past = [
            (i, x, x.R + (u := Var("past", ROWS - x.R)), u) for i, x in enumerate(t.members) if x.G.axes["row"] < ROWS
        ]
        claim = Claim((tie(k, i) * tie(row, at) * s.G[x](at, at)).sum(u) for i, x, at, u in past)
        if past:
            self.join(claim, self.array(on_kind, kind=k), self.array(on_row, row=row))
        self.pages_are_clean(t, total, claim)

    def are_zero(self, s, kind, rows, total):
        self.infer(rules.bitWithin(rows, vs := rows.claim.free), by=[rows, s.bits[kind]])
        self.infer(rules.tallyWithin(rows, rows.tops, 1, volume(vs)))
        return self.infer(
            rules.zeroBySum(rows, vs, volume(vs)), by=[rows, s.G[kind], s.bits[kind]], adding=[(total, -ONE.sum(vs[2]))]
        )[0]

    def page_ends(self, t, total, u):
        s, v, near = self.tick_of[t].state, self.axes(t), self.near(t)
        rows = define("unused rows", [v.p, v.c, u, v.lane], s.kinds[t](v.p, v.c, ROWS - u.size + u, v.lane))
        for zero in self.entry_claims(t, near).zeros:
            self.show(zero, [near, rows], [(self.are_zero(s, t, rows, total), -ONE, {u: zero.free[2]})])
        self.page_is_clean(t, total)

    def claims_of_pages(self, tick):
        """A page's row values under the claims of its piece, times their weights."""
        s, (_, _, row, c, lane), card = tick.state, tick.state.variables, Var("card", self.cards)
        for t in (t for t in tick.tables if isinstance(t, Region)):
            v, x, claim = self.axes(t), self.labels(t.labels), Var("own claim", t.own.axes["claim"])
            zs = {
                (i, n): self.readings[id(taken)]
                for i, piece in enumerate(t.members)
                for n, taken in enumerate(piece.claims.values())
            }
            V, vs = define(
                "weights of claims",
                [x.k, claim, v.a, lane],
                *(tie(x.k, i) * tie(claim, n) * z.weights for (i, n), z in zs.items()),
            ), [card, claim, x.page, row]
            Z = define(
                "z",
                vs,
                (
                    tie(card, (v.side, c))
                    * x.kind(x.page, x.k)
                    * V(x.k, claim, v.a, lane)
                    * s.wide[t]((v.side, x.page, v.a), c, row, lane)
                ).sum(v.side, c, x.k, v.a, lane),
            )
            thetas, terms, alike = [], [], []
            for (i, n), z in zs.items():
                (_, j1, j2, _), r, y = z.claim.free, Var("r", z.shape[3]), x.pieces[i]
                theta, term = self.gathered(z, z.claim.free)
                alike.append(
                    self.show(
                        equal(z(card, j1, j2, r), (y.L(x.page, (j1, j2)) * Z(card, n, x.page, r)).sum(x.page)),
                        [z, Z, y.kind, V, self.near(t.members[i]), s.kinds[t.members[i]]],
                    )
                )
                thetas.append((y, (j1, j2), (tie(claim, n) * tie(row, r) * theta(card, j1, j2, r)).sum(r)))
                terms.append(term)
            theta = veil(define("weights on z", vs, *((y.L(x.page, j) * w).sum(*j) for y, j, w in thetas)))
            part = self.summand(
                t.product,
                dict(zip(("card", "claim", "page", "row"), vs)),
                [],
                [theta(*vs), Z(*vs)],
                old=terms,
                by=[theta, *alike],
            )
            s.own[t] = SimpleNamespace(part=part, vs=vs, V=V, Z=Z, zs=zs, theta=theta, thetas=thetas)

    def on_kinds(self, tick, t):
        if not isinstance(t, Region):
            return super().on_kinds(tick, t)
        s, v, x, own = tick.state, self.axes(t), self.labels(t.labels), tick.state.own[t]
        first = [*s.kinds].index(t.members[0])
        own.k = [define("k", [x.k], w.at({s.table: first + x.k})) for w in (s.of_Q * s.on_square, s.of_l * s.on_total)]
        own.on_page = [
            define("k of pages", [x.page], *(x.kind(x.page, i) * w(i) for i in range(x.k.size))) for w in own.k
        ]
        return *(w(v.j1) for w in own.on_page), v.digits, [*own.on_page, *own.k]

    def own_lanes(self, tick, lanes):
        s, products, by = tick.state, [], []
        for t, own in s.own.items():
            v, x, (card, claim, page, _), part = self.axes(t), self.labels(t.labels), own.vs, own.part
            own.v = define(
                "v",
                [page, v.a, v.lane],
                (part.coefs[1] * part.eq(claim) * x.kind(page, x.k) * own.V(x.k, claim, v.a, v.lane)).sum(x.k, claim),
            )
            own.omega = part.eq(page).at({page: v.j1})
            products.append(
                ([s.on_z[t].on_card, own.omega, own.v(v.j1, v.a, lanes)], [s.f[t](v.digits, v.c, lanes)], v.digits)
            )
            by += own.v, own.Z
        return products, by

    def own_on_u(self, tick, t, part, others, is_u, over_lanes):
        s, v, x, own = tick.state, self.axes(t), self.labels(t.labels), tick.state.own[t]
        (card, claim, page, row), first = own.vs, own.part
        wa = define(
            "weights on a",
            [x.k, v.a],
            *(
                tie(x.k, i) * first.coefs[1] * first.eq(claim).at({claim: n}) * over_lanes(z)
                for (i, n), z in own.zs.items()
            ),
        )
        on_side = part.coefs[0] * part.at_point(s.on_z[t].on_card)
        W = define(
            "weights on u",
            [v.p],
            (tie(v.p, v.digits) * on_side * own.omega * x.kind(v.j1, x.k) * wa(x.k, v.a)).sum(*v.digits, x.k),
        )
        self.trade(
            self.trade(part.terms, [(W(v.p) * s.us[t](v.p)).sum(v.p)], by=[is_u, W, wa, own.v, own.V]),
            [self.with_u(t, W)],
            by=[s.laid[t]],
        )

        u = yield "reduced", tick.u.buffer
        (on, u_row, col), (_, i), G = u.at, self.in_block(), self.p.block
        run = gcd(t.blocks, start := t.first // G, self.F.engine.u_grain // i.size)
        which, upper, lower, high = variables(part=3, upper=t.blocks // run, lower=run, high=col.size // i.size // run)
        ks, m = u.coins(col), log2(i.size)
        eqs = [u.eq(on), eq_at(ks, i), eq_at(ks[m:], lower), eq_at(ks[m + log2(run) :], high)]
        at = (tick.u.offset // i.size + start) // run + tick.numbers // G // run * v.side + aff((page, upper))
        coarse = define(
            "coarse point", [v.side, page, upper], (tie((u_row, high), at) * u.eq(u_row) * eqs[3]).sum(u_row, high)
        )
        on_page = define(
            "weights on pages",
            [which, upper, page],
            tie(which, 0) * tie(upper, 0) * first.eq(page),
            (tie(which, 1) * coarse(v.side, page, upper) * on_side * first.eq(page)).sum(v.side),
            (tie(which, 2) * coarse(v.side, page, upper)).sum(v.side),
        )
        folded = define(
            "weights on a",
            [x.k, upper],
            (tie(v.a, (upper, lower, on, i)) * u.coefs[1] * product(eqs[:3]) * wa(x.k, v.a)).sum(v.a, lower, on, i),
        )
        both = define("k", [x.k], *(y.coefs[1] * z.coefs[0] * w(x.k) for y, z, w in zip((u.squares, u), others, own.k)))
        at_z = [
            (tie(x.a, y.at) * tie(y.vs, j) * y.masks * first.coefs[0] * first.eq(card, claim, row) * w).sum(
                *y.vs, *j, card, claim, row
            )
            for y, j, w in own.thetas
        ]
        weights = define(
            "weights on addresses",
            [which, upper, x.a],
            *(tie(which, 0) * tie(upper, 0) * w for w in at_z),
            *((tie(which, n) * x.K(x.a, x.k) * w).sum(x.k) for n, w in ((1, folded(x.k, upper)), (2, both(x.k)))),
        )
        apart = self.show(
            equal(u.eq(col).at({col: (high, lower, i)}), product(eqs[1:])), product([u.eq(col), *eqs[1:]]).leaves
        )
        on_kind = [
            (on_page(n, upper, page) * x.kind(page, x.k) * w).sum(upper, page, x.k)
            for n, w in ((1, folded(x.k, upper)), (2, both(x.k)))
        ]
        self.trade(self.held(W), on_kind[:1], by=[W, folded, on_page, coarse, apart])
        summed = [
            self.show(
                equal(w(page), (x.kind(page, x.k) * k(x.k)).sum(x.k)),
                [w],
                [(self.in_ranges(x.k, [1] * x.k.size), (x.kind(page, x.k) * k(x.k)).sum(x.k))],
            )
            for w, k in zip(own.on_page, own.k)
        ]
        if (short := [*u.squares.at][1]) is not u_row:
            summed.append(
                self.show(
                    equal(u.squares.eq(short), u.eq(u_row).at({u_row: short})),
                    (u.squares.eq(short) * u.eq(u_row)).leaves,
                )
            )
        self.trade(
            self.held(*own.on_page),
            on_kind[1:],
            by=[*summed, both, on_page, coarse, apart, *map(self.adds_to_one, product(eqs[:3]).leaves)],
        )
        self.addressed[t] = (
            dict(part=which, upper=upper),
            on_page,
            weights,
            [first.terms[0], *on_kind],
            [own.theta, x.kind, *(y.L for y in x.pieces), on_page],
        )

    # Copies

    @cache
    def within_pages(self, t):
        """The draws of a page, on (side and page, draw, a), and the equation that brings them out."""
        M, n = self.picks[t], self.axes(t).side.size * t.shape[0]
        j, i, k, a = variables(j=n, i=M.shape[0] // n, k=n, a=t.shape[1])
        own, (both, total, _), (d, p) = (
            define("draws of a page", [j, i, a], M((j, i), (j, a))),
            self.one_hot(M),
            variables(d=M.shape[0], p=M.shape[1]),
        )
        own.runs = self.show(
            equal(M((j, i), (k, a)), tie(j, k) * own(j, i, a)), by=[own], adding=[(self.in_runs(M, j, i, k, a), -ONE)]
        )
        own.total = self.show(equal(own(j, i, a).sum(a), ONE), [own.runs], [(total, -ONE, {d: (j, i)})])
        own.twice = self.show(twice(lambda _, a: own(j, i, a), i, a), [own, both])
        return own

    def drawn(self, copy):
        return self.picks_of(copy.source) if hasattr(copy, "region") else super().drawn(copy)

    @cache
    def picks_of(self, t):
        """The draws from a piece. Where it is dead, they pick a = 0. Their .N lies on (side, chunk, draw, a)."""
        v, y, own, page = self.axes(t), self.piece_of(t), self.within_pages(t.region), self.labels(t.region.labels).page
        q, vs = Var("q", own.shape[1]), (v.side, (v.j1, v.j2))
        N = define(
            "draws of a chunk",
            [v.side, y.j, q, v.a],
            (y.L(page, y.j) * own((v.side, page), q, v.a)).sum(page),
            tie(v.a, 0),
            -tie(v.a, 0) * y.live(y.j),
        )
        N.total = self.show(equal(N(v.side, y.j, q, v.a).sum(v.a), ONE), [N, own.total, y.alive, y.total])
        N.twice = self.show(twice(lambda _, a: N(v.side, y.j, q, a), q, v.a), [N, y.once, own.twice, y.alive, y.bit])
        N.paged = self.show(
            equal(y.L(page, y.j) * N(v.side, y.j, q, v.a), y.L(page, y.j) * own((v.side, page), q, v.a)),
            [N, y.once, y.alive],
        )
        d = Var("d", v.side.size * y.j.size * q.size)
        M = self.picks[t] = define(
            f"draw from {t.name}",
            [d, v.p],
            (tie(d, (v.side, v.j1, v.j2, q)) * tie(v.p, v.digits) * N(*vs, q, v.a)).sum(*v.digits, q),
        )
        M.N, M.hot = N, [
            self.show(twice(M, d, v.p), [M, N.twice]),
            self.show(equal(M(d, v.p).sum(v.p), ONE), [M, N.total]),
            None,
        ]
        source, copy = (self.alive_at(t, n) for n in (v.p.size, d.size))
        M.alive = self.show(equal((M(d, v.p) * source(v.p)).sum(v.p), copy(d)), [M, source, copy, N.total])
        return M

    def one_hot(self, M):
        return getattr(M, "hot", None) or super().one_hot(M)

    def setting_rule(self, table, M, X, d, *more):
        if not hasattr(M, "hot"):
            return super().setting_rule(table, M, X, d, *more)
        rule = settingAt(table, M, X, d, *more)
        for need, known in zip(rule.needs[-2:], M.hot):
            self.show(need, [known])
        return rule

    @cache
    def as_source(self, copy, n=0):
        if not hasattr(copy, "region"):
            return super().as_source(copy, n)
        v, q, p = self.axes(t := copy.source), Var("draw", copy.places), Var("p", self.drawn(copy).shape[0])

        def moved(leaf, *rest):
            return (tie(p, (v.side, q)) * self.entry(leaf, v.side, v.c, q.aff, *rest)).sum(v.side, q)

        leaf, theirs = define(
            copy.name, [p, v.c, v.row, v.lane], moved(self.near(copy), v.row, v.lane)
        ), self.entry_claims(copy, self.near(copy))
        own = self.entry_claims(t, leaf)
        alike = self.show(
            equal(
                own.live(p),
                (tie(p, (v.side, q)) * theirs.live((v.side, q) if theirs.live.shape[0] == p.size else q)).sum(
                    v.side, q
                ),
            ),
            [own.live, theirs.live],
        )
        self.inherit(t, leaf, copy, moved, [alike])
        self.show(*own.dead, [leaf, alike, (*theirs.dead, 1)])
        return leaf

    def drawing(self, copy):
        if not hasattr(copy.handle, "region"):
            return super().drawing(copy)
        t, M, X = copy.source, self.drawn(copy.handle), self.reference(copy.source.handle)

        def entry(*index):
            card, *index = index if copy.link.card else (0, *index)
            at = [
                flat_index(axes, index[first:])
                for axes, first in ((copy.chunk, 0), (copy.along, len(copy.chunk)), (t.along, len(copy.place)))
            ]
            return self.by_halves(X, card, lambda side, _: M.N(side, *at))

        self.meanings[copy.link], self.twice[copy.link] = entry, M.N.twice
        return [M.hot[1], M, M.N.total, M.N.twice]

    def on_ticking(self, tick):
        super().on_ticking(tick)
        for copy in (t for t in tick.tables if isinstance(t, Region) and t.whole):
            t, X, s = copy.source, self.near(copy), tick.state
            v, x, own, C = self.axes(t), self.labels(t.labels), self.within_pages(t), self.as_source(copy)
            q, adding = Var("q", own.shape[1]), []
            entry = self.entry(X, v.side, v.c, aff((x.page, q)), v.row, v.lane)
            for piece, y in zip(copy.members, x.pieces):
                w, near, M, r = self.axes(piece.source), self.near(piece), self.drawn(piece), Var("r", piece.source.R)
                mine, part = self.entry(near, v.side, v.c, aff((y.j, q)), v.row, v.lane), self.as_source(piece)
                back = self.show(
                    equal(y.L(x.page, y.j) * entry, y.L(x.page, y.j) * mine), [near, s.kinds[piece], X, y.once]
                )
                cover = [(self.in_ranges(v.row, [r.size, ROWS - r.size]), -mine)] if r.size < ROWS else []
                short = self.show(
                    equal(mine, (tie(v.row, r) * part((v.side, y.j, q), v.c, r, v.lane)).sum(r)),
                    [part, *self.entry_claims(piece, near).zeros],
                    cover,
                )
                picked = (
                    tie(v.row, r)
                    * y.L(x.page, (w.j1, w.j2))
                    * own((v.side, x.page), q, v.a)
                    * self.reference(piece.source)(w.digits, v.c, r, v.lane)
                )
                claim = equal(y.on.terms[0] * entry, picked.sum(w.j1, w.j2, r, v.a))
                adding.append((self.show(claim, [y.on, back, short, self.is_copy(piece), M, M.N.paged]), -ONE))
            rows = with_rows(s.kinds[copy.blank], ROWS)
            args = dict(zip(own_variables(rows), entry.fs[0].args))
            adding += (
                self.show(equal(x.blank * entry), [rows, s.kinds[copy.blank], X], [(equal(rows(*args)), -ONE, args)]),
                -ONE,
            ), (x.cover, -entry)
            self.show_by_parts(
                self.is_copy(copy),
                {Var("d", C.shape[0]): (v.side, x.page, q)},
                by=[C, own.runs, self.reference(t).laid],
                adding=adding,
            )

    # Terms on draws

    def index_of(self, use):
        if not use.paged:
            return super().index_of(use)
        return named(
            {axis: n for axis, n in address(use.paged.base, {}, i=use.toss.n)[1].items() if axis != "chunk"}
            | use.paged.chunk
        )

    def on_page(self, use, index):
        """The page, its label at the use's chunk, and the byte."""
        y, page = self.piece_of(use.paged.piece), self.labels(use.paged.piece.region.labels).page
        return (
            page,
            y.L(page, address(lambda a: a, index, **use.paged.chunk)[0]),
            address(use.paged.base, index | {"chunk": page}, i=use.toss.n)[0],
        )

    def at_byte(self, use, index, entry):
        if not use.paged:
            return super().at_byte(use, index, entry)
        page, label, byte = self.on_page(use, index)
        return (label * entry(byte)).sum(page)

    def on_paged_use(self, use):
        self.last_use = use, *self.last_use[1:]

    def unpicked(self, use):
        """The table's further factor, and equations."""
        if not use.paged:
            return super().unpicked(use)
        y, N, index = self.piece_of(t := use.paged.piece), self.picks[t].N, named(use.paged.chunk)
        (side, _, q, a), page, j = (
            N.claim.free,
            self.labels(t.region.labels).page,
            address(lambda a: a, index, **use.paged.chunk)[0],
        )
        switch = [self.leaf_of_mask(mask.unit)(0) for mask in use.paged.masks]
        masks = [*self.masks_on(use.paged.chunk.values(), [index.get(axis, 0) for axis in use.paged.chunk]), *switch]
        own = self.within_pages(t.region)
        alive = [self.show(equal(y.L(page, j) * mask, y.L(page, j)), [y.L]) for mask in masks]
        return product(switch), [
            self.show(
                equal(N(side, j, q, a) * product(masks), (y.L(page, j) * own((side, page), q, a)).sum(page)),
                [N, y.live, *alive],
            ),
            own,
            *alive,
        ]

    def hidden_bytes(self, toss, part, total, vs, uses):
        """The weights on bytes, at the point, become weights on addresses."""
        ks, (times, groups, sides), by_region = (
            tuple(k for v in vs[::-1] for k in part.coins(v)),
            toss.axes.values(),
            {},
        )
        old = self.trade(
            part.terms[1:],
            [(part.coefs[1] * part.eq(*vs) * -t.at({total.claim.free[0]: vs})).sum(*vs) for t in total.claim.terms[1:]],
            by=[total],
        )
        point = define("point of bytes", [b := Var("byte", toss.n)], (tie(b, vs) * part.eq(*vs)).sum(*vs))
        for use, term in zip(uses, old):
            by_region.setdefault(use[0].paged.piece.region, []).append((*use, term))
        for t, own in by_region.items():
            x, pitch = self.labels(t.labels), t.blocks * toss.in_block["group"]
            run = gcd(pitch, t.shape[1] // toss.g, t.first // toss.g, groups, 2**40)
            again, upper, lower, side, high, low = variables(
                any_again=times,
                upper=pitch // run,
                lower=run,
                side=sides,
                high=toss.n // (run * sides),
                low=run * sides,
            )
            eqs = eq_at(ks, low), eq_at(ks[log2(low.size) :], high)
            on_page = define(
                "weights on pages",
                [again, upper, x.page],
                eqs[1].at({high: t.first // toss.g // run + groups // run * again + aff((x.page, upper))}),
            )
            apart = self.show(equal(point((high, low)), product(eqs)), [point, *point.reads, *product(eqs).leaves])
            terms, new = [], []
            for use, index, weights, term in own:
                y, (page, label, byte) = self.piece_of(use.paged.piece), self.on_page(use, index)
                j, group = (address(lambda a: a, index, **axes)[0] for axes in (use.paged.chunk, use.paged.groups))
                [term] = self.trade(
                    [term],
                    [(part.coefs[1] * label * point(byte) * product(weights)).sum(page, *index.values())],
                    by=[point],
                )
                vs = again, (g := Var("any group", group.most + 1)), y.j, side.moved(LEVEL)
                flat = define(
                    "weights on groups",
                    vs,
                    (
                        product(map(tie, vs, (index.get("again", 0), group, j, side)))
                        * part.coefs[1]
                        * product(weights)
                    ).sum(*index.values()),
                )
                byte = sides * (t.first // toss.g + groups * again + pitch * page + g) + vs[3]
                [term] = self.trade([term], [(flat(*vs) * y.L(page, y.j) * point(byte)).sum(page, *vs)], by=[flat])
                W = define(
                    "weights on chunks",
                    [again, upper, y.j],
                    (tie((upper, lower), g) * eqs[0].at({low: (lower, side)}) * flat(*vs[:3], side)).sum(
                        lower, g, side
                    ),
                )
                new += self.trade(
                    [term],
                    [
                        (W(again, upper, y.j) * on_page(again, upper, page) * y.L(page, y.j)).sum(
                            again, upper, page, y.j
                        )
                    ],
                    by=[W, on_page, apart],
                )
                terms.append((tie(x.a, y.at) * y.masks * W(again, upper, y.vs)).sum(*y.vs))
            self.addressed[toss, t] = (
                dict(again=again, upper=upper),
                on_page,
                define("weights on addresses", [again, upper, x.a], *terms),
                new,
                [y.L for y in x.pieces],
            )

    # The end

    def on_addressed(self, summands, keys):
        parts = []
        for s, (t, key) in zip(summands, keys):
            x, (dims, on_page, W, old, by) = self.labels(t.labels), self.addressed.pop(key)
            M = define(
                "pages by address", [*(vs := dims.values()), x.a], (on_page(*vs, x.page) * x.L(x.page, x.a)).sum(x.page)
            )
            parts.append(
                (
                    x,
                    vs,
                    on_page,
                    M,
                    self.summand(s, dims | dict(address=x.a), [W(*vs, x.a)], [M(*vs, x.a)], old=old, by=[W, M, *by]),
                )
            )
        yield s
        for x, vs, on_page, M, part in parts:
            (d, sub), weights, labelled = (
                x.parts[x.page],
                define("weights on pages", [x.page], (part.eq(*vs) * on_page(*vs, x.page)).sum(*vs)),
                self.labels_at(x.L, part.coins(x.a)),
            )
            self.trade(
                part.terms,
                [(part.coefs[0] * weights((d, sub)) * -labelled.terms[1]).sum(d, sub)],
                by=[M, weights, labelled],
            )

    @cache
    def labels_at(self, L, ks):
        """The claim that eq at a page's address is a product over the label's bits."""
        [bundled], (_, a) = L.reads, L.claim.free
        [E], (d, y) = bundled.reads, bundled.claim.free
        sub, side = variables(in_bundle=a.size // y.size, of_bit=2)
        factors = [
            define("bit of a label", [d], (E(d, b, side) * bit(k, 0, side)).sum(side))
            for b, k in enumerate(ks[log2(sub.size) :])
        ]
        value, eqs = define("eq of a label", [d], product(f(d) for f in factors)), (
            eq_leaf(ks, a.size)(a),
            eq_at(ks, sub),
        )
        return self.show(
            equal((L((d, sub), a) * eqs[0]).sum(a), value(d) * eqs[1]),
            [L, bundled, value, *factors, *product(eqs).leaves],
        )
