# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The carry of implicit sums, and steps 1 and 2 of a run up to U (spec/LONG.md, sections 2 and 5)."""

from functools import cached_property
from types import SimpleNamespace

from plan.moves import fields, rules
from plan.moves.fields import ints, two
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import LEVEL, EXACT, ONE, Claim, Var, define, equal, in_field, product, tie, variables
from plan.moves.tensors import flat_index
from plan.program import log2
from plan.tensors import Term, size

LOW, LIMB = 64, 42  # as in plan/chain


def eq_or_one(ks, n):
    return eq_leaf(tuple(ks), n) if n > 1 else lambda *_: ONE


def with_claims(*leaves):
    return [x for x in leaves if hasattr(x, "claim")]


class Folds:
    """A part of the late equation's schedule."""

    @cached_property
    def carried_folds(self):
        return []

    @cached_property
    def riders(self):
        return set()

    cells_left = None

    def on_reduced(self, array, source):
        if source.buffer in self.residues:
            self.leaves[array.buffer] = self.residues[source.buffer]

    def on_carry(self, r, claims, point):
        rows, heads, features = (self.vars(axes) for axes in (r.tokens, r.heads, r.features))
        m, band, i, n, d = variables(
            m=r.g,
            band=size(r.tokens) // r.g,
            head_and_band=size(r.tokens) // r.g * size(r.heads),
            its_total=len(r.totals),
            any_feature=size(r.features),
        )
        eqs = {axis: self.meanings[leaf] for axis, leaf in point.items()}
        ks = [k for axis in reversed(r.tokens) if axis.size > 1 for k in eqs[axis].point]
        on_m, on_band = eq_leaf(tuple(ks[: log2(r.g)]), r.g), eq_or_one(ks[log2(r.g) :], band.size)
        a = define(
            "on bands",
            [i],
            (
                tie(i, (*heads, band))
                * product(eqs[axis](self.var(axis)) for axis in r.heads if axis.size > 1)
                * on_band(band)
            ).sum(*heads, band),
        )

        def weights(kind):
            own = [claim for claim in claims if claim.factors[0][0].kind == kind]
            terms = [
                Term(x.coef, tuple(f for f in x.factors[1:] if f[0] not in point.values())).times(
                    Term(x.factors[0][0].unit, ())
                )
                for x in own
            ]
            return [self.term(term, self.naming(r.features)) for term in terms]

        c0 = define("on totals", [n], *(tie(n, k) * t for k, kind in enumerate(r.totals) for t in weights(kind)))
        c = define("on features", [d], *((tie(d, features) * t).sum(*features) for t in weights("mix")))
        sums = {leaf.kind: leaf for leaf in self.F.parts if getattr(leaf, "region", None) is r}
        inner = [
            (
                int(1 / leaf.unit)
                * a((*heads, band))
                * tie(rows, (band, m))
                * (c0(r.totals.index(kind)) if kind in r.totals else c(features))
                * self.long(leaf)(*self.naming(leaf.axes).values())
            ).sum(*heads, band, *rows, *features * (kind == "mix"))
            for kind, leaf in sums.items()
        ]
        terms = self.trade(
            list(map(self.take_term, claims)),
            [(on_m(m) * t).sum(m) for t in inner],
            by=[on_m, *with_claims(on_band), a, c0, c, *eqs.values()],
        )
        self.carried_of[r] = x = SimpleNamespace(
            region=r,
            m=m,
            band=band,
            on_m=on_m,
            a=a,
            c0=c0,
            c=c,
            sums=sums,
            inner=inner,
            terms=terms,
            age=len(self.since),
        )
        self.residues.update(
            {r.carried.on_m.buffer: on_m, r.carried.a.buffer: a, r.carried.c0.buffer: c0, r.carried.c.buffer: c}
        )
        self.carried_folds.append(x)

    def carried_value(self, value_of, words):
        """With advice each card carries a number of its own, and V is their sum."""
        if not self.F.engine.advice:
            return value_of(self.committed_number(words))
        card = Var("card of a number", self.cards)
        return value_of(self.committed_number(words), card).sum(card)

    def end_folds(self, value_of, unit):
        for x in self.carried_folds:
            numbers = [
                2 ** (unit + 8 * LOW * i) * self.carried_value(value_of, words)
                for i, words in enumerate(x.region.carried.numbers)
            ]
            with in_field(EXACT):
                x.said, x.numbers = Claim([*x.terms, *(-t for t in numbers)]), numbers
            [said] = self.infer(fields.down(x.said))
            self.trade(
                [self.aged(x.age, t) for t in x.terms],
                [self.aged(x.age, t) for t in numbers],
                adding=[(said, -self.aged(x.age, ONE))],
            )
        if (c := self.cells_left) and hasattr(c, "lots"):
            b = define("weights", [place := c.on_place.claim.free[0]], self.aged(c.age, c.on_place(place)))
            c.claims = [(r(*r.claim.free), b(place), entry, c) for _, r, entry in c.lots]
            self.trade(
                [self.aged(c.age, t) for t in c.term],
                [(t := a * b * fields.parities(entry)).sum(*t.free) for a, b, entry, _ in c.claims],
                by=[b],
            )
        elif c:
            b = define("weights", [place := c.on_place.claim.free[0]], self.aged(c.age, c.on_place(place)))
            c.claim = c.on_rows(*c.on_rows.claim.free), b(place), c.entry, c
            self.trade(
                [self.aged(c.age, c.term)],
                [(t := c.claim[0] * c.claim[1] * fields.parities(c.entry)).sum(*t.free)],
                by=[b],
            )

    # Step 1

    def on_take_back(self, r, coin, s):
        x, coin = self.carried_of[r], self.array(coin)
        old = self.join(fields.here(x.by_keys), coin)[: len(x.on_pairs)]
        x.fold = define("fold", [x.m], *x.on_pairs)
        x.part = self.summand(s, {"m": x.m}, [coin * x.on_m(x.m)], [x.fold(x.m)], old=old, by=[x.fold])

    def on_keys(self, run, s, t):
        S, xs = self.stacked(run), [self.carried_of[r] for r in run.regions]
        f, c = S.flat, S.tiling
        card, seat, layer, key, band, m = c.card, c.seat, f.layer, f.vs[3], c.band, c.m
        y = run.late_moves = SimpleNamespace(vs=(card, seat, layer, key), on_m=xs[0].part.weights(m), curves=[])
        first = 0
        for hi, _ in run.curves:
            j = Var("piece of a curve", len(hi))
            y.curves.append((first + j, self.exact_numbers(tuple(hi), (len(hi),))(j), j))
            first += len(hi)
        y.on_band = define(
            "on bands",
            [card, seat, layer, band],
            *(tie(layer, i) * x.part.coefs[0] * x.a((seat, card, band)) for i, x in enumerate(xs)),
        )
        y.by_key = [
            define(
                "by key",
                y.vs,
                (
                    y.on_band(card, seat, layer, band)
                    * y.on_m(m)
                    * hi
                    * ints(f.low)(layer, (seat, card), (band, m), key, at)
                ).sum(band, m, j),
            )
            for at, hi, j in y.curves
        ]
        old, stack, flats = [t for x in xs for t in x.part.terms], [], []
        for i, (x, own) in enumerate(zip(xs, f.layers)):
            heads, keys = self.vars(own.region.heads), self.vars(own.s.keys)
            apart = {
                v: v.moved(LEVEL) for v in heads if v in (seat, card)
            }  # Regions by heads have the card among them.
            heads = tuple(apart.get(v, v) for v in heads)
            stack.append(
                (tie(layer, i) * tie(key, keys) * tie((seat, card), heads) * x.at_key.at(apart)).sum(*keys, *heads)
            )
            flats += self.infer(fields.alike(own.is_flat[-1]))
        y.W, dims = define("W", y.vs, *stack), dict(zip(("card", "seat", "layer", "key"), y.vs))
        new = [(y.by_key[0](*y.vs) * y.W(*y.vs)).sum(*y.vs)]
        if t:
            on_other = define("on layers", [layer], *(tie(layer, i) * x.c0(1) for i, x in enumerate(xs)))
            new.append((y.by_key[1](*y.vs) * on_other(layer)).sum(*y.vs))
        self.trade(old, new, by=[y.W, *y.by_key, y.on_band, *(x.fold for x in xs), *flats, *([on_other] if t else [])])
        y.parts = [self.summand(s, dims, [], [y.by_key[0](*y.vs), y.W(*y.vs)])]
        y.parts += [self.summand(t, dims, [], [y.by_key[1](*y.vs), on_other(layer)])] if t else []

    # Step 2

    def on_tiles_first(self, run, first):
        """With advice, the first sum-check takes units and bands, so that no weight has both units and tiles."""
        S, y = self.stacked(run), run.late_moves
        c, (card, *_), unit, band = S.tiling, y.vs, S.tiling.unit, S.tiling.band
        lots, new, on_unit, on_block = self.to_tiles(run)
        y.folds = [y.fold(lot, own) for lot, own in lots]
        self.riders.add(y.rider)
        by_band = define(
            "by band",
            [card, unit, band],
            *(
                (
                    ints(c.listed)((lot.first + own) * c.tile.size + c.tile, (band, c.block))
                    * on_block(c.block)
                    * fold(card, unit, own, c.tile)
                ).sum(own, c.tile, c.block)
                for (lot, own), fold in zip(lots, y.folds)
            ),
        )
        old = self.trade(
            new,
            [(on_unit(card, unit, band) * by_band(card, unit, band)).sum(card, unit, band)],
            by=[by_band, *y.folds, y.on_tile],
        )
        y.first = self.summand(
            first,
            dict(card=card, unit=unit, band=band),
            [on_unit(card, unit, band)],
            [by_band(card, unit, band)],
            old=old,
            by=[by_band],
        )
        y.on_block, y.by_band, y.own = on_block, by_band, lots

    def to_tiles(self, run):
        """The late terms, traded for a sum for each lot over its pages' tiles."""
        S, y = self.stacked(run), run.late_moves
        c, (card, seat, layer, key), (s, *t), J, m = S.tiling, y.vs, y.parts, S.piece[0], S.tiling.m
        unit, page, tile, j, band, block = c.unit, c.page, c.tile, c.j, c.band, c.block
        coefs = [s.coefs[0], t[0].coefs[0]] if t else [ONE]
        products = define(
            "products",
            [m, J],
            *((tie(J, at) * y.on_m(m) * hi * coef).sum(i) for (at, hi, i), coef in zip(y.curves, coefs)),
        )
        limbs = self.digits(products, LIMB)
        spells, k = self.m.spells(limbs), Var("k", limbs.shape[-1])
        with in_field(None):
            u_is = S.define_u(limbs, limbs.bound)
        ks = s.coins(key)
        on_key, on_block = eq_leaf(ks[: log2(run.g)], run.g), eq_or_one(ks[log2(run.g) :], band.size)
        on_unit = define(
            "on units",
            [card, unit, band],
            (
                tie(unit, (seat, layer))
                * (ONE if t else s.coefs[0])
                * s.eq(card, seat, layer)
                * y.on_band(card, seat, layer, band)
            ).sum(seat, layer),
        )
        on_tile = define(
            "on tiles",
            [card, unit, c.any],
            (ints(c.listed)(c.any, (band, block)) * on_unit(card, unit, band) * on_block(block)).sum(band, block),
        )
        under, cell = on_tile(card, unit, (page, tile)) * on_key(j), (card, unit, page, tile, j)
        unstack, u_is, *listed = (
            self.infer(fields.lift(claim, [S.bounds[a] for a in claim.leaves]))[0]
            for claim in (S.unstack, u_is, *([S.on_listed] if c.mixed else []))
        )
        old = self.trade(
            [s.terms[0], *(x.terms[0] for x in t)],
            [(under * products(m, J) * ints(S.low)(card, unit, page, (tile, j), m, J)).sum(*cell, m, J)],
            by=[
                *y.by_key,
                unstack,
                *listed,
                on_tile,
                on_unit,
                products,
                on_key,
                *with_claims(on_block),
                s.weights(key),
            ],
        )
        inner = under * two(LIMB * k) * ints(S.u)(card, unit, k, page, (tile, j))
        old = self.trade(old, [inner.sum(*cell, k)], by=[u_is, (spells, 1)])
        lots = [(lot, Var("page" if run.lots[1:] else "page of the lot", lot.pages)) for lot in run.lots]
        new = [inner.at({page: lot.first + own}).sum(card, unit, own, tile, j, k) for lot, own in lots]
        self.trade(
            old,
            new,
            adding=(
                [(*self.infer(fields.lift(self.in_ranges(page, [lot.pages for lot in run.lots]), [])), -old[0])]
                if lots[1:]
                else []
            ),
        )
        y.lots, y.on_key, y.k, y.age, y.on_tile = [], on_key, k, len(self.since), on_tile
        y.fold = lambda lot, own: define(
            "fold",
            [card, unit, own, tile],
            (two(LIMB * k) * on_key(j) * ints(S.u)(card, unit, k, lot.first + own, (tile, j))).sum(k, j),
        )
        y.rider = s.terms[1]
        return lots, new, on_unit, on_block

    def on_tiles(self, run, summands):
        S, y = self.stacked(run), run.late_moves
        c, card = S.tiling, y.vs[0]
        if getattr(y, "first", None) is None:
            lots, new, *_ = self.to_tiles(run)
            y.first = None
            for (lot, own), x, term in zip(lots, summands, new):
                fold = y.fold(lot, own)
                vs = [card, c.unit, own, c.tile]
                part = self.summand(
                    x,
                    dict(zip(("card", "unit", "page", "tile"), vs)),
                    [y.on_tile(card, c.unit, (lot.first + own) * c.tile.size + c.tile)],
                    [fold(*vs)],
                    old=[term],
                    by=[fold],
                )
                y.lots.append((lot, own, fold, part))
            self.riders.add(y.rider)
            return
        f, lots = y.first, y.own
        on_card = define("on cards", [card], f.coefs[0] * f.eq(card))
        on_tiles = [
            define(
                "on tiles at the band",
                [own, c.tile],
                (
                    ints(c.listed)((lot.first + own) * c.tile.size + c.tile, (c.band, c.block))
                    * f.eq(c.band)
                    * y.on_block(c.block)
                ).sum(c.band, c.block),
            )
            for lot, own in lots
        ]
        folds = [
            define(
                "folds at the unit", [card, own, c.tile], (f.eq(c.unit) * fold(card, c.unit, own, c.tile)).sum(c.unit)
            )
            for (lot, own), fold in zip(lots, y.folds)
        ]
        new = [
            (on_card(card) * w(own, c.tile) * x(card, own, c.tile)).sum(card, own, c.tile)
            for (lot, own), w, x in zip(lots, on_tiles, folds)
        ]
        self.trade(f.terms, new, by=[on_card, *on_tiles, *folds, y.by_band])
        for (lot, own), x, term, w, fold in zip(lots, summands, new, on_tiles, folds):
            vs = [card, own, c.tile]
            part = self.summand(
                x,
                dict(zip(("card", "page", "tile"), vs)),
                [on_card(card), w(own, c.tile)],
                [fold(*vs)],
                old=[term],
                by=[fold, *y.folds],
            )
            y.lots.append((lot, own, fold, part))
        self.riders.discard(y.rider)
        self.riders.add(rode := self.aged(y.age, y.rider))  # It rode the first sum-check too.
        y.rode = lambda: self.trade(
            [self.since[-1]().inside(rode)], [self.aged(y.age, y.rider)], by=[self.since[y.age]]
        )

    def on_cells_left(self, run):
        S, y = self.stacked(run), run.late_moves
        c, k, (card, unit, page, place, _) = S.tiling, y.k, S.vs
        on_place = define(
            "on places", [place], (tie(place, (c.tile, c.j)) * y.lots[0][3].eq(c.tile) * y.on_key(c.j)).sum(c.tile, c.j)
        )
        if y.first is not None:  # With advice each lot's weights are spelled apart.
            rows = [
                define(
                    "on rows",
                    [card, unit, k, own],
                    part.coefs[0] * part.eq(card, own) * y.first.eq(unit) * two(LIMB * k),
                )
                for lot, own, _, part in y.lots
            ]
            entries = [S.u(card, unit, k, lot.first + own, place) for lot, own, _, _ in y.lots]
            terms = [
                (r(card, unit, k, own) * on_place(place) * fields.parities(e)).sum(card, unit, k, own, place)
                for (lot, own, _, _), r, e in zip(y.lots, rows, entries)
            ]
            self.trade(
                [part.terms[0] for *_, part in y.lots],
                terms,
                by=[*rows, on_place, *(fold for _, _, fold, _ in y.lots), *y.folds],
            )
            self.cells_left = SimpleNamespace(
                age=len(self.since),
                lots=list(zip(y.lots, rows, entries)),
                on_place=on_place,
                term=terms,
                bound=S.bounds[S.u],
                run=run,
            )
        else:
            self.close_cells_left(run, S, y, c, k, card, unit, page, place, on_place)
        self.term_on_W(run, S, y)

    def close_cells_left(self, run, S, y, c, k, card, unit, page, place, on_place):
        on_rows = define(
            "on rows",
            [card, unit, k, page],
            *(
                (tie(page, lot.first + own) * part.coefs[0] * part.eq(card, unit, own) * two(LIMB * k)).sum(own)
                for lot, own, _, part in y.lots
            ),
        )
        entry = S.u(card, unit, k, page, place)
        term = (on_rows(card, unit, k, page) * on_place(place) * fields.parities(entry)).sum(card, unit, k, page, place)
        self.trade(
            [part.terms[0] for *_, part in y.lots], [term], by=[on_rows, on_place, *(fold for _, _, fold, _ in y.lots)]
        )
        self.cells_left = SimpleNamespace(
            age=len(self.since),
            on_rows=on_rows,
            on_place=on_place,
            entry=entry,
            term=term,
            bound=S.bounds[S.u],
            run=run,
        )

    def term_on_W(self, run, S, y):
        """The term on W parts by layer."""
        card = S.vs[0]
        (_, seat, layer, key), s, new = y.vs, y.parts[0], []
        for i, x in enumerate(self.carried_of[r] for r in run.regions):
            r, head, ks = x.region, Var("any_head", size(x.region.heads)), s.coins(key)
            x.on_head = define(
                "on heads",
                [head],
                (
                    tie(head, (seat, card))
                    * self.aged(y.age, s.coefs[1])
                    * s.eq(seat, card)
                    * s.eq(layer).at({layer: i})
                ).sum(seat, card),
            )
            x.on_axes = {}
            for axis in reversed(r.tokens):
                x.on_axes[axis], ks = eq_or_one(ks[: log2(axis.size)], axis.size), ks[log2(axis.size) :]
            names = self.naming(r.tokens + r.heads)
            x.on_W = (
                x.on_head(self.vars(r.heads))
                * product(eq(names[a]) for a, eq in x.on_axes.items())
                * x.W(*names.values())
            ).sum(*filter(None, names.values()))
            new.append(x)
        if y.first is not None:
            y.rode()
        self.trade(
            [self.aged(y.age, s.terms[1])],
            [x.on_W for x in new],
            by=[y.W, s.weights(key), *(a for x in new for a in (x.on_head, *with_claims(*x.on_axes.values())))],
        )

    def on_claim_on_W(self, r, given):
        x, (on_head, *others) = self.carried_of[r], given
        self.meanings[on_head] = lambda *index: x.on_head(flat_index(r.heads, index))
        self.meanings.update(zip(others, x.on_axes.values()))
        self.expect([x.on_W], [self.m.definition(a) for a in (x.W, self.long(self.pairs(r).seen, False))])


class Carry:
    @cached_property
    def carried_of(self):
        return {}

    """The first equation's side."""
    returning = ()

    @cached_property
    def residues(self):
        """By buffer, those of an earlier prime."""
        return {}

    def residues_in(self, a):
        for leaf in (leaf for term in a.terms for leaf, _ in term.factors if hasattr(leaf, "given")):
            self.meanings[leaf] = lambda *index, leaf=leaf: self.residues[leaf.given.buffer].of(
                flat_index(leaf.axes, index)
            )

    def on_run_returns(self, run):
        self.returning = run.regions

    def further_claims(self):
        regions, self.returning = self.returning, ()
        return [self.by_keys(self.carried_of[r]) for r in regions]

    def by_keys(self, x):
        """The carried claim as a sum over pairs. It gives the claim on the implicit sums, once the rule on the folded values holds."""
        r, own, first = x.region, self.pairs(x.region), 0
        names, rule = self.naming(r.tokens + r.heads + r.features), getattr(r, "keys_rule", None)
        rows, heads, keys, features = (self.vars(axes) for axes in (r.tokens, r.heads, own.s.keys, r.features))
        seen = self.long(own.seen, False)
        folded = (
            [self.exact_term(term, names, False) for term in r.keys.terms]
            if rule
            else [(int(1 / r.v_unit) * x.c(features) * seen(*names.values())).sum(*features)]
        )
        x.W = self.let(
            "W", [names[a] or Var(f"only {n}", 1) for n, a in enumerate(r.tokens + r.heads)], x.c0(0), *folded
        )
        x.at_key, x.on_pairs = x.W(*(own.names[a] for a in own.s.keys + r.heads)), []
        for (hi, _), w in zip(r.run.curves, (x.at_key, x.c0(1) if r.run.curves[1:] else None)):
            j = Var("piece of a curve", len(hi))
            term = (
                x.a((*heads, x.band))
                * tie(rows, (x.band, x.m))
                * self.exact_numbers(tuple(hi), (len(hi),))(j)
                * ints(own.low)(*own.at, first + j)
                * w
            )
            x.on_pairs.append(term.sum(*heads, x.band, *rows, *keys, j))
            first += len(hi)
        with in_field(EXACT):
            x.by_keys = Claim([*((x.on_m(x.m) * t).sum(x.m) for t in x.on_pairs), *(-t for t in x.numbers)])
            by = [self.definition(a) for a in (x.W, seen, *(self.long(a, False) for a in x.sums.values()))]
            if rule and not hasattr(rule, "claim"):  # It joins later.
                self.residues_in(rule)
                rule.claim = self.exact_claim(rule, False)
            if rule:
                by += [
                    self.definition(self.long(leaf, False))
                    for term in r.keys.terms
                    for leaf, _ in term.factors
                    if leaf.name == "sum"
                ] + [rule.claim]
            self.show(x.said, by, [(x.by_keys, -ONE)])
            self.show_back(x, by)
        return x.by_keys

    def show_back(self, x, by):
        pass

    def close_cells(self, a, b, term, c):
        if hasattr(c, "lots"):
            c.ons = [*getattr(c, "ons", []), (a, b, term)]
            c.run.on_u, c.run.cells_left = c.ons, c
            return
        c.run.on_u = a, b, term

    def on_fold_u(self, run):
        S, (a, b, term) = self.stacked(run), run.on_u
        (card, unit, page, place, _), k, i = S.vs, run.late_moves.k, Var("i", run.U.size)
        S.on_rows, S.U = a.leaves[0], define(
            "U", [place], (tie(place, (card, i)) * self.array(run.U, card=card, place=i)).sum(card, i)
        )
        S.U_is = equal(S.U(place), (a * S.u(card, unit, k, page, place)).sum(card, unit, k, page))
        self.folded_u(run, S)
        self.unfold(self.trade([term], [(b * S.U(place)).sum(place)], adding=[(S.U_is, b.sum(place))]), S.U)

    def on_fold_u_words(self, run, words):
        """With advice, the closing's terms on u by lot become one on U, which rides a sum-check on its words."""
        S, ons = self.stacked(run), run.on_u
        (card, unit, page, place, _), k, i = S.vs, run.late_moves.k, Var("i", run.U.size)
        b = ons[0][1]
        S.on_rows = define(
            "on rows",
            [card, unit, k, page],
            *(
                (tie(page, lot.first + own) * a).sum(own)
                for ((lot, own, _, _), _, _), (a, _, _) in zip(run.cells_left.lots, ons)
            ),
        )
        S.U = define("U", [place], (tie(place, (card, i)) * self.array(run.U, card=card, place=i)).sum(card, i))
        S.U_is = equal(
            S.U(place), (S.on_rows(card, unit, k, page) * S.u(card, unit, k, page, place)).sum(card, unit, k, page)
        )
        self.folded_u(run, S)
        [old] = self.trade(
            [term for *_, term in ons], [(b * S.U(place)).sum(place)], adding=[(S.U_is, b.sum(place))], by=[S.on_rows]
        )
        s = (yield "ride", words)["s"]
        part = self.summand(
            s, dict(card=card, i=i), [(tie(place, (card, i)) * b).sum(place)], [S.U((card, i))], old=[old]
        )
        yield s
        self.unfold(part.terms, S.U)

    def folded_u(self, run, S):
        pass

    # Claims that reach a hashed table before its tick

    @cached_property
    def sooner(self):
        return {}

    def row_values(self, t, taken, wa, wl):
        if t in self.nears:
            return super().row_values(t, taken, wa, wl)
        if id(taken) not in (own := self.sooner.setdefault(t, {})):
            v = self.axes(t)
            term = tie(v.card, (v.side, v.c)) * wa * wl * self.reference(t)(v.digits, v.c, v.row, v.lane)
            own[id(taken)] = (
                define(f"z of {t.name}", [v.card, v.j1, v.j2, v.row], term.sum(v.side, v.c, v.a, v.lane)),
                taken,
                wa,
                wl,
            )
        return own[id(taken)][0]

    def recut(self, t):
        return [self.natural(t, self.near(t.handle) if t.handle in self.nears else self.reference(t.handle))] * 2

    def on_root_A(self, tick):
        super().on_root_A(tick)
        for t in tick.tables:
            for old, *how in self.sooner.pop(t, {}).values():
                new = self.row_values(t, *how)
                same = self.show(rules.same(old, new, old.claim.free), [old, new, self.same(t)])
                self.trade(terms := self.held(old), [rules.renamed(term, {old: new}) for term in terms], by=[same])
