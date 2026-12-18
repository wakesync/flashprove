# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The term on e, down to the function's tables (to_squares in plan/chain, and run.py, link.py and total.py in functions/far)."""

from functools import cache, cached_property, partial
from types import SimpleNamespace

from plan.moves.chain.carry import eq_or_one, with_claims
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import ONE, Claim, Term as KernelTerm, Var, aff, clear, define, equal, tie, variables
from plan.moves.tensors import flat_index, leaves_of, live
from plan.program import log2
from plan.tensors import Term, Virtual, size


def is_reading(leaf):
    return hasattr(leaf, "states")


class Links:
    # To squares

    def on_term_on_e(self, run, on_unit, on_half, on_page, on_place):
        run.link_moves = SimpleNamespace()

    def on_e_by_places(self, s, run):
        S, y = self.stacked(run), run.link_moves
        (card, unit, page, place, _), c, h = S.vs, S.tiling, Var("k", 2)
        term, (y.on_unit, y.on_half, y.on_page, on_place) = S.on_e
        y.fold = define(
            "fold of e",
            [c.tile, c.j],
            (y.on_unit * y.on_half * y.on_page * S.e(card, unit, h, page, (c.tile, c.j))).sum(card, unit, h, page),
        )
        y.part = self.summand(
            s,
            {"tile": c.tile, "key": c.j},
            [on_place.at({place: (c.tile, c.j)})],
            [y.fold(c.tile, c.j)],
            old=[term],
            by=[y.fold],
        )

    def on_e_by_squares(self, s, run):
        S, y = self.stacked(run), run.link_moves
        f, c, pushes = S.flat, S.tiling, run.pushes
        (layer, head, row, key), band, block, m, j = f.vs, c.band, c.block, c.m, c.j
        h, push, which, square = variables(k=2, push=len(pushes), which=2, square=band.size**2)
        y.on_key, y.square = y.part.weights(j), square
        y.t = t = define("t", [push, which, m], (S.t(m, push, which, h) * y.on_half).sum(h))
        y.on_head = define(
            "on heads",
            [layer, head],
            (tie(head, (c.seat, c.card)) * y.on_unit.at({c.unit: (c.seat, layer)})).sum(c.seat, c.card),
        )
        weights = define(
            "on squares",
            [square],
            (c.S((c.page, c.tile), square) * y.part.coefs[0] * y.on_page * y.part.eq(c.tile)).sum(c.page, c.tile),
        )

        def exponent(gate, later, d, own):
            terms = [t(i, 0, m) * a for i, x in enumerate(pushes) for a in (d[i], x.lift * gate)] + [
                t(i, 1, m) * a for i, x in enumerate(pushes) if x.classes > 1 for a in later
            ]
            return [(tie(own, (band, m)) * a).sum(band, m) for a in terms]

        E = define(
            "flat e", f.vs, *exponent(f.gate(*f.vs), [f.cls(*f.vs)] if f.cls else [], [d(*f.vs) for d in f.d], row)
        )
        under = y.on_head(layer, head) * y.on_key(j)
        old = self.trade(
            y.part.terms,
            [
                (weights((band, block)) * under * E(layer, head, (band, m), (block, j))).sum(
                    band, block, layer, head, m, j
                )
            ],
            by=[y.fold, S.e_is, S.gate, *S.G[1:], *S.d, weights, E, t, y.on_head],
        )
        by, values, y.layers = [], [], []
        for i, x in enumerate(f.layers):
            rows, heads, keys = x.parts[row], x.parts[head], x.parts[key]
            later = [self.term(term, x.names, False) for term in x.s.later.terms] if x.G[1:] else []
            x.D = define("d under t", x.vs, *exponent(ONE, later, [d(*x.at) for d in x.plain_d], rows))
            x.wide = (
                define("wide gate", x.vs, *(self.term(term, x.names, False) for term in x.s.wide_gate.terms))
                if hasattr(x.s, "wide_gate")
                else x.gate
            )
            is_E = self.show(
                equal(E(i, heads, rows, keys), x.gate(*x.at) * x.D(*x.at)), [E, *x.is_flat, x.D, *x.d, *x.G[1:]]
            )
            x.ties = y.on_head(i, heads) * y.on_key(j) * tie(rows, (band, m)) * tie(keys, (block, j))
            x.summed = *rows, *heads, *keys, m, j
            values.append(x.ties * x.wide(*x.at) * x.D(*x.at))
            by.append(is_E)
        if layer.top:
            new = [
                t.at({layer: i}).sum(band, block, head, m, j)
                for t in [weights((band, block)) * under * E(layer, head, (band, m), (block, j))]
                for i in range(layer.size)
            ]
            old = self.trade(old, new, adding=[(self.in_ranges(layer, [1] * layer.size), -old[0])])
        new = []
        for x, term, value, is_E in zip(f.layers, old, values, by):
            [term] = self.trade(
                [term],
                [(weights((band, block)) * x.ties * x.gate(*x.at) * x.D(*x.at)).sum(band, block, *x.summed)],
                by=[is_E],
            )
            if x.wide is not x.gate:
                [term] = self.trade(
                    [term],
                    [(weights((band, block)) * value).sum(band, block, *x.summed)],
                    by=[x.gate, x.wide, self.off_tiles(c, x.s, weights)],
                )
            new.append(term)
        y.values = define(
            "e on squares",
            [square],
            *((tie(square, (band, block)) * value).sum(band, block, *x.summed) for x, value in zip(f.layers, values)),
        )
        y.terms = values
        y.part = self.summand(s, {"square": square}, [weights(square)], [y.values(square)], old=new, by=[y.values])

    @cache
    def off_tiles_at(self, c_S, weights, below, wide, cover, twice):
        bands, n = cover.shape[0], below.shape[0]
        t, band, block, outer, b, k = variables(
            any_tile=c_S.shape[0], band=bands, block=bands, outer=bands // n, band_within=n, block_within=n
        )
        [rows] = self.law(
            [],
            [
                equal(
                    (c_S(t, (band, block)) * cover(band, block)).sum(band, block),
                    c_S(t, (band, block)).sum(band, block),
                )
            ],
        )
        other = band.moved(4096), block.moved(4096)
        once = self.show(equal(c_S(t, other) * cover(*other), c_S(t, other)), [twice], [(rows, -c_S(t, other))])
        [same] = self.law(
            [], [equal(cover((outer, b), (outer, k)) * wide(b, k), cover((outer, b), (outer, k)) * below(b, k))]
        )
        index = aff((outer, b)) * bands + aff((outer, k))
        on_tile = self.show(
            equal(c_S(t, index) * wide(b, k), c_S(t, index) * below(b, k)),
            adding=[
                (once, wide(b, k), dict(zip(other, ((outer, b), (outer, k))))),
                (once, -below(b, k), dict(zip(other, ((outer, b), (outer, k))))),
                (same, -c_S(t, index)),
            ],
        )
        return self.show(equal(weights(index) * wide(b, k), weights(index) * below(b, k)), [weights, on_tile])

    def off_tiles(self, c, s, weights):
        """No weight lies where the wide gate differs."""
        return self.off_tiles_at(c.S, weights, self.data_of(s.below), self.data_of(s.wide), c.cover, c.twice)

    def on_e_by_layers(self, run):
        S, y = self.stacked(run), run.link_moves
        c, ks, n = S.tiling, y.part.coins(y.square), log2(S.tiling.band.size)
        y.on_block, y.on_band = eq_or_one(ks[:n], c.band.size), eq_or_one(ks[n:], c.band.size)
        y.block_coins, y.band_coins, y.coef = ks[:n], ks[n:], y.part.coefs[0]
        new = [
            (y.coef * y.on_band(c.band) * y.on_block(c.block) * value).sum(c.band, c.block, *x.summed)
            for x, value in zip(S.flat.layers, y.terms)
        ]
        self.trade(y.part.terms, new, by=[y.values, y.part.weights(y.square), *with_claims(y.on_band, y.on_block)])
        layer, head = S.flat.vs[:2]
        y.scaled = define(
            "on heads",
            [i := Var("layer and head", layer.size * head.size)],
            (tie(i, (layer, head)) * y.coef * y.on_head(layer, head)).sum(layer, head),
        )
        for x, term in zip(S.flat.layers, new):
            x.link_terms = {"all": ([term], [x.gate, x.D, *x.plain_d, y.scaled])}

    def on_plain_link(self, run, given, t, on_head):
        y, (push, which, m) = run.link_moves, run.link_moves.t.claim.free
        self.meanings.update(zip(given, (y.on_band, y.on_block, y.on_key)))
        self.leaves[on_head.buffer] = y.scaled
        self.leaves[t.buffer] = flat = define(
            "t", [i := Var("i", t.size)], (tie(i, (push, which, m)) * y.t(push, which, m)).sum(push, which, m)
        )
        for r in run.regions:
            self.pairs(r).link_terms["all"][1].append(flat)

    def on_link_term(self, held, kind):
        r = getattr(held, "pairs", held)
        old, by = self.pairs(r).link_terms.pop(kind)
        if part := by and hasattr(by[-1], "readings") and by.pop():
            self.unfolds = part
        self.expect(old, by)

    unfolds = None

    def on_terms(self, new, given, plain):
        if part := self.unfolds:
            self.unfolds = None
            self.expected[1].extend(
                [*(self.leaf(a) for a in leaves_of(given) if isinstance(a, Virtual) and a.array), *self.unfolding(part)]
            )
        super().on_terms(new, given, plain)

    # Readings

    @cached_property
    def state_weights(self):
        """By reading, its weights as a leaf on the states; for a stepped one, on the place in a strip and the states."""
        return {}

    def body(self, leaf, names, near, read=None):
        if not is_reading(leaf):
            return super().body(leaf, names, near, read)
        w, entry = self.state_weights[leaf], self.leaf(leaf.states, near)(
            *map(names.get, leaf.axes), state := self.var(leaf.states.state)
        )
        if len(w.shape) == 1:
            return [(w(state) * entry).sum(state)]
        strip, i = variables(any_strip=size(leaf.table.along[1:]) // w.shape[0], in_strip=w.shape[0])
        return [
            (tie(live(*map(names.get, leaf.table.along[1:])), (strip, i)) * w(i, state) * entry).sum(strip, i, state)
        ]

    @cache
    def congruence(self, leaf, ticking):
        if not is_reading(leaf):
            return super().congruence(leaf, ticking)
        old, new, index = self.leaf(leaf, False), self.leaf(leaf), self.naming(leaf.axes).values()
        return self.show(equal(old(*index), new(*index)), [old, new, self.congruence(leaf.states, ticking)])

    def plane_weights(self, form, plane):
        if not is_reading(form):
            return super().plane_weights(form, plane)
        w, planes = self.state_weights[form], form.states.field_of[1]
        k, own = variables(its_state=len(planes), any_plane=plane.size)
        return define(
            "on planes",
            [own],
            (tie(own, planes.start + k) * w(1 + k)).sum(k),
            -(tie(own, planes.start + k) * w(0)).sum(k),
        )(plane)

    def constant_of(self, form):
        return self.state_weights[form](0) if is_reading(form) else super().constant_of(form)

    def read_states(self, form, old, weights, taken, by):
        form.coefs, form.c0, form.varying = {form.states.field_of[1].stop - 1: 1}, 1, False
        self.form_claim(form, old, weights, taken, lambda: [self.leaf(form.states), *by])

    def on_implicit_claim(self, claim, weights):
        form, old = claim.factors[0][0], self.take_term(claim)
        t, by = form.table, self.folded(weights, [claim])
        names = self.naming(t.axes)
        theta, on_place, on_lane = terms = [self.term(Term(1, [f]), names) for f in weights]
        if len(self.state_weights[form].shape) == 1:
            return self.read_states(form, old, terms, (yield "read", form)["taken"], by)
        card, places, others, state = (
            self.vars([t.card]),
            self.vars(t.along),
            self.vars(t.j1 + t.j2 + t.slots + t.lanes),
            self.var(form.states.state),
        )
        w, entry = self.state_weights[form], self.leaf(form.states)(*names.values(), state)
        strip, i = variables(any_strip=size(t.along[1:]) // w.shape[0], in_strip=w.shape[0])
        tally = define("tally", vs := [*card, *places, state], (theta * on_lane * entry).sum(*others))
        public = define(
            "on places and states",
            vs[len(card) :],
            (on_place * tie(self.vars(t.along[1:]), (strip, i)) * w(i, state)).sum(strip, i),
        )
        self.steps_of[form] = lambda s: self.summand(
            s,
            {"card": card, "place": places, "state": state},
            [public(*vs[len(card) :])],
            [tally(*vs)],
            old=[old],
            by=[tally, public, self.leaf(form), *by],
        )
        inner = (yield "after_steps", form)["inner"]
        part = self.steps_of.pop(form)
        self.state_weights[inner] = part.weights(state)
        self.read_states(
            inner,
            part.terms[0],
            [theta * part.eq(*card) * part.coefs[0], part.eq(*places), on_lane],
            (yield "read", inner)["taken"],
            [tally],
        )

    @cached_property
    def steps_of(self):
        return {}

    def on_stepped(self, s, reading):
        self.steps_of[reading] = self.steps_of[reading](s)

    def on_looked(self, t, s, readings):
        """The list of readings is complete by the time of the replay."""
        part = self.link_parts[s]
        for form, kind, first in readings:
            state, v = self.var(form.states.state), part.by_kind
            if kind == "signed":
                body = [
                    (tie(state, first + v.high) * part.eq(v.high)).sum(v.high),
                    -(tie(state, first + 8 + v.high) * part.eq(v.high)).sum(v.high),
                ]
            elif kind == "low":
                self.state_weights[form] = part.weights(v.low)
                continue
            elif kind == "rank":
                body = [(tie(state, first + v.rank) * part.eq(v.rank)).sum(v.rank)]
            elif kind == "up":
                body = [(tie(first + state, v.up) * part.eq(v.up)).sum(v.up)]
            elif kind == "down":
                quarter, other = self.listed("pick", (13, 4), tuple(p % 4 for p in range(13))), Var("other down", 4)
                body = [
                    (
                        (quarter(state, v.down) * part.eq(v.down)).sum(v.down)
                        if first is None
                        else (
                            (quarter(state, other) * tie(other, 1 + v.down) * part.eq(v.down)).sum(other, v.down)
                            if first
                            else quarter(state, 0) * part.eq(v.down).at({v.down: 3})
                        )
                    )
                ]
            else:
                coarse = part.run.link_moves.coarse
                rung, i = coarse.claim.free
                behind = define("behind", [rung, state], (tie(rung + v.up, state) * part.eq(v.up)).sum(v.up))
                self.state_weights[form] = define(
                    "on states", [i, state], (coarse(rung, i) * behind(rung, state)).sum(rung)
                )
                up, index = v.up.moved(4096), self.naming(t.axes).values()
                steps, states = self.leaf(
                    next(held for held in part.run.held() if held.q is t).states[0].stepped, False
                ), self.leaf(form.states, False)
                claim = equal(
                    (steps(*index, rung, up) * part.weights(v.up)(up)).sum(up),
                    (behind(rung, state) * states(*index, state)).sum(state),
                )
                self.state_weights[form].below = [self.show(claim, [steps, behind])]
                part.readings += [form]
                continue
            self.state_weights[form] = define("on states", [state], *body)
        part.readings += [form for form, kind, _ in readings if kind != "stepped"]

    @cached_property
    def link_parts(self):
        return {}

    def unfolding(self, part):
        """The leaves that unfold a point's readings."""
        return [
            x
            for form in part.readings
            for w in [self.state_weights[form]]
            for x in (self.leaf(form), *[w, *getattr(w, "below", ())] * (not hasattr(w, "point")))
        ]

    # functions/far

    def on_link_weights(self, run):
        y, link, c = run.link_moves, run.model.link, run.model.config
        shape, within = (self.cards, c["slots"], link.strips), log2(link.length // run.g)
        b, m, i, n = variables(
            band_in_strip=2**within, m=run.g, in_strip=link.length, any_strip_of_all=shape[0] * shape[1] * shape[2]
        )
        (on_block, y.on_key_strip), (on_band, y.on_strip) = (
            (eq_or_one(ks[:within], b.size), eq_leaf(tuple(ks[within:]), n.size))
            for ks in (y.block_coins, y.band_coins)
        )
        y.splits = [y.on_band, y.on_block, y.on_strip, y.on_key_strip, *with_claims(on_band, on_block)]
        by_push = [
            define("on rows", [i], (tie(i, (b, m)) * on_band(b) * y.t(k, 0, m)).sum(b, m))
            for k in range(len(run.pushes))
        ]
        y.on_keys = define("on keys", [i], (tie(i, (b, m)) * on_block(b) * y.on_key(m)).sum(b, m))
        first, second, *rungs = (a(i) for a in by_push)
        cell, middle, lifts = 128, c["mid"], [x.lift for x in run.pushes]
        arrays = {
            run.weights["on_strip"]: y.on_strip,
            run.weights["on_key_strip"]: y.on_key_strip,
            run.weights["on_key"]: y.on_keys,
            run.on_head: y.scaled,
            run.weights["fine"]: by_push[1],
        }
        if rungs:
            from functions.far.format import STEPS

            rung = Var("rung", len(rungs) + 1)
            y.coarse = define(
                "coarse",
                [rung, i],
                -tie(rung, 0) * first,
                -cell * tie(rung, 0) * second,
                *(
                    t
                    for k, (a, below) in enumerate(zip(rungs, [first, *rungs]), 1)
                    for t in (-tie(rung, k) * a, 16 * tie(rung, k) * below)
                ),
            )
            numbers = zip(
                [first, *rungs],
                [middle // cell + lifts[0], *(x + 1 for x, _ in STEPS)],
                [*(16 * x for _, x in STEPS), -(2**12)],
            )
            y.on_row = define("on rows", [i], (middle + 1) * second, *((own + above) * a for a, own, above in numbers))
            arrays |= dict(zip(run.rungs[1:], by_push[2:]))
            y.rows = [y.on_row]
        else:
            y.coarse, on_top = define("coarse", [i], -first, -cell * second), define("on tops", [i], 2048 * first)
            y.on_row = define("on rows", [i], (middle // cell + lifts[0]) * first, (middle + lifts[1]) * second)
            arrays |= {run.weights["coarse"]: y.coarse, run.on_top: on_top}
            y.rows = [y.on_row, on_top]
        y.fine, y.by_push, y.i = by_push[1], by_push, i
        j, upper = Var("j", run.g), self.numbers(
            [int(k > n) for n in range(run.g) for k in range(run.g)], (run.g, run.g)
        )
        masked = clear(
            "masked", [m], *((upper(m, j) * y.on_key(j) * t).sum(j) for t in (c["offset"] * y.t(0, 0, m), y.t(0, 1, m)))
        )
        masked.fed = False
        band = Var("band", b.size * n.size)
        y.later = [
            on_later := define("on later keys", [], (y.on_band(band) * y.on_block(band) * masked(m)).sum(band, m)),
            masked,
        ]
        self.leaves[run.on_later.buffer] = lambda _: on_later()
        self.leaves.update({array.buffer: leaf for array, leaf in (arrays | {run.on_row: y.on_row}).items()})
        strip, low = variables(strip=link.strips, span_in_strip=run.model.T[2].size // link.strips)
        self.meanings[link.to_strip] = lambda span, strip: tie(span, aff(strip) * low.size + low).sum(low)
        y.tri = self.numbers(
            [int(k <= n) for n in range(link.strips) for k in range(link.strips)], (link.strips, link.strips)
        )

    def earlier_of(self, x):
        [(leaf, _)] = x.s.earlier.terms[0].factors
        return self.data_of(leaf)

    def on_by_position(self, given, link, array):
        strip, i = variables(any_strip=link.strips, in_strip=link.length)
        self.meanings[given] = lambda *index: (
            tie(flat_index(given.axes, index), (strip, i)) * self.array(array, i=i)
        ).sum(strip, i)

    @cache
    def strip_laws(self, wide, tri, earlier):
        """wide is tri on the strips, and 1 on a row's own block, which isn't earlier."""
        n, k = tri.shape[0], wide.shape[0] // tri.shape[0]
        strip, other, b, d, band, card, slot = variables(
            strip=n,
            other_strip=n,
            band_in_strip=k,
            block_in_strip=k,
            band=wide.shape[0],
            card=earlier.shape[0],
            slot=earlier.shape[1],
        )
        claims = (
            equal(wide((strip, b), (other, d)), tri(strip, other)),
            equal(wide(band, band), ONE),
            equal(earlier(card, slot, card, slot)),
        )
        return [self.law([], [claim])[0] for claim in claims]

    def copies(self, x, held):
        """Equations that send the copies' bits to card 0, and that live leaves a pick as it is."""
        t, names = held.copies, self.naming(held.copies.axes)
        card, *others, source, _ = names.values()
        on, far = (self.leaf(getattr(t, name), False) for name in ("on", "far"))
        same = []
        for leaf, rule in zip((on, far), held.same):
            claim = self.show(
                equal(leaf(*names.values()), leaf(0, *list(names.values())[1:])),
                adding=[(Claim(self.tensor(rule, False)), -ONE)],
            )
            same.append((claim, 0, lambda values: values[card] != aff(0)))
        other = source.moved(4096)
        once = equal(
            (on(card, *others, source, 0) * on(card, *others, other, 0)).sum(other), on(card, *others, source, 0)
        )
        return SimpleNamespace(
            picked=lambda *at: on(*at, 0),
            far=far,
            same=same if card else [],
            once=self.show(once, adding=[(Claim(self.tensor(x.s.follows[0], False)), -ONE)]),
        )

    def outer(self, x):
        """Of rows and of keys: the card, the slot and the position."""
        for axes in x.region.tokens, x.s.keys:
            card, slot, *position = [x.names[a] for a in axes]
            yield card, slot, position

    def on_join_layer(self, run, layer, on_head):
        held, y, link = run.held()[layer], run.link_moves, run.model.link
        x, [head] = self.pairs(held.pairs), variables(any_head=y.on_head.shape[1])
        x.on_head = self.leaves[on_head.buffer] = define("on heads", [head], y.scaled(layer * head.size + head))
        r, z = x.region, SimpleNamespace(run=run, y=y)
        z.rows, z.heads, z.keys = (live(*map(x.names.get, axes)) for axes in (r.tokens, r.heads, x.s.keys))
        z.strip, z.other, z.i, z.k = variables(
            strip=link.strips, other_strip=link.strips, in_strip=link.length, key_in_strip=link.length
        )
        (card, slot, position), (key_card, key_slot, key_position) = self.outer(x)
        z.on_row = tie(live(*position), (z.strip, z.i)) * y.on_strip(live(card, slot, z.strip))
        z.on_key = (
            tie(live(*key_position), (z.other, z.k))
            * y.on_key_strip(live(key_card, key_slot, z.other))
            * y.on_keys(z.k)
        )
        under, summed = x.on_head(z.heads) * z.on_row * z.on_key * x.wide(*x.at), (
            *z.rows,
            *z.heads,
            *z.keys,
            z.strip,
            z.other,
            z.i,
            z.k,
        )
        rung = y.coarse.claim.free[:-1]
        c, s = (self.leaf(a, False) for a in (x.s.c, x.s.s))
        z.scores = [
            (under * y.coarse(*rung, z.i) * c(*x.at, *rung)).sum(*summed, *rung),
            (under * y.fine(z.i) * s(*x.at)).sum(*summed),
        ]
        if rung:
            forms = [
                (a, t)
                for a, digit in zip(y.by_push[3:], x.s.tops)
                for t in [self.term(term, x.names, False) for term in digit.terms]
            ]
        else:
            forms = [(y.rows[1], self.term(term, x.names, False)) for term in x.s.tops[0].terms]
        base = [(under * a(z.i) * t).sum(*summed) for a, t in [*forms, (y.on_row, ONE)]]
        m, band = variables(m=run.g, band=y.on_band.shape[0] if hasattr(y.on_band, "shape") else 1)
        [old], _ = x.link_terms.pop("all")
        later = [self.term(term, x.names, False) for term in x.s.later.terms]
        block, j = variables(block=band.size, j=run.g)
        around = y.coef * y.on_band(band) * y.on_block(block) * x.ties * x.wide(*x.at)
        later = [
            (around * w * t).sum(band, block, *x.summed)
            for t in later
            for w in (run.model.config["offset"] * y.t(0, 0, m), y.t(0, 1, m))
        ]
        self.trade(
            [old],
            [*z.scores, *base, *later],
            by=[x.D, *x.plain_d, x.on_head, y.scaled, y.coarse, *y.rows, *y.by_push, y.on_keys, *y.splits],
        )
        z.copies, z.laws = self.copies(x, held), self.strip_laws(self.data_of(x.s.wide), y.tri, self.earlier_of(x))
        x.link_terms = {
            "base": (base, [x.wide, z.laws[0]]),
            "later": (later, [x.wide, x.on_head, y.scaled, *z.laws[1:], *y.later, *z.copies.same[:1]]),
        }
        x.link = z

    def on_link_rows(self, s, held):
        x = self.pairs(held.pairs)
        z, M, (q, k) = x.link, held.pairs.model, held.states
        y, (a, b, _), (A, B) = z.y, M.link.whole_table(), M.link.mantissas()
        names = self.naming((M.source, *M.C, *a, *A, *b, *B), x.names)
        z.source, z.C, z.a, z.A, z.b, z.B = ([names[v] for v in axes] for axes in ([M.source], M.C, a, A, b, B))
        (card, slot, position), (key_card, key_slot, _) = self.outer(x)
        z.dims = vs = [card, slot, z.strip, *z.source, *z.C, *z.a, *z.A]
        rows, heads, keys = ([x.names[v] for v in axes] for axes in (x.region.tokens, M.H, x.s.keys))
        picked, rung, entry = z.copies.picked(card, *heads, *z.source), y.coarse.claim.free[:-1], (*rows, *heads, *z.C)
        own = x.on_head(z.heads) * z.on_row * picked * self.leaf(q.mantissa, False)(*entry, *z.A)
        ranks = [
            y.coarse(*rung, z.i) * self.leaf(q.coarse, False)(*entry, *rung, *z.a),
            y.fine(z.i) * self.leaf(q.fine, False)(*entry, *z.a),
        ]
        params = [v or Var(f"only {n}", 1) for n, v in enumerate(vs)]
        z.X = define(
            "X",
            params,
            *((own * t).sum(*z.heads, *live(*position), z.i, *(v for v in rung if v in t.free)) for t in ranks),
        )
        looked = z.on_key * self.leaf(k.looked, False)(*keys, *z.source, *z.C, *z.a, *z.A)
        z.earlier, z.far = self.earlier_of(x), z.copies.far(key_card, *[0] * (len(held.copies.axes) - 1))
        z.same = tie(card, key_card) * tie(slot, key_slot)
        seen = [z.same * y.tri(z.strip, z.other), z.earlier(card, slot, key_card, key_slot) * z.far]
        z.both = define("both", params, *((looked * t).sum(*z.keys, z.other, z.k) for t in seen))
        by = [
            x.wide,
            *map(partial(self.leaf, near=False), (x.s.c, x.s.s)),
            z.X,
            z.both,
            z.laws[0],
            z.copies.once,
            *z.copies.same[1:],
        ]
        dims = {
            "card": card,
            "slot": slot,
            "strip": z.strip,
            "source": z.source[0],
            "c": tuple(z.C),
            "a": tuple(z.a),
            "A": tuple(z.A),
        }
        z.rows_part = self.summand(
            s, {axis: v for axis, v in dims.items() if v}, [], [z.X(*vs), z.both(*vs)], old=z.scores, by=by
        )
        z.planned = s
        self.at_point(s, z.rows_part, z.run, z.a, z.A)

    def at_point(self, s, part, run, ranks, mantissa):
        part.by_kind = SimpleNamespace(high=mantissa[0], low=mantissa[1], rank=ranks[0], up=ranks[0], down=ranks[-1])
        part.run, part.readings, self.link_parts[s] = run, [], part

    def on_link_keys(self, held, u, v):
        x = self.pairs(held.pairs)
        z, M, k = x.link, held.pairs.model, held.states[1]
        y, s, table = z.y, z.rows_part, M.link.whole_table()[2]
        (card, slot, _), (key_card, key_slot, position) = self.outer(x)
        names, terms, by = self.naming(table.axes, x.names), [], []
        for t in (self.term(term, names) for term in table.terms):  # The sum over the mantissas goes first.
            mine = [f for f in t.fs if not f.vars.keys().isdisjoint(z.A)]
            inner = KernelTerm(1, (), tuple(mine))
            left = [w for w in inner.free if w not in z.A]
            buffer = self.taped and left and z.planned.folded.buffer
            rows = (
                buffer and self.fed.get(buffer.name) or clear("table at a point", left, (s.eq(*z.A) * inner).sum(*z.A))
            )
            rows.fed = bool(left)
            by.append(self.feeds(buffer, rows) if buffer else rows)
            terms.append(
                (
                    t._replace(fs=tuple(f for f in t.fs if f not in mine)) * rows(*left)
                    if not left
                    else KernelTerm(t.coef, t.bound, tuple(f for f in t.fs if f not in mine) + rows(*left).fs)
                )
                * s.eq(*z.a)
                * s.coefs[1]
            )
        public = clear("table at a point", [*z.b, *z.B], *(t.sum(*z.a) for t in terms))
        public.fed = False
        which, outer = Var("which", 2), live(key_card, key_slot)
        on_rows = s.eq(*live(card, slot, z.strip))
        under = y.on_key_strip((*outer, z.other)) * on_rows
        z.weights = define(
            "on strips",
            [which, *outer, z.other],
            *(
                (tie(which, n) * under * t).sum(*live(card, slot), z.strip)
                for n, t in enumerate((z.same * y.tri(z.strip, z.other), z.earlier(card, slot, key_card, key_slot)))
            ),
        )
        entry = *(x.names[a] for a in x.s.keys), *z.source, *z.C
        keys = (
            tie(live(*position), (z.other, z.k))
            * y.on_keys(z.k)
            * s.eq(*live(*z.source, *z.C))
            * self.leaf(k.ranks, False)(*entry, *z.b)
            * self.leaf(k.mantissa, False)(*entry, *z.B)
        )
        z.inside = (z.weights(which, *outer, z.other) * keys).sum(
            *live(key_slot, *position, *z.source, *z.C), z.other, z.k
        )
        z.folds = define("folds", [which, *live(key_card), *z.b, *z.B], z.inside)
        dims, folds = {"card": key_card, "b": tuple(z.b), "B": tuple(z.B)}, [
            z.folds(n, *live(key_card), *z.b, *z.B) for n in range(2)
        ]
        summed = *live(key_card), *z.b, *z.B
        old = self.trade(
            s.terms[1:],
            [(public(*z.b, *z.B) * t).sum(*summed) for t in (folds[0], folds[1] * z.far)],
            by=[z.both, self.leaf(k.looked, False), public, *by, z.folds, z.weights],
        )
        dims = {axis: w for axis, w in dims.items() if w}
        z.u, z.v = self.summand(u, dims, [public(*z.b, *z.B)], folds[:1], old=old[:1]), self.summand(
            v, dims, [public(*z.b, *z.B)], [folds[1], z.far], old=old[1:]
        )
        self.at_point(u, z.u, z.run, z.b, z.B)

    def on_link_ends(self, held, link, inner, arrays, on_bit):
        x = self.pairs(held.pairs)
        z, ((card, slot, _), (key_card, key_slot, _)) = x.link, self.outer(x)
        y, s, i = z.y, z.rows_part, Var("slot and strip", arrays[0].size)

        def each(own, card, slots, *terms):
            leaf = define(
                "on strips",
                [card or Var("card", 1), i],
                *((tie(i, live(*slots)) * t).sum(*live(*slots)) for t in terms),
            )
            self.leaves[own.buffer] = leaf
            return leaf

        z.each = each
        weights = [
            coef * z.weights(n, *live(key_card, key_slot), z.other) * z.u.eq(*live(key_card))
            for n, coef in enumerate((z.u.coefs[0], z.v.coefs[0]))
        ]
        keys = each(arrays[0], key_card, (key_slot, z.other), *weights)
        rows = each(
            arrays[1],
            card,
            (slot, z.strip),
            s.coefs[0] * s.eq(*live(card, slot, z.strip)) * y.on_strip(live(card, slot, z.strip)),
        )
        self.leaves[on_bit.buffer] = lambda card, _: (z.v.coefs[1] * z.v.eq(*live(key_card))).at(
            {key_card: card} if key_card else {}
        )
        for given, vs in zip(inner, (z.source, z.C)):
            self.meanings[given] = lambda *index, vs=vs: s.eq(*live(*vs)).at({v: a for v, a in zip(vs, index) if v})

        def below(held):
            return [
                self.leaf(getattr(side, name), False)
                for side in held.states
                for name in ("mantissa", "signed", "below", "coarse", "fine", "ranks")
                if hasattr(side, name)
            ]

        x.link_terms |= {
            "keys": ([z.u.terms[0], z.v.terms[0]], [z.folds, keys, *below(held), z.u]),
            "rows": (s.terms[:1], [z.X, rows, *below(held), s]),
            "bit": (z.v.terms[1:], []),
        }

    def on_link_seen(self, held, near, far):
        x = self.pairs(held.pairs)
        z, ((card, slot, _), (key_card, key_slot, _)) = x.link, self.outer(x)
        y = z.y
        total = define("total", [], y.on_keys(z.k).sum(z.k))
        own = y.tri(z.strip, z.other) * y.on_key_strip(live(card, slot, z.other)) * total()
        others = z.earlier(card, slot, key_card, key_slot) * y.on_key_strip(live(key_card, key_slot, z.other)) * total()
        by_slot = define("on slots", live(card, slot), others.sum(*live(key_card, key_slot), z.other))
        by = [
            total,
            by_slot,
            z.each(near, card, (slot, z.strip), own.sum(z.other)),
            z.each(far, card, (slot, z.strip), by_slot(*live(card, slot))),
        ]
        x.link_terms["base"][1].extend(by)
