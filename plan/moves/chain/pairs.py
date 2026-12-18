# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The statement of a layer's pairs, and the same leaves for all layers, by cells.

A region's statement() gives, as tensors on (tokens, heads, keys): gate, a bit; later, the public class of push 0, or None; each push's d;
and seen, the values on (tokens, heads, features). Each term of gate has the factor below or earlier (Region.squares). A law gives ranges
from the rules of tables and from bounding, and also the claims in follows.
Labels and one-hots exist three times: by layer on the function's axes, *flat* on (layer, head, row, key), and *stacked* on cells.
"""

from functools import cache, cached_property, partial
from math import prod
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.charts import Charts
from plan.moves.fields import dyadic, ints
from plan.moves.rules import is_bit, within
from plan.moves.statement import definitions
from plan.moves.syntax import (
    EXACT,
    LEVEL,
    ONE,
    Claim,
    Law,
    Leaf,
    Var,
    aff,
    define,
    equal,
    in_field,
    product,
    props,
    tie,
    variables,
    volume,
)
from plan.moves.tensors import flat_index, leaves_of, live
from plan.moves.chain.third import hotOnce, third
from plan.tensors import Virtual, Weight, size

# The kernel's rules on one-hots of labels


def hot_ghost(a, D):
    H = Leaf(f"hot {a}", (*a.shape, D))
    H.move, H.reads, H.label = ("ghost", ("is", H, "hot", a, a.tops, D - 1)), [a], a
    return H


def counts(N):
    y = Var("count", N.shape[0] - 1)
    return y, [equal(N(0)), Claim([N(1 + y), -N(y), -ONE])]


@third(None)
def hotIs(H, a, vs, x, N):
    y, needs = counts(N)
    return needs, [equal(H(*vs, x) * a(*vs), H(*vs, x) * N(x))], H, a, vs, x, N, y


@third(None)
def isHot(C, H, vs, x):
    (y, counting), entry = counts(N := C.index), C(*vs, x)
    needs = [is_bit(entry), Claim([entry.sum(x), -ONE]), equal(H.label(*vs), (entry * N(x)).sum(x)), *counting]
    return needs, [equal(entry, H(*vs, x))], C, list(map(aff, (*vs, x))), H, H.label, vs, x, N, y


@third(None)
def hotSum(H, a, vs, x):
    return [within(a, 0, x.top)], [equal(H(*vs, x).sum(x), ONE)]


@third(None)
def hotAlike(H, one, K, other, guard, x):
    """one and other are lists of affine forms, and guard is a term without bound variables."""
    return (
        [equal(guard * H.label(*one), guard * K.label(*other))],
        [equal(guard * H(*one, x), guard * K(*other, x))],
        H,
        H.label,
        H.label.tops,
        list(map(aff, one)),
        K,
        K.label,
        K.label.tops,
        list(map(aff, other)),
        list(guard.fs),
        x,
    )


@third(None)
def withinHot(a, vs, terms, bounds, lo, hi):
    """As withinBy. Each term begins with a one-hot, whose label is a number plus all its bound variables."""
    hots = {H: (H, H.label, H.label.tops, H.shape[-1] - 1) for H in (t.leaves[0] for t in terms)}
    return (
        [equal(a(*vs), *terms), *bounds],
        [within(a, lo, hi)],
        a,
        [[v] for v in vs],
        [(len(t.bound), t) for t in terms],
        list(hots.values()),
        [b[1:] for b in bounds],
        lo,
        hi,
    )


def is_states(leaf):
    return hasattr(leaf, "field_of")


class Pairs(Charts):
    # A one-hot field's states, on a last axis

    def body(self, leaf, names, near, read=None):
        if not is_states(leaf):
            return super().body(leaf, names, near, read)
        (t, planes), state = leaf.field_of, names[leaf.axes[-1]]
        k = Var("its state", len(planes))
        bit = self.bit_of_table(t, names, planes.start + k, near)
        return [(tie(state, 1 + k) * bit).sum(k), tie(state, 0), -(tie(state, 0) * bit).sum(k)]

    @cache
    def congruence(self, leaf, ticking):
        if not is_states(leaf):
            return super().congruence(leaf, ticking)
        old, new, t, index = self.leaf(leaf, False), self.leaf(leaf), leaf.field_of[0], self.naming(leaf.axes).values()
        by = [
            *(
                self.natural(t, X)
                for X in (self.reference(t.handle), self.near(t.handle))
                if t.abreast != size(t.slots)
            ),
            self.same(t.handle),
        ]
        return self.show(equal(old(*index), new(*index)), [old, new, *by])

    def factor(self, leaf, index, near=True):
        if getattr(leaf, "is_tie", False):
            source = sum(map(aff, index[: len(leaf.source)]), aff(0)) if leaf.added else flat_index(leaf.source, index)
            return tie(source + (leaf.is_tie - 1), flat_index(leaf.target, index[len(leaf.source) :]))
        return super().factor(leaf, index, near)

    # The leaves of one level

    @cache
    def counting(self, n):
        """The numbers below n."""
        return self.numbers(range(n))

    def pair_labels(self, run, vs, gate, later, d, name):
        """From gate(vs), later(vs) and the gated d(vs). Returns the level's leaves."""
        x = SimpleNamespace(vs=vs, gate=gate, d=d, b={}, H={}, run=run, cls=later)
        x.G = [define(name("gate0"), vs, gate(*vs), -later(*vs)), later] if later else [gate]
        x.y = [Var("label", push.D) for push in run.pushes]
        for i in reversed(range(len(run.pushes))):
            x.b[i] = self.label_leaf(x, i, name)
            x.H[i] = hot_ghost(x.b[i], run.pushes[i].D)
            x.H[i].name = name(f"H{i}")
        x.b_is = [Claim(self.label_terms(x, i)) for i in range(len(run.pushes))]
        x.on_table = [self.in_table(x, i) for i in range(len(run.pushes))]
        x.range = [within(x.b[i], 0, y.top) for i, y in enumerate(x.y)]
        x.bits = [within(G, 0, 1) for G in dict.fromkeys([gate, *x.G])]
        J, w = x.piece = variables(piece=sum(len(hi) for hi, _ in run.curves), within_piece=len(run.curves[0][1]))
        x.lo = self.numbers([a for hi, lo in run.curves for _ in hi for a in lo], (J.size, w.size))
        x.low = define(name("low"), [*vs, J], *self.low_terms(x, vs, x.G[0](*vs)))
        return x

    def low_terms(self, x, at, gate):
        (J, w), lift = x.piece, x.run.pushes[0].lift
        return [(x.H[0](*at, lift - 1 + aff((J, w))) * gate * x.lo(J, w)).sum(w)]

    def phi(self, run, j):
        return self.numbers(run.pushes[j].phi)

    def label_terms(self, x, i):
        run, vs = x.run, x.vs
        served = [
            (x.H[j](*vs, push.lift - 1 + (z := Var("entry", len(push.phi)))) * self.phi(run, j)(z) * x.gate(*vs)).sum(z)
            for j, push in enumerate(run.pushes)
            if j and j - push.back == i
        ]
        lifted = [(1 - run.pushes[i].lift) * x.gate(*vs)] * (run.pushes[i].lift > 1)
        return [x.b[i](*vs) if i in x.b else None, -x.d[i](*vs), *lifted, *served]

    def label_leaf(self, x, i, name):
        return define(name(f"b{i}"), x.vs, *(-t for t in self.label_terms(x, i)[1:]))

    def in_table(self, x, i):
        push = x.run.pushes[i]
        gates = x.G if push.classes > 1 else [x.gate]
        return equal(
            x.gate(*x.vs),
            *(
                (G(*x.vs) * x.H[i](*x.vs, push.lift - 1 + (z := Var("entry", n)))).sum(z)
                for G, n in zip(gates, push.lengths, strict=True)
            ),
        )

    def hot_rules(self, x, i):
        self.law([], counts(N := self.counting(x.y[i].size))[1])
        return [
            *self.infer(hotIs(x.H[i], x.b[i], x.vs, x.y[i], N)),
            self.infer(hotOnce(x.H[i], x.b[i], x.vs, x.y[i], Var("other_label", x.y[i].size)))[1],
        ]

    # By layer

    @cache
    def pairs(self, r):
        with in_field(None):
            s = r.statement()
            for t in s.tables:  # Some are laid later.
                self.on_table(t)
            axes = r.tokens + r.heads + s.keys
            names = self.naming(axes)
            vs = [v or Var(f"only {i}", 1) for i, v in enumerate(names.values())]

            def leaf(key, a):
                terms = [self.term(term, names, False) for term in a.terms]
                if all(t.shown for t in terms):  # No verifier computes it.
                    terms.append(0 * self.reference(r.held[0].handle)(0, 0, 0, 0))
                return define(f"{r}/{key}", vs, *terms)

            gate = leaf("gate", s.gate)
            later = s.later is not None and define(
                f"{r}/gate1", vs, *(gate(*vs) * self.term(term, names, False) for term in s.later.terms)
            )
            plain_d = [leaf(f"d{i}", a) for i, a in enumerate(s.d)]
            d = [define(f"{r}/gated d{i}", vs, gate(*vs) * a(*vs)) for i, a in enumerate(plain_d)]
            x = self.pair_labels(r.run, vs, gate, later, d, lambda key: f"{r}/{key}")
            x.at = list(names.values())
            x.s, x.names, x.plain_d, x.region, x.seen = (
                s,
                names,
                plain_d,
                r,
                Virtual(f"{r}/seen", s.seen, r.tokens + r.heads + r.features),
            )
            x.hot = [self.hot_rules(x, i) for i in range(len(x.y))]
            return x

    def over_keys(self, leaf, x):
        r = leaf.region
        curves, names, keys = r.run.curves, self.naming(leaf.groups[1], x.names), self.vars(x.s.keys)
        second = leaf.kind == "other"
        hi, j = curves[second][0], Var("piece", len(curves[second][0]))
        term = ints(x.low)(*x.vs, len(curves[0][0]) * second + j) * self.exact_numbers(tuple(hi), (len(hi),))(j)
        if leaf.groups[1]:
            at = [names[a] for a in x.s.keys + r.heads + r.features]
            term = term * self.long(x.seen, False)(*at)
        return dyadic(leaf.unit / (r.v_unit if leaf.groups[1] else 1)) * term.sum(*keys, j)

    @cache
    def long_version(self, leaf, ticking):
        if not hasattr(leaf, "region"):
            return super().long_version(leaf, ticking)
        if ticking:
            return self.long_version(leaf, frozenset())
        names = self.naming(leaf.axes)
        return self.let(
            leaf.name,
            [x or Var(f"only {i}", 1) for i, x in enumerate(names.values())],
            self.over_keys(leaf, self.pairs(leaf.region)),
        )

    def range_law(self, r, s, *xs):
        """That gates are bits and labels in range, from the bounding rules. All layers share it."""
        needs = [claim for t in s.tables for claim in self.natural_claims(t, self.reference(t.handle))]
        needs += [Claim(self.tensor(a, False)) for a in s.bounding] + [y for x in xs for both in x.hot for y in both]
        gives = [*(y for x in xs for y in (*x.bits, *x.range)), *(Claim(self.tensor(a, False)) for a in s.follows)]
        read = [leaf for y in needs + gives for leaf in (y.leaves if isinstance(y, Claim) else y[1:2])]
        words = [self.leaf(w, False) for a in s.bounding for w in below(a) if isinstance(w, Weight)]
        needs += definitions(read, [*self.references.values(), *map(self.spoken_of, s.tables), *words])
        needs = list(dict.fromkeys(needs))
        leaves = list(
            dict.fromkeys(leaf for y in needs + gives for leaf in (y.leaves if isinstance(y, Claim) else y[1:2]))
        )
        first, old = self.shared("range law", lambda: (Law(props(needs), props(gives)), leaves))
        self.laws[first] = None
        rule = rules.law(first, {a: b for a, b in zip(old, leaves, strict=True) if a is not b})
        assert set(rule.needs) == set(needs) and set(rule.gives) == set(
            gives
        ), f"the layers' laws differ at {r}: {[*(set(rule.needs) - set(needs))][:3]} against {[*(set(needs) - set(rule.needs))][:3]}"
        return self.infer(rule)

    # All layers of a run

    def by_layers(self, f, claim, slices):
        """A claim on the flat leaves, from its slices."""
        cover = self.in_ranges(f.layer, [1] * f.layer.size) if f.layer.top else None
        adding = (
            [(s, -tie(f.layer, i)) for i, s in enumerate(slices)] + [(cover, -t) for t in claim.terms]
            if cover
            else [(slices[0], -ONE)]
        )
        return self.show(claim, adding=adding)

    def from_layers(self, f, claim, own):
        """The same, if own(x) is the claim on the leaves of a layer x."""
        return self.by_layers(
            f,
            claim,
            [
                self.show_by_parts(
                    Claim(t.at({f.layer: i}) for t in claim.terms), x.parts, by=x.is_flat, adding=[(own(x), -ONE)]
                )
                for i, x in enumerate(f.layers)
            ],
        )

    @cache
    def flat_pairs(self, run):
        layers, first = [self.pairs(r) for r in run.regions], run.regions[0]
        vs = layer, head, row, key = variables(
            layer_of_run=run.layers, any_head=size(first.heads), any_row=run.tokens, any_key=run.tokens
        )
        for x in layers:
            x.parts = {
                v: live(*map(x.names.get, axes))
                for v, axes in ((head, x.region.heads), (row, x.region.tokens), (key, x.s.keys))
            }

        def stack(name, part):
            return define(
                f"flat {name}",
                vs,
                *(
                    (tie(layer, i) * product(tie(*pair) for pair in x.parts.items()) * part(x)(*x.vs)).sum(
                        *sum(x.parts.values(), ())
                    )
                    for i, x in enumerate(layers)
                ),
            )

        given = (
            [("gate", lambda x: x.gate)]
            + [("gate1", lambda x: x.G[1])] * len(layers[0].G[1:])
            + [(f"d{i}", lambda x, i=i: x.d[i]) for i in range(len(layers[0].y))]
        )
        gate, *others = leaves = [stack(*item) for item in given]
        f = self.pair_labels(run, vs, gate, layers[0].G[1:] and others.pop(0), others, lambda key: f"flat {key}")
        f.layer, f.layers = layer, layers
        for i, x in enumerate(layers):
            at = i, *x.parts.values()
            x.is_flat = by = [
                self.show(equal(leaf(*at), part(x)(*x.vs)), [leaf]) for leaf, (_, part) in zip(leaves, given)
            ]
            by += [self.show(equal(f.G[0](*at), x.G[0](*x.vs)), [f.G[0], x.G[0], *by])] * len(x.G[1:])
            for n in reversed(range(len(x.y))):
                rule = hotAlike(f.H[n], at, x.H[n], x.vs, ONE, x.y[n])
                by += (self.show(*rule.needs, [f.b[n], x.b[n], *by]), *self.infer(rule))
                self.alike_layers(f, x, n, at, rule)
            by.append(self.show(equal(f.low(*at, J := f.piece[0]), x.low(*x.vs, J)), [f.low, x.low, *by]))
            for n, goal in enumerate(x.on_table):
                self.show(goal, by, [(f.on_table[n], -ONE, dict(zip(vs, at)))])
        f.are_bits = [
            self.from_layers(
                f,
                is_bit(G(*vs)),
                lambda x: self.infer(rules.withinBits(list(dict.fromkeys([x.gate, *x.G]))[c], x.vs))[0],
            )
            for c, G in enumerate(dict.fromkeys([gate, *f.G]))
        ]
        f.one = [
            self.from_layers(
                f, equal(f.H[n](*vs, y).sum(y), ONE), lambda x: self.infer(hotSum(x.H[n], x.b[n], x.vs, y))[0]
            )
            for n, y in enumerate(f.y)
        ]
        return f

    @cache
    def tiling(self, run):
        """The variables of a cell, and the map from tiles to squares. A tile that doesn't exist goes past all squares."""
        bands = run.tokens // run.g
        c = SimpleNamespace(
            **dict(
                zip(
                    "card unit page place m seat tile j band block any".split(),
                    variables(
                        card=self.cards,
                        unit=run.units,
                        page=run.pages,
                        place=run.F.chain.page,
                        m=run.g,
                        seat=run.seats,
                        tile=run.per_page,
                        j=run.g,
                        band=bands,
                        block=bands,
                        any_tile=len(run.exists),
                    ),
                )
            )
        )
        c.S = self.listed(
            "pick",
            (c.any.size, bands * bands + 1),
            tuple(int(b * bands + k if e else bands * bands) for b, k, e in zip(run.band_of, run.block_of, run.exists)),
        )
        d, p, q = variables(d=c.S.shape[0], p=c.S.shape[1], q=c.S.shape[1])
        [c.twice] = self.law([], [equal(c.S(d, p) * c.S(d, q), tie(p, q) * c.S(d, p))])
        c.pick = c.S((c.page, c.tile), (c.band, c.block))
        c.listed = L = self.listed(
            "pick", c.S.shape, tuple(int(b * bands + k) for b, k in zip(run.band_of, run.block_of))
        )  # also of tiles that don't exist
        [twice], S, q = self.law([], [equal(L(d, p) * L(d, q), tie(p, q) * L(d, p))]), c.S, Var("square", bands**2)
        [rows] = self.law([], [equal((S(d, q) * L(d, q)).sum(q), S(d, q).sum(q))])
        p = q.moved(LEVEL)
        once = self.show(equal(S(d, p) * L(d, p), S(d, p)), [c.twice], [(rows, -S(d, p))])
        c.mixed = (
            self.show(equal(L(d, q) * S(d, p), tie(p, q) * S(d, p)), [twice], [(once, L(d, q)), (once, -tie(p, q))])
            if L is not S
            else None
        )
        cover = [0] * bands**2
        for b, k, e in zip(run.band_of, run.block_of, run.exists):
            cover[b * bands + k] += int(e)
        c.cover = self.numbers(cover, (bands, bands))
        [c.columns] = self.law([], [equal(c.S(c.any, (c.band, c.block)).sum(c.any), c.cover(c.band, c.block))])
        return c

    @cache
    def stacked(self, run):
        with in_field(None):
            return self.stack_pairs(run)

    def stack_pairs(self, run):
        f, c = self.flat_pairs(run), self.tiling(run)
        vs, layer = (c.card, c.unit, c.page, c.place, c.m), f.layer
        c.flat, c.cell = flat, cell = (layer, (c.seat, c.card), (c.band, c.m), (c.block, c.j)), (
            c.card,
            (c.seat, layer),
            c.page,
            (c.tile, c.j),
            c.m,
        )
        ties, digits = tie(c.unit, (c.seat, layer)) * tie(c.place, (c.tile, c.j)), (c.seat, layer, c.tile, c.j)

        def stack(leaf):
            return define(
                leaf.name.replace("flat", "stacked"), vs, (ties * c.pick * leaf(*flat)).sum(*digits, c.band, c.block)
            )

        def alike(a, b, by, *more):
            return self.show(equal(a(*cell, *more) * c.pick, b(*flat, *more) * c.pick), by)

        gate, *others = leaves = list(map(stack, given := [f.gate, *f.G[1:], *f.d]))
        x = self.pair_labels(run, vs, gate, f.G[1:] and others.pop(0), others, lambda key: f"stacked {key}")
        x.flat, x.tiling, x.phi = f, c, {j: self.phi(run, j) for j in range(1, len(run.pushes))}
        by = [alike(a, b, [a, c.twice]) for a, b in zip(leaves, given)]
        by += [alike(x.G[0], f.G[0], [x.G[0], f.G[0], *by])] * len(f.G[1:])
        for n in reversed(range(len(x.y))):
            self.show(*(rule := hotAlike(x.H[n], cell, f.H[n], flat, c.pick, x.y[n])).needs, [x.b[n], f.b[n], *by])
            by += self.infer(rule)
        by.append(alike(x.low, f.low, [x.low, f.low, *by], J := f.piece[0]))
        x.b_is = [self.show(claim, [x.b[n]]) for n, claim in enumerate(x.b_is)]

        # Gates are bits, and labels in range.
        parts, gates = {c.unit: (c.seat, layer), c.place: (c.tile, c.j)}, list(dict.fromkeys([gate, *x.G]))
        picked = [
            self.show(
                equal(a(*cell), (c.pick * b(*flat)).sum(c.band, c.block)),
                [*dict.fromkeys([a, b, *leaves[: len(x.G)]])][::-1],
            )
            for a, b in zip(gates, dict.fromkeys([f.gate, *f.G]))
        ]
        x.are_bits = [
            self.show_by_parts(is_bit(G(*vs)), parts, by=[claim, c.twice, bits])
            for G, claim, bits in zip(gates, picked, f.are_bits)
        ]
        for G in gates:
            self.infer(rules.bitWithin(G, vs))
        x.hot, x.one = [self.hot_rules(x, n) for n in range(len(x.y))], []
        for n, y in enumerate(x.y):
            one = equal((x.H[n](*vs, y) * gate(*vs)).sum(y), gate(*vs))
            x.one.append(self.show_by_parts(one, parts, by=[picked[0], *by, f.one[n]]))
            gated = self.gated(x, n, parts, picked[0], by)
            gated = self.show(equal(gate(*vs) * x.b[n](*vs), x.b[n](*vs)), [x.b[n], x.are_bits[0], gated])
            N = self.counting(y.size)
            terms, bounds = [(x.H[n](*vs, y) * N(y) * gate(*vs)).sum(y)], [
                x.hot[n][1],
                *self.law([], [within(N, 0, y.top)]),
                within(gate, 0, 1),
            ]
            self.infer(
                withinHot(x.b[n], vs, terms, bounds, 0, y.top),
                adding=[(x.hot[n][0], -gate(*vs).sum(y)), (one, x.b[n](*vs)), (gated, ONE)],
            )

        # Back to the layers
        covered = [self.covered(f, c, G) for G in dict.fromkeys([f.gate, *f.G])]
        x.unstack = self.show(
            equal(f.low(*flat, J), (c.pick * x.low(*cell, J)).sum(c.page, c.tile)),
            [*by, f.low],
            [(covered[len(f.G) - 1], -t) for t in self.low_terms(f, flat, ONE)],
        )
        if c.mixed:
            low = self.show(
                equal(x.low(*cell, J), (c.pick * f.low(*flat, J)).sum(c.band, c.block)),
                [x.low, f.low, picked[len(x.G) - 1], *by[:-1]],
            )
            x.on_listed = self.show(
                equal(c.listed((c.page, c.tile), (c.band, c.block)) * x.low(*cell, J), c.pick * x.low(*cell, J)),
                [low, c.mixed, c.twice],
            )
        for n, (claim, push) in enumerate(zip(f.on_table, run.pushes)):
            own = covered[1:] if push.classes > 1 else covered[:1]
            adding = [(covered[0], -ONE), (x.on_table[n], -c.pick.sum(c.page, c.tile), dict(zip(vs, cell)))]
            adding += [
                (G, f.H[n](*flat, push.lift - 1 + (z := Var("entry", k))).sum(z)) for G, k in zip(own, push.lengths)
            ]
            self.show_by_parts(claim, dict(zip(f.vs[1:], flat[1:])), by=by, adding=adding)
        x.by = by
        self.tables_back(x, parts, picked)
        x.bounds = (
            {G: within(G, 0, 1) for G in gates}
            | {x.b[n]: debt for n, debt in enumerate(x.range)}
            | {x.H[n]: both[1] for n, both in enumerate(x.hot)}
        )
        x.bounds |= {
            a: self.law([], [within(a, 0, most)])[0]
            for a, most in [
                (x.lo, max(max(lo) for _, lo in run.curves)),
                *((x.phi[j], max(run.pushes[j].phi)) for j in x.phi),
            ]
        }
        x.p = {}
        for j, phi in x.phi.items():
            push, z = run.pushes[j], Var("entry", phi.shape[0])
            x.p[j] = self.picked_by_label(x, f"p{j}", vs, (x.H[j](*vs, push.lift - 1 + z) * phi(z) * gate(*vs)).sum(z))
        x.bounds |= {
            f.G[0]: self.infer(rules.bitWithin(f.G[0], f.vs))[0],
            f.H[0]: self.hot_rules(f, 0)[1],
            c.S: self.are_bits(c.S),
            c.listed: self.are_bits(c.listed),
        }
        for low in x.low, f.low:
            self.bounded_by(x, low, rules.withinBy)
        x.define_u, x.define_e = partial(self.define_u, x), partial(self.define_e, x)
        return x

    def alike_layers(self, *_):
        """For the honest prover."""

    tables_back = alike_layers

    def bounded_by(self, x, leaf, rule, most=None):
        terms = [-t for t in leaf.claim.terms[1:]]
        bounds = [x.bounds[a] for a in Claim(terms).leaves]
        most = most or sum(t.coef * volume(t.bound) * prod(x.bounds[a][-1] for a in t.leaves) for t in terms)
        [x.bounds[leaf]] = self.infer(rule(leaf, leaf.claim.free, terms, bounds, 0, most))
        return leaf

    def picked_by_label(self, x, name, vs, term):
        return self.bounded_by(x, define(name, vs, term), withinHot, prod(x.bounds[a][-1] for a in term.leaves))

    def define_u(self, x, limbs, bound):
        """limbs is a leaf on (m, piece, k). Returns the claim that u adds up limbs times low."""
        (card, unit, page, place, m), (J, w), k = x.vs, x.piece, Var("k", limbs.shape[-1])
        x.limbs, x.bounds[limbs] = lambda k, m, j: limbs(m, j, k), bound
        term = x.H[0](*x.vs, x.run.pushes[0].lift - 1 + aff((J, w))) * x.G[0](*x.vs) * limbs(m, J, k) * x.lo(J, w)
        x.w = self.picked_by_label(x, "w", [card, unit, k, page, place, m], term.sum(J, w))
        x.u = self.bounded_by(x, define("u", vs := [card, unit, k, page, place], x.w(*vs, m).sum(m)), rules.withinBy)
        assert x.bounds[x.u][-1] <= x.run.u_most
        return self.show(equal(x.u(*vs), (limbs(m, J, k) * x.low(*x.vs, J)).sum(m, J)), [x.u, x.w, x.low])

    def define_e(self, x, t, bound=None):
        """t is a leaf on (m, push, which, h). The claim .e_is has the form on d."""
        (card, unit, page, place, m), h, pushes, gate = x.vs, Var("h", 2), x.run.pushes, x.gate(*x.vs)
        x.t, x.bounds[t], vs = t, bound or within(t, 0, 2**64 - 1), [card, unit, h, page, place]
        classes = [t(m, i, 1, h) * x.cls(*x.vs) for i, push in enumerate(pushes) if push.classes > 1]
        terms = [t(m, i, 0, h) * a for i in range(len(pushes)) for a in (x.b[i](*x.vs), gate)] + [
            t(m, j - pushes[j].back, 0, h) * p(*x.vs) for j, p in x.p.items()
        ]
        x.e = self.bounded_by(x, define("e", vs, *(a.sum(m) for a in terms + classes)), rules.withinBy)
        on_d = [t(m, i, 0, h) * a for i, push in enumerate(pushes) for a in (x.d[i](*x.vs), push.lift * gate)]
        x.e_is = self.show(
            equal(x.e(*vs), *(a.sum(m) for a in on_d + classes)),
            [x.e, *(x.b[i] for i in reversed(range(len(pushes)))), *x.p.values()],
        )
        return x.e

    def gated(self, x, n, parts, picked, by):
        """The gate times the gated d is that d."""
        f, c, vs = x.flat, x.tiling, x.vs
        claim = self.from_layers(
            f,
            equal(f.gate(*f.vs) * f.d[n](*f.vs), f.d[n](*f.vs)),
            lambda y: self.show(
                equal(y.gate(*y.vs) * y.d[n](*y.vs), y.d[n](*y.vs)),
                [y.d[n], *self.infer(rules.withinBits(y.gate, y.vs))],
            ),
        )
        return self.show_by_parts(
            equal(x.gate(*vs) * x.d[n](*vs), x.d[n](*vs)), parts, by=[x.gate, x.d[n], c.twice, claim]
        )

    def covered(self, f, c, G):
        """Each square on which a gate isn't 0 is one tile."""
        flat, pick = c.flat, c.pick.sum(c.page, c.tile)
        claim = equal(G(*flat), pick * G(*flat))
        if G is not f.gate:
            return self.show(claim, adding=self.like_gate(f, c, G))
        s, below = f.layers[0].s, self.data_of(f.layers[0].s.below)
        outer, b, k = variables(
            outer=c.band.size // below.shape[0], band_within=below.shape[0], block_within=below.shape[0]
        )
        on = [*self.law([], [equal(below(b, k) * c.cover((outer, b), (outer, k)), below(b, k))])]
        if s.earlier:
            rows, keys = (self.vars(axes[: s.outer]) for axes in (f.layers[0].region.tokens, s.keys))
            entry = self.term(s.earlier.terms[0], self.naming(s.earlier.axes))
            on += self.law([], [equal(c.cover((*rows, b), (*keys, k)) * entry, entry)])
        return self.by_layers(
            f,
            claim,
            [
                self.show(Claim(t.at({f.layer: i}) for t in claim.terms), [f.gate, x.gate, c.columns, *on])
                for i, x in enumerate(f.layers)
            ],
        )

    def like_gate(self, f, c, G):
        """G is G times the gate."""
        k = f.G.index(G)
        claim = self.from_layers(
            f,
            equal(G(*f.vs) * f.gate(*f.vs), G(*f.vs)),
            lambda y: self.show(
                equal(y.G[k](*y.vs) * y.gate(*y.vs), y.G[k](*y.vs)), [*y.G, *self.infer(rules.withinBits(y.gate, y.vs))]
            ),
        )
        at = dict(zip(f.vs, c.flat))
        return [(claim, ONE, at), (claim, -c.pick.sum(c.page, c.tile), at), (self.covered(f, c, f.gate), -G(*c.flat))]

    @cached_property
    def stated_pairs(self):
        return {}

    def state_pairs(self, r):
        x = self.stated_pairs[r] = self.pairs(r)
        self.state_law(x)
        self.goals.update(dict.fromkeys([*(y for both in x.hot for y in both), *x.on_table]))

    def state_law(self, x):
        """Once all its tables have their roots."""
        if not hasattr(x, "law") and all(
            w in self.committed or getattr(w, "root", None) in self.roots
            for w in (t.handle.words for t in x.s.tables if t.hashed)
        ):
            x.law = self.range_law(x.region, x.s, x)

    def state_exact(self, tables, copies, due):
        """Rules that are aside only serve the proof. Those on a cell speak of the near matrix."""
        for x in self.stated_pairs.values():
            self.state_law(x)
        for a, _ in due:
            for r in {leaf.region: None for leaf in below(a) if hasattr(leaf, "region")}:
                if r not in self.stated_pairs:
                    self.state_pairs(r)
        for t in tables:
            for r in {
                leaf.region: None
                for site in getattr(t, "sites", ())
                if hasattr(site, "S")
                for leaf in below(site.S)
                if hasattr(leaf, "region")
            }:
                if r not in self.stated_pairs:
                    self.state_pairs(r)
        aside = [a for a, _ in due if getattr(a, "aside", False)]
        for a in aside:
            self.residues_in(a)
        others = super().state_exact(tables, copies, [item for item in due if item[0] not in aside])
        for a in aside:
            self.aside_rule(a)
        return others

    def residues_in(self, a):
        pass

    def aside_rule(self, a):
        old, new = (self.exact_claim(a, near) for near in (False, True))
        with in_field(EXACT):
            a.claim = old if old == new else self.show(old, self.exact_to_near(a), [(new, -ONE)])

    def in_references(self, a):
        if any(getattr(t, "on_copy", None) for t in a.reads):
            assert all(t.on_copy for t in a.reads & self.ticking), "a rule on cells reads another table of its tick"
            return Claim(self.tensor(a))
        return super().in_references(a)

    def named(self):
        yield from super().named()
        for x in self.stated_pairs.values():
            index = [x.names[a] for a in x.names]
            for leaf in dict.fromkeys([x.gate, *x.G, *x.plain_d, *x.d, *x.b.values()]):
                yield self.line(None, "stored", leaf.name, leaf, x.names, map(aff, index))
            for leaf, key, v in [
                *((H, "label", x.y[i]) for i, H in x.H.items()),
                (x.low, "piece" if "piece" not in x.names else "octave", x.piece[0]),
            ]:
                yield self.line(None, "stored", leaf.name, leaf, x.names | {key: v}, map(aff, [*index, v]))
            for a in x.s.named:
                names = self.naming(a.axes)
                yield self.line(None, "stored", a.name, self.leaf(a, False), names, map(aff, names.values()))
            names, seen = self.naming(x.seen.axes), self.long(x.seen, False)
            yield self.line(None, "long", x.seen.name, seen.of, names, seen(*names.values()).fs[0].args)


def below(a, seen=None):
    """All leaves under a tensor."""
    seen = {} if seen is None else seen
    for leaf in leaves_of(a.terms):
        if leaf not in seen:
            seen[leaf] = None
            if isinstance(leaf, Virtual):
                below(leaf.definition, seen)
    return seen
