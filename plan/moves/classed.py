# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof of a class (plan/classed.py): tests of words, and sets on rows as they are committed."""

from collections import defaultdict, namedtuple
from functools import cache, cached_property
from itertools import combinations

from plan.moves import rules
from plan.moves.algebra import Plain, Work
from plan.moves.later import Later
from plan.moves.indexed import below, on_rows
from plan.moves.layout import Layout
from plan.moves.rules import is_bit, within
from plan.moves.statement import word
from plan.moves.syntax import (
    ONE,
    Claim,
    List,
    Term,
    Var,
    Writer,
    aff,
    bit,
    coin,
    constants,
    define,
    equal,
    product,
    tie,
    tops,
    variables,
)
from plan.moves.tensors import leaves_of
from plan.moves.tiles import total
from plan.moves.weights import eq_at
from plan.named import laid_as
from plan.program import PRIME, ceil_div, log2
from plan.tensors import Axis

LIMB, shared = 7, cache(define)
Guest, Starred = namedtuple("Guest", "a F g b vs"), namedtuple("Starred", "marks s V c lo star")


def marked(m, j, k, card):
    needs = [m.s.D.claim, m.s.P.claim, m.s.N.claim, is_bit(m.s.b(k, card, m.s.v)), m.s.c.claim]
    for a, F, g in ((q.a(card, *q.vs), q.F(j, card, *q.vs), q.g(card, *q.vs)) for q in m.marks):
        needs += equal(F, ONE, g * m.s.x(j), -g * a, -g), is_bit(g), equal(a, g * a, m.star * ONE, -m.star * g)
    return needs


def even(sets, j, card):
    return rules.balance([j, card], [q.F for m in sets for q in m.marks], [m.s.N for m in sets])


def parts(m):
    return List((q.a, tops(q.vs)) for q in m.marks)


@rules.rule
def byMarked(sets, j, k, cards, w):
    needs, [card] = [], cards
    for m, v in ((m, m.s.v) for m in sets):
        needs += (
            *marked(m, j, k, card),
            rules.same(m.V, m.s.V, [v]),
            equal(m.V(v.size), m.star * ONE),
            rules.same(m.c, m.s.c, [card, v]),
        )
        needs.append(equal(m.c(card, v.size), *(t.sum(*q.vs) for q in m.marks for t in (ONE, -q.g(card, *q.vs)))))
    return [*needs, even(sets, j, card)], [("counted", tops(cards), parts(m), m.V, m.s.v.size, m.c) for m in sets]


@rules.rule
def markedBack(sets, j, k, cards):
    needs, [card] = [], cards
    for m in sets:
        needs += (
            *marked(m, j, k, card),
            *(equal(q.g(card, *q.vs) * q.a(card, *q.vs), q.g(card, *q.vs) * q.b(card, *q.vs)) for q in m.marks),
        )
        needs += (within(m.s.V, m.lo, m.star - 1), *(("among", q.b, q.b.tops, m.s.V, m.s.v.top) for q in m.marks))
    return needs, [even(sets, j, card)]


@rules.rule
def countWithin(pre, parts, V, top, c):
    return [], rules.countedAmong(pre, parts, V, top, c).gives[:1]


@rules.rule
def fewOnes(M, m, d, other, vs):
    return [equal(m(*vs), M(d, *vs).sum(d)), within(M, 0, 1), within(m, 0, 1)], [
        equal(M(d, *vs) * M(other, *vs), tie(d, other) * M(d, *vs))
    ]


@rules.rule
def withinAt(C, M, a, d, p, other, rows, lo, hi):
    return [*rules.hot(M, d, p, other).gives[:2], rules.picked(C, M(d, p), a, d, p, rows), within(a, lo, hi)], [
        within(C, lo, hi)
    ]


@rules.rule
def amongWithin(a, shape, V, top, lo, hi):
    return [("among", a, shape, V, top), within(V, lo, hi)], [within(a, lo, hi)]


@rules.rule
def withinBoth(a, shape, lo, hi, lower, higher):
    return [within(a, lo, higher), within(a, lower, hi)], [within(a, lo, hi)]


@rules.rule
def amongRun(a, shape, V, v, lo):
    return [equal(V(0), lo * ONE), equal(V(1 + v), V(v), ONE), within(a, lo, lo + v.size)], [
        ("among", a, shape, V, v.size)
    ]


def in_a_row(leaves):
    """Along their last index. Its .layers unfold it, two parts at a time."""
    parts = [in_a_row(leaves[: len(leaves) // 2]), in_a_row(leaves[len(leaves) // 2 :])] if leaves[1:] else leaves
    *vs, i = (Var(f"index {n}", size) for n, size in enumerate((*parts[0].shape[:-1], sum(x.shape[-1] for x in parts))))
    leaf = define(
        "row",
        [*vs, i],
        *(
            (tie(i, at + (j := Var("own", x.shape[-1]))) * x(*vs, j)).sum(j)
            for x, at in zip(parts, (0, parts[0].shape[-1]))
        ),
    )
    leaf.parts, leaf.layers = parts, [leaf, *(y for x in parts * bool(leaves[1:]) for y in x.layers)]
    return leaf


def finder(marks):
    """For a claim, the marks whose leaf g it has."""
    places = defaultdict(list)
    for i, q in enumerate(marks):
        places[q.g].append(i)
    return lambda claim: [marks[i] for i in sorted(i for leaf in claim.leaves for i in places.get(leaf, ()))]


class Classed:
    def run_named(self, name):
        return self.run_of_words(*self.p.told.at[name][:2])

    def named_words(self):
        """Those that the function reads, each with its name, its axes and its entry."""
        taken = {w.name for c in getattr(self.F, "commitments", ()) for w in c.values()}
        for name, (_, n, *_) in self.p.told.at.items():
            if name in self.p.told.axes:
                names = self.naming(axes := [Axis(*x, kept=Axis.named[x[0]]) for x in self.p.told.axes[name].items()])
                yield name + "/word" * (name in taken), {a: v or self.var(a) for a, v in names.items()}, self.run_named(
                    name
                )(self.flat_in(axes, names.values()))
            elif name.startswith("mask/"):
                yield name, {"all": (v := Var("all", n))}, self.run_named(name)(v if v.top else 0)

    def write(self, path):
        """Only this program knows all that the format includes, so it writes the layout of the class."""
        super().write(path)
        if self.p.once and self.tidied:
            weights = [
                (w.name, {a: self.var(a) for a in w.axes}, self.leaf(w)(*self.naming(w.axes).values()))
                for c in self.F.commitments
                if c is not self.F.words
                for w in c.values()
            ]
            with open(f"{path}.laid", "w") as file:
                writer = Writer(file, self.reserved)
                file.writelines(self.F.lineup)
                for x in *weights, *self.named_words():
                    writer.line(Layout.line(self, "weight", *x))
                for claim, fact in self.tidied.items():
                    low, high, terms = (
                        (0, 0, claim.terms) if isinstance(fact, Claim) else (*fact[-2:], [-t for t in claim.terms[1:]])
                    )
                    writer.line((0, "weight", word(f"tidy {-low} {high}"), [], list(terms)))
            if self.F.engine.settings.laid:
                laid_as(Layout.digest(self, "weight", open(f"{path}.laid").read()), path.removesuffix(".moves"))

    def on_advice(self, once):
        super().on_advice(once)
        for copy, note in self.notes("secret"):
            names = self.naming(copy.axes)
            same = equal(
                self.leaf(copy)(*names.values()), self.factor(note["word"], [names[a] for a in note["word"].axes])
            )
            self.goals[
                self.show(same, [self.leaf(copy)], [(Claim(self.tensor(self.where_it_holds(note["rule"]))),)])
            ] = None
        for w in (w for c in self.F.commitments for w in c.values() if w.tiled and w.name.endswith("/lines")):
            self.goals.update(
                (self.show(Claim(-t for t in claim.terms[::-1]), [claim]), None) for claim in self.absorbs(w)
            )

    def on_masks(self, mask, n):
        self.meanings[mask] = lambda i: self.masks(n, i)

    def on_runs(self, x, names, limits, rooms):
        """Their limbs are the proof's own, and not the function's advice."""
        X = self.leaves[x.buffer] = in_a_row(list(map(self.run_named, names)))
        X.names, X.limits, X.powers = names, limits, []
        for w, a in rooms.items():
            self.rooms[w] = X, a
            for leaf in (leaf for leaf in leaves_of(a.terms) if leaf.axes == (w.limb,) and w.limb.size > 1):
                X.powers = [self.meanings.setdefault(leaf, constants(*map(int, leaf.data)))]

    @cached_property
    def rooms(self):
        return {}

    def on_rules(self, due):
        super().on_rules([a for a in due if not any(a is room for _, room in self.rooms.values())])

    def of_rows(self, name, vs, entry):
        """A leaf that reads the rows themselves. By .same it is this entry."""
        twin, _ = on_rows(Claim([entry]))
        a = define(name, [twin.names[v] for v in vs], *twin.terms)
        work = Later(Plain, (claim := equal(a(*vs), entry)).terms, [a, *below(entry.leaves)])
        [a.same] = self.because(work.used, [claim], steps=work.steps)
        return a

    def ranges_of_words(self, bounds):
        found = defaultdict(list)
        for w, (X, a) in self.rooms.items():
            sign, [i], claim, names = -1 if found[X] else 1, X.claim.free, Claim(self.tensor(a)), self.naming(w.axes)
            end, most, index = (
                X.limits[sign < 0],
                2 ** (LIMB * w.limb.size),
                [i if a == w.axes[-1] else 0 for a in w.axes],
            )
            terms = [end * ONE, *(sign * 2 ** (LIMB * k) * self.leaf(w)(*index[:-2], k, i) for k in range(w.limb.size))]
            at = {v: x for v, x in zip(names.values(), index) if v in claim.free}
            found[X] += self.infer(
                rules.withinBy(X, [i], terms, [bounds[w]], *sorted((end, end + sign * most))),
                by=X.powers,
                adding=[(claim, -sign * ONE, at)],
            )
        for X, (low, high) in found.items():
            bound, first = self.infer(withinBoth(X, X.tops, *X.limits, high[-2], low[-1])), 0
            for run in map(self.run_named, X.names):
                [j] = run.claim.free
                self.has_range(run, [X(first + j)], bound, X.limits, X.layers)
                first += j.size

    def has_range(self, run, terms, bounds, limits, by):
        [j] = run.claim.free
        [own], a = self.infer(rules.withinBy(run, [j], terms, bounds, *limits), by=by), self.of_rows(
            "words", [j], run(j)
        )
        [self.tidied[a.claim]] = self.infer(rules.withinBy(a, [j], [run(j)], [own], min(limits[0], 0), limits[1]))  # The layout's ranges have 0.
        self.goals |= dict.fromkeys([own, self.tidied[a.claim]])

    def on_identities(self, due):
        self.on_rules(due)

    def bits_within(self, leaf, *by):
        self.show(is_bit(leaf(*leaf.claim.free)), [leaf, *by])
        return self.infer(rules.bitWithin(leaf, list(leaf.claim.free)))

    # Tests of words

    def word_claim(self, name, kind):
        (_, n, limits, *_), x = self.p.told.at[name], self.run_named(name)
        i, (low, high) = Var("entry of a mask", {"run": n - 1, "sides": n // 2}.get(kind, n)), limits or (0, 1)
        a, b = dict(values=(i, i), first=(i, 0), run=(1 + i, i), sides=(2 * i, 1 + 2 * i))[kind]
        terms = (
            [x(a), x(b), -ONE]
            if kind == "sides"
            else (
                [x(a), -low * ONE]
                if low == high
                else [x(a) * x(b), *(t for t in (-(low + high) * x(a), low * high * ONE) if t.coef)]
            )
        )
        return self.tidy(Claim(terms))[0]

    def on_word_test(self, coins, name, kind):
        claim, Work.standing = self.word_claim(name, kind), {}
        if name.startswith("mask/"):
            self.goals[claim] = None
        elif not name.startswith("pages"):
            x, (low, high) = self.run_named(name), self.p.told.at[name][2]
            more = define("room", x.claim.free, x.claim.terms[0], -low * ONE)
            self.has_range(
                x,
                [low * ONE, *more.claim.terms[: high - low]],
                self.bits_within(more, claim),
                (low, high),
                [more if high - low else claim],
            )
        self.join(claim, *(self.array(y, i=claim.free[0]) for y in coins))

    def on_part(self, coin, part):
        self.goals[claim := self.is_part(part)] = None
        self.join(claim, self.array(coin))

    @cache
    def label_tests(self, region):
        """Those on bits, and what follows from them."""
        x = self.region(region)
        s, other, k = x.tensor, Var("other tensor", x.tensor.size), Var("bit", x.bits)
        hot, some = define("tensor", [s, x.tile], x.hot(s)), define("any tensor", [x.tile], x.hot(s).sum(s))
        has = [
            (tie(k, b := Var("had", y.bits - region.bits)) * x.hot(n)).sum(b)
            for n, y in enumerate(region.shapes)
            if y.bits > region.bits
        ]
        tests = self.tidy(
            is_bit(x.hot(s)),
            is_bit(some(x.tile)),
            is_bit(x.number(k, x.side)),
            Claim([x.number(k, x.side).sum(x.side), *has, -2 * ONE]),
        )
        self.bits_within(hot, tests[0])
        self.infer(rules.bitWithin(some, [x.tile]))
        x.apart = self.show(
            equal(x.hot(s) * x.hot(other), tie(s, other) * x.hot(s)),
            [hot],
            [(*self.infer(fewOnes(hot, some, s, other, [x.tile]), by=[some, hot]), -ONE)],
        )
        for n, past in x.past.items():
            b = x.lacked[n]
            both = self.show(
                Claim([x.hot(n) * x.number(b, 0), x.hot(n) * x.number(b, 1), -2 * x.hot(n)]),
                [x.apart],
                [(tests[3], -x.hot(n), {k: b})],
                2,
            )
            each = [
                self.show(
                    Claim(t.at({x.side: e}) for t in past.terms),
                    tests[2:3],
                    [
                        (both, (PRIME - 1) // 2 * u * v)
                        for u in (ONE, -x.number(b, e))
                        for v in (ONE, x.number(b, 1 - e))
                    ],
                )
                for e in range(2)
            ]
            self.show(
                past,
                adding=[(claim, -tie(x.side, e)) for e, claim in enumerate(each)]
                + [(self.in_ranges(x.side, [1, 1]), -t) for t in past.terms],
            )
        return tests, {"tensor": s, "tile": x.tile, "bit": k, "side": x.side}

    def on_labels(self, region, c, coins, on_tile):
        (tests, index), Work.standing = self.label_tests(self.own_region(c, region)), {}
        for claim, own in zip(tests, coins):
            self.join(claim, self.array(own, index), self.array(on_tile, index))

    @cache
    def cover_of(self, s):
        """That the tensor's labels add up to .live, which is 1 on the numbers of its live tiles."""
        (tile, n), bits, at, masks = self.label_of(s).claim.free, s.region.bits, aff(0), []
        for m, a in enumerate((*s.places, *(a for a in s.w.axes if a not in s.places))):
            i = Var(f"tile {m}", ceil_div(int(a.size), step := s.outside(bits).get(a, int(a.size))))
            at, masks = at + (2 ** max(s.at[a] - bits, 0) * i if i.top else 0), masks + self.masks_on(
                [a.size], [step * i if i.top else 0]
            )
        live = define("live tiles", [n], (tie(n, at) * product(masks)).sum(*at.weights()))
        [claim] = self.tidy(equal(self.label_of(s)(tile, n).sum(tile), live(n)))
        claim.live = live
        return claim

    def on_tiles(self, region, c, coefs, r):
        region, ks = self.own_region(c, region), self.point(r)
        coefs, x = list(zip(region.shapes, map(coin, self.point(coefs)))), self.region(region)
        old = [
            self.join(claim := self.cover_of(s), coef, *filter(ONE.__ne__, [eq_at(ks, *claim.free)]))[0]
            for s, coef in coefs
        ]
        on, shares = self.weights_on_tiles(x, region, coefs, ks)
        self.trade(old, [total(on(x.tile))], by=[*shares.values(), *on.layers])

    def on_pages(self, name, coin, r):
        _, n, _, (bits, *form) = self.p.told.at[name]
        x, ks, coin = (
            self.bundle_labels(self.run_named(name), n // bits // 2, bits, form),
            self.point(r),
            self.array(coin),
        )
        L, E, (d, y), side = x.L, x.E, x.L.claim.free, x.E.claim.free[2]

        def by_axes(w, weights):
            return product(
                shared(
                    "on an axis",
                    (),
                    (product(Term(fs=(f,)) for f in w.live.fs if c in f.args[0].weights()) * weights(c, m)).sum(c),
                )()
                for m, c in w.at.ms
            )

        factors, new = [
            define("factor of a label", [d], (bit(k, 0, side) * E(d, i, side)).sum(side))
            for i, k in zip(range(bits), ks)
        ], []
        for w in x.pieces:
            on, width = product(Term(fs=(f,)) for f in w.live.fs if not f.args[0].ms), sum(log2(c.size) for c in w.cs)
            high = eq_at(ks[width:], v := Var("high", y.size >> width)).at({v: w.at.c >> width})
            new += -coin * on * high * by_axes(w, lambda c, m: eq_at(ks[log2(m) :], c)), coin * on * eq_at(ks, y).at(
                {y: x.blank}
            ) * by_axes(w, lambda c, m: ONE)
        if " dealt " in self.p.header.get("form", ""):  # eq at the blank label would unfold into a term for each subset of its zeros.
            x.columns.restated = Plain
        old = self.join(x.columns, coin, eq_at(ks, y))
        self.trade(old[:1], [total(coin * product(f(d) for f in factors))], by=[L, *factors, *eq_at(ks, y).leaves])
        for term, own, names in (old[1], new[::2], ("eq", "on an axis")), (old[3], new[1::2], ["on an axis"]):
            self.trade(
                [term], own, by=[x.used, *(leaf for leaf in below(Claim([term, *own]).leaves) if leaf.name in names)]
            )

    # Sets

    def starred(self, sets, members, depths, levels):
        """All entries are marked. Returns the starred sets, the rule and its width, and adds the members' and the chunks' levels."""
        (j, card), self.in_chunks, marks, k = (
            self.js,
            [],
            {own: [] for own in sets},
            next(iter(sets.values())).b.claim.free[0],
        )
        for own, s in sets.items():
            for w, (a, plain, vs) in zip(members[own], s.parts):
                g = define("marks", [card, *vs], ONE)
                marks[own].append(q := self.guest(s, a, g, [g]))
                [plain.debt] = self.infer(rules.pair(plain, [q.F], self.js, vs), by=[plain, q.F, g])
                levels[w] = self.levels(plain, depths[w])
        chunks = [w for w in depths if hasattr(w, "sets")]
        for region in dict.fromkeys(self.own_region(w.commitment.handle, w.region) for w in chunks):
            own = sorted((w for w in chunks if w.region.name == region.name), key=lambda w: w.first)
            self.marked_region(region, own, sets, marks)
            levels |= {w: self.chunk_levels(w, depths[w]) for w in own}
        found = []
        for own, s in sets.items():
            star, v = min(own.values, key=abs), Var("value or star", s.v.size + 1)
            V = define("set", [v], (tie(v, s.v) * s.V(s.v)).sum(s.v), star * tie(v, v.top))
            c = define(
                "counts",
                [card, v],
                (tie(v, s.v) * s.c(card, s.v)).sum(s.v),
                *((tie(v, v.top) * t).sum(*q.vs) for q in marks[own] for t in (ONE, -q.g(card, *q.vs))),
            )
            found.append(m := Starred(marks[own], s._replace(parts=[]), V, c, min(own.values), star))
            m.V.range = self.law([V.claim], [within(V, min(own.values), max(own.values))])[0][-2:]
            marks_in = finder(m.marks)
            for claim in byMarked([m], j, k, [card], 0).needs[5:-1]:
                self.show(claim, [V, c, *(y for q in marks_in(claim) if c not in claim.leaves for y in q.g.facts)])
        width = max(k.size, *(sum(rules.volume(q.vs) for q in m.marks).bit_length() for m in found))
        return found, byMarked(found, j, k, [card], width), width

    def guest(self, s, a, g, facts):
        (j, card), (_, *vs), g.facts = self.js, g.claim.free, facts
        return Guest(
            a,
            define("factors", [j, card, *vs], ONE, g(card, *vs) * s.x(j), -g(card, *vs) * a(card, *vs), -g(card, *vs)),
            g,
            a,
            vs,
        )

    def marked_region(self, region, chunks, sets, marks):
        """A tile counts for the set of its tensor. The factors of all sets are multiplied, and then cut into chunks."""
        (j, card), x, of = self.js, self.region(region), chunks[0].sets
        tile, col, low, word = variables(
            tile=x.rows.shape[1] >> chunks[0].bits,
            col=chunks[0].array.axes["col"],
            low=2 ** chunks[0].bits,
            word=x.rows.shape[2],
        )
        R, by = define(
            "tiles", vs := [card, tile, col], (tie(col, (low, word)) * x.rows(card, (tile, low), word)).sum(low, word)
        ), ([x.apart] if region.bits and self.label_tests(region) else [])
        on = {
            own: define(
                "marks",
                [tile],
                *(
                    x.hot(n) if by else tie(tile, s.first + (i := Var("i", 2**s.bits))).sum(i)
                    for n, s in enumerate(region.shapes)
                    if of.get(s.name) is own
                ),
            )
            for own in sets
            if any(of.get(s.name) is own for s in region.shapes)
        }
        facts = [
            self.show(equal(a(tile) * b(tile), *[a(tile)] * (a is b)), [a, b, *by])
            for a, b in (*zip(on.values(), on.values()), *combinations(on.values(), 2))
        ]
        G = None
        for n, (own, mark) in enumerate(on.items()):
            a, g = self.of_rows("marked tiles", vs, mark(tile) * R(*vs)), define("marks", vs, mark(tile))
            marks[own].append(q := self.guest(sets[own], a, g, [g, a.same, *facts]))
            a.shapes, a.by, some = (
                [s for s in region.shapes if of.get(s.name) is own],
                [a.same, mark, R, *by],
                list(on.items())[: n + 1],
            )
            used, points = define("used", [tile], *(y(tile) for _, y in some)), define(
                "points", [j, tile], *(y(tile) * sets[t].x(j) for t, y in some)
            )
            G, before = define("factors", [j, *vs], points(j, tile), -used(tile) * R(*vs), ONE, -used(tile)), [
                G
            ] * bool(G)
            G.by = [G, used, points]
            G.debt = self.refined(
                *self.infer(
                    rules.pair(G, [*before, q.F], self.js, vs[1:]),
                    by=[*G.by, *(y for old in before for y in old.by), q.F, *g.facts],
                ),
                *before,
            )
        x.used, x.points, x.tiles = used, points, R
        x.kept = [self.show(equal(used(tile) * t, t), [used, points, *facts]) for t in (used(tile), points(j, tile))]
        for w in chunks:
            w.x, w.at, row = x, w.first * w.along, Var("row", int(w.array.axes["row"]))
            w.factors = G
            if w is not chunks[-1]:
                rest = Var("rest", G.shape[2] - row.size)
                w.factors, later = define("factors", [j, card, row, col], G(j, card, row, col)), define(
                    "factors", [j, card, rest, col], G(j, card, row.size + rest, col)
                )
                self.in_chunks.append(
                    self.refined(*self.infer(rules.cut(G, w.factors, later, self.js, row, rest, [col])), G)
                )
                w.factors.by, later.by, G = [w.factors, *G.by], [later, *G.by], later

    def chunk_levels(self, w, depth):
        """The prover's nodes are 0 on tiles without a set, and the true products 1."""
        (j, card), x, row, G = self.js, w.x, Var("row", w.factors.shape[2]), w.factors
        w.used, col = x.used(w.at + row), Var("col", G.shape[3])
        w.nodes = [
            define("nodes", [j, card, row, col], x.points(j, w.at + row), -w.used * x.tiles(card, w.at + row, col))
        ]
        w.kept, same = [], [
            self.show(
                equal(G(j, card, row, col), w.nodes[0](j, card, row, col), ONE, -w.used), [*G.by[:-2], w.nodes[0]]
            )
        ]
        for n in range(depth + 1):
            entry = w.nodes[n](j, card, row, col)
            w.kept.append(self.show(equal(w.used * entry, entry), [w.nodes[n], *(w.kept[-1:] or x.kept)]))
            if n < depth:
                col = Var("col", col.size // 2)
                w.nodes.append(
                    node := define(
                        "nodes", [j, card, row, col], product(w.nodes[n](j, card, row, 2 * col + h) for h in range(2))
                    )
                )
                G, lower = define("products", [j, card, row, col], node(j, card, row, col), ONE, -w.used), G
                G.debt = self.refined(
                    *self.infer(
                        rules.level(G, lower, self.js, [row], [col], [], 2), by=[G, *same, node, w.kept[n], x.kept[0]]
                    ),
                    lower,
                )
                same = [G]
        return [G]

    def take_top(self, w):
        x = self.trees[w]
        (on_point, on_col), [G], entry = x.weights, x.levels, w.nodes[-1](*x.index, Var("col", x.levels[0].shape[3]))
        x.weights, x.levels, x.chunk = [on_point, on_col, w.used], w.nodes, w
        every = (on_point * on_col).sum(*entry.free)
        x.held = self.trade(
            x.held,
            [total(product(x.weights) * entry), every, -(on_point * on_col * w.used).sum(*entry.free)],
            by=[G, w.kept[-1]],
        )[:1]

    def ranges_of(self, found, rule, members):
        """The goals: ranges of the marked rows, and so of the tensors."""
        bounds = {}
        for m, counted, own in zip(found, self.infer(rule), members.values()):
            for q, among, w in zip(m.marks, self.infer(rules.from_counts(counted))[1:], [*own, *[None] * len(m.marks)]):
                if w:
                    [bounds[w]] = self.infer(amongWithin(*self.on_own_axes(w, among)[1:], *m.V.range))
                    self.goals |= {} if w in self.rooms else {bounds[w]: None}
                    continue
                [small] = self.infer(amongWithin(*among[1:], *m.V.range))
                self.goals[small], self.tidied[q.a.claim] = None, small
                bounds |= {s: self.range_of_places(s, q.a, small) for s in q.a.shapes}
        for w in (w for c in self.F.commitments for w in c.values() if w.tiled and self.pieces_of(w)[0] in bounds):
            self.range_of_tensor(w, bounds)
        self.ranges_of_words(bounds)

    def range_of_places(self, s, a, small):
        X, ends = self.places_of(s), small[-2:]
        card, at, word = X.claim.free
        if not s.region.bits:
            return self.infer(
                rules.withinBy(X, [card, at, word], [a(card, s.first + at, word)], [small], *ends), by=[X, *a.by]
            )[0]
        L, cover, tests = self.label_of(s), self.cover_of(s), self.label_tests(s.region)[0]
        (tile, n), live, (col, low, other) = (
            L.claim.free,
            cover.live,
            variables(col=a.shape[2], low=2**s.region.bits, other_tile=a.shape[1]),
        )
        bits = [*self.bits_within(L, *tests[::2]), *self.bits_within(live)]
        [apart] = self.infer(fewOnes(L, live, tile, other, [n]), adding=[(cover,)])
        kept = self.show(equal(live(n) * L(tile, n), L(tile, n)), [(cover, 1), apart])
        M, turned = define("picks", [n, tile], L(tile, n), tie(tile, 0), -tie(tile, 0) * live(n)), define(
            "marked tiles", [tile, card, col], a(card, tile, col)
        )
        C = define("picked", [n, card, col], (M(n, tile) * turned(tile, card, col)).sum(tile))
        self.infer(rules.withinBy(turned, [tile, card, col], [a(card, tile, col)], [small], *ends))
        rule = withinAt(C, M, turned, n, tile, other, [card, col], *ends)
        self.show(rule.needs[0], [M, apart, kept, is_bit(live(n))])
        self.show(rule.needs[1], [M], [(cover, -ONE)])
        mark = a.by[1]
        marked = self.show(equal(L(tile, n) * mark(tile), L(tile, n)), [L, *a.by[1:]])
        return self.infer(
            rules.withinFlat(
                X, [[card], [n, low], [word]], [live(n) * C(n, card, (low, word))], [bits[1], *self.infer(rule)], *ends
            ),
            by=[X, C, M, turned, kept, is_bit(live(n)), a.same, marked, a.by[2]],
        )[0]

    def range_of_tensor(self, w, bounds):
        own, pieces, names = self.leaf(w), self.pieces_of(w), self.naming(w.axes)
        s, masks = pieces[0], self.masks_on([a.size for a in w.axes], names.values())
        groups = {a: [v] for a, v in zip(w.axes, own.claim.free)}
        groups |= {s.shared: list(variables(its_card=self.cards, share=s.share.size))} if s.shared else {}
        groups |= {s.cut: list(variables(its_place=int(s.high.size), in_place=s.width // s.low))} if s.high else {}
        vs = [Var(f"wide {n}", rules.volume(group)) for n, group in enumerate(groups.values())]
        wide = define(
            "wide", vs, *(y.scale * self.entry_in_tiles(y, dict(zip(w.axes, vs)), self.places_of(y)) for y in pieces)
        )
        terms = Work([-t.at(dict(zip(vs, map(tuple, groups.values())))) for t in wide.claim.terms[1:]]).run()
        ends = [sum(y.scale * bounds[y][n] for y in pieces) for n in (-2, -1)]
        bits = [
            self.infer(rules.bitWithin(x, [Var("entry of a mask", *x.shape)]), by=[])[0]
            for x in Claim([*terms, *masks]).leaves
            if hasattr(x, "is_mask")
        ]
        bits += self.infer(
            rules.withinFlat(wide, list(groups.values()), terms, [*map(bounds.get, pieces), *bits], *ends), by=[wide]
        )
        self.goals[
            self.infer(
                rules.withinBy(own, list(own.claim.free), [product(masks) * wide(*own.claim.free)], bits, *ends),
                by=[own, wide],
            )[0]
        ] = None

    # A chunk's claim on the rows

    def hand_over_chunk(self, w, x):
        (on_point, on_row, on_col), (j, card, row), part = x.weights, x.index, x.last
        low, word, i = variables(low=2**w.bits, word=w.x.rows.shape[2], i=w.x.rows.shape[2] // 2)
        ks = part.coins(Var("col", low.size * i.size))
        on_word = define(
            "on words",
            [word],
            *((tie(word, 2 * i + h) * coef * eq_at(ks, i)).sum(i) for h, coef in enumerate(part.coefs)),
        )
        on_tile, w.on_low = define("on tiles", [card, row], -(on_point * on_row).sum(j)), eq_at(ks[log2(i.size) :], low)
        w.by_word = define(
            "by word",
            [card, word],
            (on_tile(card, row) * w.on_low * w.x.rows(card, low.size * (w.at + row) + low, word)).sum(row, low),
        )
        w.on_tile, w.on_word, eqs = (
            on_tile,
            on_word(word),
            product([eq_at(ks, i), w.on_low, eq_at(ks, Var("col", low.size * i.size))]).leaves,
        )
        new = [total(w.on_word * w.by_word(card, word)), total(product(x.weights) * w.x.points(j, w.at + row))]
        w.terms = self.trade(
            x.held,
            new[::-1],
            by=[x.levels[0], w.x.kept[0], w.by_word, on_tile, on_word, w.x.tiles, *on_col.leaves, *eqs],
        )[1:]

    def flat_columns(self, s, claim):
        w = claim.chunk
        return self.summand(
            s, dict(zip(("card", "word"), vs := w.by_word.claim.free)), [w.on_word], [w.by_word(*vs)], old=w.terms
        )

    def flat_rows(self, c, s, claim, part, on_word):
        w, (card, row, high, low) = claim.chunk, (
            vs := variables(card=self.cards, **{a: int(s.sizes.get(a, 1)) for a in ("row", "high", "low")})
        )
        public = [part.coef() * part.eq(card) * w.on_tile(card, (row, high)), w.on_low]
        return self.rows_part(c, s, w.x.first + w.first, vs, public, on_word, part.terms, [w.by_word, w.x.rows])


class HonestClassed:
    def true_limbs(self, w, V):
        """They follow from the words, so nothing is promised."""
        (X, a), own, made = self.rooms[w], self.leaf(w), {}
        sign, width, (*_, k, i) = (
            1 if w is next(y for y in self.rooms if self.rooms[y][0] is X) else -1,
            LIMB * w.limb.size,
            own.claim.free,
        )
        end = X.limits[sign < 0]
        for run in map(self.run_named, X.names):
            room = define("room", run.claim.free, *(terms := [sign * run.claim.terms[0], -sign * end * ONE]))
            self.by_rule(rules.withinBy(room, list(run.claim.free), terms, [within(run, *X.limits)], 0, 2**width - 1))
            bits, *facts = self.binary(room, width)
            made[bits] = *facts, room
        B, b, powers = in_a_row(list(made)), Var("its bit", width), constants(*(2**n for n in range(width)))
        for x, y in list(zip(B.layers, X.layers))[::-1]:
            j, by = y.claim.free[0], [made[part] for part in x.parts]
            cover = [(self.in_ranges(j, [part.shape[1] for part in x.parts]), -sign * end * ONE)] * bool(by[1:])
            made[x] = (
                *self.holds(is_bit(x(b, j)), [x, *(fact[0] for fact in by)]),
                *self.holds(
                    equal((powers(b) * x(b, j)).sum(b), sign * y(j), -sign * end * ONE),
                    [x, y, *(z for fact in by for z in fact[1:])],
                    cover,
                ),
            )
        terms, v = [2**n * B(LIMB * k + n, i) for n in range(LIMB)], Var("value", V.shape[0] - 1)
        by = self.makes(own, own.claim.free, *terms)
        self.by_rule(
            rules.withinBy(own, list(own.claim.free), terms, self.by_rule(rules.bitWithin(B, [b, j])), 0, v.size)
        )
        self.law([], (rule := amongRun(own, own.tops, V, v, 0)).needs[:2])
        self.by_rule(rule)
        self.holds(
            Claim(self.tensor(a)), [*by, *X.powers, powers], [(made[B][1], ONE, {j: self.naming(w.axes)[w.axes[-1]]})]
        )
        return {}

    def equal_marked(self, found, arrays, members, same, whole):
        """The prover counts unmarked entries as a number above the set."""
        (j, card), back, counted = self.js, [], []
        for m, (own, ws) in zip(found, members.items()):
            s, star, marks = m.s, m.V.range[1] + 1, []
            for q, w in zip(m.marks, [*ws, *[None] * len(m.marks)]):
                g = q.g(card, *q.vs)
                marks.append(
                    q._replace(a=define("entry or star", [card, *q.vs], g * q.a(card, *q.vs), star * ONE, -star * g))
                )
                among = "among", q.a, q.a.tops, s.V, s.v.top
                if w:
                    self.promised |= (
                        self.true_limbs(w, s.V)
                        if w in self.rooms
                        else {("among", self.leaf(w), self.leaf(w).tops, *among[3:]): None}
                    )
                    self.member(w, *among)
                else:
                    self.law([rules.FORMAT, q.a.claim], [among])
            back.append(m := m._replace(marks=marks, star=star))
            self.law([], [within(s.V, m.lo, star - 1)])
            marks_in = finder(marks)
            for claim in (x for x in markedBack([m], j, s.b.claim.free[0], [card]).needs[5:] if isinstance(x, Claim)):
                [q] = marks_in(claim)
                if q.a in claim.leaves:
                    self.holds(claim, [q.F, q.a, is_bit(q.g(card, *q.vs))])
            words = tops([card]), parts(m), s.V, s.v.top
            counted.append(
                (s, arrays[own], ("count", *words), [q.a for q in marks], *self.by_rule(countWithin(*words, s.c)))
            )
        self.counted_products(counted, markedBack(back, j, s.b.claim.free[0], [card]), same, whole)
