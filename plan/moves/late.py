# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A tick's late equation (plan/exact.py, late.py). It runs like the first one, on residues modulo the tick's prime."""

from collections import Counter, defaultdict
from functools import cache, partial
from itertools import count
from types import SimpleNamespace

from plan.exact import WORD_BYTES, WORDS
from plan.extra import mixins
from plan.moves import fields, rules
from plan.moves.algebra import Cell
from plan.moves.descent import Descent, entry_of
from plan.moves.fields import dyadic, half, ints, two
from plan.moves.lots import wrapping
from plan.moves.replay import Replay
from plan.moves.schedule import EQUATION, find
from plan.moves.sumchecks import Sumchecks
from plan.moves.syntax import EXACT, ONE, Claim, Var, define, equal, in_field, ones, product, tie
from plan.moves.tensors import LIMB, Tensors
from plan.moves.ticks import Ticks
from plan.moves.waiting import Waiting
from plan.tensors import Public, Term

UNIT, WORD = 133, Var("word of a number", WORDS)


def value_of(number, *card):
    return (two(8 * WORD_BYTES * WORD) * half(UNIT) * ints(number)(0, (*card, WORD))).sum(WORD)


def pending(ks, step):
    if type(step) is tuple and step[0] == "both":
        return pending(pending(ks, step[1]), step[2])
    return (*ks, step[1]) if step[0] == "start" else ks[1:] if step[0] == "round" else ks


class Uncarried:
    riders, cells_left = (), None

    def end_folds(self, value_of, unit):
        pass


class Late(*mixins("plan.moves.chain.carry.Folds"), Uncarried, Waiting, Descent, Tensors, Sumchecks, Replay):
    """Attributes that it lacks, but for on_EVENT methods, come from m, the first equation's schedule."""

    gathered = Ticks.gathered
    now = property(lambda self: self.m.now, lambda self, now: setattr(self.m, "now", now))

    def __init__(self, m, late, q):
        self.m, self.field, self.planned = m, q, late
        self.parts, self.trace, self.sleeping, self.bundles, self.last_merge, self.met = (
            {},
            [],
            defaultdict(list),
            [],
            0,
            set(),
        )
        self.cells, self.unseen, self.serials = [Cell(0 * ONE)], None, count()
        self.equation = SimpleNamespace(claim=Claim([0 * ONE]), merged=[])
        self.since, self.done = [], {}  # by age: the later sum-checks' product, and the terms that move no more
        self.readings, self.matrices, self.alike = {}, [], {}
        t, i = late.mask_table, Var("i", late.pool.size)
        v = self.axes(t)
        z = self.row_values(t, late.masks_point, ONE, two(v.lane))
        self.pool = define(
            "late masks",
            [i],
            (tie(i, (v.card, v.j1, v.slot)) * two(32 * v.plane) * z(v.card, v.j1, 0, (v.slot, v.plane))).sum(
                v.card, v.j1, v.slot, v.plane
            ),
        )
        self.leaves = {late.pool.buffer: self.pool}

    def __getattr__(self, name):
        def outside(*args, **named):
            with in_field(None):
                return found(*args, **named)

        if name.startswith("on_"):
            raise AttributeError(name)
        return outside if callable(found := getattr(self.m, name)) else found

    # The kernel holds the equation as a debt, so each of its states is written out.

    def look(self):
        if self.unseen is not None:
            self.unseen += (cell.term for cell in self.cells)
        self.unseen = None

    def add(self, kind, *entry, round=None):
        def result(steps):
            ks = x.claim.pending
            for step in steps:
                ks = pending(ks, step)
            with in_field(self.field):  # A claim may join in an earlier round than steps that went before it here.
                return Claim(terms + [t for n, more in x.merged if n > serial for t in more], ks)

        self.look()
        x, serial = self.equation, next(self.serials)
        if kind == "steps" and entry[0] is EQUATION:
            self.unseen = terms = []
            kind, entry = "late_steps", (x, entry[1], entry[2], result)
        elif kind == "merge":
            a, b = (None if y is EQUATION else y for y in entry[:2])
            kind, entry = "late_merge", (x, a, b, entry[2], lambda: b and x.merged.append((serial, b.terms)))
        super().add(kind, *entry, round=round)

    def on_equation(self):
        self.look()
        return super().on_equation()

    def trade(self, old, new, **how):
        self.look()
        return super().trade(old, new, **how)

    def label(self, n, round, key=None):
        return round, ints(self.made("late coins", [n], super().label(n, round, key), ("late", n)))

    def send(self, *what):
        return ints(super().send(*what))

    # Tensors

    def term(self, term, names={}, near=True, read=None):
        every = self.naming(term.variables, names)
        factors = [self.factor(leaf, [every[v] for v in vs]) for leaf, vs in term.factors]
        return (dyadic(term.coef) * product(factors)).sum(*(x for v, x in every.items() if x and v not in names))

    def factor(self, leaf, index):
        if hasattr(leaf, "given"):  # residues of an earlier prime
            return self.exact_factor(leaf, index)
        if (
            leaf in self.meanings
            or not getattr(leaf, "of_bits", False)
            and (leaf.made_of or leaf.weighed or isinstance(leaf, Public) and leaf.data is None)
        ):
            return super().factor(leaf, index)
        return self.exact_factor(leaf, index)

    def leaf(self, leaf, near=True):
        """The leaf, or else the claim that unfolds it."""
        return (
            super().leaf(leaf)
            if leaf.weighed or leaf.made_of and not getattr(leaf, "of_bits", False)
            else self.m.definition(self.long(leaf))
        )

    def number(self, x):
        return dyadic(x)

    def plane_weights(self, form, plane):
        [total, *_] = self.form_terms(form, partial(tie, own := Var("any plane", plane.size))) or [0 * ONE]
        return define("on planes", [own], total)(plane)

    @cache
    def recut(self, t):
        with in_field(None):
            N, bits = self.m.natural(t, X := self.current(t.handle)), self.are_bits(X)
            small = self.infer(rules.withinBy(N, N.claim.free, [-N.claim.terms[1]], [bits], 0, t.shape[2]))
        return ints(N), *self.infer(fields.lift(N.claim, [*small, bits]))

    def current(self, t):
        return self.near(t) if t in self.nears else self.reference(t)

    @cache
    def hot(self, link):
        claim = self.outside_hot(link)
        return self.infer(fields.lift(claim, [self.are_bits(*claim.leaves)]))[0]

    def on_terms(self, new, given, plain):
        if self.expected is None and any(
            term in self.like_terms or self.waiting_terms[term] for term in given
        ):  # They were only taken out.
            self.expect(list(map(self.take_term, given)))
        super().on_terms(new, given, plain)

    # Sum-checks never divide. All other terms take the product of the coins.

    def aged(self, age, t):
        return self.since[age]().inside(t) if age < len(self.since) else t

    def park(self, own):
        moving = {
            *map(self.term, +self.waiting_terms),
            *self.riders,
            *(self.aged(age, x()) for (age, _), x in self.done.items()),
        }
        done = [cell for cell in self.cells if cell not in own and not cell.term.shown and cell.term not in moving]
        for waits in False, True:
            if cells := [
                cell for cell in done if cell.term and all(x.shown or x.veiled for x in cell.term.leaves) == waits
            ]:
                self.done[len(self.since), waits] = self.pack("done", cells)
        riding = self.pack("riding", [cell for cell in self.cells if cell not in own])
        riding.shown = False
        return riding

    def spread(self, leaf, around):
        work, [cell] = self.on_equation(), find(self.cells, [around.inside(leaf())])
        work.collect(work.use(leaf.claim, -around, n=0)[0], cell)
        self.record(work)

    def dismount(self, rider, riding, ks):
        scale = define("scale", [], ones(ks))
        self.trade([rider.term], [scale() * riding()], by=[scale])
        self.spread(riding, scale())
        old = [scale().inside(self.aged(age, x())) for (age, _), x in self.done.items()]
        self.since = [define("since", [], scale() * x()) for x in self.since] + [scale]
        self.trade(old, [self.aged(age, x()) for (age, _), x in self.done.items()], by=self.since[:-1])
        return lambda: ONE

    def on_aged(self, new, old, age, before):
        self.meanings[new.factors[-1][0]] = partial(entry_of, self.aged(age, ONE), [])
        self.trade([self.aged(before, self.take_term(old))], [self.term(new)], by=self.since[:-1][age : age + 1])
        self.waiting_terms[new] += 1

    # Draws

    @property
    def bytes(self):
        return {toss: ints(D) for toss, D in self.m.bytes.items()}

    @cache
    def by_bytes(self, M):
        W = wrapping(M.lot.A, M.lot.g)
        with in_field(None):
            (claim, *whole), own = self.m.by_bytes(M), wrapping(M.lot.A, M.lot.g)
            bounds = [self.one_hot(x)[2] for x in (M, M.D)] + self.infer(
                rules.withinBy(own, own.claim.free, [-t for t in own.claim.terms[1:]], [], 0, 2**40)
            )
        lifted, laid = (self.infer(fields.lift(x, more))[0] for x, more in ((claim, bounds), (own.claim, bounds[2:])))
        return [
            self.show(
                rules.renamed(lifted, {ints(own): W}),
                [self.show(rules.same(ints(own), W, W.claim.free), [laid, W])],
                [(lifted, -ONE)],
            ),
            *[W] * len(whole),
        ]

    def on_waits(self, term, parts):
        self.twice.update((x, self.hot(x)) for x, _ in parts[0].factors if x in self.m.twice)
        super().on_waits(term, parts)

    def on_waited(self, late, age):
        self.spread_done(True)
        self.waited = self.aged(age, ONE)

    def spread_done(self, waits=False):
        for key in [key for key in self.done if key[1] == waits]:
            self.spread(self.done.pop(key), self.aged(key[0], ONE))

    # Claims

    def row_values(self, t, point, wa, wl):
        if (t, id(point)) not in self.readings:
            v, X = self.axes(t), self.current(t)
            b = define("on places and lanes", [v.a, v.lane], wa * wl)
            term = tie(v.card, (v.side, v.c)) * wa * wl * ints(X)(v.digits, v.c, v.row, v.lane)
            z = self.readings[t, id(point)] = define(
                f"z of {t.name}", [v.card, v.j1, v.j2, v.row], term.sum(v.side, v.c, v.a, v.lane)
            )
            z.table, z.X, z.b, z.point = t, X, b, point
        return self.readings[t, id(point)]

    def on_matrix_claim(self, claim, parts, k, taken):
        """On weights, or on a tensor whose claim is carried to a later tick. A third part weighs the cards, which then carry a number each."""
        (leaf, axes), apart = claim.factors[0], len(parts) - 2
        sides = axes[apart and axes[0] not in parts[0].variables : k], axes[k:], axes[:1]
        a, b, *c = map(self.weights_on, sides, parts)
        term, around = (a * b * self.tensor(leaf)[0]).sum(*self.vars(axes[apart:])), product(c).sum(
            *self.vars(axes[:apart])
        )
        self.trade([self.take_term(claim)], [around.inside(term)], by=(a * b * around).leaves)
        self.matrices.append(
            SimpleNamespace(leaf=leaf, a=a, b=b, k=k, term=term, around=around, taken=taken, age=len(self.since))
        )

    def weights_on(self, axes, part):
        if (key := (axes, part.coef, frozenset(Counter(part.factors).items()))) not in self.alike:
            self.alike[key] = define("weights", vs := self.vars(axes), self.term(part, self.naming(axes)))(*vs)
        return self.alike[key]

    def on_back(self, term, words):
        x, (_, *coins, a, b) = self.carried_sums[words], term.factors
        for (leaf, axes), w in zip((a, b), (x.a, x.b)):
            self.meanings[leaf] = partial(entry_of, w, list(map(self.var, axes)))
        self.expect(self.join(fields.here(x.back), *(self.term(Term(1, [k]), self.naming(k[1])) for k in coins))[:1])

    def on_late_end(self, late):
        assert not +self.waiting_terms
        self.m.late = None

    def on_pause_late(self, late):
        self.m.late = None

    def end(self):
        """Once the numbers are committed. Returns the equation, and its terms as (a, b, the leaf that they weigh, how to claim it)."""
        self.spread_done()
        self.unfold([self.gathered(self.pool, self.pool.claim.free)[1]], self.pool)
        tables, weights, numbers = [], [], []
        for z in self.readings.values():
            v, (a, term) = self.axes(z.table), self.gathered(z, z.claim.free)
            tables.append((a((v.side, v.c), v.j1, v.j2, v.row), z.b(v.a, v.lane), z.X(v.digits, v.c, v.row, v.lane), z))
            self.trade([term], [whole(*tables[-1])], by=[z, z.b])
        for x in self.matrices:
            old = [self.aged(x.age, x.around.inside(x.term))]
            if x.leaf.carried:
                with in_field(EXACT):
                    x.said = equal(x.term, value_of(self.committed_number(x.taken), *x.around.bound))
                self.carried_sums[x.taken], [said] = x, self.infer(fields.down(x.said))
                self.trade(
                    old,
                    [self.aged(x.age, -x.around.inside(said.terms[1]))],
                    adding=[(said, -self.aged(x.age, x.around))],
                )
                continue
            entry, scale, by = self.m.in_limbs(x.leaf)
            b = define("weights", x.b.free, self.aged(x.age, x.b) * scale)
            weights.append((x.a, b(*x.b.free), entry, x))
            self.trade(old, [whole(*weights[-1])], by=[b, *by])
        self.end_folds(value_of, UNIT)
        for words in (c.words for c in self.planned.on_numbers):
            a, term = self.gathered(
                ints(number := self.committed_number(words)), [Var("only", 1), word := Var("any word", number.shape[1])]
            )
            numbers.append((a(0, word), ONE, number(0, word), words))
            self.trade([term], [whole(*numbers[-1])])
        self.absorb()
        self.add("late_end", self.equation)
        return Claim(cell.term for cell in self.cells), tables, weights, numbers


def whole(a, b, x, _):
    term = a * b * fields.parities(x) * (two(64 * LIMB) if LIMB in x.free else ONE)
    return term.sum(*term.free)
