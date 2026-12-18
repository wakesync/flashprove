# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Claims over the field E of spec/PROTOCOL.md, section 5. The kernel holds them as debts, and its rules named "cross" work on them.

All leaves stay mod p, and E reads them through views. A coin of E is (a time, a view). E keeps a clock of its own.
"""

from functools import cache, cached_property, partial, wraps

from plan.moves import rules, syntax
from plan.moves.algebra import Cell, Work, chain
from plan.moves.later import Later
from plan.moves.rules import DOMAIN, is_bit, within
from plan.moves.schedule import NOTHING, exchange_later
from plan.moves.syntax import (
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    View,
    bit,
    coin,
    define,
    equal,
    ones,
    product,
    tie,
    variables,
    vec,
)

PARITY, WORD, ELEMENT, COLUMN, BASIS = range(5)
X, Y, BASIS_AT_POINTS = syntax.TWO, syntax.HALF, View(DOMAIN, 7, (2**32, 2**32))
H, I, J = variables(word_of_element=2, bit_of_word=64, bit_of_element=128)
TWO = Claim([2 * ONE])


@cache
def view(leaf, kind=PARITY):
    shape = leaf.shape
    x = View(leaf, kind, (shape, shape, shape[:-1], shape[1:], (2**32, *shape[:-1]))[kind])
    x.shown |= leaf.veiled  # The verifier works in E by itself.
    return x


def parities(x):
    """A term or claim on integers, read in E."""
    return rules.renamed(x, {leaf: view(leaf) for leaf in x.leaves})


def monomial(h, i):
    return Y.power(h) * X.power(i)


def eq(ks, v):
    return product(bit(k, b, v) for b, k in enumerate(ks))


def coins_in(claim):
    return [f.head[1] for t in claim.terms for f in t.fs if f.kind in ("vec", "pow", "bit")]


def reads(terms):
    claim = Claim(terms)
    return list({x.of: None for x in (*claim.leaves, *(k[1] for k in coins_in(claim)))})


def clock(claim):
    """The first time at which all its coins are drawn."""
    return max((k[0] + 1 for k in coins_in(claim)), default=0)


def over(claim, now=None):
    return "over", (List(), clock(claim) if now is None else now, claim)


def indices(shape):
    return [Var(f"index {n}", size) for n, size in enumerate(shape)]


def cross(function):
    @wraps(function)
    def make(*args):
        rule = rules.rule(function)(*args)
        return rule._replace(words=("cross", *rule.words))

    return make


@cross
def steps(back, now, claim, xs, used, result):
    ends, beside = ([over(result, now)] if result else [], [over(claim, now)]), [
        over(x, min(now, clock(x))) for x in used
    ]
    return ends[back] + beside, ends[not back], back, over(claim, now)[1], [b[1] for b in beside], xs


@cross
def merge(back, now, a, b, k):
    ends = [over(Claim(a.terms + b.terms, a.pending), now)], [over(a, now), over(b, now)]
    return ends[back], ends[not back], back, over(a, now)[1], b, k


@cross
def assume(claim, wanted, now):
    return [over(claim, now)], [over(claim, wanted)], over(claim, wanted)[1], [], now


@cross
def settled(claim, now):
    return [over(claim, now + 1)], [over(claim, now)], over(claim, now)[1]


@cross
def sumIs(leaf, params, body, now):
    return [], [over(equal(view(leaf, ELEMENT)(*params), *body), now)]


@cross
def wordBits(b, a, i, vs):
    return [], [is_bit(b(i, *vs)), over(equal(view(a, WORD)(*vs), (view(b)(i, *vs) * X.power(i)).sum(i)))]


@cross
def extWords(a, h, vs):
    return [], [over(equal(view(a, ELEMENT)(*vs), (Y.power(h) * view(a, WORD)(*vs, h)).sum(h)))]


@cross
def column(a, h, i, j):
    return [], [over(equal(view(a, COLUMN)(j), (view(a)((h, i), j) * monomial(h, i)).sum(h, i)))]


@cross
def coinIs(k, v):
    return [], [over(equal(vec(k, v), k[1](v)))]


@cross
def two():
    return [], [over(TWO)]


@cross
def modulus():
    return [], [
        over(equal(X.power(64), X.power(4), X.power(3), X.power(1), ONE)),
        over(equal(Y.power(2), Y.power(1), X.power(61))),
    ]


@cross
def invert(inverse, x, ks, now):
    return (
        [over(x.claim, now), over(inverse.claim, now)],
        [over(equal(inverse() * ones(ks), ONE), now)],
        inverse,
        x,
        [(k, 1) for k in ks],
        now,
    )


@cross
def lift(claim, bounds):
    return [claim, *bounds], [over(parities(claim))], list(claim.terms), [], [b[1:] for b in bounds]


@cross
def apart(claim, bounds, hs, vs):
    in_E = Claim(map(monomial(hs, vs).sum(*hs, *vs).inside, parities(claim).terms))
    return [over(in_E), *bounds], [claim], list(claim.terms), [b[1:] for b in bounds], hs, vs


@cross
def lined(root, W, g, columns, M, cell, tosses, ks, c, q, i, r, s):
    f, ans, z, *_ = root
    of_column, of_answers, of_rows = (
        (x * eq(ks, r)).sum(r) for x in (view(columns, WORD)(q, r), view(ans, ELEMENT)((s, r)), view(W, ELEMENT)(c, r))
    )
    tests = equal(of_column, (view(M)(q, i) * g(c) * BASIS_AT_POINTS(c, i)).sum(i, c)), equal(
        of_answers, (g(c) * view(z, BASIS)(c, s)).sum(c)
    )
    return (
        [*map(over, tests), columns.claim],
        [over(equal(g(c), of_rows))],
        root,
        W,
        g,
        columns,
        M,
        cell,
        tosses,
        ks,
        c,
        q,
        i,
        r,
        s,
        [],
        clock(tests[0]),
    )


@cross
def byPoint(D, point, h, i):
    return [equal((D(h, i) * point.power(h, 0) * point.power(i, 1)).sum(h, i))], [equal(D(h, i))]


def claims(debts):
    return [x if isinstance(x, Claim) else x[1][2] for x in debts]


class Plain(Work):
    """Leaves a tie whole if neither side is a variable."""

    def hard_tie(self, cell, f):
        return False


class Even(Work):
    """Terms with even coefficients are 0."""

    def run(self):
        super().run()
        for cell in (cell for cells in self.resting.values() for cell in cells if cell.term.coef % 2 == 0):
            self.collect(cell, *self.use(TWO, cell.term._replace(coef=-cell.term.coef // 2)))
        return [cell.term for cell in self.cells]


class Extension:
    """Reasoning in E, and the binary equation."""

    def __init__(self, moves):
        self.moves, self.now, self.equation, self.newest = moves, 0, Claim([0 * ONE]), None
        self.bounds = {}  # by leaf, its debt "within"; any other leaf that E reads has bits
        for claim in NOTHING, self.equation:
            self.show(claim)

    def infer(self, rule):
        return claims(self.moves.infer(rule))

    def define(self, name, params, *terms):
        terms = List(t.at({v: 0 for v in t.free if not v.top}) for t in terms)
        leaf = Leaf(name, (*(v.size for v in params), H.size), all(t.shown for t in terms))
        leaf = self.moves.shared(("in E", *params, terms), lambda: leaf) if leaf.shown else leaf  # one for all branches
        x = view(self.moves.ghost(leaf, ("is", leaf, "sum", List(params), terms), reads(terms)), ELEMENT)
        [x.claim], x.body = self.infer(sumIs(leaf, List(params), terms, clock(Claim(terms)))), terms
        assert len(x.claim.free) == len(params), f"{name} has other free variables than {params}: {x.claim}"
        return x

    def proof(self, claim, by=(), adding=(), now=0, kind=Work):
        """Gives, afterwards, the rules by which the claim follows from these equations, whose coins are all drawn."""
        return partial(self.rules_of, claim, Later(kind, claim.terms, by, adding), now)

    def rules_of(self, claim, work, now):
        now = max(now, *map(clock, [claim, *work.used]))
        found = [steps(False, now, claim, [chain(work.steps)], work.used, None), assume(claim, clock(claim), now)]
        return found[: 1 + (now > clock(claim))] * (claim not in work.used)

    def show(self, claim, *how, **more):
        self.moves.afterwards(lambda found: [*map(self.moves.infer, found())], self.proof(claim, *how, **more))
        return claim

    # Integers

    def bounds_in(self, terms):
        return [self.bounds.get(leaf) or within(leaf, 0, 1) for leaf in Claim(terms).leaves]

    def lift(self, claim):
        return self.infer(lift(claim, self.bounds_in(claim.terms)))[0]

    def has_bits(self, leaf, by):
        self.moves.infer(rule := rules.bitWithin(leaf, indices(leaf.shape)), by=by)
        [leaf.bits] = rule.needs
        return leaf

    @cached_property
    def units(self):
        return self.define("units", [J], (tie(J, (H, I)) * monomial(H, I)).sum(H, I))

    @cache
    def element(self, leaf):
        """The leaf's last index runs over the coefficients of an element."""
        return self.define(f"{leaf} in E", vs := indices(leaf.shape[:-1]), (self.units(J) * view(leaf)(*vs, J)).sum(J))

    @cache
    def bits_of(self, x):
        """The reverse. Its .spells is the claim that x is these bits."""
        vs, ghost = indices(x.shape), Leaf(f"bits of {x}", (I.size, *x.of.shape), x.shown)
        ghost = self.moves.shared(("bits", x), lambda: ghost)
        self.moves.ghost(ghost, ("is", ghost, "bits", x.of, x.of.tops), [x.of])
        are_bits, word = self.infer(wordBits(ghost, x.of, I, [*vs, H]))
        self.moves.infer(rules.bitWithin(ghost, [I, *vs, H]))
        leaf = self.moves.shared(
            ghost, lambda: define(ghost.name, [*vs, J], (tie(J, (H, I)) * ghost(I, *vs, H)).sum(H, I))
        )
        by = [
            *self.infer(extWords(x.of, H, vs)),
            word,
            self.units,
            self.lift(self.has_bits(leaf, [leaf, are_bits]).claim),
        ]
        leaf.spells = self.show(equal(x(*vs), (self.units(J) * view(leaf)(*vs, J)).sum(J)), by)
        return leaf

    # Coins

    def coins(self, name, n, label, later=0):
        return self.now + later, view(self.moves.made(name, (n, H.size), label, ("ext", n)), ELEMENT)

    def as_leaf(self, k, leaf=None):
        """Equations that turn coins into their view, or into a leaf that is defined as it."""
        [claim] = self.infer(coinIs(k, v := Var("its coin", *k[1].shape)))
        return [
            self.show(equal(x, (leaf or k[1])(at)), [leaf] * bool(leaf), [(claim, -ONE, {v: at})])
            for x, at in ((vec(k, v), v), (coin(k), 0))
        ]

    def invert(self, ks):
        """Returns a leaf, and the claim that it cancels these coins, the last of which is the newest."""
        inverse = self.define("inverse", [], (coins := self.define("coins", [], ones(ks))).power(2**128 - 2))
        self.infer(sumIs(inverse.of, [], inverse.body, self.now))
        return inverse, *self.infer(invert(inverse, coins, list(ks), self.now))

    # A claim gives way to the next. For the honest prover each step also runs the other way.

    def both_ways(self, rule, *args):
        self.moves.afterwards(
            lambda now: (self.moves.infer(rule(False, now, *args)), self.moves.by_rule(rule(True, now, *args))),
            self.now,
        )

    def advance(self, claim, xs, terms, used=(), pending=()):
        self.newest = Claim(terms, pending or claim.pending)
        self.both_ways(steps, claim, xs, used, self.newest)
        return self.newest

    def record(self, claim, work, pending=()):
        return self.advance(claim, [chain(work.steps)], [cell.term for cell in work.cells], work.used, pending)

    def restate(self, claim, old, new, **how):
        if old == new:
            return claim
        work = exchange_later(cells := list(map(Cell, claim.terms)), old, new, **how)
        return self.advance(claim, work.steps, [cell.term for cell in cells], work.used)

    def weigh(self, claim, *weights):
        """A weight is (coins, their variables)."""
        if clock(claim) < self.now and claim != self.newest:
            self.moves.infer(assume(claim, clock(claim), self.now))
            self.moves.by_rule(assume(claim, self.now, clock(claim)))
        around = Term(1, tuple(v for _, vs in weights for v in vs), tuple(vec(*w).fs[0] for w in weights))
        return self.advance(claim, [("weigh", List(vs), k) for k, vs in weights[::-1]], map(around.inside, claim.terms))

    def merge(self, a, b, k):
        self.both_ways(merge, a, b, k)
        return Claim(a.terms + b.terms, a.pending)

    def settle(self, claim, k):
        """The draw of k, and of the other coins of this time."""
        self.moves.watch(k[1].of.round, "luck", "settle", self.now, claim)
        for x in {claim: None, self.equation: None}:
            self.moves.infer(settled(x, self.now) if x == claim else assume(x, self.now, self.now + 1))
            self.moves.by_rule(assume(x, self.now + 1, self.now))
        self.now += 1

    def wait_till(self, now):
        """So that all branches give the next coins the same time."""
        assert now >= self.now
        if now > self.now:
            self.moves.infer(assume(self.equation, self.now, now))
            self.moves.by_rule(assume(self.equation, now, self.now))
            self.now = now

    # The equation

    def join(self, *items):
        """Each is a claim and one weight, all from one draw. Returns their terms."""
        weighed = [self.weigh(*item) for item in items]
        for claim, (_, (k, _)) in zip(weighed, items):
            self.equation = self.merge(self.equation, claim, k)
        self.settle(self.equation, k)
        return [claim.terms for claim in weighed]

    def trade(self, old, new, **how):
        self.equation = self.restate(self.equation, old, new, **how)
        return new

    def held(self, leaf):
        return [t for t in self.equation.terms if leaf in t.leaves]

    def pack(self, name, terms):
        self.trade(terms, [(leaf := self.define(name, [], *terms))()], by=[leaf])
        return leaf

    def absorb(self):
        """The terms without a secret become one leaf, which is the machine's -phi."""
        return self.pack("binary public", [t for t in self.equation.terms if t.shown])

    def conclude(self, *how):
        self.moves.infer(assume(self.show(self.equation, *how), self.now, 0))
        self.moves.by_rule(assume(self.equation, 0, self.now))
