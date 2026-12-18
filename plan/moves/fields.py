# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Exact claims, and claims modulo a drawn prime (spec/PROTOCOL.md, section 8). All leaves stay mod p, and these claims read them through views."""

from collections import namedtuple
from functools import cache, wraps

from plan.moves import rules
from plan.moves.extension import reads
from plan.moves.syntax import (
    EXACT,
    FIELD,
    HALF,
    ONE,
    TWO,
    Claim,
    Leaf,
    List,
    View,
    equal,
    given,
    in_field,
    of_field,
    single,
    tie,
    volume,
)
from plan.rationals import rational

Let = namedtuple("Let", "id params n g body")
Extent = namedtuple("Extent", "terms lo hi shut")


@cache
def ints(leaf):
    x = View(leaf, 0, leaf.shape)
    x.shown, x.veiled = (True, False) if hasattr(leaf, "large") else (leaf.shown, leaf.veiled)
    return x


def parities(x):
    return rules.renamed(x, {leaf: ints(leaf) for leaf in x.leaves})


def is_veiled(leaf, terms):
    return not leaf.shown and all(x.shown or x.veiled for x in Claim(terms).leaves)


def two(k):
    return TWO.power(k)


def half(k):
    return HALF.power(k) if k else ONE


def dyadic(x):
    x = rational(x)
    return x.numerator * half(x.denominator.bit_length() - 1)


class Long(View):
    """The integer of n limbs of 64 bits, on the leaf's last index, over 2^g."""

    let = None

    def __init__(self, of, g):
        super().__init__(of, 2, of.shape[:-1])
        self.n, self.g = of.shape[-1], g

    def __call__(self, *args):
        assert len(args) == len(self.shape), f"{self} has the shape {self.shape}"
        return single(("leaf", self), *args, self.n, self.g)

    @property
    def claim(self):
        """Its definition, in the current field."""
        if self.let:
            with in_field(FIELD[-1] or EXACT):
                return given(("longIs", self.let), equal(self(*self.let.params), *self.let.body))

    def in_limbs(self, j, *args):
        return given(
            ("limbs", self.of, List(self(*args).fs[0].args[:-2]), self.g, j),
            equal(self(*args), (ints(self.of)(*args, j) * two(64 * j) * HALF.power(self.g)).sum(j)),
        )


def halves(t):
    return sum(f.args[0].most if f.leaf is HALF else getattr(f.leaf, "g", 0) for f in t.fs)


def most(terms, g, sizes={}):
    """The size of their sum times 2^g. Some views have sizes in bits, and the others may hold anything."""

    def bits(f):
        return (
            0
            if not f.leaf
            else (
                sizes[f.leaf]
                if f.leaf in sizes
                else (
                    f.args[0].most
                    if f.leaf is TWO
                    else f.args[0].most - f.args[0].c if f.leaf is HALF else 127 + 64 * getattr(f.leaf, "n", 0)
                )
            )
        )

    return sum(abs(t.coef) * volume(t.bound) << g - halves(t) + sum(map(bits, t.fs)) for t in terms)


def long(name, params, g, *terms, n=None):
    """An exact sum that is whole after g doublings, by default as many as its form asks for."""
    terms = List(t.at({v: 0 for v in t.free if not v.top and v not in params}) for t in terms)
    g = max(map(halves, terms), default=0) if g is None else g
    least = (most(terms, g).bit_length() + 1) // 64 + 1
    assert least <= (n := n or least)
    leaf = Leaf(name, (*(v.size for v in params), n), all(t.shown for t in terms))
    leaf.move, leaf.reads = ("ghost", ("is", leaf, "digits", List(params), terms, g, 64, n, True)), reads(terms)
    x = Long(leaf, g)
    x.veiled = leaf.veiled = is_veiled(leaf, terms)
    x.let, x.reads = Let(leaf, List(params), n, g, terms), list(Claim(terms).leaves)
    return x


def residue(q, leaf, params, terms):
    """What define() makes modulo q. Its .bound is a known debt."""
    leaf.veiled = is_veiled(leaf, terms)
    leaf.move, leaf.reads, x = ("ghost", ("is", leaf, "residue", q, params, terms)), [q, *reads(terms)], ints(leaf)
    x.claim, x.bound = equal(x(*params), *terms), rules.within(leaf, 0, 2**126 - 1)
    x.reads = list(given(("residueIs", leaf, params, terms, x.claim.over()[1]), x.claim, x.bound).leaves)[1:]
    assert len(x.claim.free) == len(params), f"{leaf} has other free variables than {params}: {x.claim}"
    return x


def here(claim):
    """The same terms in the current field."""
    return Claim(claim.terms)


def exactly(claim):
    with in_field(EXACT):
        return here(claim)


def exact(function):
    """A rule of the current field."""

    @wraps(function)
    def make(*args):
        rule = rules.rule(function)(*args)
        return rule._replace(words=of_field(*rule.words))

    return make


def lift(claim, bounds):
    return rules.Rule(
        of_field("shared", "lift", list(claim.terms), [], [b[1:] for b in bounds]),
        [claim, *bounds],
        [here(parities(claim))],
    )


@exact
def lower(claim):
    return [exactly(parities(claim))], [claim], list(claim.terms)


@exact
def alike(claim):
    """Of a claim mod p that two entries are equal."""
    (a,), (b,) = (t.fs for t in claim.terms)
    return [claim], [here(parities(claim))], a.leaf, b.leaf, list(a.args), list(b.args)


@exact
def down(claim):
    return [claim], [here(claim)], claim.over()


@exact
def nought(back, claim):
    ends = [claim], [("ranged", Extent(List(claim.terms), 0, 0, True))]
    return ends[back], ends[not back], back, list(claim.terms)


@exact
def byPrime(bounds, longs, claims, bits):
    return (
        [*map(here, claims), *(exactly(x.claim) for x in longs), *bounds],
        claims,
        [b[1:] for b in bounds],
        [x.let for x in longs],
        claims,
        bits,
    )


@exact
def squares(rest, t, vs, R, bounds, longs):
    needs = [Claim([t.inside(t).sum(*vs), *rest]), *(x.claim for x in longs), *bounds]
    return (
        needs,
        [("ranged", Extent(List([t]), -R, R, True))],
        rest,
        list(t.fs),
        vs,
        R,
        [b[1:] for b in bounds],
        [x.let for x in longs],
    )


def ranged(terms, lo, hi):
    return "ranged", Extent(List(terms), lo, hi, True)


@exact
def reached(terms, lo, hi, bounds, ranges, longs):
    """A range is (a Long, its variables, lo, hi)."""
    needs = [*(ranged([x(*vs)], *ends) for x, vs, *ends in ranges), *(exactly(x.claim) for x in longs), *bounds]
    return (
        needs,
        [ranged(terms, lo, hi)],
        terms,
        lo,
        hi,
        [b[1:] for b in bounds],
        [(Let(x.of, List(vs), x.n, x.g, []), *ends) for x, vs, *ends in ranges],
        [x.let for x in longs],
    )


@exact
def rangedPick(x, M, d, p):
    return [("ranged", x)], [ranged(map(ints(M)(d, p).sum(p).inside, x.terms), x.lo, x.hi)]


def digits(name, vs, x, point, width, j):
    """The unsigned digits of the sum in the range x, times 2^point. Returns the leaf, and the rule that gives its claim and bound."""
    leaf, terms = Leaf(name, (v.size for v in (*vs, j))), x[1].terms
    leaf.move, leaf.reads = ("ghost", ("is", leaf, "digits", List(vs), terms, point, width, j.size, False)), reads(
        terms
    )
    gives = [
        equal((ints(leaf)(*vs, j) * two(width * j)).sum(j), *(2**point * t for t in terms)),
        rules.within(leaf, 0, 2**width - 1),
    ]
    return leaf, rules.Rule(of_field("digitsIn", leaf, List(vs), x[1], point, width, j, False), [x], gives)


@exact
def restate(x, terms, d, ds, values, n):
    both = [*terms, *(-t.instance(values, n) for t in x.terms)]
    return (
        [("ranged", x), Claim(map(tie(d, ds).inside, both))],
        [("ranged", x._replace(terms=List(terms)))],
        x,
        list(terms),
        d,
        ds,
        list(values.items()),
        n,
    )
