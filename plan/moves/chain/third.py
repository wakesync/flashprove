# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Claims in G = GF(2^127) and in the ring Z of its logarithms (spec/LONG.md, section 3).

All leaves stay mod p, and an element of G is two words on a last index.
"""

from functools import cache, cached_property, wraps
from itertools import accumulate

from plan.moves import rules
from plan.moves.algebra import Work, chain
from plan.moves.extension import ELEMENT, WORD, clock, over, parities, reads, steps, view
from plan.moves.syntax import (
    DOMAIN,
    ONE,
    TWO,
    Claim,
    Leaf,
    List,
    Ring,
    Var,
    View,
    above,
    aff,
    define,
    equal,
    given,
    in_field,
    of_field,
    ones,
    product,
    single,
    some,
    substituted,
    tie,
    vec,
)

G, Z = Ring(False), Ring(True)
T, ints, ORDER = TWO, view, 2**127 - 1


def element(leaf):
    return view(leaf, ELEMENT)


@cache
def number(leaf):
    """In Z: two words as one number."""
    return View(leaf, 1, leaf.shape[:-1])


@cache
def log(x):
    return View(x.of, 3, x.shape)


@cache
def bits_view(leaf):
    """In G: a bit of an entry."""
    return View(leaf, 3, (64, *leaf.shape))


@cache
def index_leaf():
    return View(DOMAIN, 7, (2**64,))


def index(a):
    return index_leaf()(a)


def sum_in_G(leaf, params, terms):
    """What define() makes in G."""
    leaf.shape += (2,)
    leaf.move, leaf.reads, x = ("ghost", ("is", leaf, "sumG", params, terms)), reads(terms), element(leaf)
    x.claim = equal(x(*params), *terms)
    x.reads = list(given(("sumIs", leaf, params, terms, x.claim.over()[1]), x.claim).leaves)[1:]
    assert len(x.claim.free) == len(params), f"{leaf} has other free variables than {params}: {x.claim}"
    return x


G.residue = sum_in_G


def exp(name, params, *body):
    """T to the power of this sum in Z. The claim of its logarithm is known, and so is .alive."""
    params, body = List(params), List(body)
    leaf = Leaf(
        name, (*(v.size for v in params), 2), all(t.shown and not any(x.kind == 3 for x in t.leaves) for t in body)
    )
    leaf.move, leaf.reads, x = ("ghost", ("is", leaf, "exp", params, body)), reads(body), element(leaf)
    x.alive, x.body = alive([], x, params), body
    with in_field(Z):
        log(x).claim = given(("expIs", leaf, params, body, 0), equal(log(x)(*params), *body), x.alive)
    x.params = params
    return x


def in_ring(ring, terms):
    with in_field(ring):
        return Claim(terms)


def alive(under, Y, args):
    """Where these bits are 1, Y isn't 0."""
    front = parities(product(under))
    return in_ring(G, [front * Y.power(ORDER, *args), -front])


def factors(terms):
    return [f for t in terms for f in t.fs]


def affs(args):
    return list(map(aff, args))


def spans(bounds):
    return [b[1:] for b in bounds]


def logs(front, sign, terms):
    return [sign * front * rules.renamed(t, {x: log(x) for x in t.leaves}) for t in terms]


def third(ring):
    def wrap(function):
        @wraps(function)
        def make(*args):
            with in_field(ring):
                rule = rules.rule(function)(*args)
            return rule._replace(words=("third", ring is Z, rule.words))

        return make

    return wrap


def known(ring, words, *terms):
    with in_field(ring):
        return given(words, Claim(terms))


def index_is(a):
    a = aff(a)
    return known(Z, ("index", a), index(a), -a.c * ONE, *(-m * index(v) for m, v in a.ms))


def number_is(leaf, *vs):
    return known(Z, ("halves", leaf, affs(vs)), number(leaf)(*vs), -ints(leaf)(*vs, 0), -(2**64) * ints(leaf)(*vs, 1))


def pair_bits(a, vs, h, i):
    """The element is its bits, less the last."""
    return known(
        G,
        ("pairBits", a, affs(vs), h, i),
        element(a)(*vs),
        -(T.power((h, i)) * bits_view(a)(i, *vs, h)).sum(h, i),
        T.power(127) * bits_view(a)(63, *vs, 1),
    )


def word_bit(b, a, vs, i):
    return known(G, ("wordBit", b, a, a.tops, affs(vs), aff(i)), bits_view(a)(i, *vs), -ints(b)(i, *vs))


def coin_is(ring, k, v):
    return known(ring, ("shared", "coinIs", k, v), vec(k, v), -k[1](v))


def lift(ring, claim, bounds):
    with in_field(ring):
        return rules.Rule(
            of_field("shared", "lift", list(claim.terms), [], spans(bounds)),
            [claim, *bounds],
            [Claim(parities(claim).terms)],
        )


def alike(ring, claim, to):
    """Of a claim mod p that two entries are equal for each word. 'to' gives the view."""
    (a,), (b,) = (t.fs for t in claim.terms)
    with in_field(ring):
        gives = equal(*(single(("leaf", to(f.leaf)), *f.args[:-1]) for f in (a, b)))
        return rules.Rule(
            of_field("alikePairs", a.leaf, b.leaf, list(a.args[:-1]), list(b.args[:-1]), a.args[-1].alone),
            [claim],
            [gives],
        )


def words_alike(claim):
    """The same in E, for one word."""
    (a,), (b,) = (t.fs for t in claim.terms)
    gives = equal(*(view(f.leaf, WORD)(*f.args) for f in (a, b)))
    return rules.Rule(
        ("third", True, ("alike", a.leaf, b.leaf, list(a.args), list(b.args), aff(0))), [claim], [over(gives)]
    )


@third(G)
def alikeWords(a, b, one, other, h):
    return (
        [over(equal(view(a, WORD)(*one, h), view(b, WORD)(*other, h)))],
        [equal(element(a)(*one), element(b)(*other))],
        a,
        b,
        affs(one),
        affs(other),
        h,
    )


@third(G)
def invert(inverse, x, ks):
    return (
        [x.claim, inverse.claim],
        [equal(inverse() * ones(ks), ONE)],
        inverse,
        x,
        [(k, k[1].shape[0]) for k in ks],
        x.claim.over()[1],
    )


@third(G)
def unlog(under, left, right, bounds, live=()):
    """under has terms on leaves mod p, and the others entries of exp leaves, or of those in live: (a leaf, variables)."""
    front, live = parities(product(under)), [
        *((x, x.params) for x in Claim(left + right).leaves if x not in dict(live)),
        *live,
    ]
    needs = [in_ring(Z, logs(front, 1, left) + logs(front, -1, right)), *(alive([], *x) for x in live), *bounds]
    return (
        needs,
        [equal(front * product(left), front * product(right))],
        factors(under),
        factors(left),
        factors(right),
        [(x.of, list(vs)) for x, vs in live],
        spans(bounds),
    )


@third(G)
def relog(back, under, Y, args, bits, fs, bounds):
    with in_field(None):
        ok = equal(product(under + bits), product(under))
    front, lives, claim = (
        parities(product(under)),
        alive(under, Y, args),
        equal(Y(*args), parities(product(bits)) * product(fs)),
    )
    in_logs = in_ring(Z, [front * log(Y)(*args), *logs(front, -1, fs)])
    live = [(x, x.params) for x in Claim(fs).leaves] * back
    needs, gives = (
        ([ok, claim, *(x.alive for x, _ in live), *bounds], [in_logs, lives])
        if back
        else ([claim, lives, *bounds], [ok, in_logs])
    )
    return (
        needs,
        gives,
        back,
        factors(under),
        Y.of,
        affs(args),
        factors(bits),
        factors(fs),
        [(x.of, list(vs)) for x, vs in live],
        spans(bounds),
    )


@third(G)
def level(back, under, P, Q, pre, j, r, post, bounds):
    front, ends = parities(product(under)), (alive(under, P, [*pre, j, *post]), alive(under, Q, [*pre, r, *post]))
    claim = equal(P(*pre, j, *post), Q(*pre, 2 * j, *post) * Q(*pre, 1 + 2 * j, *post))
    sums = in_ring(Z, [(front * log(P)(*pre, j, *post)).sum(j), -(front * log(Q)(*pre, r, *post)).sum(r)])
    return (
        [claim, ends[back], *bounds],
        [ends[not back], sums],
        back,
        factors(under),
        P.of,
        Q.of,
        pre,
        j,
        r,
        post,
        spans(bounds),
    )


@third(G)
def pick(back, under, L, ls, once, m, Y, ys, bounds):
    js, bit, ends = once[:1], parities(m), (alive(under, L, ls), alive([*under, m], Y, ys))
    with in_field(None):
        most = [equal(m * m.at({once[0]: once[1]}), tie(*once) * m)] if once else []
    claim, in_logs = equal(L(*ls), ONE, (bit * Y(*ys)).sum(*js), -bit.sum(*js)), in_ring(
        Z, [log(L)(*ls), -(bit * log(Y)(*ys)).sum(*js)]
    )
    return (
        [*most, claim, ends[back], *bounds],
        [ends[not back], in_logs],
        back,
        factors(under),
        L.of,
        affs(ls),
        some(tuple(once) or None),
        m.fs[0],
        Y.of,
        affs(ys),
        spans(bounds),
    )


@third(Z)
def small(claim, bounds):
    return [Claim(parities(claim).terms), *bounds], [claim], list(claim.terms), spans(bounds)


@third(G)
def switch(back, claim, h, i):
    """Each term of the claim in E begins with y^a times a word, or with y^a x^b."""

    def bit(t):
        y, x, *rest = t.fs
        front = tie(h, y.args[0]) * (tie(i, x.args[0]) if x.kind == "power" else bits_view(x.leaf.of)(i, *x.args))
        return t._replace(fs=front.fs + tuple(rest))

    ends = over(claim), Claim(map(bit, claim.terms))
    return [ends[back]], [ends[not back]], back, over(claim)[1], h, i


@third(G)
def byRound(C, B, t, F, c, x, lam):
    return (
        [Claim([C(), (B(c, x) * F(c, x)).sum(c, x)])],
        [Claim([C()]), Claim([B(c, x)])],
        C.of,
        B.of,
        t,
        F.of,
        c,
        x,
        list(lam),
    )


def netted(net, claims):
    return [(some(claim.field and claim.field.log), net.place, List(claim.terms)) for claim in claims]


def byNet(net, claims):
    """The claims, in any ring, have the net's variable of places."""
    needs, picks = [], net.W(net.lines * net.t + net.place, net.b) * net.flips(net.b, net.t, net.i)
    for claim in claims:
        needs.append(
            in_ring(
                claim.field, map((parities(picks) if claim.field else picks).sum(net.place, net.b).inside, claim.terms)
            )
        )
    return rules.Rule(
        ("third", False, ("byNet", net.W, net.flips, net.rows, net.t, net.b, net.i, netted(net, claims))), needs, claims
    )


@third(None)
def wires(M, R, r, j, k, b):
    return [], [equal(M((r, j), b) * M((r, k), b), tie(j, k) * M((r, j), b))]


@third(None)
def hotOnce(H, a, vs, x, y):
    in_Z = in_ring(Z, [ints(H)(*vs, x) * ints(a)(*vs), -ints(H)(*vs, x) * index(x)])
    return [], [equal(H(*vs, x) * H(*vs, y), tie(x, y) * H(*vs, x)), rules.within(H, 0, 1), in_Z]


def cases_of(a):
    """The leaf's terms each begin with a tie of one variable and a number."""
    terms = [-t for t in a.claim.terms[1:]]
    return terms[0].fs[0].args[0].alone, [(t.fs[0].args[1].c, t._replace(fs=t.fs[1:])) for t in terms]


@third(None)
def withinCases(a, bounds, lo, hi):
    return [a.claim, *bounds], [rules.within(a, lo, hi)], a, list(a.claim.free), *cases_of(a), spans(bounds), lo, hi


@third(None)
def caseAt(a, c):
    (v, cases), entry = cases_of(a), a.claim.terms[0]
    return (
        [a.claim],
        [equal(entry.at({v: c}), *(t for n, t in cases if n == c))],
        a,
        list(entry.fs[0].args),
        v,
        cases,
        c,
    )


@third(G)
def caseIn(claim, v, c):
    first, *rest = claim.terms
    return [claim], [Claim([first.at({v: c}), rest[c]._replace(fs=rest[c].fs[1:])])], claim.over(), v, c


@third(None)
def inK(W, root, c, r):
    return [], [over(equal(element(W)(c, r), view(W, WORD)(c, r, 0)))]


def cut_up(work, cell, v, sizes):
    done = []
    for n in sizes[:-1]:
        work.cut(cell, v, n)
        done.append(cell)
        cell = work.todo[-1]
        v = cell.term.bound[-1]
    return done + [cell]


class Reasoning:
    def shown_by(self, claim, prepare, by=(), adding=()):
        """Like show, after steps of one's own."""
        if not self.has_reason(claim):
            with in_field(claim.field):
                prepare(work := Work(claim.terms, by))
                work.finish(adding)
            self.because(work.used, [claim], steps=work.steps)
        return claim

    def by_cases(self, claim, v, cases, by=(), how=None):
        """A case is (a variable u, or None for a single value; the claim at the next values of v; the values of its variables)."""

        def prepare(work):
            w = v.moved(above([x for t in claim.terms for x in (*t.vars, *t.bound, v)]))
            for cell in list(work.cells):
                work.copy(cell, v.aff, w, substituted(cell.term.fs, {v: w.aff}))
                cut_up(work, cell, w, sizes)

        sizes = [u.size if u else 1 for u, *_ in cases]
        assert sum(sizes) == v.size
        adding = [
            (own, -(tie(v, first + u).sum(u) if u else tie(v, first)), values)
            for first, (u, own, values) in zip(accumulate(sizes, initial=0), cases)
        ]
        return (how or self.shown_by)(claim, prepare, by, adding)

    def merged(self, term, v, sizes, ring, E=None):
        """Returns the pieces of the term, and the claim that it is their sum."""
        work = Work([term])
        pieces = [cell.term for cell in cut_up(work, work.cells[0], v, sizes)]
        claim = in_ring(ring, [term, *(-t for t in pieces)])
        if not E:
            return pieces, self.shown_by(claim, lambda work: cut_up(work, work.cells[0], v, sizes))
        cut_up(work := Work(claim.terms), work.cells[0], v, sizes)
        self.infer(steps(False, clock(claim), claim, [chain(work.finish().steps)], work.used, None))
        return pieces, claim

    @cached_property
    def spans(self):
        """By leaf, its debt "within"."""
        return {}

    def in_G(self, name, params, *terms):
        with in_field(G):
            return define(name, params, *terms)

    def lifted_to(self, ring, claim):
        return self.infer(lift(ring, claim, [self.spans[x] for x in claim.leaves]))[0]

    def bits_by(self, leaf, by=(), adding=(), expand=0):
        vs = leaf.claim.free if leaf.claim else [Var(f"index {n}", size) for n, size in enumerate(leaf.shape)]
        leaf.bits = self.show(rules.is_bit(leaf(*vs)), by, adding, expand)
        [self.spans[leaf]] = self.infer(rules.bitWithin(leaf, vs))
        return leaf
