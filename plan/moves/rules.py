# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The kernel's rules that we use, with what each needs and gives. Arguments are in the kernel's order. See README.md."""

from collections import namedtuple
from functools import wraps
from itertools import filterfalse
from math import prod

from plan.moves.syntax import (
    DOMAIN,
    ONE,
    Claim,
    List,
    Term,
    Var,
    Variable,
    aff,
    bit,
    equal,
    factor,
    in_field,
    numbered,
    product,
    some,
    tie,
    tops,
    vec,
    volume,
)

Code = namedtuple("Code", "n len e slack skip", defaults=[0])  # The answers read a row from column skip on.
Word = namedtuple("Word", "f ans z rows code")
Close = namedtuple("Close", "a b n rows e")
Near = namedtuple("Near", "r y K n m rows e")
Rule = namedtuple("Rule", "words needs gives")

FORMAT = ("format",)
LUCKY = {
    "unique",
    "bySpots",
    "unmix",
    "valueMember",
    "formatBy",
    "unlap",
    "byMarked",
    "byPrime",
}  # These rest on a draw's luck.
LUCKY |= {"bySieve", "byPowers", "granted"}
LUCKY |= {"byLots", "farBy", "halved"}


def rule(function):
    """The function returns what the rule needs and gives, and its words if they aren't the arguments. Variables come in lists."""

    @wraps(function)
    def make(*args):
        args = [list(a) if type(a) is tuple and all(isinstance(v, Variable) for v in a) else a for a in args]
        needs, gives, *words = function(*args)
        return Rule((function.__name__, *(words or args)), needs, gives)

    return make


def near_at(r, y, K, p, o, rows, e):
    return Near(r, y, K, p.size, o.size, tops(rows), e)


def close(a, b, p, rows, e):
    return "close", Close(a, b, p.size, tops(rows), e)


def within(a, lo, hi):
    return "within", a, a.tops, lo, hi


def same(a, b, vs):
    return equal(a(*vs), b(*vs))


def sums(x, K, y, p, o, rows):
    return equal(y(o, *rows), (x(p, *rows) * K(p, o)).sum(p))


def picked(C, pick, a, d, p, rows):
    return equal(C(d, *rows), (pick * a(p, *rows)).sum(p))


def agree(M, a, b, first, s, i, rows):
    return equal(*((M(s, i) * x(first + i, *rows)).sum(i) for x in (a, b)))


def evaluated(f, x, w, i, s, col):
    return equal(f(i, s), (w(col, s) * x.power(col, i)).sum(col))


def past(col, k):
    return numbered(col.top - k, col.name)


def answered(k, f, x, w, i, s, col):
    return equal(f(i, s), (w(k + (c := past(col, k)), s) * x.power(k + c, i)).sum(c))


def mixed(a, b, lo0, c, f, lo, i, s, j, k):
    return equal(a(i, s), b(i, lo0 + s), c * (vec(k, (s, j)) * f(i, lo + j)).sum(j))


def is_bit(x):
    return equal(x * x, x)


def renamed(x, leaves):
    """The same term, claim or debt on other leaves."""
    if isinstance(x, Claim):
        with in_field(x.field):
            return Claim(renamed(t, leaves) for t in x.terms)
    if isinstance(x, Term):
        return x._replace(fs=tuple(factor((f.kind, leaves[f.leaf]), f.args) if f.leaf in leaves else f for f in x.fs))
    return getattr(x, "_make", type(x))(renamed(y, leaves) for y in x) if isinstance(x, tuple) else leaves.get(x, x)


def copied(t, pick, leaves, d, terms):
    """A rule of the table t on copies of its leaves."""
    return [
        Term(
            u.coef,
            (*t.ps, *u.bound),
            pick.fs
            + tuple(
                (
                    factor(("leaf", leaves.get(f.leaf, f.leaf)), (d.aff, *f.args[1:]))
                    if f.leaf and f.leaf in (t.T, *t.inner)
                    else f
                )
                for f in u.fs
            ),
        )
        for u in terms
    ]


@rule
def nearIs(X, r, y, K, p, o, rows, e):
    return [("near", near_at(r, y, K, p, o, rows, e))], [sums(X, K, y, p, o, rows), close(X, r, p, rows, e)]


@rule
def witness(u, r, y, K, p, o, rows, e):
    return [sums(u, K, y, p, o, rows), close(u, r, p, rows, e)], [("near", near_at(r, y, K, p, o, rows, e))]


@rule
def pickPower(M, y, a, e, q, p):
    return [y.claim], [equal(y.power(e, q), (M(q, p) * a.power(e, p)).sum(p))]


@rule
def closeImage(c, a, b, first, p, rows, terms):
    """A term is (a list of affine forms, a Term)."""
    images = [
        equal(x(p, *rows), *(y(first + p, *args).inside(t) for args, t in terms)) for x, y in ((a, c.a), (b, c.b))
    ]
    return [*images, ("close", c)], [close(a, b, p, rows, c.e)]


@rule
def closeAlong(c, a, b, ps, x, rows, terms):
    images = [equal(u(ps, *rows), *(y(x, *args).inside(t) for args, t in terms)) for u, y in ((a, c.a), (b, c.b))]
    return [*images, ("close", c)], [close(a, b, Var("p", volume(ps)), rows, c.e)]


@rule
def bySpots(items):
    return [agree(M, c.a, c.b, 0, s, i, rows) for c, M, s, i, rows in items], [("close", c) for c, *_ in items]


@rule
def setting(t, M, C, d, quotients, inner):
    """M is a leaf or None. A quotient is (leaf, list of variables), and inner maps leaves to their copies."""
    pick, leaves = M(d, t.ps) if M else tie(d, t.ps), {t.T: C} | inner
    needs = [*t.rests[0], *t.rests[1], *(Claim(copied(t, pick, leaves, d, terms)) for terms in t.rules)]
    for (h, vs), (terms, lo, hi) in zip(quotients, t.wholes, strict=True):
        needs += equal(h(*vs), *copied(t, pick, leaves, d, terms)), ("within", h, tops(vs), lo, hi)
    p = Var("p", volume(t.ps))
    return needs, [picked(C, (M or tie)(d, p), t.T, d, p, t.rows)], t, some(M), C, d, p, quotients, list(inner.items())


@rule
def settingAt(t, M, C, d, quotients, inner):
    """The same for a defined M, whose claims come last."""
    plain, p, q = setting(t, M, C, d, quotients, inner), Var("p", M.shape[1]), Var("q", M.shape[1])
    return plain.needs + hot(M, d, p, q).gives[:2], plain.gives, t, M, C, d, p, q, quotients, list(inner.items())


@rule
def refBits(t):
    return [], [is_bit(t.T(p := Var("p", volume(t.ps)), *t.rows))], t, p


@rule
def memberBy(w, y, O, col, pos, pt, s):
    return [
        evaluated(y, DOMAIN, w, pos, s, col),
        answered(O.code.skip, O.ans, O.z, w, pt, s, col),
        close(y, O.f, pos, [s], O.code.e),
    ], [("member", w, O, 0)]


@rule
def unmix(w, f, ans, g, W, B, lo0, O, lo, col, pos, pt, s, j, k):
    return (
        [
            mixed(f, B.f, lo0, 1, O.f, lo, pos, s, j, k),
            mixed(ans, B.ans, lo0, 1, O.ans, lo, pt, s, j, k),
            mixed(g, w, 0, -1, W, lo, col, s, j, k),
            ("member", w, Word(f, ans, O.z, 2, O.code), 0),
        ],
        [("member", g, B, lo0), ("good", O, lo, j.size)],
    )


@rule
def zeroMember(g, B, lo, col, pos, pt, s):
    return [equal(B.f(pos, lo + s)), ("member", g, B, lo)], [equal(g((k := B.code.skip) + past(col, k), s))]


@rule
def valueMember(g, W, O, lo, col, pos, pt, s):
    at = O.code.skip + past(col, O.code.skip)
    return [("member", g, O, lo)], [equal(g(at, s), W(at, lo + s)), ("good", O, lo, 2)]


@rule
def goodJoin(O, lo, n, m):
    return [("good", O, lo, n), ("good", O, lo + n, m)], [("good", O, lo, n + m)]


@rule
def granted(src, ghosts, law, needs, gives):
    return needs, gives, src, ghosts, law, []


@rule
def formatBy(O):
    return [("good", O, 0, O.rows)], [FORMAT]


@rule
def bitWithin(a, vs):
    return [is_bit(a(*vs))], [("within", a, tops(vs), 0, 1)]


@rule
def withinBits(a, vs):
    return [("within", a, tops(vs), 0, 1)], [is_bit(a(*vs))]


@rule
def withinBy(a, vs, terms, bounds, lo, hi):
    """The bounds are debts "within"."""
    return (
        [equal(a(*vs), *terms), *bounds],
        [("within", a, tops(vs), lo, hi)],
        a,
        vs,
        list(terms),
        [b[1:] for b in bounds],
        lo,
        hi,
    )


@rule
def withinPick(C, M, a, d, p, rows, lo, hi):
    return [picked(C, M(d, p), a, d, p, rows), within(a, lo, hi)], [within(C, lo, hi)]


def withinCases(a, vs, v, cases, bounds, lo, hi):
    words = "withinCases", a, list(vs), v, list(cases), [b[1:] for b in bounds], lo, hi
    return Rule(
        ("third", False, words),
        [equal(a(*vs), *(tie(v, n).inside(t) for n, t in cases)), *bounds],
        [("within", a, tops(vs), lo, hi)],
    )


@rule
def withinAt(C, M, a, d, p, q, rows, lo, hi):
    plain = withinPick(C, M, a, d, p, rows, lo, hi)
    return plain.needs + hot(M, d, p, q).gives[:2], plain.gives


@rule
def fits(x, K, y, p, o, rows, lo, hi, R, B):
    return [sums(x, K, y, p, o, rows), within(x, lo, hi)], [within(y, -R * B, R * B)]


@rule
def spell(b, a, vs, w):
    return [within(a, 0, 2**w - 1)], [equal(a(*vs), *(2**n * b(n, *vs) for n in range(w)))]


@rule
def withinFlat(a, groups, terms, bounds, lo, hi):
    gives = "within", a, List(volume(vs) - 1 for vs in groups), lo, hi
    return (
        [equal(a(*groups), *terms), *bounds],
        [gives],
        a,
        list(map(list, groups)),
        list(terms),
        [b[1:] for b in bounds],
        lo,
        hi,
    )


@rule
def bitsBySum(X, r, p, rows, summed, e, R):
    bits = is_bit(X(*(vs := (p, *rows))))
    return [
        is_bit(r(*vs)),
        Claim(t.sum(p, *summed) for t in bits.terms),
        close(X, r, p, rows, e),
        ("within", X, tops(vs), -R, R),
    ], [bits]


@rule
def tallyWithin(a, shape, hi, T):
    return [("within", a, shape, 0, hi)], [("tally", a, shape, T)]


@rule
def zeroBySum(a, vs, T):
    return [equal(a(*vs).sum(*vs)), ("tally", a, tops(vs), T)], [equal(a(*vs))]


@rule
def law(L, leaves):
    return (
        *(
            [renamed(x, leaves) for x in (*claims, *(x[2][2] if x[0] == "late" else x for x in debts))]
            for claims, debts in L
        ),
        L,
        list(leaves.items()),
    )


@rule
def hot(M, d, p, q):
    return [], [equal(M(d, p) * M(d, q), tie(p, q) * M(d, p)), equal(M(d, p).sum(p), ONE), within(M, 0, 1)]


@rule
def binaryBits(b, a, i, vs):
    return [], [is_bit(b(i, *vs))]


@rule
def runs(M, j, i, k, a):
    return [], [equal(f := M((j, i), (k, a)), tie(j, k) * f)]


@rule
def bitsAt(b, a, shape, args, C, cs, i, M):
    """args and cs are lists of affine forms, and M is (a one-hot, its two variables) or None."""

    def pick(t):
        return (M[0](*M[1:]) * t).sum(M[2]) if M else t

    spelled = equal(pick(a(*args)), *(2**k * C(*cs).at({i: k}) for k in range(i.size)))
    return [is_bit(C(*cs)), spelled], [equal(C(*cs), pick(b(i, *args)))], b, a, shape, args, C, cs, i, some(M)


@rule
def unique(a, b, r, y, K, p, o, rows, e, d):
    return [sums(a, K, y, p, o, rows), sums(b, K, y, p, o, rows), close(a, r, p, rows, e), close(b, r, p, rows, e)], [
        same(a, b, [p, *rows])
    ]


Joined = namedtuple("Joined", "parts V c b x D P N v")  # a set; a part is (a member, its factors, a list of variables)


def balance(js, left, right):
    return "balance", tops(js), *(List((leaf, List(leaf.tops[len(js) :])) for leaf in side) for side in (left, right))


@rule
def bySets(sets, j, k, cards):
    """All of a set's leaves but V, b and x must be defined by the claims that the rule needs."""
    needs = [
        claim
        for s in sets
        for claim in (
            is_bit(s.b(k, *cards, s.v)),
            *(x.claim for x in (s.c, s.D, s.P, s.N, *(part[1] for part in s.parts))),
        )
    ]
    even = balance([j, *cards], [part[1] for s in sets for part in s.parts], [s.N for s in sets])
    gives = [
        ("counted", tops(cards), List((leaf, tops(vs)) for leaf, _, vs in s.parts), s.V, s.v.top, s.c) for s in sets
    ]
    return [*needs, even], gives, False, sets, j, k, cards


@rule
def countedAmong(pre, parts, V, top, c):
    counts = within(c, 0, sum(prod(n + 1 for n in shape) for _, shape in parts))
    return [("counted", pre, parts, V, top, c)], [counts, *(("among", leaf, leaf.tops, V, top) for leaf, _ in parts)]


@rule
def amongFlat(a, groups, entry, among):
    return (
        [equal(a(*groups), entry), among],
        [("among", a, a.tops, *among[3:])],
        a,
        groups,
        among[1],
        list(entry.fs[0].args),
        *among[2:],
    )


@rule
def byRows(sets, coins, j, k, limb, cards):
    """Here a set's x is the number of its limbs, or 0."""
    plain = bySets(sets, j, k, cards)
    return (
        plain.needs,
        [("countedRows", *debt[1:], s.x) if s.x else debt for debt, s in zip(plain.gives, sets)],
        False,
        list(zip(sets, coins)),
        j,
        k,
        limb,
        cards,
    )


@rule
def rowsCounted(pre, parts, V, top, c, limbs):
    among = [("rowsAmong", leaf, List(leaf.tops[:-1]), V, top, limbs) for leaf, _ in parts]
    return [("countedRows", pre, parts, V, top, c, limbs)], [countedAmong(pre, parts, V, top, c).gives[0], *among]


@rule
def countRows(*args):
    return rowsCounted(*args).gives[1:], rowsCounted(*args).needs


@rule
def rowsFlat(a, groups, entry, among):
    """The last group is the limb."""
    gives = "rowsAmong", a, List(a.tops[:-1]), *among[3:]
    return (
        [equal(a(*groups), entry), among],
        [gives],
        a,
        groups[:-1],
        among[1],
        list(entry.fs[0].args[:-1]),
        *among[2:-1],
        *groups[-1],
    )


def from_counts(debt):
    return (countedAmong if debt[0] == "counted" else rowsCounted)(*debt[1:])


def reshaped(a, groups, entry, among):
    return (amongFlat if among[0] == "among" else rowsFlat)(a, groups, entry, among)


@rule
def level(upper, T, js, pre, us, post, n):
    claim = equal(upper(*js, *pre, *us, *post), product(T(*js, *pre, n * aff(us) + k, *post) for k in range(n)))
    return [claim], [balance(js, [T], [upper])]


@rule
def pair(upper, Ts, js, vs):
    return [equal(upper(*js, *vs), product(T(*js, *vs) for T in Ts))], [balance(js, Ts, [upper])]


@rule
def cut(T, a, b, js, u, v, post):
    return [same(a, T, [*js, u, *post]), equal(b(*js, v, *post), T(*js, u.size + v, *post))], [balance(js, [T], [a, b])]


@rule
def turn(a, b, js, u, v):
    return [equal(a(*js, v, u), b(*js, u, v))], [balance(js, [b], [a])]


@rule
def horner(sets, T, R, first, j, k, cards):
    """A set comes with the leaf of its bits' factors."""
    js, needs = [j, *cards], [
        claim for s, Q in sets for claim in (s.P.claim, s.N.claim, is_bit(s.b(k, *cards, s.v)), Q.claim)
    ]
    needs += equal(R(*js, k.size), ONE), equal(R(*js, k), R(*js, 1 + k) * R(*js, 1 + k) * T(*js, k)), first.claim
    return [*needs, balance([*js, k], [Q for _, Q in sets], [T])], [balance(js, [s.N for s, _ in sets], [first])]


@rule
def count(pre, parts, V, top, c):
    return [("among", leaf, leaf.tops, V, top) for leaf, _ in parts], [("counted", pre, parts, V, top, c)]


@rule
def root(a, b, js):
    return [balance(js, [a], [b])], [same(b, a, js)]


@rule
def regroup(step, debt, order=None):
    """Both are debts "balance". On the left of the second, the first one's left gives way to its right."""
    (_, pre, A, B), (L, R) = step, debt[2:]
    X = List(filterfalse(set(A).__contains__, L))
    new = order or List(X[: (at := L.index(A[0]) if A else 0)] + B + X[at:])
    return [step, debt], [("balance", pre, *sides) for sides in ((new, R), (R, new), (B, A))], pre, A, B, X, L, new, R
