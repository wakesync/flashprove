# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Committed words, and the test of two folded rows at positions and outside points (spec/PROTOCOL.md, section 4)."""

from math import isqrt

from plan.moves import rules
from plan.moves.syntax import ONE, Leaf, Var, clear, define, equal, variables, vec

SLACK = 1024
FOLD, POINT = variables(fold=2, point=2)


def johnson(n, length, slack=SLACK, skip=0):
    return rules.Code(n, length, n - isqrt((slack + 1) ** 2 * (length - 1) * n) // slack - 1, slack, skip)


def value_of(moves, word):
    """The rows that the word and its answers name, on (column, row)."""
    V = Leaf(f"value of {word.f}", (word.code.len, word.rows))
    return moves.shared(word, lambda: moves.ghost(V, ("isValue", V, word), word[:3]))


def defined(name, params, claim):
    """The leaf x for which claim(x) is the definition."""
    return define(name, params, *(-t for t in claim(Leaf(name, (v.size for v in params))).terms[1:]))


class Fold:
    """Two rows, to which blocks of a word's rows are added under coins. They start as 0, or as the word 'start'."""

    s, point = FOLD, POINT

    def __init__(self, moves, word, V, start=None):
        self.moves, self.word, self.V, self.blocks, self.sums = moves, word, V, [], []
        self.answers = word.ans
        self.col, self.pos = variables(column=word.code.len, position=word.code.n)
        self.vs, self.skip = (self.col, self.pos, POINT, FOLD), word.code.skip
        self.past = rules.past(self.col, self.skip)
        self.nothing = 0 * word.f(self.pos, 0)  # The verifier never computes a leaf that has this term.
        self.words = [
            start
            or moves.shared(
                ("no rows", word),
                lambda: word._replace(
                    f=define("zeros", [self.pos, FOLD], self.nothing), ans=define("zeros", [POINT, FOLD]), rows=2
                ),
            )
        ]

    def add(self, first, count, k):
        self.blocks.append((first, j := Var("j", count), k))
        self.mix(first, j, k)
        before = [x(self.col, self.s) for x in self.sums[-1:]]
        self.sums.append(
            self.moves.shared(
                (self.V, *self.blocks),
                lambda: define("true fold", [self.col, self.s], *before, self.mixes(self.V, self.col)[-1]),
            )
        )

    def mix(self, first, j, k):
        self.moves.watch(k[0], "mix", B := self.words[-1], 0, self.word, first, j.size, k)
        f, ans = (
            self.moves.shared(
                (b, first, j, k),
                lambda: defined("mixed", [i, FOLD], lambda a: rules.mixed(a, b, 0, 1, x, first, i, FOLD, j, k)),
            )
            for b, x, i in zip(B, self.word, (self.pos, POINT))
        )
        self.words.append(B._replace(f=f, ans=ans))

    def mixes(self, x, i):
        return [(vec(k, (self.s, j)) * x(i, first + j)).sum(j) for first, j, k in self.blocks]

    def compare(self, w):
        """w is said to be the two rows. Returns the leaves that take each block off it in turn; the last is a member of the start's list."""
        moves, self.w, rest = self.moves, w, [w]
        for (first, j, k), B, after in reversed(list(zip(self.blocks, self.words, self.words[1:]))):
            rest.append(
                defined(
                    "unmixed",
                    [self.col, FOLD],
                    lambda g: rules.mixed(g, rest[-1], 0, -1, self.V, first, self.col, FOLD, j, k),
                )
            )
            moves.infer(
                rules.unmix(rest[-2], after.f, after.ans, rest[-1], self.V, B, 0, self.word, first, *self.vs, j, k)
            )
        self.y = define(
            "code word",
            [self.pos, FOLD],
            (w(self.col, FOLD) * rules.DOMAIN.power(self.col, self.pos)).sum(self.col),
            self.nothing,
        )
        moves.infer(rule := rules.memberBy(w, self.y, self.words[-1], *self.vs))
        encoded, self.outside, (_, self.close) = rule.needs
        moves.show(encoded, [self.y])
        return rest[1:]

    def commit(self, w):
        """.true says that w is the true fold where the answers read it. Returns that on all columns, which the honest prover knows."""
        rest, moves = self.compare(w), self.moves
        [zero] = moves.infer(rules.zeroMember(rest[-1], self.words[0], 0, *self.vs), by=[self.words[0].f])
        self.whole, self.true = (
            equal(w(at, FOLD), self.sums[-1](at, FOLD)) for at in (self.col, self.skip + self.past)
        )
        moves.show(self.true, rest + self.sums, [(zero, -ONE)])
        self.skip and moves.holds(self.true, [self.whole])
        return self.whole

    def follows(self, inside, outside, values={}):
        """The test passes if these two claims hold, which say so of the columns and of the answers."""
        self.moves.show(
            self.inside,
            [self.y, self.columns, *(B.f for B in self.words)] + [self.w] * bool(values),
            [(inside, -ONE, values)],
        )
        self.moves.show(self.outside, [B.ans for B in self.words] + [self.w] * bool(values), [(outside, ONE, values)])

    def encodings(self):
        return self.moves.encodings(self.word, self.V)

    def join(self, inside, outside, rho):
        """Joins the test under these coins. Returns its terms on w, and the weights on w's columns of those that are still to have them."""
        moves, col, q, FOLD, POINT = self.moves, self.col, self.q, self.s, self.point
        powers = (self.M(q, self.pos) * rules.DOMAIN.power(col, self.pos)).sum(self.pos), self.word.z.power(col, POINT)
        claims = [
            equal((x * self.w(col, FOLD)).at({col: first + v}).sum(v), *self.mixes(*shown))
            for x, shown, first, v in zip(
                powers, [(self.columns, q), (self.answers, POINT)], (0, self.skip), (col, self.past)
            )
        ]
        self.follows(*claims)
        for claim in claims:
            moves.holds(claim, [self.whole, *self.sums, self.columns, *self.encodings()])
        coins = moves.array(inside, point=q), moves.array(outside, point=POINT)
        terms = [moves.join(claim, weight, rho)[0] for claim, weight in zip(claims, coins)]
        if points := getattr(self.M, "points", None):
            [same], around = moves.infer(rules.pickPower(self.M, points, rules.DOMAIN, col.aff, q, self.pos)), (
                coins[0] * rho * self.w(col, FOLD)
            ).sum(q, col, FOLD)
            terms[:1], powers = moves.trade(terms[:1], [around.inside(same.terms[0])], adding=[(same, around)]), (
                same.terms[0],
                powers[1],
            )
        each = [(weight * x).sum(i) for weight, x, i in zip(coins, powers, (q, POINT))]
        return terms, *(define("powers", [col], *x) for x in [each] + [[x] for x in each] * bool(self.skip))

    def test(self, inside, outside, rho, tails):
        """Joins the test, and moves its terms to what w is made of."""
        moves, w, k, n = self.moves, self.w, self.skip, self.col.size
        terms, *powers = self.join(inside, outside, rho)
        runs, cuts = [(0, self.col)], []
        if k:  # The positions weigh the whole tail, the outside points its pad.
            runs = (tails, Var("entry", n - tails)), (0, Var("tail", tails)), (k, Var("pad", tails - k))
            cuts = [
                (moves.in_ranges(v, [first, n - tails]), -t)
                for t, v, first in zip(terms, (self.col, self.past), (tails, tails - k))
            ]
        new = [(rho * x(first + v) * w(first + v, self.s)).sum(self.s, v) for x, (first, v) in zip(powers, runs)]
        moves.unfold(moves.trade(terms, new, by=powers, adding=cuts), w)


class Public(Fold):
    """Of the index. Its tree holds the rows' code word plus errors, and the value of these errors is 0."""

    def __init__(self, moves, x):
        super().__init__(moves, x.errors, x.V)
        self.x, self.answers = x, x.word.ans

    def commit(self, w):
        moves, x, col = self.moves, self.x, self.col
        D = self.false = define("false part", [col, FOLD], w(col, FOLD), -self.sums[-1](col, FOLD))
        self.V = x.errors.ans
        rest = self.compare(D)
        self.V, self.w = x.V, w
        [zero] = moves.infer(rules.zeroMember(rest[-1], self.words[0], 0, *self.vs), by=[self.words[0].f])
        self.true = self.whole = moves.show(
            equal(w(col, FOLD), self.sums[-1](col, FOLD)), [*rest, D, x.nought], [(zero, -ONE)]
        )
        return self.true

    def follows(self, inside, outside):
        x, by = self.x, [self.false, *self.sums]
        self.moves.show(
            self.inside, [self.y, self.columns, x.word.f, *(B.f for B in self.words), *by], [(inside, -ONE)]
        )
        self.moves.show(self.outside, [x.word.ans, *(B.ans for B in self.words), *by, x.nought], [(outside, ONE)])

    def encodings(self):
        return [self.x.word.f, self.x.word.ans, *self.moves.by_rule(self.x.exact)]


def query(moves, word, positions):
    """Returns the variable of the opened columns, their one-hots and the columns. Those of a public word are a definition."""
    q, pos, row = variables(opened=positions.size, position=word.code.n, row=word.rows)
    M = moves.made("positions", (q.size, pos.size), moves.strings(positions), ("spots", pos.size, q.size))
    if not word.f.veiled:
        return q, M, moves.query(word.f, M, q, pos, row)
    moves.add("define", columns := clear("columns of the index", [q, row], (M(q, pos) * word.f(pos, row)).sum(pos)))
    moves.index.named[4] = columns
    return q, M, columns


def test_columns(moves, folds):
    """By fold, the query of its word. All positions come from one draw."""
    for fold, (fold.q, fold.M, fold.columns) in folds.items():
        fold.inside = rules.agree(fold.M, fold.close.a, fold.close.b, 0, fold.q, fold.pos, [fold.s])
    if folds:
        moves.watch(fold.M.round, "spots", [(x.close, x.M, x.q.size) for x in folds])
        moves.infer(rules.bySpots([(x.close, x.M, x.q, x.pos, [x.s]) for x in folds]))
