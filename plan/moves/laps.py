# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One folded row (spec/SECURITY.md, 4.1), which may lose a little agreement."""

from math import ceil, sqrt

from plan.moves import rules
from plan.moves.folding import Fold, johnson
from plan.moves.syntax import ONE, List, Name, Var, define, equal, numbered, vec


def places_left(n, t, bits):
    """So that t positions miss with chance 2^-bits."""
    return n - 1 - int(n * 2 ** (-bits / t))


def first_code(n, length, t, bits, skip=0):
    """The list is taken an eighth of the way from Johnson's bound to what the positions test."""
    return johnson(n, length, ceil(8 / ((n - places_left(n, t, bits)) / sqrt(length * n) - 1)), skip)


def on_a_line(e, after):
    return (e + 1) // (e + 1 - after)


@rules.rule
def unlap(w, y, g, r, B, lain, col, pos, pt, s):
    (first, count, e, *_), _, word, *_ = lain
    at = (k := B.code.skip) + rules.past(col, k)
    needs = [
        B.f.claim,
        B.ans.claim,
        g.claim,
        rules.evaluated(y, rules.DOMAIN, w, pos, s, col),
        rules.answered(k, B.ans, B.z, w, pt, s, col),
        r.claim,
        rules.evaluated(r, B.z, w, pt, s, numbered(k - 1, col.name)),
        rules.close(y, B.f, pos, [s], e),
    ]
    return (
        needs,
        [equal(w(at, s), g(at, s)), ("good", word, first, count)],
        w,
        y,
        g,
        r,
        B,
        [lain],
        [],
        col,
        pos,
        pt,
        s,
        Name(Var("j", 1)),
    )


class Single(Fold):
    """The positions test that it agrees but at 'last' places. 'rest' is what the answers leave out."""

    def __init__(self, moves, word, V, last, rest):
        super().__init__(moves, word, V)
        self.rest = rest
        self.last, self.s, self.point = min(last, word.code.e), Var("fold", 1), Var("point", *word.z.shape)

    def mix(self, first, j, k):
        word, lap = self.word, (first, j.size, self.last, on_a_line(self.word.code.e, self.last) * 5 // 4 + 1, 160)
        self.lain = lap, k, word, self.V, self.rest
        self.moves.watch(word.z.round, "laps", word.z, self.point.size, word.code, List(), List([(lap, word.f)]))
        self.moves.watch(k[0], "laps", word.z, self.point.size, word.code, List([self.lain]), List())

    def commit(self, w):
        moves, word, col, s, self.w, [(first, j, k)] = self.moves, self.word, self.col, self.s, w, self.blocks
        f, ans, g, self.r = (
            define("folded", [i, s], (vec(k, j) * x(i, first + j)).sum(j))
            for i, x in ((self.pos, word.f), (self.point, word.ans), (col, self.V), (self.point, self.rest))
        )
        self.words = [word._replace(f=f, ans=ans, rows=1)]
        self.y = define(
            "code word", [self.pos, s], (w(col, s) * rules.DOMAIN.power(col, self.pos)).sum(col), self.nothing
        )
        same, _ = moves.infer(
            rule := unlap(w, self.y, g, self.r, self.words[0], self.lain, col, self.pos, self.point, s)
        )
        *_, encoded, self.outside, _, self.ahead, (_, self.close) = rule.needs
        moves.show(encoded, [self.y])
        self.whole, self.true = (equal(w(at, s), self.sums[-1](at, s)) for at in (col, self.skip + self.past))
        moves.show(self.true, [g, *self.sums], [(same, -ONE)])
        moves.holds(self.true, [self.whole])
        return self.whole

    def test_rest(self, early, rho, filled):
        """Joins that the columns before the pad give the fold of the rest."""
        moves, w, s, point, c = self.moves, self.w, self.s, self.point, Var("coin", self.skip)
        power, on_point = self.word.z.power(c, point), moves.array(early, point=point)
        claim = equal((power * w(c, s)).sum(c), *self.mixes(self.rest, point))
        moves.show(self.ahead, [self.r], [(claim, ONE)])
        moves.holds(claim, [self.whole, *self.sums, self.rest, *filled])
        on_w, on_rest = moves.join(claim, on_point, rho)
        powers = define("powers", [c], (on_point * power).sum(point))
        moves.unfold(moves.trade([on_w], [(rho * powers(c) * w(c, s)).sum(s, c)], by=[powers]), w)
        moves.unfold([on_rest], self.rest)
