# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Half the distance (spec/PROTOCOL.md, section 7). The near matrix has the hashed check sums, and samples follow the held ones down to u."""

from collections import namedtuple
from functools import cache
from itertools import accumulate, product as pairs
from types import SimpleNamespace

from plan import matrices
from plan.moves import rules
from plan.moves.folding import defined
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    ONE,
    Aff,
    Claim,
    List,
    Term,
    Var,
    aff,
    bit,
    coin,
    constants,
    define,
    equal,
    product,
    tie,
    variables,
    vec,
)
from plan.program import PRIME, log2
from plan.short import HALF

Halved = namedtuple("Halved", "r y K M n m held top e g k count c z x")
U, V = variables(first_corner_bit=2, second_corner_bit=2)


def far(K, o, d):
    return "far", K, K.shape[0], o.size, d


@rules.rule
def farBy(K0, K, A, n, m, slots, s, i, o, b, l, d, less):
    return [equal(K0(Aff(0, ((slots, s), (1, i))), Aff(0, ((16, b), (1, l)))), (K((s, i), o) * A(o, b, l)).sum(o))], [
        far(K, o, less)
    ]


@rules.rule
def uniqueBy(a, b, r, y, K, p, o, rows, e):
    plain = rules.unique(a, b, r, y, K, p, o, rows, e, 0)
    return [*plain.needs, far(K, o, 2 * e)], plain.gives


def folded(h, a, f, ks, i, row, bits):
    point = product(bit(k, 0, b) for k, b in zip(ks, (U, V, *bits))) * f(i, row, *bits)
    return equal(
        a(i), *((point * w).sum(U, V, *bits, row) for w in (tie(V, 1) * vec(h.c, (U, row)), tie(V, 0) * h.M(U, row)))
    )


def sample(h, start, steps, u, p, o, j):
    eq = product(bit((h.c[0], h.z + h.g * j + n), n, o) for n in range(h.g))
    return Claim(
        [
            start(j, V),
            -(u(p) * h.K(p, h.m + o) * eq).sum(p, o),
            *(
                x * slope(j, V)
                for n, (k, slope) in enumerate(steps)
                for x in (coin(k), -(tie(Aff(0, ((n, V),)), 1) if n < 2 else coin((h.c[0], h.x + (h.k * j + n - 2)))))
            ),
        ]
    )


@rules.rule
def halved(h, start, steps, u, r, y, p, o, held, row, a, b, bits):
    both = Var("o", o.size + held.size)
    return (
        [
            rules.sums(u, h.K, y, p, o, []),
            r.claim,
            y.claim,
            *(sample(h, start, steps, u, p, held, j) for j in range(h.count)),
            rules.close(u, r, p, [], h.e),
            far(h.K, o, 2 * h.e),
            far(h.K, both, 3 * h.e),
        ],
        [("near", rules.near_at(h.r, h.y, h.K, p, o, [row, *bits], h.e))],
    )


class Samples:
    @cache
    def held_columns(self, x):
        """For each dealing: a held sum's number among all, the number under which samples weigh it, and their variables."""
        l, found = Var("held in a block", 16 - x.hashed), []
        for j, (first, n) in enumerate(zip(accumulate(x.sums, initial=0), x.sums)):
            half, b = variables(half=2, block=n // 32)
            found.append(
                (
                    first + x.hashed + 16 * aff((half, b)) + l,
                    2 ** log2(l.size) * (j + 4 * aff((b, half))) + l,
                    (half, b, l),
                )
            )
        return found

    def hashed(self, x, name, o, rest, entry):
        """The leaf on the hashed sums of entry(a sum's number among all)."""
        b, l = variables(any_block=x.m // 16, hashed_in_a_block=x.hashed)
        leaf = define(name, [o, *rest], (tie(o, (b, l)) * entry(16 * b + l)).sum(b, l))
        leaf.digits = b, l
        return leaf

    @cache
    def halve(self, K0, x):
        """The hashed columns, and then the held ones, with columns of zeros between."""
        m, e, held = x.m // 16 * x.hashed, matrices.errors(x.g), self.held_columns(x)
        P, o, few, b, l, any_l = variables(
            P=K0.shape[0],
            o=m + (max(x.sums) // 4 << log2(16 - x.hashed)),
            few=m,
            any_block=x.m // 16,
            hashed_in_a_block=x.hashed,
            l=16,
        )
        K = define(
            "K in halves",
            [P, o],
            (tie(o, (b, l)) * K0(P, 16 * b + l)).sum(b, l),
            *((tie(o, m + h) * K0(P, at)).sum(*vs) for at, h, vs in held),
        )
        A = define("hashed columns", [few, b, l], tie(few, (b, l)))
        self.is_far(K0, K, A, 2 * e, 2 * e)
        A = define(
            "all columns",
            [o, b, any_l],
            (tie(any_l, l) * tie(o, (b, l))).sum(l),
            *((tie((b, any_l), at) * tie(o, m + h)).sum(*vs) for at, h, vs in held),
        )
        rest = held[0][2][-1]
        self.is_far(
            K0,
            K,
            A,
            3 * e,
            3 * e,
            (self.in_ranges(any_l, [l.size, rest.size]), ONE),
            (self.in_ranges(b, [n // 16 for n in x.sums]), tie(any_l, l.size + rest).sum(rest)),
        )
        return K

    def is_far(self, K0, K, A, d, less, *cover):
        """K's columns give K0's through A. K0 has rows of a fixed matrix."""
        drawn, slots, s, i = getattr(K0, "fixed", None) or (K0, K0.shape[0], *variables(side=1, number=K0.shape[0]))
        rule = farBy(drawn, K, A, *drawn.shape, slots, s, i, *A.claim.free, d, less)
        self.infer(
            rule,
            by=[A, K, *[K0] * (K0 not in (drawn, K))],
            adding=[(claim, -w.inside(rule.needs[0].terms[0])) for claim, w in cover],
        )

    # The corners

    def on_four_rows(self, tick, coins, point, masks, summands):
        s, (P, o, row, c, lane), (corner, i, j) = tick.state, tick.state.variables, variables(corner=4, i=4, j=4)
        linear, Q, old = self.two_rows(tick)
        col, n = s.col, Var("sample", masks.axes["sample"])
        two = define("two rows", [U, row], tie(U, 0) * s.on_totals.eq(row), tie(U, 1) * s.on_G.eq(row))
        M = define("sum and difference", [U, row], two(0, row), (tie(U, 0) * two(1, row)), -tie(U, 1) * two(1, row))
        s.corners = define(
            "corners",
            [i, row],
            (tie(i, U) * M(U, row)).sum(U),
            (tie(i, 2 + U) * vec(self.coin_name(coins), (U, row))).sum(U),
        )
        G = define("H", [U, V], (two(U, row) * Q(row, col) * two(V, col)).sum(row, col))
        H, h = define("H", [i, j], (s.corners(i, row) * Q(row, col) * s.corners(j, col)).sum(row, col)), define(
            "h", [i], (s.corners(i, row) * linear(row)).sum(row)
        )
        old = self.trade(old, [G(1, 0), (two(0, row) * linear(row)).sum(row)], by=[G, two, Q, linear])
        known = [
            self.show(
                equal(H(k, k), G(0, 0), G(1, 1), *(sign * G(*at) for at in ((0, 1), (1, 0)))), by=[H, G, s.corners, M]
            )
            for k, sign in enumerate((1, -1))
        ]
        known.append(self.show(equal(G(0, 1), G(1, 0)), by=[G, Q, s.grams, *s.G.values()]))
        old = self.trade(
            old,
            [(quarter := HALF * HALF % PRIME) * H(0, 0), -quarter * H(1, 1), HALF * h(0), HALF * h(1)],
            by=[*known, h, s.corners, M],
        )

        x = s.held = SimpleNamespace(n=n, i=i, o=Var("held", s.K.shape[1] - o.size), told=[])
        lanes, cards = (
            tuple(Var(f"{name} bit {b}", 2) for b in reversed(range(k)))
            for name, k in (("lane", 5), ("card", log2(c.size)))
        )
        x.bits, x.index = [*lanes[1::-1], *lanes[:1:-1], *cards[::-1]], (cards, lanes)  # in the order of their rounds
        r, y = (define(f"{a} by bits", [v, row, *x.bits], a(v, row, *x.index)) for a, v in ((s.r, P), (s.y, o)))
        zs, ats = self.point(point), self.point(tick.held.at)
        x.points = [
            define("points of samples", [n], *(tie(n, j) * coin(k) for j, k in enumerate(ats[a :: len(x.bits)])))
            for a in range(len(x.bits))
        ]
        x.at = lambda a: x.points[a](n)
        x.h = Halved(
            r,
            y,
            s.K,
            M,
            P.size,
            o.size,
            x.o.size,
            row.top,
            s.e,
            g := len(zs) // n.size,
            len(x.bits),
            n.size,
            self.coin_name(coins),
            zs[0][1],
            ats[0][1],
        )
        self.watch(x.h.c[0], "corners", x.h)
        x.z = define(
            "weights of samples",
            [n, x.o],
            *(tie(n, k) * eq_leaf(zs[g * k : g * k + g], x.o.size)(x.o) for k in range(n.size)),
        )
        x.on = lambda entry: [(x.z(n, h) * entry(at)).sum(*vs) for at, h, vs in self.held_columns(tick.matrix)]
        x.first = self.unmasked(s.first, masks, [n, i])
        offsets = x.offsets = define("samples of offsets", [n], *x.on(s.offsets))
        x.values = define("samples at the corners", [n, i], x.first(n, i), -offsets(n) * s.corners(i, row).sum(row))
        x.start = define("first samples", [n, V], x.values(n, 2 * V))

        on_H, on_h, zero = constants(quarter, -quarter, 0, 0), constants(HALF, HALF, 0, 0), define("zero", [])
        mixes = [constants(*(int(a == b) for b in range(4))) for a in range(4)]
        operands = (
            [([on_H, mixes[a], mixes[b]], H(a, b)) for a, b in pairs(range(4), repeat=2)]
            + [([on_h, mixes[a]], h(a)) for a in range(4)]
            + [([on_H], zero()), ([on_h], zero())]
        )
        operands = [([leaf(corner) for leaf in public], secret) for public, secret in operands]
        self.trade(
            old,
            [Term(1, (corner,), tuple(a.fs[0] for a in (*public, secret))) for public, secret in operands],
            by=[on_H, on_h, *mixes, zero],
        )
        parts = [
            self.summand(summand, {"corner": corner}, public, [secret])
            for summand, (public, secret) in zip(summands, operands)
        ]
        yield summands[0]
        self.fold_corners(s, parts, Q, linear, [H, h, *mixes], 4)
        self.true_samples(tick)

    def on_first_samples(self, tick, n):
        tick.state.first = self.send("samples", n), 0

    def unmasked(self, sent, masks, vs):
        """sent is a message, and the first of these entries in it."""
        pads = define("masks of samples", [k := Var("k", masks.size)], self.array(masks.reshape(i=masks.size), i=k))
        leaf = define("samples", vs, sent[0](sent[1] + aff(vs)), -pads(vs))
        leaf.pads, leaf.sent, leaf.masks = pads, sent, masks
        return leaf

    def along_lanes(self, tick):
        """What each round of "lanes" also sends: how many entries, and who takes them."""
        x = tick.state.held
        return x.n.size, lambda a, *sent: x.told.append(self.unmasked(sent, tick.held.along[2].at(round=a), [x.n]))

    # From u back to the near matrix

    def sampled_fold(self, tick, ks):
        """Returns the folds of the references and the sums."""
        s, x, (P, o, row, c, lane) = tick.state, tick.state.held, tick.state.variables
        h, n, x.ks = x.h, x.n, ks
        slopes = [
            define("slope", [n, V], x.values(n, 2 * V + 1), -x.values(n, 2 * V)),
            define(
                "slope",
                [n, V],
                *(
                    (sign * bit(s.corner_coins[0], 0, U) * x.values(n, first + U)).sum(U)
                    for sign, first in ((1, 2), (-1, 0))
                ),
            ),
            *(define("slope", [n, V], told(n)) for told in x.told),
        ]
        x.steps = List(zip(s.corner_coins + ks, slopes))
        for a, step in enumerate(x.steps):
            self.watch(step[0][0], "sampled", h, x.start, List(x.steps[:a]), step)
        r, y = (
            defined(f"fold of {f}", [v], lambda a: folded(h, a, f, s.corner_coins + ks, v, row, x.bits))
            for f, v in ((h.r, P), (h.y, o))
        )
        self.infer(rule := halved(h, x.start, x.steps, s.u, r, y, P, o, x.o, row, U, V, x.bits))
        s.u_has_sums, x.owed, s.u_is_close = rule.needs[0], rule.needs[3:-3], rule.needs[-3][1]

        X, sums, close = self.near_matrix(s, h.r, h.y, [row, *x.bits])
        args, ties = list(map(aff, [row, *x.bits])), product(map(tie, (c, lane), x.index)).sum(*x.bits)
        plain = define("near matrix", [P, row, c, lane], X(P, *args).inside(ties))
        self.infer(rules.closeImage(close, plain, s.r, 0, P, [row, c, lane], [(args, ties)]), by=[h.r])
        self.infer(rules.witness(plain, s.r, s.y, s.K, P, o, [row, c, lane], s.e), by=[plain, (sums, 1), h.y])
        by = [r, y, h.r, h.y, s.lam, s.corners, eq_leaf(s.corner_coins, 4), s.eq_card, s.eq_lane]
        s.last_r, s.last_y = (
            self.show(equal(a(v), (s.weights * whole(v, row, c, lane)).sum(row, c, lane)), by=by)
            for a, whole, v in ((r, s.r, P), (y, s.y, o))
        )
        return r, y

    @cache
    def adds_to_one(self, eq):
        [i], bits = eq.claim.free, [Var(f"bit {n}", 2) for n in range(len(eq.point))]
        lines = [bit(k, 0, b) for k, b in zip(eq.point, bits)]
        steps = [
            (self.show(equal(x.sum(b), ONE), expand=2), -product(lines[:n]).sum(*bits[:n]))
            for n, (x, b) in enumerate(zip(lines, bits))
        ]
        return self.show(
            equal(eq(i).sum(i), ONE),
            adding=[(self.show(equal(eq(bits[::-1]), product(lines)), [eq]), -ONE.sum(*bits)), *steps],
        )

    def join_samples(self, tick, sums, total):
        """Returns its terms on the sums of u, and terms for their weights on all sums."""
        s, x, row = tick.state, tick.state.held, tick.state.variables[2]
        n, i, (start, first, second) = x.n, x.i, (leaf(x.n, V) for leaf in (x.start, x.steps[0][1], x.steps[1][1]))
        at_corner, on_u = eq_leaf(s.corner_coins, 4), x.on(sums)
        claim = x.claim = Claim(
            [
                *on_u,
                -(at_corner(i) * x.first(n, i)).sum(i),
                *(w * told(n) for a, (k, told) in enumerate(zip(x.ks, x.told)) for w in (-coin(k), x.at(a))),
            ]
        )
        moved = [
            start,
            coin(s.corner_coins[0]) * first,
            coin(s.corner_coins[1]) * second,
            -tie(V, 1) * second,
            -(at_corner(i) * x.values(n, i)).sum(i),
        ]
        cases = [
            (self.show(Claim(t.at({V: b}) for t in moved), [at_corner, *Claim(moved[:3]).leaves], expand=4), -tie(V, b))
            for b in range(2)
        ]
        moved = self.show(Claim(moved), adding=[*cases, *((self.in_ranges(V, [1, 1]), -t) for t in moved)])
        x.total = self.show(
            equal(total(), s.lam(row).sum(row)),
            [
                total,
                *(self.adds_to_one(eq) for eq in (s.eq_card, s.eq_lane) if eq.point),
                *[s.eq_card] * (not s.eq_card.point),
            ],
        )
        by = [
            sums,
            x.total,
            s.lam,
            *s.present,
            s.K,
            x.values,
            x.offsets,
            x.z,
            *x.z.reads,
            *(slope for _, slope in x.steps[2:]),
            *x.points,
        ]
        for j, owed in enumerate(x.owed):
            self.show(owed, by, [(moved, -ONE, {n: j}), (claim, ONE, {n: j})])
        self.samples_hold(s, sums)
        weight = x.weight = self.array(tick.held.coins, sample=n)
        terms = self.join(claim, weight)
        self.unfold(terms[len(on_u) :], *(y for leaf in (x.first, *x.told) for y in (leaf, leaf.pads)))
        return terms[: len(on_u)], [(weight * t).sum(n) for t in x.on(lambda at: tie(s.every, at))]
