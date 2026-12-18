# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The draw by bytes (spec/MACHINE.md, section 12). A table's picks lie on ((side, chunk, again, group), (side, place)), and are veiled."""

from collections import namedtuple
from functools import cache

from plan.moves import rules
from plan.moves.syntax import LEVEL, ONE, Aff, List, Var, aff, by_field, define, equal, product, tie, variables, veil
from plan.moves.waiting import Waiting
from plan.program import ceil_div

Lot = namedtuple("Lot", "S J1 J2 A g j Q q0 w packed")
Lotted = namedtuple("Lotted", "d M r s j1 a j2 h")


def at_number(x, leaf, first, v):
    d = x.d
    return leaf(Aff(d.q0 * d.g + first, ((d.Q * d.g, x.s), (d.J2 * d.w * d.g, x.j1), (d.w * d.g, x.j2), (1, v))))


def claims_of(x, a, b):
    ps = x.s, x.j1, x.a, x.j2
    return ([equal(*((x.M(x.r, ps) * at_number(x, y, 0, x.a)).sum(*ps) for y in (a, b)))] if x.d.A else []) + (
        [equal(*(at_number(x, y, x.d.A, x.h) for y in (a, b)))] if x.d.A != x.d.g * x.d.w else []
    )


@rules.rule
def byLots(c, parts, close):
    return [claim for x in parts for claim in claims_of(x, *c[:2])], [("close", close)], c, parts, []


@rules.rule
def lotIs(d, M, D, n, m, s, j1, j2, k, s2, j3, a, j4, h, w, t, o, i):
    byte = Aff(d.q0 * d.S, ((d.Q * d.S, k), (d.J2 * d.w * d.S, j1), (d.w * d.S, j2), (1, s))) + d.S * i
    picks = product([tie(s, s2), tie(j1, j3), tie(j2, j4), tie(a, d.g * i + o), tie(w, (t, o)), D(byte, (h, w))])
    return [], [equal(M(ceil_div(d.A, d.g) * aff((s, j1, j2, k)) + i, (s2, j3, a, j4)), picks.sum(h, w, t, o))]


@by_field
def wrapping(A, g):
    """On (group, a byte mod g, a): whether a is drawn. Its .ways are (group, its variables, and the digits of the byte)."""
    (i, w, a), ways = variables(group=ceil_div(A, g), offset=g, a=A), []
    for first, count, n in (0, A // g, g), (A // g, A % g > 0, A % g):
        if count:
            j, *digits = variables(whole=count, turns=ceil_div(g, n), rest=n)
            ways.append((first + j, j, *digits))
    leaf = define(
        "wrapping",
        [i, w, a],
        *((tie(i, at) * tie(a, g * at + o) * tie(w, (t, o))).sum(j, t, o) for at, j, t, o in ways),
    )
    leaf.ways = ways
    return leaf


class Lots(Waiting):
    def on_toss(self, toss):
        k, tick = self.strings(toss.bytes), toss.tick
        D = self.bytes[toss] = veil(
            self.made("bytes of a draw", (toss.n, toss.width), k, ("bytes", toss.n, toss.width, toss.packed))
        )
        s, g, D.of_label = tick.state, toss.g, k
        s.lotted, common = {}, (g, toss.times, tick.numbers // g)

        def empty(start, n):
            r, j1, a, j2 = variables(d=1, j1=1, a=1, j2=1)
            return Lotted(
                Lot(tick.sides, 1, 1, 0, *common, start // g, n // g, toss.packed),
                D,
                r,
                s.side,
                j1,
                a,
                j2,
                Var("absent", n),
            )

        for t in sorted(tick.tables, key=lambda t: t.first):
            v, d = self.axes(t, True), (M := self.lot_of(toss, t)).lot
            s.lotted[t] = Lotted(
                d, M, Var("d", M.shape[0]), v.side, v.j1, v.a, v.j2, Var("absent", max(1, g * d.w - d.A))
            )
        if n := tick.numbers - s.used:
            s.lotted[None] = empty(s.used, n)
        close = s.u_is_close
        c = (
            *close[:2],
            D,
            List(),
            close.e,
            *D.shape,
            tick.sides,
            *common,
            List(x.d for x in s.lotted.values()),
            toss.packed,
        )
        self.watch(D.round, "luck", "lots", c)
        self.infer(byLots(c, list(s.lotted.values()), close))
        for t in s.absent:
            self.show(claims_of(s.lotted[t], *c[:2])[-1], [s.u, s.last_r, s.r])

    def lot_of(self, toss, t):
        tick, g, D = toss.tick, toss.g, self.bytes[toss]
        d = Lot(
            tick.sides,
            t.shape[0],
            t.shape[2],
            t.shape[1],
            g,
            toss.times,
            tick.numbers // g,
            t.first // g,
            t.blocks * self.p.block // g,
            toss.packed,
        )
        M = self.picks[t] = veil(
            self.made(
                f"draw from {t.name}",
                (d.S * d.J1 * d.J2 * d.j * ceil_div(d.A, g), self.axes(t, True).p.size),
                D.of_label,
                ("lot", d),
            )
        )
        M.lot, M.D = d, D
        return M

    def agree_at_draws(self, t, plain, C):
        s, M, x = self.tick_of[t].state, self.picks[t], self.placing(t)
        sign = (M(s.lotted[t].r, x.vs) * x.sign).sum(*x.vs) if x.squared else ONE
        self.show(
            claims_of(s.lotted[t], *s.u_is_close[:2])[0],
            [s.u, s.last_r, s.r, self.is_picked(t, C), self.one_hot(M)[0], *self.by_columns(t)],
            [(plain, -sign)],
        )

    @cache
    def by_bytes(self, M):
        """The equations that unfold the picks."""
        d, D, W = M.lot, M.D, wrapping(M.lot.A, M.lot.g)
        (i, w, a), (s, j1, j2, k, h, c) = W.claim.free, variables(
            side=d.S, j1=d.J1, j2=d.J2, again=d.j, high=D.shape[1] // d.g, chunk=d.J1 * d.J2
        )
        s2, j3, j4 = (v.moved(LEVEL) for v in (s, j1, j2))
        byte = d.S * (d.q0 + d.Q * k + d.w * c + i) + s
        claim = equal(
            M((s, c, k, i), (s2, j3, a, j4)), (tie(s, s2) * tie(c, (j3, j4)) * W(i, w, a) * D(byte, (h, w))).sum(h, w)
        )
        known = [
            (*self.infer(lotIs(d, M, D, *D.shape, s, j1, j2, k, s2, j3, a, j4, h, w, t, o, at)), -tie(i, at).sum(j))
            for at, j, t, o in W.ways
        ]
        cover = self.in_ranges(i, [j.size for _, j, *_ in W.ways]), -claim.terms[0].at({c: (j1, j2)})
        return [self.show_by_parts(claim, {c: (j1, j2)}, by=[W], adding=[cover, *known]), *[W] * (d.A % d.g == 0)]

    def in_runs(self, M, j, i, k, a):
        d, n = M.lot, 1 + (j.size > M.lot.S)
        rows = variables(its_side=d.S, its_j1=d.J1, its_j2=d.J2, its_again=d.j, its_group=ceil_div(d.A, d.g))
        places = variables(of_side=d.S, of_j1=d.J1, of_a=d.A, of_j2=d.J2)
        return self.show_by_parts(
            *rules.runs(M, j, i, k, a).gives,
            {j: rows[:n], i: rows[n:], k: places[:n], a: places[n:]},
            by=self.by_bytes(M)[:1],
        )

    # The copies' weights on u

    def hand_to_u(self, x, coin, old):
        s, tick, terms = x.state, self.tick_of[x.copy.draws[0].table], []
        for draw in x.copy.draws:
            y, d = self.placing(draw.table), Var("draw", draw.places.size)
            terms.append(
                -(
                    tie(s.variables[0], y.number)
                    * coin
                    * x.on_place(draw.first + d)
                    * self.picks[draw.table]((x.its_side, d), y.vs)
                ).sum(*y.vs, d)
            )
        C = define("weights on u", P := s.variables[:1], *terms)
        old = self.trade([old], [(C(*P) * s.U(*P)).sum(*P)], by=[x.u, C, *s.us.values()])
        self.trade(old, [self.with_all_u(tick, C)], by=[s.U])
        self.resume(self.wait_on_u(tick, C, [(draw, -coin, x.on_place) for draw in x.copy.draws]))

    def wait_on_u(self, tick, C, draws):
        point, P = self.at_u(tick, (yield "reduced", tick.u.buffer)), C.claim.free[0]
        [term] = self.trade(self.held(C), [(C(P) * point(P)).sum(P)], by=[point])
        self.waits_on_u.setdefault(draws[0][0].toss, []).append((term, C, point, draws))
