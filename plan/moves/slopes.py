# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Summands with slopes (plan/slopes.py). That a lane is a corner is written as a product of twelve factors, and the rounds extend each by itself."""

from fractions import Fraction
from functools import cache, cached_property
from itertools import batched

from plan import slopes
from plan.moves.algebra import Cell, chain, without
from plan.moves.schedule import exchange, find, in_bits, restated
from plan.moves.syntax import ONE, Claim, List, Term, Var, bit, constants, define, product, single, some, tie, variables
from plan.program import PRIME, log2

NODES, FIRST = {4: slopes.FOUR, 8: slopes.EIGHT}, {4: 3, 8: 0}  # by the size of a lane's digit


def digits(word):
    return tuple(Var(f"{word}, of {n}", n) for n in NODES)


def bits(ks, i):
    return product(bit(ks[FIRST[i.size] + b], b, i) for b in range(log2(i.size)))


@cache
def factors(n):
    """Leaves on a lane's digit and a corner's."""
    j, i = variables(j=n, i=n)
    rows = batched((x.numerator * pow(x.denominator, -1, PRIME) for x in map(Fraction, slopes.factors(NODES[n]))), n)
    return [
        define("factor", [j, i], *(tie(j, c) * constants(*row)(i) for c, row in enumerate(own)))
        for own in batched(rows, n)
    ]


def same_lane(lane, corner):
    return [f(j, i) for j, i in zip(lane, corner) for f in factors(j.size)]


@cache
def lane_weights(ks):
    v, lane = Var("i", 32), digits("lane")
    extended = (
        define("extended", [j], (bits(ks, i) * t).sum(i))(j)
        for t in same_lane(lane, digits("corner"))
        for j, i in [t.free]
    )
    leaf = define("lanes' weights", [v], (tie(v, lane) * product(extended)).sum(*lane))
    leaf.steep = ks
    return leaf


class Slopes:
    @cached_property
    def factors_tie(self):
        return [
            self.show(
                Claim([product(same_lane([j], [i])), -tie(j, i)]),
                dict.fromkeys(x for f in factors(j.size) for x in (f, *f.reads)),
                [(self.in_ranges(j, [1] * j.size), tie(j, i))],
            )
            for j, i in zip(digits("lane"), digits("corner"))
        ]

    def sloped_part(self, rounds, at, public, secret, old, by=()):
        """Until end_slopes, the two arrays' lanes are kept variables and the factors are further operands."""
        [lanes], corner, terms = (v for v in at if v.top and not at[v]), digits("corner"), [*public, *secret]
        own = {t: digits(f"lane {n}") for n, t in enumerate(terms) if {lanes} < {v for v in t.free if v.top}}
        operands = [t.at({lanes: own.get(t, corner)}) for t in terms] + [
            t for lane in own.values() for t in same_lane(lane, corner)
        ]
        first = {v: at[v] for v in at if v is not lanes} | {i: FIRST[i.size] for i in corner}
        part = self.part(rounds, first, operands, [], old, sum(own.values(), ()), by=[*by, *self.factors_tie])
        part.at, part.lanes, part.secret, part.masked = at | first, lanes, list(dict.fromkeys(secret)), len(secret) > 1
        part.staying = part.operands[: len(terms)]
        for x, t in zip(part.staying, terms):
            x.term, x.secret, x.lane = t, t in secret, own.get(t)
        return part

    def end_slopes(self, part):
        old, B = part.cell.term, part.weights(part.lanes)
        gone = {*part.names.values(), *(v for x in part.operands[len(part.staying) :] for v in x.own.values())}
        new, sums = Term(1, without(old.bound, gone), tuple(f for f in old.fs if gone.isdisjoint(f.vars))), []
        for x in (x for x in part.staying if x.lane):
            sums.append(define("over the lanes", x.dims, (B(x.lane) * x.named).sum(*x.lane)))
            x.named = sums[-1](*x.dims)
            new = new.inside(x.named.at(x.own))
        [part.cell] = find(self.cells, self.trade([old], [new], by=[*sums, B, *B.reads]))
        part.operands, part.kept, part.definitions = part.staying, (), part.definitions + sums

    def weigh(self, claim, *weights, keep=(), bare=False):
        """A rule may also be weighed by lane_weights, beside a later coin."""
        if not (on_lane := next((w for w in weights if hasattr(w.fs[0].leaf, "steep")), None)):
            return super().weigh(claim, *weights, keep=keep, bare=bare)
        [B], others, rule = (
            on_lane.leaves,
            without(weights, [on_lane]),
            define("rule", claim.free, *claim.terms)(*claim.free),
        )
        rounds = [B.steep[0][0], *(k[0] for w in others for k in getattr(w.fs[0].leaf, "point", w.fs[0].head[1:2]))]
        old, weight = super().weigh(
            self.over_lanes(claim, rule, *on_lane.free, B.steep, min(rounds)), *others, bare=bare
        ), product(map(in_bits, weights) if bare else weights)
        for terms, by in ([rule], [B, *B.reads]), (claim.terms, rule.leaves):
            new = Claim((weight * t).sum(*(weight * rule).free) for t in terms)
            work = restated(old.terms, new.terms[::-1], by)
            self.add("steps", old, [chain(work.steps)], work.used, old := new, round=max(rounds))
        return new

    def over_lanes(self, claim, rule, v, ks, round):
        """The claim gives way to one that holds for all coins to come, and so at the corners: its sum over v under the extended factors is 0."""
        lane, corner = digits("lane"), digits("corner")
        fs, rule = same_lane(lane, corner), rule.at({v: lane})
        work = exchange(
            list(map(Cell, claim.terms)),
            claim.terms,
            [product([*fs, rule, tie(v, corner)]).sum(*corner, *lane)],
            rule.leaves + self.factors_tie,
        )
        [cell], ties, total = work.cells, ONE, rule.sum(*lane)
        for n, f in enumerate(fs):
            own = Var(f"corner {n}", (i := f.free[1]).size)
            work.copy(cell, i.aff, own, tuple(g.sub({i: own.aff}) if g in f.fs else g for g in cell.term.fs))
            ties, total = ties * single(("tie", log2(i.size)), i, own), total.inside(
                (bits(ks, i) * f).at({i: own}).sum(own)
            )
        at_corner = (tie(v, corner) * (point := product(bits(ks, i) for i in corner))).sum(*corner)
        work.steps += [("start", f.head[1], [some((f.head[2], *f.args))]) for f in point.fs]
        whole = at_corner.inside(total)
        work.steps += [
            ("rw", 0, ("order", List(whole.bound), List(ties.fs + whole.fs))),
            *[("rw", 0, "untie")] * len(fs),
        ]
        self.add(
            "steps", claim, [chain(work.steps), *[("round", [])] * len(ks)], work.used, Claim([whole]), round=round
        )
        self.show(Claim([whole]), adding=[(total := Claim([total]), -at_corner)])
        self.add("steps", total, [], [], total, round=round)
        self.holds(total, self.holds(Claim(rule.leaves[0].claim.terms[:1]), rule.leaves, [(claim, -ONE)]))
        return total
