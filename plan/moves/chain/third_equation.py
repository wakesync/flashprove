# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""G's equation. It runs like a late one (late.py), but its sum-checks divide."""

from collections import defaultdict
from functools import wraps
from itertools import count
from types import SimpleNamespace

from plan.moves.algebra import Cell, Work
from plan.moves.late import Late, pending
from plan.moves.openings import Openings
from plan.moves.replay import Replay
from plan.moves.roots import narrow
from plan.moves.schedule import EQUATION, find
from plan.moves.sumchecks import Sumchecks
from plan.moves.syntax import GIVEN, ONE, Claim, define, in_field, ones, single, vec
from plan.moves.chain.third import G, cut_up, element, in_ring, invert


def inside(method):
    @wraps(method)
    def call(*args, **more):
        with in_field(G):
            return method(*args, **more)

    return call


class Third(Sumchecks, Replay):
    """G's equation. What it lacks is that of the first equation's schedule, m. Its steps run in G, whoever calls them."""

    now = Late.now
    __getattr__, look = Late.__getattr__, Late.look

    def __init__(self, m):
        self.m, self.field = m, G
        self.parts, self.trace, self.sleeping, self.bundles, self.last_merge, self.met = (
            {},
            m.trace,
            defaultdict(list),
            [],
            0,
            set(),
        )
        self.cells, self.unseen, self.serials, self.leaves = [Cell(0 * ONE)], None, count(), {}
        self.equation = SimpleNamespace(claim=in_ring(G, [0 * ONE]), merged=[])

    def add(self, kind, *entry, round=None):
        def result(steps):
            ks = x.claim.pending
            for step in steps:
                ks = pending(ks, step)
            with in_field(G):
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

    @inside
    def trade(self, old, new, **how):
        self.unpack(old)
        self.look()
        return super().trade(old, new, **how)

    join, summand, sumcheck, unfold, pack, spread, absorb = (
        inside(getattr(Sumchecks, name, None) or getattr(Replay, name))
        for name in ("join", "summand", "sumcheck", "unfold", "pack", "spread", "absorb")
    )
    dense = inside(Openings.dense)

    def label(self, n, round, key=None):
        return self.coins_at(super().label(n, round, key), n)

    def coins_at(self, k, n):
        return k[0], element(self.made("coins in G", (n, 2), k, ("third", n)))

    def coins(self, array, *index):
        """From an array of the planner, with the card first."""
        k = self.coins_at(self.m.strings(array), array.size * self.copies_of(array.buffer))
        return vec(k, vs) if (vs := tuple(v for v in index if v.top)) else single(("pow", k, 1))

    def send(self, name, n):
        return element(narrow(self.m.send(name, n, 2)))

    def park(self, own):
        """Many bundles become one, so that a sum-check's cost doesn't grow with those before it."""
        if len(self.bundles) > 32:
            inner = self.bundles
            whole = self.pack("bundles", find(self.cells, [x() for x in inner]))
            whole.inner, whole.terms = inner, [t for x in inner for t in x.terms]
            whole.counts, self.bundles = set(whole.terms), [whole]
        return super().park(own)

    def unpack(self, terms):
        while bundle := next((x for x in self.bundles if hasattr(x, "inner") and not x.counts.isdisjoint(terms)), None):
            self.bundles.remove(bundle)
            self.spread(bundle)
            self.bundles += bundle.inner
        super().unpack(terms)

    def held(self, *leaves):
        terms = [cell.term for cell in self.cells] + [t for bundle in self.bundles for t in bundle.terms]
        return [t for t in terms if not set(leaves).isdisjoint(t.leaves)]

    def dismount(self, rider, riding, ks):
        inverse = define("inverse", [], (coins := define("coins", [], ones(ks))).power(2**127 - 2))
        GIVEN[inverse.claim] = (old := GIVEN[inverse.claim])._replace(
            rule=(*old.rule[:2], (*old.rule[2][:-1], coins.claim.over()[1]))
        )  # at the coins' time
        [inverse.claim] = self.infer(invert(inverse, coins, list(ks)))
        self.add("steps", EQUATION, [("scale", inverse())], [inverse.claim], EQUATION)
        for cell in self.cells:
            cell.term = inverse().inside(cell.term)
        self.trade([rider.term], [riding()], by=[inverse])
        self.spread(riding)
        return inverse

    def state(self):
        """The equation as a claim."""
        self.look()
        return in_ring(G, [cell.term for cell in self.cells])

    def turn(self, terms, settled):
        """The state follows from these terms' claim, by reasons that are given."""
        self.look()
        self.cells = list(map(Cell, terms))
        self.add("turn", self.equation, in_ring(G, terms), settled)

    @inside
    def leaving(self, old, new, **how):
        """A trade that leaves further terms without a secret."""
        left = Work([*old, *(-t for t in new)], how.get("by", ())).run()
        assert all(t.shown for t in left), f"secrets are left:{Claim(left)}"
        return self.trade(old, new + left, **how)[: len(new)]

    @inside
    def cut(self, term, v, sizes):
        """The equation's term falls into one for each run of its variable v."""
        self.unpack([term])
        work, [cell] = self.on_equation(), find(self.cells, [term])
        cells = cut_up(work, cell, v, sizes)
        self.record(work)
        return [cell.term for cell in cells]
