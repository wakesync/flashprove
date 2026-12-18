# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Super's attention for requests of several chunks: the join of functions/planes/whole.py on the curve of functions/super/attention.py.

A row's keys lie in segments: its own chunk, and parts of the earlier ones. Each has its top r = the row's top - e steps, and a weight G by e.
No gap is negative, and some key is at the row's top. A lower r needs a negative gap or a key at r with e > 0, and a higher one has no key
within a step. A later key's gap doesn't read r: it lies in the curve's last piece, which has no weight and no mark.
"""

from functools import partial
from types import SimpleNamespace

import numpy as np

from functions.ints.settings import bits_for
from functions.menu import far
from functions.menu.hybrid import Hybrid
from functions.super.attention import Falling
from functions.super.format import *
from functions.super.gadgets import Round
from plan.function import axes

STEP, BOUND = 1 << FALL_STEP, 2 ** (GAP - 1) - 1  # No score is larger in size than the bound.


def joined(join):
    return join | {"weights": [round(2 ** (join["live"] - FALL_OCTAVES * e)) for e in range(int((join["live"] + 1) / FALL_OCTAVES) + 1)]}


def steps_under(behind):
    """By how many steps a segment's top is lowered, if its best key is so far behind the row's."""
    return np.maximum(-(-behind // STEP) - 1, 0)


def highest(near, *others):
    return {"top": np.max([near, *others], 0).max(-1)}


class ReachingHybrid(Hybrid):
    def attention(self, stream, w):
        deal = self.menu.deal
        F, heads, C, join = self.F, self.queries, self.C, joined(self.menu.settings["join"])
        weights, chunk, more = join["weights"], 32 * self.span.size, join["live"] + join["finer"]
        q, k, v = self.projected(stream, w)
        pieces = [self.near(q, k, v), *(self.earlier_keys(l, q, k, v) for l in range(deal.pieces))]
        keys, row = deal.bits, (self.T, heads)
        coarser = F.public(deal.late.axes, np.where(deal.late.data, 1, 1 << join["finer"]))
        longest = max(chunk << join["finer"], chunk * deal.n)  # So many keys at the top have the largest total.
        own = {"top": GAP, "ties": bits_for(chunk * deal.n - 1), "factor": AVERAGE - FALL_BITS + 1 + join["finer"]}
        own |= dict.fromkeys(("rest", "room"), FALL_BITS + join["live"] + bits_for(longest - 1))
        fields = far.fields(weights, bits_for(2 * BOUND >> FALL_STEP), keys)

        args, reads = {"join": join, "tables": {}}, {f"{x}{p.number}": getattr(p, x) for p in pieces[1:] for x in "kv"}
        with self.calling("joined", "attend", args=args, q=q, k=k, v=v, **reads):
            segment = axes(segment=2)
            for p in pieces:
                p.best = self.aside(f"{p.name}/best", row, *p.seen, over=p.keys, fill=lambda x, seen: ((x + BOUND) * seen).max((-2, -1)))
            words = self.words("words", heads, own)
            words.lay(
                highest,
                pieces[0].best,
                *(deal.asks[p.number] * p.best.at({self.slot: segment}) for p in pieces[1:]),
                over=segment,
            )
            row_top = self.named("row_top", "row_top", F.store, words.top - BOUND, row, GAP + 1)
            for p in pieces:
                self.lay_tops(p, row_top, fields, weights)
            args["tables"] |= {role: {"fields": self.laid(F.writes[role])} for role in ("words", "near_tops")}
            whole = 2 ** (AVERAGE + more)
            words.lay(
                lambda n: {"factor": whole // n, "rest": whole % n, "room": n - 1 - whole % n},
                coarser * sum(p.back(p.G * p.mixed(p.early, 1)) for p in pieces),
            )
            words.hold("ties", sum(p.back(p.tops.tops) for p in pieces) - 1)
            factors = F.note("factors", row, coarser * words.factor)
            bits = FALL_BITS + join["live"] + bits_for(chunk * deal.n - 1) + VALUE.bits
            mix = F.store("mix", sum(p.back(p.G * p.mixed(p.early, p.values)) for p in pieces), q.axes, bits)

        for p in pieces:
            self.lay_scores(p, keys)
        total = words.rest + words.room + 1
        words.rule(coarser * sum(p.back(p.G * p.total) for p in pieces) - total)
        words.rule(words.factor * total + words.rest - whole)
        mix.__init__(mix.name, sum(p.back(p.G * p.mix) for p in pieces), mix.axes, mix.array)  # The pass has the same values.
        far.meet(mix, [p.total for p in pieces])

        with self.calling("blend", "average", args={"join": join}, late=True, mix=mix, factors=factors):
            rounded = self.wide("table", (heads, C), Round(MIXED.total + more, MIXED.cut + more))
            o = rounded.store("o", rounded(coarser * words.factor * mix), VALUE.bits)
        return self.add(w, o=o)

    def projected(self, stream, w):
        """As in functions/super/attention.py."""
        with self.calling("project", None, w, "q k v", stream=stream.x, features=stream.features):
            t = self.wide("queries", (self.queries, self.C), QUERY)
            q = t.store("q", t(self.times(stream.features, w, "q")), QUERY.bits)
            t = self.wide("keys", (self.key_head, self.C), {"k": KEY, "v": VALUE})
            k, v = (
                t.store(name, part(self.times(stream.x, w, name)), part.gadget.bits)
                for name, part in (("k", t.k), ("v", t.v))
            )
        return q, k, v

    # The pieces. gaps(top, q) lies on the table's axes, and rows(a) and mixed(a, b) add up a row's entries.

    def near(self, q, k, v):
        whole, (place, chunk), high = self.triangle, self.score_place(), 2**GAP - 1 + Falling.OUT - BOUND
        scores = (q * self.earlier(k)).sum(self.C)

        def gaps(top):
            top = (whole.rows * top).sum(self.span)
            return top - whole.later * top + high * whole.later - (whole.tiles * scores).sum(self.span, self.keyspan)

        return SimpleNamespace(
            name="near",
            number=-1,
            roles=("near_tops", "near_top"),
            scope="scores",
            q=q,
            k=k,
            v=v,
            values=self.earlier(v),
            place=place,
            chunk=chunk,
            keys=self.keys,
            seen=(scores, (whole.tiles * (1 - whole.later)).sum(whole.tile)),
            gaps=gaps,
            rows=lambda a: (whole.rows * a).sum(whole.tile, self.key),
            mixed=lambda a, b: (whole.tiles * a * b).sum(whole.tile, self.keys),
            asked=lambda a: a,
            back=lambda a: a,
        )

    def earlier_keys(self, l, q, k, v):
        deal, heads = self.menu.deal, (self.key_head, self.queries[0])
        (row, fold), asked = deal.tile, deal.asked(l, q)
        k, v = far.gathered(self, l, k, v, (self.key_head, self.C))
        down, up = (lambda a: a.at({self.span: row})), (lambda a: a.sum(fold, self.key).at({row: self.span}))
        return SimpleNamespace(
            name=f"far{l}",
            number=l,
            roles=(f"tops{l}", f"top{l}"),
            scope=f"far{l}/scores",
            q=q,
            k=k,
            v=v,
            values=v,
            place=(self.slot, row, self.pos, fold, heads),
            chunk=(fold, heads),
            keys=(fold, self.key),
            seen=((asked * k).sum(self.C), self.F.public((), 1)),
            gaps=lambda top: down(top) - (down(asked) * k).sum(self.C),
            rows=up,
            mixed=lambda a, b: up(a * b),
            asked=partial(deal.asked, l),
            back=partial(deal.to_rows, l),
        )

    def lay_tops(self, p, row_top, fields, weights):
        """A segment's e and G, and what the pass works out for itself."""
        F, falling, n, (query0, query1, key_head) = self.F, Falling(), len(weights), self.queries
        t = p.tops = self.named(p.roles[0], f"{p.name}/tops", self.words, (key_head, query0, query1), fields)

        def steps(behind):
            e = steps_under(behind)
            return {"hot": np.where(e < n, 1 << np.minimum(e, n), 0), "dead": 1 * (e >= n), "over": np.maximum(e - n, 0)}

        t.lay(steps, p.asked(row_top) + BOUND - p.best)
        e, p.G = far.segment(F, t, weights)
        p.top = self.named(p.roles[1], f"{p.name}/top", F.store, p.asked(row_top) - STEP * e, (self.T, self.queries), GAP + 1)
        on, gaps, keys = (F.card, p.place, query1, self.key), p.gaps(p.top), fields["tops"]
        p.early = self.aside(f"{p.name}/weights", on, gaps, fill=falling.weight, bits=FALL_BITS)
        marks = self.aside(f"{p.name}/marks", on, gaps, fill=lambda gap: (1 << keys) * (gap == 0) + (gap <= STEP))
        t.lay(lambda x: {"tops": x >> keys, "more": x % (1 << keys) - 1}, p.rows(marks))

    def lay_scores(self, p, keys):
        F, falling, bits = self.F, Falling(), FALL_BITS + keys
        with self.calling("piece", p.scope, late=True, args={"piece": p.number}, q=p.q, k=p.k, v=p.v, top=p.top):
            table = F.part("table", falling, p.place, self.queries[1], self.key, p.chunk)
            table.lay(falling.fill, gaps := p.gaps(p.top))
            gap, at_top, weights = table()
            p.total = self.named("total", f"{p.name}/total", F.store, p.mixed(weights, 1), p.top.axes, bits)
            p.mix = self.named("mix", f"{p.name}/mix", F.store, p.mixed(weights, p.values), (self.T, self.queries, self.C), bits + VALUE.bits)
        table.rule(gaps - gap)
        within = at_top + table.gap.planes("marker")[0]  # the first two pieces
        far.marked(F, p.tops, p.rows((1 << keys) * at_top + within), keys)
        if p.number >= 0:
            self.menu.pool.add(self.name, p.number, table.table)

    # Names

    def named(self, role, name, make, *args):
        """It goes by the block's name, and the call writes it under this role."""
        F = self.F
        scope, F.scope = F.scope, self.name
        made = make(name, *args)
        F.scope, F.writes[role] = scope, F.writes.pop(name)
        return made

    def aside(self, name, *args, **more):
        """A note for the Python model alone."""
        note = self.F.note(name := "aside/" + name, *args, **more)
        del self.F.writes[name]
        return note

    @staticmethod
    def laid(table):
        return {name: len(planes) for name, planes in table.fields.items()}
