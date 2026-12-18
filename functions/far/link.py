# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Terms on e, moved to the codes of q and k (CALLS.md, "The link")."""

from functools import cache
from math import prod
from types import SimpleNamespace

import numpy as np

from functions.far.format import *
from functions.far.tokens import parts
from plan.equation import Summand
from plan.chain import States, tied
from plan.function import axes, new_array
from plan.tensors import Axis, Implicit, Virtual


class Lazy:
    """Its call comes before its first read."""

    make = None

    def load(self, program):
        make, self.make = self.make, None
        if make:
            make()
        return self.array


class Product(Lazy, Virtual):
    pass


states_of = cache(States)


class Reading(Lazy, Implicit):
    """A form of a one-hot whose states have public weights."""

    def __init__(self, F, t, field, weights):
        def take(on_chunk, on_place, on_lane):
            planes, n = p.zero(p.field("weights", plane=t.width)), len(t.fields[field])
            p.sum(
                p.copy(
                    own := planes.slice("plane", t.fields[field].start, n), weights.slice("i", 1, n).rename(i="plane")
                ),
                weights.at(i=0),
                scale=-1,
                add=True,
            )
            F.engine.constant(*(p.sum("", a, each=False) for a in (on_chunk, on_place, on_lane)), weights.at(i=0))
            p.note(
                "read",
                self,
                taken=F.engine.claim(
                    t.handle,
                    [t.on_slots(on_chunk), planes],
                    on_place.reshape(a=on_place.size),
                    on_lane.reshape(lane=32),
                ),
            )

        p = F.program
        super().__init__(f"{t}/{field}", t.axes, [t], new_array(p, "field", f"{t}/{field}", t.axes))
        self.table, self.states = t, states_of(t, field)
        self.groups, self.take = [(t.card, *t.j1, *t.j2, *t.slots), t.along, t.lanes], take


class Link:
    def __init__(self, model, strips):
        self.model, self.F, self.p, c = model, model.F, model.F.program, model.config
        self.strips, self.length = strips, c["positions"] // strips
        assert self.length % max(32, c["g"]) == 0, "a strip is whole spans and bands"
        self.shape = dict(slot=c["slots"], strip=strips, source=c["sources"], c=HEAD)
        request, part = parts(c)
        self.made, self.ranks = [], model.coding.ranks
        self.sizes = dict.fromkeys("ab", self.ranks - 1)
        self.earlier = 1 * (request == request[:, None]) * (part < part[:, None])
        self.strip, self.folded = Axis("strip", strips), {}
        self.to_strip = self.F.map(model.T[2], self.strip, np.arange(span := model.T[2].size) * strips // span)

    @cache
    def table(self):
        first, table = self.model.coding.link_table()
        shifts, (a, b) = len(table), np.ogrid[: self.ranks - 1, : self.ranks - 1]
        rows = np.where(a + b + 2 < first, shifts, a + b + 2 - first)
        table = self.p.const([*np.ravel(table), *[0] * 128**2], shift=shifts + 1, A=128, B=128)
        return table, self.p.const(rows.ravel(), "list", a=rows.shape[0], b=rows.shape[1])

    def public(self, s):
        """The table at the point of s, by b and B."""
        table, shifts = self.table()
        return self.p.sum("b B", self.fold(table, s).take("shift", shifts), s.eq("a"), s.coefs[1])

    def fold(self, table, s):
        if (
            key := (s.r.buffer, s.at["A"])
        ) not in self.folded or not self.F.engine.advice:  # Layers that share a point share this fold.
            on_A = s.eq("A")
            with self.p.at_once(self.F.engine.advice):
                self.folded[key] = self.p.sum("shift B", table, on_A)
        s.folded = self.folded[key]
        return s.folded

    # For the kernel's statement

    @cache
    def mantissas(self):
        return axes(high_a=8, low_a=16), axes(high_b=8, low_b=16)

    def states(self, t, mantissa, first):
        """By name: the states of the one-hots, and the signed one-hot of the mantissa, whose first state is that of high."""
        own, (high, low) = {name: states_of(t, name) for name in ("high", "low", "rank", "power")}, mantissa
        plus, minus = (
            (tied(high, own["high"].state, i) * own["high"]).sum(own["high"].state) for i in (first, first + 8)
        )
        own["signed"] = Virtual(f"{t}/signed", plus - minus, (*t.axes, high))
        own["mantissa"] = Virtual(
            f"{t}/mantissa states", own["signed"] * own["low"].at({own["low"].state: low}), (*t.axes, *mantissa)
        )
        return SimpleNamespace(**own)

    @cache
    def whole_table(self):
        """On the ranks a and b, and the mantissas."""
        (first, table), (a, b), (A, B) = (
            self.model.coding.link_table(),
            axes(rank_a=self.ranks - 1, rank_b=self.ranks - 1),
            self.mantissas(),
        )
        shift, (i, j) = Axis("shift", len(table) + 1), np.ogrid[: a.size, : b.size]
        shifts = self.F.map((a, b), shift, np.where(i + j + 2 < first, len(table), i + j + 2 - first))
        return (a,), (b,), (shifts * self.F.public((shift, A, B), [*np.ravel(table), *[0] * 128**2])).sum(shift)

    def ranked(self, x, t, name, a, first):
        return Virtual(f"{t}/{name}", (tied(a, x.rank.state, first) * x.rank).sum(x.rank.state), (*t.axes, *a))

    def sides(self, held):
        """The rows' side, the keys', and the tensors that have names."""
        if not hasattr(held, "states"):
            *held.states, held.named = self.both_sides(held)
        return *held.states, held.named

    def both_sides(self, held):
        M, (a, b, table), (A, B) = self.model, self.whole_table(), self.mantissas()
        q, k = self.states(held.q, A, 0), self.states(held.k, B, 0)
        q.coarse, q.fine = (self.ranked(q, held.q, name, a, 1 + M.coding.shifts[name]) for name in ("coarse", "fine"))
        k.ranks = self.ranked(k, held.k, "ranks", b, 1)
        k.looked = self.look(k, held.k, held.k.axes)
        return (
            q,
            k,
            [
                q.high,
                q.low,
                q.rank,
                q.signed,
                q.mantissa,
                q.coarse,
                q.fine,
                k.high,
                k.low,
                k.rank,
                k.signed,
                k.mantissa,
                k.ranks,
                k.looked,
            ],
        )

    def look(self, k, name, on):
        (a, b, table), (A, B) = self.whole_table(), self.mantissas()
        return Virtual(f"{name}/looked", (table * (k.ranks * k.mantissa)).sum(b, B), (*on, *a, *A))

    def scores(self, r, keys, picked, q, looked):
        """c and s on (tokens, heads, keys). Coarse may have a further axis, ahead of the ranks."""
        M, (a, *_), (A, _) = self.model, self.whole_table(), self.mantissas()
        for name, ranks in ("c", q.coarse), ("s", q.fine):
            total = (picked * ranks * q.mantissa * looked.at({r.tokens: keys})).sum(M.source, M.C, a, A)
            yield Virtual(f"{r}/{name}", total, (*r.tokens, *M.H, *keys, *(x for x in ranks.axes if x == "rung")))

    def by_position(self, array):
        """The same in every strip."""
        return self.p.note(
            "by_position",
            self.F.given(self.model.T[2:], self.p.copy("strip i", array.repeat(strip=self.strips))),
            link=self,
            array=array,
        )

    def spread(self, weights, held):
        """From (card, slot, strip) to the tokens."""
        card, slot = held.rows.axes[:2]
        return (self.F.given((card, slot, self.strip), weights) * self.to_strip).sum(self.strip)

    def looked(self, t, side, s, rank, mantissa, **by_row):
        """Each entry's weight at the point of a sum-check over ranks and mantissas, as two factors."""

        def made(a, part, **reads):
            def make():
                """The GPU prover reads the looks in its place."""
                args = {"side": side, "part": part}
                p.coded[a.array.buffer] = t.looks.buffer, args | {"codes": t.looks.buffer.name} | {
                    role: x.buffer.name for role, x in reads.items()
                }
                F.call("far_look", args, reads | {"looks": t.looks}, {"out": a.array})

            a.make = make
            self.made.append(a)
            return a

        F, p, low = self.F, self.p, s.at[mantissa]
        on = dict(low=s.point.eq(low, i=16), high=s.point.eq(low + 4, i=8), rank=s.eq(rank).rename(**{rank: "i"}))
        signed = p.sum("sign i", p.const([1, -1], sign=2), on["high"]).reshape(i=16)
        high, low = made(Reading(F, t, "high", signed), "high", high=on["high"]), made(
            Reading(F, t, "low", on["low"]), "low", low=on["low"]
        )
        both = made(
            Product(f"{t}/mantissa", high * low, t.axes, new_array(p, "field", f"{t}/mantissa", t.axes)),
            "mantissa",
            high=on["high"],
            low=on["low"],
        )
        ranks = []
        for first in [1 + self.model.coding.shifts[name] for name in by_row] or [1]:
            weights = p.zero(p.field("weights", i=self.ranks))
            p.copy(weights.slice("i", first, self.ranks - first), on["rank"].slice("i", 0, self.ranks - first))
            ranks.append(Reading(F, t, "rank", weights))
        self.made += ranks
        p.note(
            "looked",
            t,
            s=s,
            readings=[
                (high, "signed", 0),
                (low, "low", 0),
                *(
                    (x, "rank", first)
                    for x, first in zip(ranks, [1 + self.model.coding.shifts[name] for name in by_row] or [1])
                ),
            ],
        )
        if not by_row:
            return made(*ranks, "rank", rank=on["rank"]) * both
        ranks = Product(
            f"{t}/rank", sum(self.by_position(w) * x for w, x in zip(by_row.values(), ranks)), t.axes, ranks[0].array
        )
        return made(ranks, "rank", rank=on["rank"], **by_row) * both

    def join(self, held, on_head, on_strip, on_key_strip, on_key, **by_row):
        """Takes the sum over rows and keys of their weights times coarse x c + fine x s. The weights on strips are shared, on (card, slot, strip).
        It yields the summands of two sum-checks, and returns the keys' total weight for each strip of rows."""
        M, F, p, shape = self.model, self.F, self.p, self.shape
        queries, others = ({"looks": t.looks} for t in (held.q, held.k))
        X, both = (p.field(name, True, **shape, a=self.sizes["a"], A=128) for name in ("X", "table"))
        K = p.field("K", True, **shape, b=self.sizes["b"], B=128)
        F.call(
            "far_rows",
            {},
            queries | {"picks": held.picks, "on_head": on_head, "on_strip": on_strip} | by_row,
            {"out": X},
        )
        F.call(
            "far_keys",
            {},
            others | {"on_key": on_key, "on_strip": on_key_strip, "copies": held.copies},
            {"K": K, "out": both},
        )
        yield [s := p.note("link_rows", Summand([], [X, both]), held=held)]

        rows = p.field("weights", **on_strip.axes)
        p.sum(rows.by_card("card"), s.eq_card, s.eq("slot"), s.eq("strip"))
        near = p.const(np.tri(self.strips, dtype=int).ravel(), strip=self.strips, other=self.strips)
        far = p.const(self.earlier.ravel(), card=p.cards, slot=shape["slot"], home=p.cards, place=shape["slot"])
        weights = p.field("weights", True, which=2, slot=shape["slot"], strip=self.strips)
        p.sum(
            weights.at(which=0).rename(strip="other"),
            rows.by_card("card"),
            near,
            on_key_strip.by_card("card").rename(strip="other"),
        )
        p.sum(
            weights.at(which=1),
            p.sum("home place", rows, far).rename(place="slot").by_card("home"),
            on_key_strip.by_card("card"),
        )
        folds = p.sum("which b B", weights, p.sum("slot strip b B", p.sum("source c", s.eq("source"), s.eq("c")), K))
        public = self.public(s)
        bit = F.terms.evaluate(held.far, (F.card,))
        p.note(
            "link_keys",
            held,
            u=(u := Summand([public], [folds.at(which=0)])),
            v=(v := Summand([public], [folds.at(which=1), bit], u.at)),
        )
        yield [u, v]

        coefs = p.field("weights", which=2)
        p.copy(coefs.at(which=0), u.coefs[0]), p.copy(coefs.at(which=1), v.coefs[0])
        inner = F.given(M.source, s.eq("source")), F.given(M.C, s.eq("c"))
        keys = (
            self.spread(on_keys := p.sum("slot strip", coefs, weights, u.eq_card), held)
            * self.by_position(on_key)
            * prod(inner)
            * self.looked(held.k, "k", u, "b", "B")
        )
        own = (
            self.spread(
                on_rows := p.sum("slot strip", s.coefs[0], rows.by_card("card"), on_strip.by_card("card")), held
            )
            * F.given(M.H, on_head)
            * inner[1]
            * (held.picked * inner[0]).sum(M.source)
        )
        terms = [keys, own * self.looked(held.q, "q", s, "a", "A", **by_row)]
        terms.append(held.far * F.given(F.card, on_bit := p.sum("", v.coefs[1], v.eq_card)))
        p.note("link_ends", held, link=self, inner=inner, arrays=(on_keys, on_rows), on_bit=on_bit)
        for a, kind in zip(terms, ("keys", "rows", "bit")):
            p.note("link_term", held, kind=kind)
            F.terms.add(a.sum(a.axes).terms)
        total, seen = p.sum("", on_key), on_key_strip.rename(strip="other")
        near = p.sum("slot strip", near, seen.by_card("card"), total)
        far = p.sum(
            "slot strip",
            p.sum("card slot", far, seen.rename(card="home", slot="place"), total)
            .repeat(strip=self.strips)
            .by_card("card"),
        )
        p.note("link_seen", held, near=near, far=far)
        return self.spread(near, held) + held.far * self.spread(far, held)
