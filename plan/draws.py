# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A tick's draw, and the terms that wait on it (spec/PROTOCOL.md, section 10)."""

import os
from math import log, prod
from types import SimpleNamespace
from typing import Callable, NamedTuple

from plan.equation import Eq, Summand
from plan.program import Array, ceil_div, log2, round_up, sizes_of
from plan.rooms import held_by, is_roomy, masks_of

CHUNK_PRICE = 400  # A chunk of a table counts as so many a's.


def pattern(g, largest):
    """A group's size and its draws, which miss a place no more often than one draw from g does."""
    ways = [
        (2**b, times)
        for times in (1, 3, 5)
        for b in range(1, log2(largest) + 1)
        if times * log(1 - 2**-b) <= log(1 - 1 / g)
    ]
    return max(ways, key=lambda way: way[0] / way[1])


DEALT = 2**30  # entries from which a class's members don't hold the draws' weights whole


def parted(along, g):
    """The axes of a, as the first ones and the fewest last ones that hold whole groups."""
    axes = list(along.items())
    k = max(k for k in range(len(axes) + 1) if not k or prod(n for _, n in axes[k:]) % g == 0)
    return dict(axes[:k]), dict(axes[k:])


def product(p, axes, arrays):
    """A shared array on these axes. Others are summed."""
    arrays = sorted(arrays, key=lambda a: a.size)
    if arrays[6:]:
        return product(p, axes, [product(p, sizes_of(arrays[:6]), arrays[:6]), *arrays[6:]])
    return p.sum(p.field("weights", **axes), *arrays)


def joined(p, arrays, axes, name):
    """The same product, with one axis in place of several. Only its first factor has that one."""
    some = [a for a in arrays if any(axes.get(axis, 1) > 1 for axis in a.axes)]
    others, n = {axis: n for axis, n in sizes_of(some).items() if axis not in axes}, prod(axes.values())
    ready = (
        len(some) == 1
        and some[0].is_run
        and [a for a, k in some[0].axes.items() if k > 1] == [a for a, k in (others | axes).items() if k > 1]
    )
    held = ready and some[0].buffer  # The schedule's arrays have none.
    if held and any(masks_of(k) - masks_of(n) - held_by(held) for k in map(some[0].axes.get, axes)):
        raise ValueError(f"{some[0]} would lose its mask")
    if held:
        p.trusted.update((held, m) for k in map(some[0].axes.get, axes) for m in masks_of(k) - masks_of(n))
    return [
        (some[0] if ready else product(p, others | axes, some)).reshape(**others, **{name: n}),
        *(a for a in arrays if a not in some),
    ]


def recut(p, arrays, old, new):
    """The same product, with its index on the old axes spelled on the new ones."""
    todo = [[(axis, n) for axis, n in axes.items() if n > 1] for axes in (old, new)]
    arrays = [
        p.filled(a) if any(is_roomy(a.axes.get(axis, 1)) and not is_roomy(n) for axis, n in todo[0]) else a
        for a in arrays
    ]  # or masks would be lost
    while todo[0]:
        runs = [todo[0].pop(0)], []
        while excess := prod(n for _, n in runs[0]) - prod(n for _, n in runs[1]):
            runs[excess > 0].append(todo[excess > 0].pop(0))
        axis = runs[0][0][0]
        arrays = joined(p, arrays, dict(runs[0]), axis) if runs[0][1:] else arrays
        arrays = [a.split(axis, **dict(runs[1])) if axis in a.axes else a for a in arrays]
    return arrays


class Use(NamedTuple):
    """The sum over some of a toss's bytes of weights x the table at "offset" = the byte mod g. All are shared."""

    toss: "Toss"
    part: Callable  # takes an array on all bytes to these
    weights: list
    table: Array
    paged: object = None  # If set, only the model's program knows the part (pages.py).


class Toss:
    """The bytes of a tick's draw."""

    def __init__(self, engine, tick, g):
        p, block = engine.p, engine.settings.block
        self.e, self.p, self.tick, self.draws, self.folds = engine, p, tick, [], []
        self.width, self.run = min(engine.settings.group, block), block
        self.g, self.times = g, times = pattern(g, self.width)
        self.axes, self.in_block = dict(again=times, group=tick.numbers // g, side=tick.sides), dict(
            group=block // g, side=tick.sides
        )
        self.packed = self.width <= 64
        self.bytes = engine.toss_bytes(
            round_up(prod(self.axes.values()), max(self.run * p.cards, 128 * self.packed)), self.packed
        )
        self.n = p.note("toss", self).bytes.size
        plain, self.offsets = self.digits(g, g)
        for t in (t for t in tick.tables if t.shape[1] % g):
            p.index(self.last_groups(t, self.offsets), terms=[(self.last_groups(t, plain), 1, t.shape[1] % g, 1)])

    def digits(self, *widths):
        every = self.p.unroll(self.p.new("list", "bytes", i=self.n), self.bytes)
        return [self.p.index("i", terms=[(every, 1, width, 1)]) for width in widths]

    def groups(self, t, array):
        """A table's part of an array on the bytes: on (again, chunk, group, side)."""
        chunks, groups = t.places // t.shape[1], ceil_div(t.shape[1], self.g)
        return array.split("i", **self.axes).substitute(
            "group", t.first // self.g, chunk=(chunks, t.blocks * self.in_block["group"]), group=(groups, 1)
        )

    def last_groups(self, t, array):
        return self.groups(t, array).at(group=t.shape[1] // self.g).split("chunk", **t.chunks)

    def blocks(self, array):
        return array.split("i", block=self.n // prod(self.in_block.values()), **self.in_block)

    def draw(self, tables):
        """Returns the shape of their copy, and a Draw for each."""
        draws, total, t = [], 0, tables[0]
        for table in tables:
            draws.append(Draw(self, table, total))
            total += draws[-1].places.size
        self.draws += draws
        chunks, along = 1 if t.words else draws[0].axes["chunk"], self.e.settings.copy_along

        def cost(J1):
            A = total // J1
            if 0 < self.e.copy_runs * along < 2 * total:
                return abs(log(A / along)) + (A % 64 > 0)
            return J1 * (CHUNK_PRICE + -A % self.run) + A * (total > 2**15)

        J1 = (
            t.shape[0]
            if t.keeps_chunks
            else min((k for k in range(1, chunks + 1) if chunks % k == t.grain % (chunks // k) == 0), key=cost)
        )
        return (J1, total // J1, 1), draws

    # The copies' weights on u

    def minus_u(self, draws, coin, factors):
        """Takes -coin[side] x weights on the copy's axes x u at the drawn places."""
        self.folds.append((draws, coin, factors))
        if sum(len(draws) for draws, _, _ in self.folds) < len(self.tick.tables):
            return
        p, e, blocks, n = self.p, self.e, self.tick.numbers // self.run, min(self.g, self.e.u_run)
        offsets, *weights = (
            a.split("i", **self.axes).split("group", block=blocks, group=self.in_block["group"])
            for a in (self.offsets, self.on_copies())
        )
        if n == self.g:
            offsets, *weights = (a.share("group", p.cards) for a in (offsets, *weights))
        else:  # A group lies on several cards.
            k, cards = self.g // n, range(p.cards)
            offsets, *weights = (
                a.take("group", p.const([c // k for c in cards], "list", card=p.cards).by_card("card"))
                for a in (offsets, *weights)
            )
            offsets, part = (p.index(offsets.axes, terms=[(offsets, *cut, 1)]) for cut in ((1, n), (n, 0)))
            weights.append(
                p.const([c % k == i for c in cards for i in range(k)], card=p.cards, part=k)
                .by_card("card")
                .take("part", part)
            )
        u = e.hidden(self.tick.u, lambda s: e.on_draws.add(lambda: self.uses_of_u(s)))
        p.sum(u.split("place", block=blocks, group=e.u_run // n, offset=n).take("offset", offsets), *weights, add=True)

    def on_copies(self):
        out = self.p.zero(self.p.field("weights", i=self.n))
        for draws, coin, factors in self.folds:
            factors = [
                self.p.eq(a.r, **a.axes) if isinstance(a, Eq) else a for a in factors
            ]  # so that none is held till the end
            on_place, *numbers = joined(
                self.p, factors, {axis: n for a in factors for axis, n in a.axes.items()}, "place"
            )
            for d in draws:
                self.p.sum(d.part(out), coin, *numbers, d.own(on_place).reshape(**d.axes), scale=-1)
        return out

    def uses_of_u(self, s):
        p, g, point, on_copies = self.p, self.g, self.e.at_u(self.tick, s), self.on_copies()
        low = p.sum("i", s.coefs[1], point.low).reshape(group=self.run // g, offset=g)
        high = p.zero(p.field("weights", **self.blocks(on_copies).at(group=0).axes))
        p.copy(high.split("block", again=self.times, block=point.high.axes["block"]), point.high)
        main, short = Use(self, self.blocks, [self.blocks(on_copies), high], low), {}
        for t, A in ((t, t.shape[1]) for t in self.tick.tables if t.shape[1] % g):
            last = low.at(group=A % self.run // g)
            wrapped = p.sum("offset", last.take("offset", p.const([d % (A % g) for d in range(g)], "list", offset=g)))
            weights = [point.of(t).at(block=t.blocks - 1), self.last_groups(t, on_copies)]
            short[t] = Use(
                self, lambda array, t=t: self.last_groups(t, array), weights, p.sum(wrapped, last, scale=-1, add=True)
            )
        p.note("uses_of_u", self, main=main, short=short)
        return [main, *short.values()]


class Draw:
    """A table's drawn .places, for the card's side. They are those of its copy from .first on."""

    def __init__(self, toss, t, first, name="drawn"):
        p, (_, A, J2) = toss.p, t.shape
        self.toss, self.table, self.first = toss, t, first
        self.axes = dict(chunk=t.places // A, again=toss.times, group=ceil_div(A, toss.g))
        offsets = toss.e.at_side(self.part(toss.offsets).split("chunk", **t.chunks))
        self.places = p.new("list", name, offsets.per_card, place=offsets.size)
        p.index(
            self.places.reshape(**self.axes).split("chunk", **t.chunks),
            steps=dict(j1=A * J2, group=toss.g * J2, j2=1),
            terms=[(offsets, 1, 0, J2)],
        )

    def part(self, array):
        return self.toss.groups(self.table, array)

    def own(self, on_place):
        return on_place.slice("place", self.first, self.places.size)

    def use(self, arrays, copy, chunk, along):
        """The sum of a product over the cards and the drawn places. Its axes spell the copy's place, and the source's chunk and a."""
        p, lower = self.toss.p, parted(along, self.toss.g)[1].keys()
        # The table may need only one of j1 and j2.
        tied = p.prime and 1 not in self.table.shape and any(lower & a.axes and chunk.keys() & a.axes for a in arrays)
        arrays = [across(p, a.rename(**{axis: f"its {axis}" for axis in a.axes}), self.toss.tick.sides) for a in arrays]
        weights, table, groups = self.parted(p, arrays, *(axes := (copy, chunk, along, 0, tied)))
        return p.note(
            "use",
            Use(self.toss, lambda array: self.cut(self.part(array), groups), weights, table),
            draw=self,
            arrays=arrays,
            axes=axes,
        )

    def parted(self, p, arrays, copy, chunk, along, sides=0, tied=False):
        g, A, sides = self.toss.g, self.table.shape[1], sides or self.toss.tick.sides
        copy, chunk, along = ({f"its {axis}": n for axis, n in axes.items()} for axes in (copy, chunk, along))
        first = [a for a in arrays if "card" in a.axes or a.size == 1]
        first += [p.const(p.cards // sides)] * (sides > 1 and "card" not in sizes_of(first))
        arrays = [
            product(p, {axis: n for axis, n in sizes_of(first).items() if axis != "card"}, first),
            *(a for a in arrays if a not in first),
        ]
        upper, lower = parted(along, g)
        groups = upper | {"group": ceil_div(prod(lower.values()), g)}
        apart = tied or self.toss.e.settings.chunks_apart
        arrays = recut(
            p,
            arrays,
            copy,
            (chunk if apart else {"chunk": self.axes["chunk"]}) | {"again": self.axes["again"]} | groups,
        )
        table, *weights = joined(
            p, arrays if apart else recut(p, arrays, chunk, {"chunk": self.axes["chunk"]}), lower, "a"
        )
        groups = (
            SimpleNamespace(chunk=chunk if apart else {"chunk": self.axes["chunk"]}, group=groups) if apart else groups
        )
        if A % g:
            table = table.take(
                "a",
                p.const([a + d % min(g, A - a) for a in range(0, A, g) for d in range(g)], "list", a=round_up(A, g)),
            )
        weights.sort(key=lambda a: -a.size)
        if weights[5:]:
            weights[4:] = [product(p, sizes_of(weights[4:]), weights[4:])]
        return weights, table.split("a", group=table.axes["a"] // g, offset=g), groups

    def cut(self, array, groups):
        return (
            array.split("chunk", **groups.chunk).split("group", **groups.group)
            if isinstance(groups, SimpleNamespace)
            else array.split("group", **groups)
        )


def across(p, a, sides):
    """An array that depends on the card, as a shared one with the further axes side and card."""
    if a.buffer.each:
        a = p.copy(p.field("weights", card=p.cards, **a.axes).by_card("card"), a)
    if a.card:
        return a.but(axes={"card": p.cards} | a.axes, strides={"card": a.card} | a.strides, card=0).split(
            "card", side=sides, card=p.cards // sides
        )
    return a


class Waiting:
    """An equation's terms that have no secret but draws."""

    def __init__(self, equation):
        self.e, self.p, self.steps = equation, equation.p, []

    def add(self, step):
        """The step returns Uses. It is taken at the closing, where many small lines run side by side."""
        self.steps.append(step)

    def close(self, tosses):
        with self.p.tag("draws"), self.e.aligned():
            steps, self.steps = self.steps, None
            if uses := [use for step in steps for use in step()]:
                digits = {toss: toss.digits(toss.width)[0] for toss in tosses}
                self.over_bytes(digits, *self.over_digits(digits, uses, tosses[0].width))

    def over_digits(self, digits, uses, width):
        p, laid, count = self.p, [], 0
        for use in sorted(uses, key=lambda use: -log2(use.table.at(offset=0).size)):  # So its rows are a subcube.
            tied = use.table.at(offset=0)
            laid.append(
                (use, lambda a, first=count, tied=tied: a.slice("row", first, int(tied.size)).split("row", **tied.axes))
            )
            count += 2 ** log2(tied.size)
        count = self.e.largest(count)
        if p.nothing and count * width >= int(os.environ.get("DEALT", DEALT) if p.toy else DEALT):
            return self.dealt(digits, laid, count, width)
        T, H = (
            p.zero(p.field(name, each, row=count, digit=width))
            for name, each in (("weights", False), ("by digit", True))
        )
        self.lay_tables(T, laid, width)
        for use, rows in laid:
            arrays = [rows(H).take("digit", use.part(digits[use.toss])), *use.weights]
            lost = {axis for a in arrays for axis, n in a.axes.items() if is_roomy(n)}  # Shares have no mask.
            if axis := next(
                (a for a, n in arrays[0].picks.axes.items() if n % p.cards == 0 and not is_roomy(n) and a not in lost),
                None,
            ):
                p.sum(*(a.share(axis, p.cards) if axis in a.axes else a for a in arrays), add=True)
            else:
                p.sum(*arrays, p.const([1] + [0] * (p.cards - 1), card=p.cards).by_card("card"), add=True)
        return self.summed(T, p.sum("row digit", H, each=False), laid)

    def lay_tables(self, T, laid, width):
        for use, rows in laid:
            out = rows(T).split("digit", high=width // use.toss.g, offset=use.toss.g)
            self.p.sum(out, use.table, *use.paged.switch, add=True) if use.paged else self.p.copy(out, use.table)

    def summed(self, T, total, laid):
        self.e.sumcheck([s := self.p.note("over_digits", Summand([T], [total]), laid=laid)])
        self.line = self.p.lines[-1]
        on_rows = self.p.sum("row", s.coefs[0], s.eq("row"))
        return [use._replace(weights=[*use.weights, rows(on_rows)]) for use, rows in laid], s

    def dealt(self, digits, laid, count, width):
        """The model's program gives each card a share of the rows, whose highest bits are the last rounds anyway (rooms.deal_rows)."""
        p, share = self.p, 2 ** log2(count) // self.p.cards
        assert all(use.table.at(offset=0).size <= share for use, _ in laid), "a use has rows on two cards"
        T, H = p.zero(p.field("weights", row=count, digit=width)), p.field("by digit", True, row=count, digit=width)
        cards = [p.const([int(i == k) for i in range(p.cards)], card=p.cards).by_card("card") for k in range(p.cards)]
        self.lay_tables(T, laid, width)
        with p.only("model"):
            p.zero(H)
            for use, rows in laid:
                p.sum(rows(H).take("digit", use.part(digits[use.toss])), *use.weights, cards[0], add=True)
        with p.only("class"):
            total = p.zero(p.field("t", row=count, digit=width))
        found = self.summed(T, total, laid)
        assert self.line.op == "sumcheck" and self.line.fields["rounds"] == log2(count) + log2(width)
        p.dealt_rows = self.line, T.buffer, H.buffer, total.buffer, share, width, cards
        return found

    def over_bytes(self, digits, uses, first):
        def own(a):
            """With other bits for the card, a compiler would lose the weights' factors."""
            return a.split("i", i=a.size // p.cards, card=p.cards).by_card("card")

        p = self.p
        totals = {toss: p.zero(p.field("weights", i=toss.n)) for toss in digits}
        weights = {toss: [[total]] for toss, total in totals.items()}
        hidden, paged = {}, [use for use in uses if use.paged]
        for toss, part, factors, *_ in paged:
            hidden[toss] = hidden.get(toss) or p.zero(p.field("hidden", i=toss.n))
            with p.only("model"):
                p.sum(part(hidden[toss]), *factors, add=True)
        for toss, part, factors, *_ in (use for use in uses if not use.paged):
            if part == toss.blocks:  # The weights of the copies and of u have short forms, but their product hasn't.
                weights[toss].append(
                    [a.reshape(i=toss.n) for a in (factors[0], product(p, factors[0].axes, factors[1:]))]
                )
            else:
                p.sum(part(totals[toss]), *factors, add=True)
        summands = []
        for toss, every in digits.items():
            at_y = first.eq("digit").take("digit", own(every))
            at_y = p.copy(at_y.axes, at_y)
            summands.append([Summand([*map(own, factors)], [at_y]) for factors in weights[toss]])
            if toss in hidden:
                hidden[toss] = Summand([], [at_y, own(hidden[toss])], summands[-1][0].at)
                summands[-1].append(hidden[toss])
        p.note("over_bytes", first, summands=dict(zip(digits, summands)))
        self.e.sumcheck(sum(summands, []))

        r, cards = summands[0][0].r, log2(p.cards)
        with p.clear_lines():
            point = p.field("point", round=r.size)
            for to, start, n in [(0, r.size - cards, cards)] * bool(cards) + [(cards, 0, r.size - cards)]:
                p.copy(point.slice("round", to, n), r.slice("round", start, n))
            values = p.at_point([toss.bytes for toss in digits], point, first.r.slice("round", 0, log2(toss.width)))
        p.note("cleared", first, values=values)
        for i, s in ((i, s) for i, own_summands in enumerate(summands) for s in own_summands):
            self.e.constant(s.coefs[0], values.at(segment=i))
        if paged:
            self.e.draws_by_address(paged, hidden, point)
