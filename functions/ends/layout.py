# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Requests that share slots (spec/ENDS.md sections 5 and 7)."""

from bisect import bisect_left, bisect_right, insort

import numpy as np

from plan.tensors import Axis, Map, Virtual, flat, sizes


def with_rows(config):
    """Calls know a slot's rows as "positions", and a request's most as "longest"."""
    return {"longest": config["positions"]} | config | {"positions": config.get("rows") or config["positions"]}


def reach(longest):
    return (longest + 15) // 16 * 4


def first_keys(spans, longest):
    """Each span's first span of keys. If a slot is longer than a request, its scores are two triangles that overlap.
    If it is twice as long they lie side by side, and the third quarter sees back across the middle."""
    if spans == 2 * longest and longest % 8 == 0:
        return [0] * longest + [longest - reach(longest)] * (longest // 2) + [longest] * (longest // 2)
    second = spans // 8 * 4
    if spans != longest and (longest % 4 or not longest < spans <= longest + min(second, longest // 2)):
        raise ValueError(f"slots of {spans} spans don't suit requests of {longest}")
    return [0] * longest + [second] * (spans - longest)


def tiles(config):
    """The spans of each tile's queries and keys."""
    firsts = first_keys(config["positions"] // 32, config.get("longest", config["positions"]) // 32)
    return np.array([(span, keys) for span, first in enumerate(firsts) for keys in range(first, span + 1)]).T


class Layout:
    """Make it before any other step. T is (card, slot, span, position in the span).
    Calls read the lists in 'listed'. One has the span from which positions count, and one, if nested, the last that sees a span.
    """

    def __init__(self, F, T, longest=None, nested=False):
        def since(start):
            return F.program.index(self.spans[1:], steps={self.span: 1}, terms=[(start, 1, 0, -1)])

        self.F, self.spans, self.span, self.pos, self.longest, self.nested = (
            F,
            tuple(T[:3]),
            T[2],
            T[3],
            longest or T[2].size,
            nested,
        )
        self.first, *trees = (
            x.reshape(**sizes(self.spans[1:]))
            for x in F.program.layout(T[1].size, first_keys(self.span.size, self.longest), nested)
        )
        self.depth, self.parent, self.last = trees or (since(self.first), None, None)
        F.program.note("layout", self, least=first_keys(self.span.size, self.longest))
        self.listed = {"layout": since(self.depth), "last": self.last} if nested else {"layout": self.first}
        self.maps, self.digits = {}, {
            x: self.spelled(x) for x in (self.first, *trees) if F.plan and F.terms.large.least
        }

    def spelled(self, through):
        """One-hots of each entry's two digits."""
        p, n, made = self.F.program, self.span.size, []
        for digit, step in (Axis("high_span", (n + 7) // 8), 8), (Axis("low_span", min(n, 8)), 1):
            table = p.const(
                [int(x // step % digit.size == d) for x in range(n) for d in range(digit.size)], x=n, **sizes([digit])
            )
            with p.clear_lines():
                made.append(
                    self.F.given((*self.spans, digit), p.sum((*self.spans[1:], digit), table.take("x", through)))
                )
        p.note("span_digits", through, digits=made)
        return made

    def map(self, through, other):
        """1 where a span's entry in the list is 'other'."""
        if not self.digits:
            return Map(self.spans, (other,), array=through)
        if (key := (through, other.size)) not in self.maps:
            own = self.maps[key] = Map(self.spans, (Axis(f"entry{other.size}", other.size),), array=through)
            high, low = self.digits.get(through, self.digits[self.first])
            digits, x = (high.axes[-1], low.axes[-1]), np.arange(other.size)
            if through in self.digits:
                spells = self.F.program.note("spells", self.F.map(own.target, digits, x))
            else:  # The depth counts from the first span.
                on, first = (self.span, *own.target), np.arange(self.span.size)[:, None] - x
                present = self.F.public(on, 1 * (first >= 0))
                spells = self.F.program.note("spells", self.F.map(on, digits, first.clip(0)), present=present) * present
            own.one_hot = Virtual("layout", (spells * high * low).sum(digits), own.axes)
        return self.maps[key].at({self.maps[key].target: other})

    def read(self, a, through):
        span = a.axes[a.axes.index(self.span)]  # It may be as short as a request.
        other = Axis(f"listed_span{span.size}", span.size)
        return (self.map(through, other) * a.at({span: other})).sum(other)

    def by_position(self, a):
        """A tensor on positions, read at each token's position in its own request."""
        return self.read(a, self.depth)

    def starts(self):
        """1 at each request's first span."""
        other = Axis("listed_span", self.span.size)
        same = self.F.map(self.span, other, range(other.size))
        return self.once((self.map(self.first, other) * same).sum(other), self.spans)

    def unseen(self, keys):
        """Of the spans of keys up to a span, 1 at those that aren't part of its text."""
        below = np.tri(keys.size, k=-1, dtype=int)
        if not self.nested:
            return self.read(self.F.public((self.span, keys), below), self.first)
        return self.read(self.F.public((keys, self.span), below), self.last).at({self.span: keys, keys: self.span})

    def foreign(self, triangle):
        """The same on tiles. The triangle maps a tile to (span, span of keys)."""
        tile, span, keys = triangle.axes
        return self.once((triangle * self.unseen(keys)).sum(span, keys), (*self.spans[:2], tile))

    def total(self, a):
        """At each span, the sum of a over the spans that its request takes."""
        other, owner = Axis("other_span", self.span.size), Axis("listed_span", self.span.size)
        named = self.map(self.first, owner)
        same = self.once((named * named.at({self.span: other})).sum(owner), (*self.spans, other))
        return (same * a.at({self.span: other})).sum(other)

    def history(self, a):
        """At a request's first span, the sum of a over the spans that it shares."""
        other = Axis("other_span", self.span.size)
        shared = (
            self.starts()
            * self.F.public((self.span, other), np.tri(other.size, k=-1, dtype=int))
            * (1 - self.unseen(other))
        )
        self.shared = self.once(shared, (*self.spans, other))
        return (self.shared * a.at({self.span: other})).sum(other)

    def shared_rows(self, a, holder):
        """After history(): the rows that the span 'holder' shares, each at its position."""
        other, depth = self.shared.axes[-1], Axis("depth_span", self.span.size)
        rows = (self.map(self.depth, depth) * a).at({self.span: other})
        return (self.shared.at({self.span: holder}) * rows).sum(other).at({depth: self.span})

    def back(self, a, lags, own):
        """In a nested layout, the sum of a over the rows that lie so far back in the text. With own, shared rows don't count."""
        earlier, distance = Axis("earlier_pos", 32), np.arange(32)[:, None] - np.arange(32)
        goes_on = 1 - (self.starts() if own else self.by_position(self.F.map((), self.span, 0)))
        goes_on, a, total = self.once(goes_on, self.spans), a.at({self.pos: earlier}), 0
        for up in range(0, max(lags) + 32, 32):
            total += (self.F.public((self.pos, earlier), 1 * np.isin(up + distance, lags)) * a).sum(earlier)
            a = goes_on * self.read(a, self.parent)
        return total

    def once(self, a, axes):
        """The same public tensor of bits, computed once for the whole batch."""
        if not self.F.plan:
            return a
        given = self.F.given(axes, self.F.terms.evaluate(a, flat(axes)))
        given.origin, given.made_of, given.of_bits = a, tuple(a.terms), True
        return given


def spans_of(request, extra):
    return (len(request["prompt"]) + len(request["reply"]) + extra + 31) // 32 - request.get("shared", 0)


def turns(item):
    return item.get("turns", [item])


def nest(requests, longest, extra):
    """Makes one item {"turns": [...]} of a chat's turns, as far as each goes on from the one before and all fit so many spans."""
    items, latest = [], {}
    for request in map(dict, reversed(requests)):
        chat, tokens, own = request.pop("chat", None), request["prompt"] + request["reply"], spans_of(request, extra)
        later, shared = latest.get(chat), max(
            own - 1 - (extra + 31) // 32, 0
        )  # These spans are full in any text that takes so many.
        follows = chat is not None and later and later[0]["prompt"][: len(tokens)] == tokens
        if follows and own - shared + sum(spans_of(r, extra) for r in later) <= longest:
            later[:1] = request, later[0] | {"shared": shared}
        else:
            latest[chat] = [request]
            items.append({"turns": latest[chat]})
    return items[::-1]


def lines(items):
    """The requests of placed items."""
    for item in items:
        number = item["number"]
        for request in turns(item):
            yield request | {"number": number, "extra": item["extra"]}
            number += spans_of(request, item["extra"])


def layout_bytes(requests, cards, slots, spans):
    """What the verifier is given of placed requests that share no spans."""
    first = np.tile(np.arange(spans, dtype="<u4"), (slots * cards, 1))
    for request in requests:
        slot, span = divmod(request["number"], spans)
        first[slot, span : span + spans_of(request, request["extra"])] = span
    return first.reshape(slots, cards, spans).swapaxes(0, 1).tobytes()


def in_halves(needs, slots, half):
    """First spans in slots of two halves, or None. The right group ends the slot, shortest first, and may begin a little before the middle.
    Whatever begins there ends in the third quarter: it is short, or a long request follows."""
    order = sorted(range(len(needs)), key=lambda i: -needs[i])
    long = [i for i in order if 2 * needs[i] > half]
    threes = max(len(long) - 2 * slots, 0)  # slots with three long requests, the shortest two by two on the right
    kept, most = len(long) - 2 * threes, half + reach(half)
    if threes > slots:
        return None
    groups, others = [], long[:kept][::-1]
    for i in range(threes):
        right = [long[kept + i], long[-1 - i]]
        fits = bisect_right(others, 2 * half - sum(needs[j] for j in right), key=needs.__getitem__)
        groups.append(([others.pop(fits - 1)] if fits else [], right))
    twos = slots - threes
    if len(others) > 2 * twos:
        return None
    lefts, rights = others[::-1][:twos], others[: max(len(others) - twos, 0)]
    groups += [
        (lefts[i : i + 1], rights[len(rights) - twos + i :][:1] if i >= twos - len(rights) else []) for i in range(twos)
    ]
    loads = [[sum(needs[i] for i in group) for group in pair] for pair in groups]

    def rooms(slot):
        left, right = loads[slot]
        return (min(half, 2 * half - right) - left, slot, 0), (min(most, 2 * half - left) - right, slot, 1)

    free = sorted(room for slot in range(slots) for room in rooms(slot))
    if free[0][0] < 0:
        return None
    for i in order[len(long) :]:
        if free[-1][0] < needs[i]:
            return None
        _, slot, side = free[bisect_left(free, (needs[i],))]
        for room in rooms(slot):
            free.pop(bisect_left(free, room))
        groups[slot][side].append(i)
        loads[slot][side] += needs[i]
        for room in rooms(slot):
            insort(free, room)

    starts = [0] * len(needs)
    for slot, (left, right) in enumerate(groups):
        for group, start in (left, 0), (sorted(right, key=needs.__getitem__), 2 * half - loads[slot][1]):
            for i in group:
                starts[i], start = 2 * half * slot + start, start + needs[i]
    return starts


def place(requests, slots, spans, extra, longest=None):
    """Gives each request or item, the longest first, the fullest slot that has room. Returns them with their numbers, or None."""
    needs = [min(sum(spans_of(r, extra) for r in turns(item)), spans) for item in requests]
    if spans == 2 * (longest or spans):
        starts = in_halves(needs, slots, longest)
        return starts and [r | {"number": start, "extra": extra} for r, start in zip(requests, starts)]
    rooms, held, placed = [(spans, slot) for slot in range(slots)], [[] for _ in range(slots)], list(requests)
    for i in sorted(range(len(needs)), key=lambda i: -needs[i]):
        if rooms[-1][0] < needs[i]:
            return None
        room, slot = rooms.pop(bisect_left(rooms, (needs[i], 0)))
        held[slot].append(i)
        insort(rooms, (room - needs[i], slot))

    def total(group):
        return sum(needs[i] for i in group)

    for slot, own in enumerate(held):  # The larger group begins the first triangle, and the smaller ends the second.
        cut = next(k for k in range(len(own) + 1) if total(own[k:]) <= (longest or spans))
        smaller, larger = sorted((own[:cut], own[cut:]), key=total)
        for group, number in (larger, slot * spans), (smaller, (slot + 1) * spans - total(smaller)):
            for i in group:
                placed[i], number = placed[i] | {"number": number, "extra": extra}, number + needs[i]
    return placed


def batch(requests, slots, spans, extra=0, longest=None):
    """Places as many of the first requests as fit, with so many extra rows each for a safeguard's question."""
    count = bisect_left(
        range(len(requests)), True, key=lambda n: not place(requests[: n + 1], slots, spans, extra, longest)
    )
    return place(requests[:count], slots, spans, extra, longest)
