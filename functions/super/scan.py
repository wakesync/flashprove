# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The scan's sums as a tensor, and the way that claims on its value go on. See FUNCTION.md.

    sums[i, head, channel] = total over j and two windows of window[i, j] weight[j] (c[i] . b[j]) x[j, head, channel]
    value = sums + skip x

Each step below only moves brackets in this sum. It names a partial sum under the claims' own weights, whose values
the prover gets from a recurrence. So no array has an entry for every pair of tokens, and a tick never reads the sums.
"""

from copy import copy

import numpy as np

from functions.super.format import MOST_SCANNED
from plan.cuts import weights_of
from plan.rooms import is_roomy
from plan.tensors import Axis, Ones, Tensor, Term, Virtual, flat, union


def parted(claim, these, also=()):
    """A claim's weights as two tensors. Only the first has these axes. It may also have some others, and the second has the numbers."""
    (leaf, variables), weights = claim.factors[0], weights_of(claim)
    assert variables == leaf.axes and not any(other.reads for other, _ in claim.factors[1:])
    assert all(has.isdisjoint(flat(these)) or has.issubset(flat((these, also))) for has, _ in weights), (weights, these)
    for first in True, False:
        own = [(has, factors) for has, factors in weights if has.isdisjoint(flat(these)) != first]
        axes = tuple(a for a in leaf.axes if any(a in has for has, _ in own))
        yield Tensor(axes, [Term(1 if first else claim.coef, sum((factors for _, factors in own), ())).refreshed(axes)])


def total(a):
    return a.sum(a.axes).terms


class Scan:
    """The first window runs from the first edge to the token itself, and the second from the second edge up to the first.
    An edge is a position, given as a one-hot on the spans (high, or upper times high) and one within a span (low)."""

    def __init__(self, m, x, bc, weights, skip, marks, steps, skips):
        self.m, self.F, self.x, self.bc, self.weights, self.skip, self.skips, self.notes = (
            copy(m),  # Its axes may change after the block.
            m.F,
            x,
            bc,
            weights,
            skip,
            skips,
            {"steps": steps},
        )
        self.edges = {name: hot.where[1] for name, hot in marks.items()}
        b, c = (bc.at({m.side: i}) for i in range(2))

        def less(a, b, by=1):
            return m.F.public((a, b), np.triu(np.ones((a.size, b.size), int), by))

        def equal(a, b):
            return m.F.public((a, b), np.eye(a.size, b.size, dtype=int))

        (self.before, self.counted), (self.past, _) = (
            m.in_order(less(m.keyspan, m.span) + equal(m.keyspan, m.span) * less(m.key, m.pos, by), rows)
            for by, rows in ((1, "counted"), (0, "laid"))
        )
        # Whether a key lies ahead of an edge goes by the first digit in which they differ.
        digits = m.edge_digits().values()
        self.digits = flat(digit[2] for digit in digits)
        self.ahead, self.chunks_ahead, same = 0, 0, 1
        for hot, (_, _, axes, own) in zip(marks.values(), digits):
            under, at = (m.F.public((axes, m.mark), 1 * how.outer(own, np.arange(32))) for how in (np.less, np.equal))
            self.ahead += same * (hot * under).sum(m.mark)
            same *= (hot * at).sum(m.mark)
            if hot is marks.get("top"):  # It doesn't read the keys' spans.
                self.ahead, self.chunks_ahead = 0, self.ahead
        ahead = self.ahead
        if "upper" in marks:
            ahead = (
                self.tie(m.F.map(m.keyspan, m.span_digits, range(m.keyspan.size)), (m.keyspan,), m.span_digits) * ahead
            ).sum(m.span_digits)
        self.first, self.signs = m.F.public(m.window, [1, 0]), m.F.public((m.window, m.edge), [[-1, 0], [1, -1]])
        self.windows = self.first * self.past + (self.signs * (ahead + self.chunks_ahead)).sum(m.edge)
        self.pairs = Virtual("pairs", (self.windows * m.earlier(weights)).sum(m.window), flat((m.T, m.heads, m.keys)))
        matches = Virtual("matches", (c * m.earlier(b)).sum(m.states), flat((m.T, m.group, m.keys)))
        self.sums = Virtual("scan/sums", (self.pairs * matches * m.earlier(x)).sum(m.keys), x.axes)
        m.F.known(self.sums, MOST_SCANNED << m.finer)  # by the total of its weights
        self.value = Virtual("scan/value", self.sums + skip * x, x.axes)
        self.value.jointly, self.value.opens = self.by_states, (self.sums, matches)

    def evaluated(self, a, axes):
        return self.F.evaluated(a, flat(axes))

    def tie(self, a, left, right, plus=0):
        """a is 1 where the number on the left axes is that on the right ones, plus so much."""
        return self.F.program.note("unit", a, left=left, right=right, plus=plus)

    def given(self, a, axes):
        given = self.F.given(axes, self.evaluated(a, axes))
        given.made_of = tuple(a.terms)
        return self.F.program.note("given", given)

    def kept(self, name, a, axes):
        return Virtual("scan/" + name, a, axes, self.evaluated(a, axes))

    def by_call(self, name, definition, axes, reads, onward=None):
        a = Virtual("scan/" + name, definition, flat(axes), self.F.buffer("scan/" + name, "field", axes))
        with self.F.tag("scan"):
            self.F.program.call("super_" + name, self.m.far, self.F.arrays(reads), {"out": a.array})
        a.onward = onward
        return a

    def by_states(self, claims):
        """The claims' weights are a sum of parts, each (any on the tokens' heads) x (any on cards and channels).
        Folding the channels and heads of each group leaves it one vector of states."""
        m, F, half = self.m, self.F, self.m.channels[0]
        tokens = union(m.T[1:], flat(m.position))
        claims = [tuple(parted(claim, tokens, also=(F.card, m.heads, half))) for claim in claims]
        starts = np.cumsum([0] + [half.size if half in heads.axes else 1 for heads, _ in claims])
        self.part = part = Axis(f"part{starts[-1]}", int(starts[-1]))
        self.parts, self.on_heads, on_channels = {}, 0, 0
        for i, (heads, channels) in enumerate(claims):
            halves = (half,) * (half in heads.axes)  # A drawn place may be half a head.
            axes = F.card, halves, m.word_axes(m.group if set(heads.axes) <= {*m.T, m.group} else m.heads)[1:]
            which = self.tie(
                F.public((halves, part), np.eye(part.size, dtype=int)[starts[i] : starts[i + 1]]),
                (part,),
                halves,
                starts[i],
            )
            self.parts[f"part{i}"] = self.given(heads, axes)
            self.on_heads += (which * self.parts[f"part{i}"]).sum(halves)
            on_channels += which * channels
        on_channels = self.given(on_channels, flat((F.card, part, [a for a in m.heads if a not in tokens], m.channels)))
        x = self.by_call(
            "channels",
            (on_channels * self.x).sum(m.channels),
            (F.card, part, m.word_axes(m.heads)[1:]),
            {"x": self.x, "weights": on_channels},
        )
        skipped = self.by_call("skipped", self.on_heads * self.skip, x.axes, self.parts | {"skips": self.skips})

        b, c = (self.bc.at({m.side: i}) for i in range(2))
        states = (self.on_heads * (self.pairs * m.earlier(x) * m.earlier(b))).sum(part, m.keys, m.heads[1:])
        states = self.by_call(
            "states",
            states,
            (m.T, m.group, m.states),
            self.notes | self.parts | {"x": x, "bc": self.bc},
            lambda claim: self.by_keys(claim, x, b),
        )
        return total(states * Virtual("scan/c", c, states.axes, self.bc.array.at(side=1))) + total(x * skipped)

    def reach(self, on_heads):
        """For each key, the total weight of the tokens whose windows reach it."""
        m = self.m
        return (on_heads * self.windows).as_written().sum(m.position).at({m.keys: m.position})

    def by_keys(self, claim, x, b):
        m, axes = self.m, self.m.word_axes(self.m.group)
        on_states, on_groups = parted(claim, m.states)
        groups = self.given(on_groups, axes)
        keys = (self.reach(self.on_heads * groups) * self.weights).sum(m.window)
        keys = self.by_call(
            "keys",
            keys,
            x.axes,
            self.notes | self.parts | {"groups": groups},
            lambda claim: self.by_windows(claim, groups),
        )
        return total(keys * x * self.kept("b", (on_states * b).sum(m.states), axes))

    def by_windows(self, claim, groups):
        axes = self.m.word_axes(self.m.heads)
        on_parts, others = parted(claim, self.part)
        heads = self.given((on_parts * self.on_heads).sum(self.part), axes)
        reach = self.by_call(
            "reach",
            self.reach(heads * groups),
            self.weights.axes,
            self.notes | {"part0": heads, "groups": groups},
            lambda claim: self.by_queries(claim, heads * groups),
        )
        return total(others * reach * self.weights)

    def by_queries(self, claim, on_heads):
        m = self.m
        on_keys, others = parted(claim, (m.window, m.position))
        if m.group in m.position and is_roomy(m.group.size):  # The reach has its mask.
            on_keys *= Ones(m.group)
        by_digits = self.digits != m.keys and self.by_digits(on_keys)
        on_keys = (on_keys * self.tie(self.F.public(m.span, [1] * m.span.size), (), ())).at({m.position: m.keys})
        seen, past, before = (
            (on_keys * a).sum(m.window, m.keys)
            for a in (self.windows, self.first * self.past, self.signs * self.before)
        )
        if by_digits:
            seen = past + (by_digits * self.signs * self.ahead).sum(m.window, m.edge, self.digits)
        if self.chunks_ahead:
            seen += (on_keys * self.signs * self.chunks_ahead).sum(m.window, m.edge, m.keys)
        totals = {"past": self.evaluated(past, m.position), "before": self.evaluated(before, (m.edge, self.counted))}
        return total(
            others * on_heads * self.by_call("seen", seen.as_written(), m.word_axes(m.heads), self.edges | totals)
        )

    def by_digits(self, on_keys):
        """The same weights on the keys' digits. That on the spans is eq at a point, and so a product of one for each digit."""
        m, [term] = self.m, on_keys.terms
        [(spans, _)] = [factor for factor in term.factors if m.span in factor[1]]
        (point, start), (upper, high) = spans.rounds, m.span_digits
        others = Tensor(
            tuple(a for a in on_keys.axes if a != m.span),
            [Term(term.coef, tuple(f for f in term.factors if f[0] is not spans))],
        )
        digits = self.F.given(high, point.eq(start, i=high.size)), self.F.given(
            upper, point.eq(start + 5, i=upper.size)
        )
        exists = None
        if m.span.size % high.size:  # The digits spell more spans than there are.
            others *= (exists := self.F.public(m.span_digits, 1 * (np.arange(upper.size * high.size) < m.span.size)))
        self.F.program.note("digits", spans, digits=digits, exists=exists)
        return others.at({m.pos: m.key, m.position[:-2]: m.keys[:-2]}) * digits[0] * digits[1]
