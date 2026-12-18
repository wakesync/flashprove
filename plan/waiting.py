# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Public arrays that only the prover has, and the operands that are linear in them (spec/PROTOCOL.md, sections 3 and 9)."""

from collections import defaultdict
from itertools import accumulate, count

TRACK = 3


class Waiting:
    def __init__(self, program):
        self.p, self.serial = program, count()
        self.sources = {}  # buffer -> a step that takes weights on it
        self.flows = {}  # buffer -> the sums and copies that write it from a source, however indirectly
        self.known = {}  # such a buffer -> the verifier's, which has what it would hold if the sources were 0
        self.valued = {}  # a buffer -> a step that gives its value at a summand's point
        self.written, self.aside = set(), False

    def source(self, array, take):
        """The last line wrote this array."""
        self.p.lines[-1].can = "p"
        self.sources[array.buffer], self.flows[array.buffer] = take, []
        return array

    def holds(self, array):
        return array.buffer in self.flows

    def constant_part(self, array):
        return array.buffer in self.known and array.but(buffer=self.known[array.buffer]) if self.holds(array) else array

    def record(self, out, inputs, scale=1):
        """Sees each sum and copy before it is written. Returns its output, which for hidden weights (clear.py) is the prover's."""
        p, held = self.p, [a for a in inputs if self.holds(a)]
        if out.buffer in p.twins:
            twin, *twins = (a.but(buffer=p.twins.get(a.buffer, a.buffer)) for a in (out, *inputs))
            if held and all(parts := [*map(self.constant_part, inputs)]):
                del p.twins[out.buffer]
                p.sum(out, *parts, scale=scale, add=True)
                p.twins[out.buffer] = twin.buffer
            self.record(twin, twins, scale)
            return twin if held else out
        if not (held or self.holds(out)):
            self.written.add(out.buffer)
            return out
        buffer, parts = out.buffer, [*map(self.constant_part, inputs)]
        if buffer not in p.twins.values():
            if buffer in self.written and not self.holds(out):
                self.known[buffer] = p.copy("i", p.field("all", i=buffer.n).but(buffer=buffer)).buffer
            if all(parts):
                self.known[buffer] = self.known.get(buffer) or p.zero(p.field("known", buffer.each, i=buffer.n)).buffer
                p.sum(out.but(buffer=self.known[buffer]), *parts, scale=scale, add=True)
        if held:
            self.flows.setdefault(buffer, []).append(
                (next(self.serial), out, held, [a for a in inputs if a not in held], scale)
            )
        return out

    def take(self, terms):
        """Moves terms (array, public factors) to the sources, but for their constant parts."""

        def visit(buffer):
            if buffer not in seen:
                seen.add(buffer)
                for flow in self.flows[buffer]:
                    flows.append(flow)
                    visit(flow[2][0].buffer)

        def add(view, inputs, scale=1):
            whole = view.buffer not in weights and view.is_run and view.size == view.buffer.n
            if view.buffer not in weights:
                new = p.field("weights", view.buffer.each, i=view.buffer.n)
                weights[view.buffer] = new if whole else p.zero(new)
            p.sum(view.but(buffer=weights[view.buffer].buffer), *inputs, scale=scale, add=not whole)

        if not terms:
            return
        p, seen, flows, weights = self.p, set(), [], {}
        self.aside = True
        with p.tag("advice"), p.aside(TRACK):
            for array, factors in terms:
                visit(array.buffer)
                add(array, factors)
            depth, levels = defaultdict(int), defaultdict(list)  # The lines of a level run side by side.
            for _, out, (held, *more), others, scale in sorted(flows, key=lambda flow: -flow[0]):
                assert (
                    not more and not any(map(self.holds, others)) and held.buffer is not out.buffer
                ), f"{out} isn't linear in the advice"
                depth[held.buffer] = max(depth[held.buffer], depth[out.buffer] + 1)
                levels[depth[out.buffer]].append((held, out, others, scale))
            for level in sorted(levels):
                for step in self.exchanged(
                    [
                        (held, [out.but(buffer=weights[out.buffer].buffer), *others], scale)
                        for held, out, others, scale in levels[level]
                    ]
                ):
                    add(*step)
            for buffer in (buffer for buffer in weights if buffer in self.sources):
                self.sources[buffer](weights[buffer])

    def exchanged(self, steps):
        """Sums into the cards' runs of blocks (places.py) share one exchange between the cards."""
        p, picked = self.p, {k: out for k, (out, *_) in enumerate(steps) if out.card and [*out.axes] == ["block", "i"]}
        if picked:
            [run], starts = {out.axes["i"] for out in picked.values()}, [
                0,
                *accumulate(out.axes["block"] for out in picked.values()),
            ]
            own = p.field("weights", True, block=starts[-1], i=run)
            for (k, out), start in zip(picked.items(), starts):
                p.sum(own.slice("block", start, out.axes["block"]), *steps[k][1], scale=steps[k][2])
            p.copy((every := p.field("weights", holder=p.cards, **own.axes)).by_card("holder"), own)
            for (k, out), start in zip(picked.items(), starts):
                axes = dict(block=out.axes["block"], holder=p.cards, i=run)
                steps[k] = (
                    out.but(axes=axes, strides={a: out.strides.get(a, out.card) for a in axes}, card=0),
                    [every.slice("block", start, axes["block"])],
                    1,
                )
        return steps

    def join(self):
        """Before the sources' weights are read."""
        if self.aside:
            self.p.join(TRACK)
        self.aside = False

    def mask(self, summands):
        """Before a sum-check. The caller's coefs keep their numbers."""
        for s in summands:
            s.waits = [a for a, secret, _ in s.operands if not secret and self.holds(a)]
            s.operands = [x for x in s.operands if x[0] not in s.waits] + [(a, True, 1) for a in s.waits]

    def follow(self, equation, summands):
        p, terms = self.p, []
        for s in summands:
            hidden = [(s.secret[1], s.coefs[1])] if hasattr(s, "known") and self.holds(s.secret[1]) else []
            for array, coef in hidden + [(array, s.coefs.pop()) for array in reversed(s.waits)]:
                if value := self.valued.get(array.buffer):
                    equation.constant(coef, value(s))
                    continue
                if known := self.constant_part(array):
                    equation.constant(coef, p.value_at(known, s.at, s.r))
                terms.append(
                    (
                        array,
                        [
                            coef,
                            *([s.eq_card] if array.per_card else []),
                            *(s.eq(axis) for axis, n in array.axes.items() if n > 1),
                        ],
                    )
                )
        self.take(terms)
