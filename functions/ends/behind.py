# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Texts behind a committed prompt: in the later half of the slots (spec/ENDS.md section 10), or in a judge's batch (section 11)."""

from plan.function import axes
from plan.tensors import sizes


def committed(guard, token):
    ends, prompt = guard.ends, guard.numbers(token, 3 * len(guard.pools) + guard.length)
    if not (ends.spread or ends.length == ends.rows and ends.tell_clients.__qualname__ == "Ends.tell_clients"):
        raise ValueError("this function can't be a judge or run a classifier in its batch")
    if ends.start:
        guard.F.rule(prompt.at({token: 0}) - ends.start["start"])
    return prompt


def ahead(guard, length, tokens):
    """Adds a judge's prompt to the zeros with which each request begins. Returns what was added."""
    F, p, ends, token = guard.F, guard.F.program, guard.ends, axes(prompt_token=length)
    assert not ends.nested, "a judge has no chats"
    own, laid, skip = p.new("list", "prompt", i=length), p.zero(p.new("list", "ahead", i=ends.length)), bool(ends.start)
    for step in "fetch", "await":
        p.call(step, {"file": "safeguard/prompt"}, writes={"out": own})
    p.copy(*(x.slice("i", skip, length - skip) for x in (laid, own)))
    laid = laid.share("i", p.cards) if ends.spread else laid
    laid = (
        laid.reshape(depth=ends.spans, **sizes(ends.T[3:])).take("depth", ends.layout.depth)
        if ends.layout
        else laid.reshape(**sizes(ends.position))
    )
    p.copy(tokens, p.index(tuple(tokens.axes), terms=[(x, 1, 0, 1) for x in (tokens, laid)]))
    added = (
        ends.rows_from(token, 0)[0] * F.public(token, [1 - skip, *[1] * (length - 1)]) * committed(guard, token)
    ).sum(token)
    return ends.layout.by_position(added) if ends.layout else added


class Behind:
    def __init__(self, guard, length):
        F, ends = self.F, self.ends = guard.F, guard.ends
        if ends.layout or ends.slot.size % 2:
            raise ValueError("a classifier needs whole slots, in pairs, so an even number of them in every room")
        self.guard, self.first, token = guard, ends.slot.size // 2, axes(prompt_token=length)
        self.half = axes(half_slot=self.first)
        self.own, self.second = (F.map(self.half, ends.slot, range(i, i + self.first)) for i in (0, self.first))
        prompt = committed(guard, token)
        for a, ahead in (ends.fed, (ends.rows_from(token, 0)[0] * prompt).sum(token)), (guard.closing, 0):
            F.rule((self.second * a - self.own * guard.back(a, [length])).sum(ends.slot) - ahead)
        last, rows = ends.rows_from(token, ends.length - length)
        F.rule((self.own * last * guard.closing).sum(ends.slot, rows))

    def cleared(self):
        return (self.own * (self.second * self.guard.total(self.guard.all_clear)).sum(self.ends.slot)).sum(self.half)

    def told(self, verdict):
        return self.F.public(self.ends.slot, [1] * self.first + [0] * self.first) * verdict

    def quiet(self, pick, noise):
        """No client checks these rows."""
        for a in noise if isinstance(noise, tuple) else [noise]:
            self.F.rule((pick * self.guard.closing).sum(self.ends.slot) * a)
