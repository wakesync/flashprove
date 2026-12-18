# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Counts the clamps that act on a row (spec/ENDS.md section 6). A table's list 'limits' makes tensors that are 0 where none acts, and else positive."""

from plan.tensors import Virtual, size, tensor

BITS, PACKED = 116, 47


def halving(t, planes, usual, held, F, T):
    """For an excess over so many held bits, whose planes all have the usual value if it is 0. It counts once the clamp halves a number.
    The planes that differ are counted with a sign. Some entries' counts are digits of one number, which is squared."""
    base, digits = len(planes := planes[held - 1 :]) + 1, []
    for axis in reversed([axis for axis in t.place + t.slots if axis not in T]):
        digits += [axis] * (base ** int(size((*digits, axis))) < 2**PACKED)
    a = (F.public(digits, [base**i for i in range(int(size(digits)))]) * sum(plane - usual for plane in planes)).sum(
        digits
    )
    a = Virtual(f"{t}/halved", a, a.axes, F.plan and F.terms.evaluate(a, a.axes))
    return a * a


def too_coarse(*_):
    raise ValueError("a clamp whose excess has a sign must hold three bits or more")


class Limits:
    """Each tick adds those of its tables to a hashed word."""

    def __init__(self, guard):
        self.guard, self.word, self.words, self.terms = guard, None, 0, 0
        self.taken, guard.F.limits = {}, self  # by table, the word that takes its marks
        self.before, guard.F.before_tick = guard.F.before_tick, self.before_tick

    def before_tick(self, tables):
        more, laid = self.before(tables)
        if (old := self.word) in tables or any(map(self.counts, (*tables, *more))):
            return [*more, *[old] * bool(old)], [*laid, self.add((*tables, *more))]
        return more, laid

    def counts(self, t):
        return t.limits and set(self.guard.T) <= set(t.axes)

    def marks(self, t):
        """By row. A table's rows may belong to other cards."""
        F, total = self.guard.F, tensor(0)
        rows = *self.guard.T, *(home := getattr(t, "home", ()))
        for a in (make(F, rows) for make in t.limits):
            self.terms += int(size(on := [axis for axis in a.axes if axis not in rows])) * F.card.size ** len(home)
            a = a.sum(on)
            total += a.at({(F.card, *home): (other := F.another_card("from"), F.card)}).sum(other) if home else a
        return total

    def add(self, tables):
        T, total = self.guard.T, tensor(0)
        with self.guard.F.tag("limits"):
            for t in filter(self.counts, tables):
                self.taken[t.name] = self.words
                total += self.marks(t)
            assert self.terms < 2 ** (BITS - 2 * PACKED)
            total = Virtual("limits", total, T) + (
                self.word.value if self.word else 0
            )  # So the rule holds where a kind of layer is off.
            self.word, self.words = self.guard.lay(f"limits{self.words}", T, value=(total, BITS)), self.words + 1
        return self.word

    def acted(self):
        """All tables must be laid by now. The first token is the same for all texts, if the function names it."""
        guard, F = self.guard, self.guard.F
        F.before_tick = self.before
        assert not guard.long or all(map(self.counts, filter(lambda t: t.limits, F.tables))), "a table's clamps aren't counted"
        if left := [t for t in F.tables if self.counts(t) and t not in F.closed]:
            self.add(left)
        return guard.past_start() * guard.not_negative("acted", self.word.value - 1, BITS) if self.word else 0
