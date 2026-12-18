# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Further public settings of a safeguard, all off by default (spec/ENDS.md section 10)."""

import json
import re
from functools import reduce
from itertools import count

import numpy as np

from functions.ends.shape import TAKEN
from plan.function import axes

BY_PROBE = "reads", "thresholds", "counts", "windows", "comparisons", "bias"
ONCE = "thresholds", "counts", "first_token", "classifier", "judge"  # what the one-time proof takes as it stands
KEYS = (
    *BY_PROBE,
    "first_token",
    "expressions",
    "joined",
    "token_bytes",
    "logits",
    "classifier",
    "behind",
    "policy",
    "names",
    "shown",
    "judge",
    "unasked",
)
DEEPEST = 12  # levels of a policy
COMPARISONS = "sum_at_least", "mean_at_least", "mean_at_most"


def whole(x, least, most):
    return type(x) is int and least <= x <= most


class Stated:
    def __init__(self, guard, patterns, given):
        assert given.keys() <= {*KEYS}, f"a safeguard has no settings {given.keys() - {*KEYS}}"
        self.guard, self.given, pools, ends = (
            guard,
            {key: given[key] for key in KEYS if given.get(key) is not None},
            guard.pools,
            guard.ends,
        )
        usual = dict(
            windows=[guard.window] * len(pools),
            comparisons=[COMPARISONS[p == "mean"] for p in pools],
            bias=[False] * len(pools),
            expressions=[None] * patterns,
            joined=[True] * patterns,
            logits=[],
        )
        for key in KEYS:
            setattr(self, key, self.given.get(key, usual.get(key, [None] * len(pools) if key in BY_PROBE else None)))
        assert (
            all(len(getattr(self, key)) == len(pools) for key in BY_PROBE)
            and len(self.expressions) == len(self.joined) == patterns
        )
        self.spelled = [x if x is None else x.encode().hex() for x in self.expressions]
        if public := [x for x in self.expressions if x is not None]:
            from functions.ends.spelled import pattern

            assert (
                [pattern(x) for x in public]
                and re.fullmatch("[0-9a-f]{64}", self.token_bytes)
                and {*map(type, self.joined)} == {bool}
            )
        assert public or not self.given.keys() & {"joined", "token_bytes"}
        taps = {
            *range(guard.layers),
            *["output"] * (guard.last == guard.layers + 1),
        }  # In a deeper branch the head's line is a layer's.
        assert all(
            own is None or all(type(x) in (int, str) and x in taps and own.count(x) == 1 for x in own)
            for own in self.reads
        ), f"a probe can read {taps}"
        assert all(x is None or whole(x, -(2**79), 2**78) for x in self.thresholds + self.counts)
        assert all(x in (None, 1) for x, p in zip(self.counts, pools) if p == "mean"), "a mean has the count 1"
        assert (
            all(whole(x, 1, min(ends.length, 1024)) for x in self.given.get("windows", ()))
            and {*self.comparisons} <= {*COMPARISONS}
            and {*map(type, self.bias)} == {bool}
        )
        assert self.first_token is None or whole(self.first_token, 0, ends.vocabulary - guard.length)
        assert all(kind in ("at_least", "at_most") and whole(x, -(2**30), 2**30) for kind, x in self.logits)
        assert all(x is None or whole(x, 1, ends.length - guard.length - 2) for x in (self.classifier, self.judge))
        assert self.behind is None or self.classifier and whole(self.behind, 0, ends.used - 1) and self.behind != guard.clear
        self.prompt, self.bits = self.classifier or self.judge or 0, len(pools) + 3 + 2 * patterns + len(
            self.logits
        ) + bool(self.classifier)
        self.known = [i for _, i in self.names] if self.names else range(self.bits)
        assert (
            all(
                re.fullmatch(r"[a-z]\w*", name, re.A) and whole(i, 0, self.bits - 1)
                for name, i in self.names or ()
            )
            and self.known[-1] == self.bits - 1
        )
        assert self.names != [], "names can't be empty"
        assert not (taken := dict(self.names or ()).keys() & TAKEN), f"a detector can't be named {taken}"
        assert (
            not self.judge or self.known[:-1] == self.shown == [len(pools)] and self.policy is self.classifier is None
        ), "a judge shows its answer alone"
        assert len({*self.known}) == len(self.known) == len(dict(self.names or enumerate(self.known)))
        assert self.bits <= 96 and (self.policy is None or type(self.policy) is list and self.is_formula(self.policy))
        if self.shown is None:
            self.shown = [*range(self.bits - 1)]
        assert all(
            type(x) is int and x in self.known[:-1] and x < self.bits and self.shown.count(x) == 1 for x in self.shown
        )
        assert self.unasked in (None, True)
        self.told = len(self.shown) + (self.policy is not None) + 1
        assert self.told <= 63, "a verdict has at most 63 bits"

    def is_formula(self, x, room=DEEPEST):
        match x:
            case ["not", _] | ["and" | "or", *_]:
                assert room, f"a policy has at most {DEEPEST} levels"
                return all(self.is_formula(a, room - 1) for a in x[1:])
        return type(x) is bool or type(x) is int and x in self.known

    def named(self):
        """For the frame."""
        return "".join(
            f", {key} {json.dumps(dict(expressions=self.spelled).get(key, x))}".replace('"', "")
            for key, x in self.given.items()
        )

    def test(self):
        """The probes' tests, the all-clear word, patterns and bounds, as the kernel's verifier reads them. It is 0 by default."""
        guard = self.guard
        wider = (
            (max(guard.window, *self.windows) - 1).bit_length() + 1
            if self.given.keys() & {"windows", "comparisons", "bias"}
            else 0
        )
        windows = [guard.window if guard.pools[0] == "mean" else self.windows[0], *self.windows[1:]]
        first, *more = (
            n - 1 + 1024 * COMPARISONS.index(x) + 4096 * b for n, x, b in zip(windows, self.comparisons, self.bias)
        )
        fields = [
            (first, 13),
            (wider, 5),
            (guard.clear ^ 3775, 20),
            (guard.patterns ^ 2, 5),
            (len(self.logits), 7),
            (len(more), 6),
        ]
        fields += (((kind == "at_most") + 2 * (x + 2**30), 33) for kind, x in self.logits)
        fields += (
            (["question", "any", "last", "mean"].index(pool) + 4 * x, 15) for pool, x in zip(guard.pools[1:], more)
        )
        fields += (0 if self.behind is None else self.behind ^ guard.clear, 20), (bool(self.unasked), 1)
        return reduce(lambda word, field: (word << field[1]) + field[0], reversed(fields), 0)

    def for_once(self):
        """The lines that must be 0 count on through the probes."""
        guard, J = self.guard, len(self.reads)
        read = [own is not None and [guard.layers if x == "output" else x for x in own] for own in self.reads]
        unread = [
            line * J + j for line in range(guard.last) for j in range(J) if read[j] is not False and line not in read[j]
        ]
        spelled = (
            dict(expressions=self.spelled, joined=self.joined, token_bytes=self.token_bytes) if self.token_bytes else {}
        )
        spelled |= (
            dict(start=[x for key, x in guard.ends.start.items() if key == "start"])
            if self.token_bytes or self.prompt
            else {}
        )
        return (
            {key: self.given[key] for key in ONCE if key in self.given}
            | ({"unread": unread} if unread else {})
            | spelled
        )

    # In a batch

    def among(self, chosen):
        """1 on these probes."""
        chosen = [*map(int, chosen)]
        return 1 if all(chosen) else self.guard.F.public(self.guard.probes, chosen)

    def lead(self, add, level, means):
        """Not negative where a probe's test holds, for the pool "mean" or the others. add(a, window) sums over the rows."""
        kinds = [
            (means or n, x) if (p == "mean") == means else None
            for p, n, x in zip(self.guard.pools, self.windows, self.comparisons)
        ]
        T, total, spare = self.guard.thresholds, 0, next(filter(None, kinds), (self.guard.window, COMPARISONS[0]))
        for window, comparison in dict.fromkeys(kinds := [kind or spare for kind in kinds]):
            a = (
                add(level, window) - T
                if comparison == "sum_at_least"
                else add(level - T if comparison == "mean_at_least" else T - level, window)
            )
            total += self.among(kind == (window, comparison) for kind in kinds) * a
        return total

    def verdict(self, bits, bit):
        """The shown bits, the policy's, and the highest."""

        def holds(x):
            match x:
                case ["not", a]:
                    return 1 - holds(a)
                case [op, *parts]:
                    lead = sum(map(holds, parts)) - (len(parts) if op == "and" else 1)
                    return (
                        int(lead >= 0)
                        if isinstance(lead, int)
                        else self.guard.not_negative(f"policy{next(number)}", lead, len(parts).bit_length())
                    )
            return int(x) if type(x) is bool else bits.at({bit: x})

        number, worth = count(), {x: 2**i for i, x in enumerate(self.shown)} | {bit.size - 1: 2 ** (self.told - 1)}
        verdict = (self.guard.F.public(bit, [worth.get(i, 0) for i in range(bit.size)]) * bits).sum(bit)
        return verdict + 2 ** len(self.shown) * holds(self.policy) if self.policy is not None else verdict


def facts(F, shape, words, numbers):
    """In the one-time proof. numbers(axis, first) gives those from so far behind the question's start, on their card, less public ones."""
    J, (_, row), (place, word) = shape.get("probes"), words.rows, words.columns
    for key, first in ("thresholds", -2), ("counts", -1):
        if any(known := [x is not None for x in shape.get(key, ())]):
            F.rule(
                F.public(probe := axes(probe=J), 1 * np.array(known))
                * numbers(probe, first * J, [x or 0 for x in shape[key]])
            )
    if (first := shape.get("first_token")) is not None:
        F.rule(numbers(axes(token=shape["question"]), 0, range(first, first + shape["question"])))
    if unread := shape.get("unread"):
        lines, run, places = (n // by for n, by in zip(shape["lines"], (1, word.size, word.size)))
        card, line = np.divmod(np.repeat(unread, run), lines)
        zero = np.zeros((F.card.size, row.size, place.size), int)
        zero[card, *np.divmod(line * run + np.tile(range(run), len(unread)), places)] = 1
        F.rule(F.public((F.card, row, place), zero) * words)
