# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The embedding, the head and the safeguard (spec/ENDS.md) on exact sums of any size.

A logit is its sum rounded up to 2^-10 nats. Each row hashes a *ceiling*, and a sign site shows that no noisy logit passes it.
Where a row counts at its gap, the ceiling is the next token's noisy logit plus that gap. Elsewhere it is free.
"""

import numpy as np

from functions.ends.gumbel import UNIT, table as noise_table
from functions.ends.rules import Ends
from functions.ends.safeguard import LOWEST, Safeguard
from functions.exact.format import GRID, NORM_GRID, NORMED_GRID, NORMED_TOP, TOP
from functions.exact.sites import two
from plan.tensors import Axis, flat, size

LEVEL_LIMBS, LOGIT_LIMBS, CEILING_LIMBS = 20, 28, 12
LEVEL_GRID, FINER = -416, 17  # So many limbs of a sum lie under a logit's unit.
LOGIT_GRID, DROP = -UNIT - 32 * FINER, NORMED_TOP + 2  # A next token that the model lacks loses 2^DROP.
THRESHOLD_GRID, CARRIED = -32, 100  # A sum of limbs has so many bits.
assert LEVEL_GRID <= 2 * GRID + NORM_GRID and LEVEL_GRID + 32 * LEVEL_LIMBS > TOP + 64
assert LOGIT_GRID <= NORMED_GRID and LOGIT_GRID + 32 * LOGIT_LIMBS > DROP + 2


class Long:
    """Hashed multiples of 2^grid in limbs of 32 bits, raised by half of their range."""

    def __init__(self, sites, name, count, grid, *rows):
        self.sites, self.count, self.grid, self.words = sites, count, grid, sites.words(name, {"all": count}, *rows)
        self.table, [self.limb] = self.words.table, self.words.table.slots
        self.limbs = (sites.F.public(sites.bit, [1 << i for i in range(32)]) * self.table.on).sum(
            sites.bit
        ) - 2**31 * self.ones(count - 1)

    def ones(self, first, count=1):
        return self.sites.public((self.limb,), first, (1,) * count)

    def value(self, first=0):
        """Rounded down to this limb."""
        return (
            self.words.number(self.table.name, first, self.count - first) * 2 ** (32 * first)
            - 2 ** (32 * self.count - 1)
        ) * two(self.grid)


class ExactSafeguard(Safeguard):
    """Levels are exact. They are pooled limb by limb, and the limbs' carries then give the sign."""

    clamps = False

    def probe(self, X):
        F, old = self.F, self.sums
        with F.tag("probe"):
            self.sums = Long(
                self.ends.sites, f"safeguard/sums{self.probed}", LEVEL_LIMBS, LEVEL_GRID, self.T, self.probes
            )
            line = (self.laid.value + LOWEST).at(
                dict(zip((F.card, self.line[1]), divmod(self.probed, self.line[1].size)))
            )
            F.exact(self.sums.value() - (old.value() if old else 0) - (X.tensor * line).sum(self.ends.D))
            F.call(
                "ends_exact_level",
                {"line": self.probed},
                X.reads | {"words": self.words} | ({"before": old.table} if old else {}),
                {"table": self.sums.table},
            )
        self.tables.append(self.sums.table)
        self.probed += 1
        return self.sums.table, [old.table] if old else []

    def levels(self):
        self.thresholds *= (unit := self.sums.ones((THRESHOLD_GRID - LEVEL_GRID) // 32))
        self.bias = self.bias and self.bias * unit
        return self.sums.limbs, 0, CARRIED

    def shortened(self, name, a, limb=None):
        limb = limb or self.sums.limb
        F, offset, lower = self.F, 2 ** (CARRIED - 1), Axis(f"lower_{limb}", limb.size)
        on = flat((self.T[:-1], [self.probes] * (self.probes in a.axes), limb, self.T[-1]))
        self.tables.append(t := F.table(f"safeguard/{name}", on[1:-1], (), on[-1], {"total": CARRIED}, hashed=True))
        carry = F.public((limb, lower), np.eye(limb.size, k=-1, dtype=int)) * (t.total[32:] - (offset >> 32)).at(
            {limb: lower}
        )
        F.rule(t.total - offset - a - carry.sum(lower))
        F.call("ends_exact_carries", {"limbs": limb.size}, {"values": self.values(a + offset, on)}, {"table": t})
        return (t.total - offset).at({limb: limb.size - 1})

    def answer(self, X):
        F, ends = self.F, self.ends
        rows = F.buffer("rows", "list", self.T[:-1])
        F.call("ends_closing", {"step": self.length}, {"steps": self.steps}, {"rows": rows})
        reads = X.reads | {"weights": ends.head["lines"], "rows": rows, "steps": self.steps}
        F.call(
            "ends_exact_answer",
            {"step": self.length, "clear": self.clear, "private": "ends", "ranked": 1},
            reads,
            {"next": ends.next_list},
        )

    def beaten(self, chosen, clear):
        lead = clear.ones(FINER, LOGIT_LIMBS - FINER) * (chosen.limbs - clear.limbs) - clear.ones(FINER)
        lead += clear.ones(FINER) * self.earlier()
        return self.not_negative("answer", self.shortened("lead", lead, clear.limb), CARRIED)

    def reaches(self, name, chosen, bound):
        lead = chosen.ones(FINER, LOGIT_LIMBS - FINER) * chosen.limbs - bound * chosen.ones(FINER)
        return self.not_negative(name, self.shortened(name + "/lead", lead, chosen.limb), CARRIED)


class ExactEnds(Ends):
    """once.py shows that head["unused"] marks the last tokens, whose lines are 0."""

    safeguard_kind, unused_digits, most_entries = ExactSafeguard, "bf16", 4

    def __init__(self, planner, lines, at_once, **more):
        super().__init__(
            planner.F, planner.T, planner.D, UNIT, 16, "bf16", "bf16", at_once, lines, lines, framed=True, **more
        )
        assert size(self.V[-2:]) == 128, "each card's share of the vocabulary must be a multiple of 128"
        self.told_at_once = at_once
        if self.rows > 1024:  # The setting counts slots of so many rows.
            self.at_once = max(1024 * at_once // self.rows, 1)
            self.told_at_once = (self.at_once * self.rows + 512) // 1024
        self.sites, self.fewer = planner.sites, self.at_once // 4

    def logit(self, name, X, line, unused, args={}, reads={}):
        """Of one token for each row."""
        F, word = self.F, Long(self.sites, name, LOGIT_LIMBS, LOGIT_GRID, self.T)
        F.exact((X.tensor * line).sum(self.D) - 2**DROP * unused + two(-UNIT) - two(LOGIT_GRID) - word.value())
        F.call(
            "ends_exact_logit",
            args | {"private": "ends"},
            X.reads | reads | {"weights": self.head["lines"]},
            {"table": word.table},
        )
        self.tables.append(word.table)
        return word

    def judge(self, X, tick):
        F, guard, V, (lines, unused) = self.F, self.safeguard, self.V, self.head.values()
        with F.tag("head"):
            F.wait(self.head)
            if guard:
                with F.tag("safeguard"):
                    guard.answer(X)
                self.next, self.next_hot = self.one_hots("next", self.next_list)
            own = self.lines("own_line", self.next_list, self.next_hot, lines)
            chosen = self.logit("chosen", X, own, (self.next_hot * unused).sum(V), reads={"tokens": self.next_list})
            if guard:
                with F.tag("safeguard"):
                    clear = self.logit(
                        "clear", X, lines.at({V: guard.clear}), unused.at({V: guard.clear}), {"token": guard.clear}
                    )
                    guard.report(chosen, clear, [t for t in self.tables if not t.fixed])
                self.token, self.next = self.token - guard.asked, self.next - guard.closing * self.next
            else:
                F.hash_soon(chosen.table)
            hashed = []
            for first in self.turns(self.fewer):  # The last layer still holds memory in the first.
                earlier, (margins, *hashed) = hashed, self.judge_slots(first, X, chosen)
                tick(margins, *earlier)
            if guard:
                with F.tag("safeguard"):
                    guard.after_head()
            return hashed

    def ceiling(self, rows):
        return Long(self.sites, "ceiling", CEILING_LIMBS, -UNIT, rows)

    def margins(self, rows, bounds, sums):
        [site] = self.sites.table("margins", ["margin"], rows, self.V).sites
        site.equals(bounds() - sums)
        return site.table, site.roles()

    def judge_slots(self, first, X, chosen):
        def picked(a):
            return (pick * a).sum(self.slot)

        F, rows, pick, (lines, unused) = self.F, (self.few, *self.position), self.pick(first), self.head.values()
        s, (noise, values), ceiling = self.score_words(rest=0, chosen=0), self.hashed_noise(), self.ceiling(rows)
        tight = s.close + (picked(self.safeguard.all_clear) if self.safeguard else 0)
        F.exact(tight * (ceiling.value() - picked(chosen.value(FINER)) - (s.noise + s.near) * two(-UNIT)))
        margins, roles = self.margins(
            rows,
            lambda: (1 - unused) * ceiling.value() - (1 - unused) * values * two(-UNIT),
            picked((X.tensor * lines).sum(self.D)),
        )

        by_row, args, table = self.by_row(pick, s), self.head_args(first, self.few.size), F.program.const(noise_table())
        gaps, score = F.buffer("rows", "raw", 24 * size(rows)), F.program.field(
            "score", True, slot=self.few.size, number=self.spans, word=3
        )
        F.call("ends_plain_noise", args, {"next": self.next_list, "table": table}, {"values": values, "noise": noise})
        reads = X.reads | {"weights": lines, "values": values, "next": self.next_list, "chosen": chosen.table}
        F.call("ends_exact_margins", args, reads, roles | {"ceiling": ceiling.table, "rows": gaps})
        F.call("ends_score", args, {"rows": gaps, "next": self.next_list}, {"words": s, "score": score})

        totals = [s.near + s.pad, s.far + s.spare]
        F.hash_soon(
            noise,
            s,
            ceiling.table,
            then=lambda: F.plan and self.tell_clients(first, totals, by_row, values - s.noise, score, table),
        )
        return margins, noise, s, ceiling.table
