# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Capped logits. In a class that has them all models lay the curve, at 0 if the word "capped" is 0. See FUNCTION.md."""

from functions.gained.format import CAP
from functions.menu.ends import Shared, Wide
from functions.super.recipes import Part, planes_of
from plan.tensors import Axis


class CappedGuard(Wide):
    def beaten(self, chosen, logit):
        ends = self.ends
        clear = ends.row("clear", ends.head["lines"].at({ends.V: self.clear}), ends.head["lines"], {"line": self.clear})
        return super().beaten(chosen, logit + clear * self.F.map((), ends.V, self.clear))


class Capped(Shared):
    safeguard_kind = CappedGuard

    def __init__(self, *args, capped, **settings):
        super().__init__(*args, **settings)
        self.capped, self.first, self.begun, self.curve = capped, 0, False, {}

    def raw(self, X, lines):
        return self.capped * (X * lines).sum(self.inputs)

    def logits(self, X, lines):
        return (1 - self.capped) * super().logits(X, lines)

    def row(self, name, line, given, args):
        """The capped logit of one line for each token."""
        F = self.F
        with F.calling("cap_row", f"head/{name}", args | self.own, family="gained", X=self.X, lines=given):
            t = F.part("table", CAP, self.T[1:-1], (), self.T[-1], hashed=True, spare=-sum(planes_of(CAP).values()) % 4)
            self.tables.append(t.table)
            return self.capped * self.gain * t(self.raw(self.X, line))

    def sums(self, X):
        self.X, own = X, self.lines("own_line", self.next_list, self.next_hot, self.head["lines"])
        return self.logits(X, own) + self.row("chosen", own, own, {}), self.logits(X, self.head["lines"])

    def finished(self, pick, logit):
        """The curve's table has four entries in a place."""
        F, V, entry = self.F, self.V, self.V[-2]
        more, four = Axis("cap_more", entry.size // 4), Axis("cap_entry", 4)
        same, chunk = F.map((more, four), entry, range(entry.size)), (*V[-4:-2], more)
        table = F.table("caps", (self.few, self.position, V[:-2], more), four, V[-1], planes_of(CAP), chunk=chunk)
        F.scope, F.writes, F.steps = "caps", {"table": table}, []
        value = Part(F, table, CAP)((same * (pick * self.raw(self.X, self.head["lines"])).sum(self.slot)).sum(entry))
        self.curve, self.begun = F.writes, False
        return logit + self.capped * self.gain * (same * value).sum(more, four)

    def lay_margins(self, args, *more):
        self.first = args["first"]
        super().lay_margins(args, *more)

    def fill_logits(self, args, X, logits):
        reads, writes = (
            ({"X": X, "weights": self.head["lines"]}, {"logits": logits}) if self.own["capped"] else ({}, {})
        )
        if not reads:
            super().fill_logits(args, X, logits)
        if reads or self.curve:
            args = args | {"at": args["first"] - self.first * args.get("parts", 1)}
            self.F.call("gained_logits", args, reads | (self.curve if self.begun else {}), writes | self.curve)
        self.begun = bool(self.curve)
