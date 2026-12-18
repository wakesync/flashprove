# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The schedule of long requests (WHOLE.md). Long is a mixin for the small proofs' schedule."""

from copy import copy
from functools import cache

import numpy as np

from functions.ints.rules import ALIGN, Llama
from functions.ints.settings import GROUP
from plan.tensors import flat, size

BLOCK = 128


class Redrawn:
    """Makes a copy's a, b, s and h from the neurons' sums, so that the large ones needn't last until the draw."""

    def __init__(self, F, args, half, buffers):
        self.p, self.args = F.program, {"halves": [args["halves"][bool(half)]], "tables": {}}
        self.sums, self.stores = (
            F.arrays({role: buffers[half + role] for role in roles}) for roles in (("gate_sums", "u"), "absh")
        )

    @cache
    def made(self, copy):
        made = {role: self.p.ints("t", a.buffer.digits, i=copy.drawn.size * GROUP) for role, a in self.stores.items()}
        self.p.call("ints_activate", self.args, self.sums | {"places": copy.drawn}, made)
        return {a.buffer: made[role] for role, a in self.stores.items()}

    def drawn(self, copy, array):
        return self.made(copy).get(array.buffer)


class Long:
    """With 'twice', most experts' weights leave the card between their two uses."""

    LONG, MOST_POSITIONS, ROWS = True, 2**15, 320
    WARMEST = 0  # Bounds hold for at least this warmth.
    WARM_FROM = 1  # Warmth goes by the chunk of position + this.

    def __init__(self, *args, twice=False, **options):
        self.twice, self.copier = twice, Redrawn
        super().__init__(*args, **options | {"late": True})
        for line in (line for line in self.F.program.lines if line.op == "sums"):
            line.fields["lean"] = False  # unless memory is short (plan/remake.py)

    def share_slots(self, nested):
        raise ValueError("long requests don't share slots")

    def make_axes(self, slots, positions):
        super().make_axes(slots, positions)
        F, chunk, warmth = self.F, self.settings["chunk"], self.settings["warmth"]
        if positions % BLOCK or chunk % BLOCK or min(positions * self.parts(), chunk) < 3 * BLOCK:
            raise ValueError("the positions and a chunk must be whole blocks of 128, at least three")
        F.program.header["config"] |= {"chunk": chunk, "warmth": warmth}
        self.warm(positions)

    def parts(self):
        """of a request"""
        return 1

    def warm(self, positions):
        self.warmth = self.F.public(
            (self.span, self.pos),
            np.take(self.settings["warmth"], (np.arange(positions) + self.WARM_FROM) // self.settings["chunk"]),
        )

    def plain_table(self, name, place, slots, lanes, fields, chunk=(), hashed=False, skip=1, align=ALIGN):
        t = self.F.table(f"{self.name}/{name}", place, slots, lanes, fields, chunk, hashed, align)
        self.layouts[t] = {"fields": fields, "slots": size(flat(slots)), "skip": skip, "align": align}
        return t

    def comes_twice(self, i):
        """The experts' gate and up, which a tick reads only two layers after the pass. With "all", down too, which is read a tick sooner."""
        return [
            w
            for w in super().experts(i)
            if self.twice
            and self.F.plan
            and i + 1 in self.numbers
            and (self.twice == "all" or not w.name.endswith("down"))
        ]

    @cache
    def experts(self, i):
        def for_pass(w):
            w = copy(w)
            w.array = w.file = self.F.program.ints(w.name, w.file.buffer.digits, i=w.file.size)
            return w

        return [for_pass(w) if w in self.comes_twice(i) else w for w in super().experts(i)]

    def neurons(self, *args):
        F, again = self.F, self.comes_twice(i := int(self.name[5:]))
        self.for_pass = {w.name.split("/")[1]: w for w in self.experts(i)}
        down = [w for w in again if w.name.endswith("down")]
        for own, later in (down, []), ([w for w in again if w not in down], [[]]):

            def ask(own=own, first=not later):  # Down is needed in the next tick.
                self.after_ticks = own + self.after_ticks if first else self.after_ticks + own

            if own or later:
                self.queue(*later, [ask], [lambda own=own: F.after_hash.append(lambda: F.wait(*own))])
        return super().neurons(*args)

    def ticks(self, count):
        for _ in range(count):
            self.after_ticks = [w for w in self.unfetched if "routed" in w.name]  # A layer leaves these time enough.
            self.unfetched = [w for w in self.unfetched if "routed" not in w.name]
            super().ticks(1)
            further = [[(name, step) for step in x] for link in self.due[:1] for name, x in link if isinstance(x, list)]
            self.due[:0] = further
            super().ticks(len(further))
            self.F.fetch(*self.after_ticks)

    def run(self, name, args, reads, writes):
        if name == "project":  # Its tables are laid from the sums.
            sums = {
                f"{x}_sum": writes.get(f"{x}_sum")
                or self.F.buffer(f"{self.name}/{x}/sum", "int", writes[x].axes, digits=3)
                for x in "qkv"
            }
            tables, far = {role: writes[role] for role in ("queries", "keys")}, self.far
            kept = sums | {role: reads[role] for role in ("first_k", "first_v")}
            self.queue([], [], [lambda: Llama.run(self, name, args | {"far": far}, kept, tables)])
            return self.first_projection(args, reads, {x: writes[x] for x in "qkv"}, sums)
        super().run(name, args, reads | self.for_pass if name == "neurons" else reads, writes)
