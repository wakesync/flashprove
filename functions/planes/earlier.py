# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The ticks of earlier chunks' keys, in global layers (WHOLE.md). Global goes above Spread."""

from types import SimpleNamespace

from functions.planes.long import Long
from functions.ints.rules import Llama
from plan.memory import buffer_bytes

SLOW, QUICK = 10, 1.4  # prices of a byte, for calls that cross the cards and for small ones
NO_PLAN = SimpleNamespace(pieces=[], ahead=0, own=1)


class Global:
    """A global layer's tables for earlier chunks tick 'ahead' of its neurons' pass."""

    def __init__(self, *args, keeps=0, away=False, **options):
        self.keeps = keeps  # So many of four layers try to keep the sums of q, k and v, and all keep o at home.
        self.crowded, self.lasting, self.closing = 0, [], []
        super().__init__(*args, **options)
        self.F.program.nearest, self.F.program.away, self.F.program.owned = True, away, True

    def make_axes(self, slots, positions):
        super().make_axes(slots, positions)
        if positions % self.settings["chunk"]:  # Then the angles differ from card to card.
            F, (span, pos) = self.F, self.sides[2]["token"][1:]
            self.cos, self.sin = self.rotary.take(range(F.card.size * positions), 1, mode="wrap")
            self.turn = [F.public((span, pos, self.C), x) for x in (self.cos, self.sin)]
            F.program.header["config"] |= {"cos": self.cos.ravel().tolist(), "sin": self.sin.ravel().tolist()}

    def shelve(self, plan, links):
        self.plan, self.new_tops = plan, [tops for _, tops in links]
        self.hash(*self.new_tops)
        self.links = [[(self.name, x) for x in (*steps, tops)] for steps, tops in links]

    def queue(self, *chain):
        """What the tables of q and k or the earlier chunks read closes after them."""

        def lasts(x):
            return any(x is t for t in self.lasting)

        self.closing += [(self.name, x) for link in chain for x in link if lasts(x)]
        super().queue(*([x for x in link if not lasts(x)] for link in chain))

    def first_projection(self, args, reads, values, sums):
        for name, args, reads, writes, cost in (
            ("cross", {}, reads, sums, SLOW),
            (
                "project",
                args | {"far": self.far},
                sums | {role: reads[role] for role in ("first_k", "first_v")},
                values,
                QUICK,
            ),
        ):
            Llama.run(self, name, args, reads, writes)
            self.as_a_whole(cost, self.F.arrays(writes).values())

    def remaking(self, *tensors):
        """What has come of o stays while there is room."""
        home = [a for a in tensors if self.keeps and a.name.endswith("o/back")]
        return lambda: (
            self.F.drop(*(a for a in tensors if not any(a is x for x in home))),
            self.F.drop(*home, cost=SLOW, now=False),
        )

    def as_a_whole(self, cost, arrays):
        """The last call has one price for any of its outputs, that for a byte of the largest."""
        for a in arrays:
            self.F.program.repeatable(
                cost
                * max(map(buffer_bytes, (b.buffer.declaration() for b in arrays)))
                / buffer_bytes(a.buffer.declaration()),
                [a],
            )

    def add(self, k, link):
        """The link stays the same list."""
        self.due += [[] for _ in range(k + 1 - len(self.due))]
        link[:0] = self.due[k]
        self.due[k] = link

    def ticks(self, count):
        late = [w for i in self.numbers if self.crowded and self.reaches(i) for w in self.experts(i)]
        self.held += [w for w in self.unfetched if w in late]
        self.unfetched = [w for w in self.unfetched if w not in late]
        if self.earlier is None:
            return Long.ticks(self, count)
        (rest, near, tables, closing), self.due, self.earlier = self.due, self.earlier, None
        self.closing += closing
        ahead = self.plan.ahead
        self.add(0, rest)
        self.add(self.plan.own, near)
        self.add(own := self.plan.own + 1, self.tops)
        if ahead > 2:
            idle = [
                x.array
                for role in (
                    *"qkv",
                    *("q_sum", "k_sum", "v_sum")[3 * (self.number % 4 >= 4 - self.keeps) :],
                )
                if (x := getattr(self.heads, role, None))
            ]
            self.add(2, [(self.name, lambda: [self.F.program.drop(a) for a in idle if self.F.plan])])
        for k, (*steps, tops) in enumerate(self.links, 1):
            self.add(k, steps)
            self.add(k + 1, [tops])
        self.add(k := max(len(self.plan.pieces) + 1, own), tables)
        self.add(max(k + 1, ahead + 3), self.closing)
        if self.apart and self.new_tops[:-3]:  # Their root closes before the last pieces tick.
            self.F.hash(*self.new_tops[:-3])
        now = [w for w in self.held if w in self.experts(self.number)]
        waiting, self.unfetched, self.held = self.unfetched, [], [w for w in self.held if w not in now]
        Long.ticks(self, ahead - 1)
        if ahead and self.arriving:
            self.F.fetch(*now[:2])
            self.F.after_hash.append(lambda: self.F.fetch(*now[2:]))
        self.after_ticks, self.unfetched = [], [] if ahead and self.arriving else now
        super(Long, self).ticks(bool(ahead))
        self.F.fetch(*self.unfetched, *self.after_ticks)
        self.unfetched = waiting
