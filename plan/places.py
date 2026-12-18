# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One numbering of a tick's places for K, u and the draw (spec/MACHINE.md, "Numbered places").

Place (j1, a, j2) of a table has the number first + (j1 J2 + j2) A' + a, where A' is A rounded up to whole blocks.
Each card holds an equal run of every block of u. So a weight on u is a product on plain axes, for any shape.
"""

from types import SimpleNamespace

from plan.program import ceil_div, log2, round_up


class Places:
    @property
    def u_run(self):
        return self.settings.block // self.cards

    @property
    def u_grain(self):
        """A side of u, its start and its sheet's rows are multiples of this."""
        return 2 * self.settings.block

    def number_places(self, tick):
        """Gives the tables their first numbers, the widest first. Returns how many there are."""
        count, block = 0, self.settings.block
        for t in sorted(tick.tables, key=lambda t: -t.R):
            t.first, t.blocks = count, ceil_div(t.shape[1], block)
            count += t.shape[0] * t.shape[2] * t.blocks * block
        tick.numbers = round_up(count, self.cards * self.u_grain)
        return tick.numbers

    def numbered_line(self, tick):
        """Adds the numbering to the line just written, which lists the tick's tables."""
        fields = self.p.lines[-1].fields
        fields |= {"block": self.settings.block, "numbers": tick.numbers}
        for listed, t in zip(fields["tables"], tick.listed, strict=True):
            listed |= dict(zip(("J1", "A", "J2"), t.shape), first=t.first, **getattr(t, "more", {}))

    def blocks_of(self, t, array):
        """A table's part of an array on the tick's blocks."""
        return array.slice("block", first := t.first // self.settings.block, array.axes["block"] - first).split(
            "block", **t.chunks, block=t.blocks
        )

    def part_of_u(self, t, u):
        """On (side, j1, j2, block, i)."""
        return self.blocks_of(t, u.split("place", block=u.axes["place"] // self.u_run, i=self.u_run))

    def on_blocks(self, wa):
        """Each card's part of a shared array on a, padded with zeros, on (block, i)."""
        p, blocks = self.p, ceil_div(wa.axes["a"], self.settings.block)
        if wa.axes["a"] % self.settings.block:
            wa, given = p.zero(p.field("padded", **wa.axes | {"a": blocks * self.settings.block})), wa
            p.copy(wa.slice("a", 0, given.axes["a"]), given)
        return wa.split("a", block=blocks, card=self.cards, i=self.u_run).by_card("card")

    def rule_absent(self, tick):
        """Joins that u is 0 where a number has no place."""
        block, u = self.settings.block, tick.u.split("place", block=tick.numbers // self.settings.block, i=self.u_run)
        ragged, used = [t for t in tick.tables if t.shape[1] % block], sum(t.u.size for t in tick.tables) // (
            tick.sides * self.u_run
        )
        first = u.axes["block"] - used
        on_side, on_block = self.coins(side=tick.sides), self.eq_coins(
            16, block=max(1, first + sum(t.places // t.shape[1] for t in ragged))
        )
        self.p.note("absent", tick, on_side=on_side, on_block=on_block, on_a=(on_a := self.eq_coins(16, a=block)))
        on_a, step = self.on_blocks(on_a).at(block=0), self.p.const([0] * block + [1] * block, a=2 * block)
        if first:
            self.term(u.slice("block", used, first), on_side, on_block.slice("block", 0, first), on_a)
        for t in ragged:
            absent, chunks = self.on_blocks(step.slice("a", -t.shape[1] % block, block)), t.places // t.shape[1]
            self.term(
                t.u.slice("block", t.blocks - 1, 1),
                on_side,
                on_block.slice("block", first, chunks).reshape(**t.chunks),
                on_a,
                absent,
            )
            first += chunks

    def at_u(self, tick, s):
        """The point that a summand over u's sheet has left, as .high on (side, block) times .low on a block's places.
        Both are shared, and .of(table) is its part of .high. That is .top times .middle, on the blocks in a grain."""
        p, point, [rows] = self.p, s.point, s.sizes.keys() - {"col"}
        u = tick.u
        low = p.sum(
            "card i", point.eq(point.r.size - log2(self.cards), card=self.cards), point.eq(s.at["col"], i=self.u_run)
        )
        grain, middle = self.u_grain, point.eq(s.at["col"] + log2(self.u_run), block=self.u_grain // self.u_run)
        top = p.sum((rows, "grain"), s.eq(rows), point.eq(s.at["col"] + log2(grain), grain=s.sizes["col"] // grain))
        top = (
            top.reshape(i=top.size)
            .slice("i", u.offset // grain, u.size // grain)
            .reshape(side=tick.sides, grain=u.size // grain // tick.sides)
        )
        high = p.sum("side grain block", top, middle).reshape(
            side=tick.sides, block=tick.numbers // self.settings.block
        )
        return SimpleNamespace(
            low=low.reshape(i=low.size), middle=middle, top=top, high=high, of=lambda t: self.blocks_of(t, high)
        )

    def over_chunks(self, at, on_side, tables):
        """For each table, the sum of at.high over sides and chunks, under on_side and its omega.
        Chunks that start at the same block of a grain are added first, grain by grain."""
        p, n = self.p, at.middle.size
        top = p.zero(p.field("weights", grain=at.top.axes["grain"] + 1))
        p.sum(top.slice("grain", 0, top.size - 1), on_side, at.top)
        high = p.sum("grain block", top, at.middle).reshape(block=top.size * n)
        for t in tables:
            first, omega, grains = (
                t.first // self.settings.block,
                t.omega.reshape(chunk=t.omega.size),
                ceil_div(t.blocks + n - 1, n),
            )
            done = omega.size // n * n * (omega.size >= 2 * n and t.blocks >= n)
            out = p.zero(p.field("weights", block=t.blocks))
            if rest := omega.size - done:
                p.sum(
                    out,
                    omega.slice("chunk", done, rest),
                    high.substitute("block", first + done * t.blocks, chunk=(rest, t.blocks), block=(t.blocks, 1)),
                    add=True,
                )
            if done:
                starts, inside = (
                    p.const(list(x), "list", chunk=n) for x in zip(*(divmod(first + i * t.blocks, n) for i in range(n)))
                )
                own = top.substitute("grain", start=(1, 1), again=(done // n, t.blocks), grain=(grains, 1)).take(
                    "start", starts
                )
                sums = p.sum(
                    "chunk grain block",
                    p.sum("chunk grain", omega.split("chunk", again=done // n, chunk=n), own),
                    at.middle,
                )
                p.sum(
                    out,
                    sums.reshape(chunk=n, i=grains * n)
                    .substitute("i", start=(1, 1), block=(t.blocks, 1))
                    .take("start", inside),
                    add=True,
                )
            yield out
