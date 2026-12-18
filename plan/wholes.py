# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tests of whole numbers under short coins (spec/PROTOCOL.md, section 6): a chain of subset sums for planes, and one polynomial for tensors."""

from itertools import accumulate
from types import SimpleNamespace

from plan import matrices
from plan.commitments import Sheet
from plan.equation import Summand
from plan.program import PRIME, ceil_div, log2, round_up
from plan.rooms import Size, is_roomy, masks_of, piece_of

GROUPS, WIDTHS = 16, (8, 10, 12, 12)  # a group's sums after each level
LENGTHS, RING_BITS = (128, 248, 488), 121.9  # of the polynomials


def live_coins(p, coins, n):
    """Those of the live entries of an axis with rooms, one after the other."""
    assert not is_roomy(n) or n.parts, "the live entries are unknown"
    if not is_roomy(n) or not masks_of(Size(0, 0, 0, n.parts[1:])):
        return coins
    axes = {f"part{i}": piece_of(part) for i, part in enumerate(n.parts)}
    return p.copy(p.new("raw", "coins", **axes, byte=coins.axes["byte"]), coins.split("i", **axes))


def ring_bound(tensors, parts):
    return (
        sum(ceil_div(x.runs, parts) * int(x.run) * int(x.y.axes["col"]) * x.most for x in tensors)
        * LENGTHS[0]
        * LENGTHS[1]
    )


class Wholes:
    whole_bits = staticmethod(lambda: 126)  # Tensors are kept within so many bits.

    def commit_sums(self, write, *sums):
        """For (Z, its bound, its words' axes). Their bits follow under root E. Returns the words and the lengths of their ranges."""
        sheet, self.sheet_C = self.sheet_C or Sheet(self.p, "subset sums"), None
        new = tuple(
            SimpleNamespace(sheet=sheet, words=write(sheet.add(**axes), Z), width=bound.bit_length() + 1)
            for Z, bound, axes in sums
        )
        if not self.pool:
            self.add_pool(sheet)
        self.commit_sheet(sheet, shrink=2)
        self.unbounded += new
        return [(x.words, 2**x.width) for x in new]

    # Planes

    def draw_subsets(self, tick):
        period = self.settings.period
        p, tables, (w1, w2, w3, w4) = self.p, tick.tables, WIDTHS
        firsts = [0, *accumulate(t.shape[0] * t.shape[2] for t in tables)]
        runs, rows, chunks = map(
            self.largest,
            (
                ceil_div(max(t.shape[1] for t in tables), period),
                round_up(max(t.R for t in tables), 64),
                round_up(firsts[-1], 64 // self.cards),
            ),
        )
        upper = [3**7 * round_up(n // 64, 8) for n in (w2 * rows, chunks * self.cards)]
        self.common_toss(self.settings.draw_work)
        self.risk("subset sums", sum(2.0**-w for w in WIDTHS) ** GROUPS)
        tick.B = [self.toss_bytes(n // 8) for n in (3**7 * period // 4, 1280 * runs, *upper)]
        tick.psi = p.windows(p.new("bits", "psi", a=period, lane=32), tick.B[0])
        tick.B2 = p.unroll(p.ints("B2", 1, False, run=runs, g=GROUPS, k2=w2, k1=w1), tick.B[1])
        tick.B3 = p.windows(p.ints("B3", 1, False, g=GROUPS, k3=w3, k2=w2, row=rows), tick.B[2])
        tick.B4 = p.windows(p.ints("B4", 1, chunk=chunks, g=GROUPS, k4=w4), tick.B[3])
        tick.L3 = p.zero(p.field("L3", True, chunk=chunks, g=GROUPS, k3=w3))
        for t, first in zip(tables, firsts):
            t.among = lambda array, t=t, first=first: array.slice("chunk", first, t.shape[0] * t.shape[2])

    def read_subsets(self, tick, t, claims):
        L = self.p.ints(
            "L",
            ((256 * t.shape[1]).bit_length() + 9) // 8,
            chunk=t.shape[0] * t.shape[2],
            g=GROUPS,
            k2=WIDTHS[1],
            row=round_up(t.R, 16),
        )
        t.L = self.p.row_subsets(t.planes, t.shape, tick.psi, L, claims, tick.B2)
        self.p.sooner.add(self.p.lines[-1])
        self.p.raise_sums(t.among(tick.L3), L, t.R, tick.B3)

    def readers(self, tick):
        """Those with an L."""
        return tick.tables

    def test_planes(self, tick):
        p, cards, tables, (w1, w2, w3, w4) = self.p, self.cards, tick.tables, WIDTHS
        bound, Z = w1 * w2 * 32 * cards * sum(t.planes.size for t in tables), p.sum("g k4 k3", tick.B4, tick.L3)
        [(words, extent)] = self.commit_sums(p.spread, (Z, bound, dict(left=GROUPS * w4 // cards, k=w3)))
        assert (
            matrices.errors(tick.matrix.g) * 32 * cards // tick.sides * (8 * extent + 1) ** 2 < PRIME
        ), "a sum of x^2 - x could wrap"
        self.common_toss()
        g4, g3 = self.common_coins(g=GROUPS, k4=w4), self.common_coins(k3=w3)
        self.term(words, g4.reshape(left=g4.size).share("left", cards), g3.rename(k3="k"), scale=-1)

        upper = Summand([], [p.sum("chunk g", g3, tick.L3), p.sum("chunk g", g4, tick.B4)])
        p.note("chain", tick, words=words, width=log2(extent), g4=g4, g3=g3, upper=upper)
        self.sumcheck([upper])
        with p.clear_lines():
            on_card, on_group = upper.point.eq(upper.r.size - log2(cards), card=cards), upper.eq("g")
            near, first = 64 // cards, upper.at["chunk"]
            on_j, on_h = p.sum("i card", upper.point.eq(first, i=near), on_card), upper.point.eq(
                first + log2(near), h=upper.sizes["chunk"] // near
            )
            value = self.weigh_panes(tick.B[3], on_j, on_h, p.sum("g k4", on_group, g4))
        self.constant(upper.coefs[1], value)
        upper.value = value

        on_chunk, folded = p.sum("chunk", upper.coefs[0], upper.eq_card, upper.eq("chunk"), each=True), p.zero(
            p.field("L2", True, **tick.B3.at(k3=0).axes)
        )
        for t in self.readers(tick):
            p.sum(folded.slice("row", 0, t.L.axes["row"]), t.among(on_chunk), t.L, add=True)
        on_k3 = p.sum("g k3", on_group, g3)
        lower = Summand([], [p.sum("g k2 row", folded, each=False), p.sum("g k2 row", on_k3, tick.B3)])
        p.note("lower", tick, s=lower)
        self.sumcheck([lower])
        p.note("subsets_of_planes", tick)
        with p.clear_lines():
            tick.on_k2 = p.sum("g k2", lower.eq("g"), lower.eq("k2"))
            first = lower.at["row"]
            on_h = p.sum("k2 h", lower.eq("k2"), lower.point.eq(first + 6, h=lower.sizes["row"] // 64))
            value = self.weigh_panes(tick.B[2], lower.point.eq(first, j=64), on_h, p.sum("g k3", lower.eq("g"), on_k3))
        self.constant(lower.coefs[1], value)
        lower.value = value

        for t in self.readers(tick):
            p.copy(
                getattr(t, "z0", None) or t.z.at(claim=0).reshape(chunk=t.L.axes["chunk"], row=t.R),
                p.sum("chunk row", tick.on_k2, t.L).slice("row", 0, t.R),
            )
        self.fix_readings(tick.readings, tick.grams)
        for t in tables:
            self.term(
                t.z.at(claim=0),
                lower.coefs[0],
                t.among(on_chunk).reshape(**t.chunks),
                lower.eq("row").slice("row", 0, t.R),
            )
        tick.on_subsets = p.bitweights(
            tick.psi,
            p.sum("run g k1", tick.on_k2, tick.B2),
            a=max(t.blocks for t in tables) * self.settings.block,
            lane=32,
        )

    def without_windows(self, sums, on_j):
        """Takes sums on (run of bits, part) to (k, part), two digits at a time."""
        p, digits, parts = self.p, log2(on_j.size), sums.axes["part"]
        for done in range(0, digits, 2):
            two = 1 + (done + 1 < digits)
            own = p.sum("j1 j0", on_j.reshape(above=on_j.size // 2 // two >> done, j1=two, j0=2, below=2**done))
            sums = sums.reshape(above=3 ** (7 - done - two), t=3**two, below=parts << done)
            sums = p.sum("above k1 k0 below", sums.substitute("t", k1=(two, 3), j1=(two, 3), k0=(2, 1), j0=(2, 1)), own)
        return sums

    def weigh_panes(self, B, on_j, on_h, on_k):
        p, w = self.p, self.p.zero(self.p.field("weights", h=8 * B.size // 3**7))
        p.copy(w.slice("h", 0, on_h.size), on_h.reshape(h=on_h.size))
        sums = self.without_windows(p.weigh(B, w, i=3**7, part=1), on_j)
        return p.sum("", sums.reshape(high=3, g=GROUPS, low=4), on_k.reshape(g=GROUPS, high=3, low=4))

    def subsets_left(self, tick, t, v, on_chunk):
        """Only the prover's weights on a start with v. The verifier takes all their terms once u is reduced."""
        p, v = self.p, v.slice("a", 0, t.blocks * self.settings.block)
        if t is tick.tables[0]:
            self.when_reduced(t.u, lambda s: self.subsets_at(tick, s))
        t.on_a = p.zero(p.field("weights", **v.axes))
        p.twins[t.on_a.buffer] = p.sum("a", t.on_claim.at(claim=0), v).buffer
        return t.on_a

    def term_by_place(self, t, on_chunk, wa):
        if wa.buffer not in self.p.twins:
            return super().term_by_place(t, on_chunk, wa)
        self.p.sum(self.hidden(t.u), on_chunk, self.on_blocks(wa.but(buffer=self.p.twins[wa.buffer])), add=True)

    def subsets_at(self, tick, s):
        p, at, runs = self.p, self.at_u(tick, s), tick.B2.axes["run"]
        parts = self.settings.period // at.low.size
        with p.clear_lines():
            low = at.low.reshape(h=at.low.size // 4, j=4)
            on_j = p.sum("j lane", low, tick.eq_lane)
            sums = self.without_windows(p.weigh(tick.B[0], p.sum("h", low), i=3**7, part=parts), on_j)
            w, values = p.sum("part g k2 k1", tick.on_k2, sums.reshape(g=GROUPS, k1=WIDTHS[0], part=parts)), p.field(
                "v", run=runs, part=parts
            )
            for i in range(parts):
                p.copy(values.at(part=i), p.weigh(tick.B[1], w.at(part=i), run=runs))
        tick.by_block = values
        for t, on_block in zip(tick.tables, self.over_chunks(at, tick.on_side, tick.tables)):
            by_block = p.sum("block", at.low, t.on_a.reshape(block=t.blocks, i=at.low.size))
            p.sum(
                by_block,
                t.on_claim.at(claim=0),
                values.reshape(block=values.size).slice("block", 0, t.blocks),
                add=True,
            )
            self.constant(s.coefs[1], on_block, by_block)

    # Tensors

    def ring_sums(self, tensors, b):
        p, parts = self.p, max((x.parts for x in tensors), default=1)
        Z = p.zero(p.field("Z", True, left=27 * parts, k=32))
        for x in tensors:
            rows = x.y.axes["row"]
            for part, first in enumerate(range(0, x.runs, x.share)):
                y = x.y.slice("row", first * x.run, min(x.share * x.run, rows - first * x.run)) if parts > 1 else x.y
                runs, inner = parts == 1 and x.apart or (y.axes["row"] // x.run, None)
                own = b[0], b[1], b[2].slice("i", x.first + first, b[2].axes["i"] - x.first - first)
                p.ring(
                    Z.slice("left", 27 * part, 27),
                    y,
                    x.run,
                    *(live_coins(p, c, n) for c, n in zip(own, (y.axes["col"], x.run, runs))),
                    inner=inner,
                )
        return Z, ring_bound(tensors, parts), Z.axes

    def whole_by_ring(self, tensors):
        """For [(int array on (row, col) that depends on the card, a run of rows, the largest size of an honest entry, its reach or None,
        and if a run's rows lie apart, the runs and the distance)].
        Returns weights on the cards, and for each tensor those on runs, within a run and on col. Each card has its own sums.
        """
        p, end = self.p, 0
        tensors = [
            SimpleNamespace(
                y=y, run=run, most=most, reach=reach, runs=int(ceil_div(y.axes["row"], run)), apart=apart and apart[0]
            )
            for y, run, most, reach, *apart in tensors
        ]
        usual, most = [x for x in tensors if not x.reach], self.whole_bits()
        for x in usual if not self.settings.rooms and ring_bound(usual, 1).bit_length() + 3 > most else ():
            x.reach = most
        kinds = {reach: [x for x in tensors if x.reach == reach] for reach in [None, *(x.reach for x in tensors)]}
        for x in tensors:  # Its runs are dealt to so many sums that the test keeps it within reach, a share to each.
            x.parts = next(
                n for n in range(1, 65) if not x.reach or ring_bound(kinds[x.reach], n).bit_length() + 3 <= x.reach
            )
            x.share = ceil_div(x.runs, x.parts)
            x.first, end = end, end + x.parts * x.share
        with p.tag("whole"):
            sizes = [
                self.largest(int(n))
                for n in (
                    max((x.y.axes["col"] for x in tensors), default=0),
                    max((x.run for x in tensors), default=0),
                    end,
                )
            ]
            self.common_toss(self.settings.draw_work)
            self.risk("subset sums", 2**-RING_BITS)
            b = [self.toss_bytes(n * length // 8).reshape(i=n, byte=length // 8) for n, length in zip(sizes, LENGTHS)]
            (words, extent), *narrow = self.commit_sums(p.copy, *(self.ring_sums(own, b) for own in kinds.values()))
            self.whole_range = max(self.whole_range or 0, 4 * extent, *(4 * n for _, n in narrow))
            assert self.whole_range * self.whole_factor < PRIME
            self.common_toss(self.settings.work + 4)
            self.risk("subset sums", words.size / PRIME)
            x = self.common_coins(i=2).slice("i", 0, 1)  # Lean's rule takes a pair.
            p.work(self.settings.work)
            self.count_round(self.settings.work)
            on_card = self.coins(card=self.cards)
            self.last_whole = dict(sums={None: (words, extent, None)}, b=b, x=x, on_card=on_card, cuts=tensors)
            powers = p.powers(p.field("powers", i=words.size), p.const([1]), x=x)
            self.term(words, on_card.by_card("card"), powers.reshape(**words.axes), scale=-1)
            with p.clear_lines():
                on_col, low, high = self.last_whole["weighed"] = [
                    p.weigh(bits, powers.slice("i", 0, length), i=n) for bits, n, length in zip(b, sizes, LENGTHS)
                ]
            for t in tensors:
                t.high = high.slice("i", t.first, t.runs)
            for (more, n), own in zip(narrow, [*kinds.values()][1:]):
                self.last_whole["sums"][own[0].reach] = more, n, (on_part := self.coins(part=own[0].parts))
                self.term(
                    more.reshape(**on_part.axes, **powers.axes), on_card.by_card("card"), on_part, powers, scale=-1
                )
                for t in own:
                    t.high = p.sum(
                        "i", t.high, on_part.take("part", p.const([i // t.share for i in range(t.runs)], "list"))
                    )
            return on_card, [
                (t.high, low.slice("i", 0, int(t.run)), on_col.slice("i", 0, int(t.y.axes["col"]))) for t in tensors
            ]
