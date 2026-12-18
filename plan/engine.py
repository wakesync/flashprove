# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables of bits and their ticks (spec/PROTOCOL.md, section 7).

The engine knows nothing of a function's rules. Its caller holds terms of its own, and hands each
of them over by constant(), sumcheck(), claim() or claim_rows(). A proof reads:

    hash(tables)        commit free tables
    begin_tick(tables)  step 1, and the engine's share of step 2
    ...                 the caller joins its rules and moves its terms down to claims: steps 2 and 3
    end_tick()          steps 4 to 7
    finish()            after as many ticks as needed
"""

import math
from collections import Counter
from dataclasses import replace
from functools import cache, partial
from types import SimpleNamespace

from plan import matrices
from plan.commitments import Commitments, Sheet, factors
from plan.draws import Toss, Waiting
from plan.equation import Pile, Point, Summand
from plan.indexed import Index
from plan.places import Places
from plan.rooms import solid_axes
from plan.program import PRIME, ceil_div, log2, round_up
from plan.early_rows import GRAM_TRACK

PRICES, LAST_PRICES = (2, 2), (
    6,
    130,
)  # prices for a bit of Y and of a copy; in the last tick they are plain words


class Table:
    """A table of bits: place = (j1 A + a) J2 + j2 and row = slot x width + plane, rounded up to 'align' rows.

    shape is (J1, A, J2), and its product a multiple of the cards. An entry rule is a pair of
    forms whose product is 0, or several pairs whose products add up to 0; a form is {plane: coefficient}, with its constant under None.
    The engine rules unused rows to be 0.

    .planes is the array on (place, row) that the pass writes. A copy is a Table of shape (J1, A, 1) with
    .source and .drawn (a list on "place"). A wide copy ticks
    as its .pieces, and its slots may then end in planes of zeros.

    A coded table has in .coded the .coefs of the forms that its binary root takes, and their .planes (binary.py).
    """

    def __init__(self, program, name, shape, slots, width, rules=(), planes=None, align=4, coded=None):
        self.name, self.shape, self.slots, self.width, self.rules = name, tuple(shape), slots, width, list(rules)
        self.align = align
        self.places, self.R = math.prod(shape), round_up(slots * width, align)
        self.chunks = {"j1": shape[0], "j2": shape[2]}
        self.planes = solid_axes(
            (planes or program.planes(name, self.places, self.R)).reshape(place=self.places, row=self.R)
        )
        self.places = self.planes.axes["place"]
        self.words, self.coded = None, coded  # if it is hashed
        self.pieces = self  # the same bits, as the table that ticks
        self.whole = None  # the copy whose pieces these are
        self.aside = False  # for plan/moves
        self.keeps_chunks = False  # whether its copy must have the same j1
        self.grain = 0  # If set, a run of its copy has a divisor of so many chunks.
        self.tenancy = None  # see tenants.py
        self.claims, self.dense_claims = {}, []
        self.late_claims = 0  # that bring their own row values, after root C
        self.state = "open"  # then "ticking", then "closed"

    def by_slot(self, array):
        return array.split("row", slot=self.slots, plane=self.width) if "row" in array.axes else array


class Engine(Places, Commitments):
    """All of a tick but its roots B and C and its row weights, which short.py adds."""

    advice = None  # see advice.py
    second_bits = 3  # more bits of positions on the second stack
    kept = ()  # the names of weights that it opens itself
    copy_runs = 8  # A large copy's j1 is a multiple of this.

    def __init__(self, program, **settings):
        super().__init__(program, **settings)
        self.tick = None  # the tick under way
        self.before = None  # the tick before it
        self.waiting = set()  # tables with terms or words, which must still tick
        self.matrices = {}
        self.on_draws, self.tosses = Waiting(self), []
        self.index = Index(self)
        self.distance = 0  # bounds the statistical distance of hiding

    def report(self):
        return (
            super().report()
            + (f"\nhiding: statistical distance under 2^{math.log2(self.distance):.1f}" if self.distance else "")
            + (f"\nindex: slots {sorted(x.slots for x in self.index.picked)}" if self.index else "")
        )

    def is_paged(self, table):
        return False

    def claim(self, table, theta, wa, wl, side=None):
        """Takes theta x wa x wl x the table's bits, at any time before its end_tick. theta is an array or
        a list of factors, on any of (j1, j2, row), the card and axes to be summed away; a factor may
        have (slot, plane) in place of row. wa and wl are shared runs of A and 32 entries. Claims with
        the same wa and wl (buffer and offset) cost as one."""
        whole, table = table, table.pieces
        assert table.state != "closed", f"a term reaches {table.name} after its tick"
        assert not (wa.per_card or wl.per_card)
        key = wa.buffer, wa.offset, wl.buffer, wl.offset
        if key not in table.claims:
            total = self.p.zero(self.p.field("theta", True, **table.chunks, row=table.R))
            table.claims[key] = SimpleNamespace(theta=total, wa=wa.reshape(a=table.shape[1]), wl=wl.reshape(lane=32))
        arrays = [table.claims[key].theta.reshape(**whole.chunks, row=whole.R), *factors(theta)]
        if any(a.axes.keys() & {"slot", "plane"} for a in arrays):
            arrays = map(whole.by_slot, arrays)
        with self.p.only(side):
            self.p.sum(*arrays, add=True)
        self.waiting.add(table)
        return table.claims[key]

    def dense_claim(self, table, theta, v, values):
        """Takes theta x v x the table's bits, with v shared and on (a, lane). The caller brings the row values."""
        t = table.pieces
        assert t.state != "closed", f"a term reaches {t.name} after its tick"
        assert t.state == "ticking" or t.words, f"a late claim reaches {t.name} before its planes are fixed"
        t.dense_claims.append(
            SimpleNamespace(theta=theta.reshape(**t.chunks, row=t.R), v=v, values=values.reshape(**t.chunks, row=t.R))
        )
        self.waiting.add(t)
        return t.dense_claims[-1]

    def begin_tick(self, tables, last=False, hash=()):
        """Returns the copies of the previous tick's prescribed tables. The caller joins their source's own
        rules on them; entry rules, links and the fold to u are the engine's. Root A also takes the tables in hash."""
        assert not self.tick and all(t.state == "open" for t in tables)
        self.index.commit_signs()
        if self.advice:
            more, laid = self.advice.before_root_A()
            tables, hash = [*tables, *more], [*hash, *laid]
        before, self.ticks_begun = self.before, self.ticks_begun + 1
        copies = {copy.pieces: copy for copy in before.copies} if before else {}
        tick = self.tick = SimpleNamespace(tables=[*tables, *copies, *([before.Y] if before else [])], last=last)

        # 1. Root A
        self.check_sums(tick)
        if hashed := [copy for copy in copies if not copy.words] + ([] if last else [tick.Y, *hash]):
            self.hash(hashed, riders=True)
        self.p.note("ticking", self.p.note("root_A", tick))
        with self.p.tag("gram"):
            self.start_reading(tick)

        # 2. The links, and the rules that tie the copies to their sources
        with self.p.tag("links"):
            for t in tick.tables:
                t.state = "ticking"
                if t.words:
                    self.link(t, copies.get(t))
        if self.advice:
            self.advice.after_root_A()
        return [copy for copy in copies.values() if copy.source]

    def end_tick(self, after_readings=lambda: None, with_lanes=lambda: None):
        """Returns what the next begin_tick will, so that the caller can gather at the drawn places early."""
        p, tick = self.p, self.tick
        for t in tick.tables:
            t.state = "closed"
        self.waiting -= set(tick.tables)
        with p.tag("gram"):
            self.read_claims(tick)  # 4
            self.read_tables(tick)  # 5
            after_readings()
        with p.tag("open"):
            sheet = Sheet(p, "u", grain=self.u_grain)
            self.hide(sheet)
            tick.u = sheet.add(side=tick.sides, place=tick.numbers // self.cards)
            self.add_folds(sheet)  # earlier commitments are folded by now, so that root E can hold the folds
        with p.tag("lanes"):
            self.bind_lanes(tick, sheet, with_lanes)  # 6
        with p.tag("open"):
            self.open_columns(self.folded)
        with p.tag("draw"):
            self.tick, self.before = None, tick
            self.draw_copies(tick)  # 7
        with p.tag("open"):
            self.open_folded()
        return [copy for copy in tick.copies if copy.source]

    def finish(self):
        """The last tick and the last commitments. The caller's own last tick must have no prescribed table;
        it may be begin_tick([])."""
        assert not self.tick
        self.running.ending = not (self.settings.tape or self.settings.tenants)
        with self.p.tag("finish"):
            while self.advice and (
                self.advice.pending or self.advice.due
            ):  # In the last tick the advice would go into plain words.
                self.begin_tick([])
                self.end_tick()
                assert not self.advice.pending, "advice waits for a term"
            if self.before:
                assert not any(copy.source for copy in self.before.copies), "copies still need their rules"
                if (s := self.settings).tape:
                    self.settings = replace(s, pool=s.pool + s.closing_masks)
                self.begin_tick([], last=True)
                self.end_tick()
            assert not self.waiting, f"never ticked: {[t.name for t in self.waiting]}"
            self.open_all()

    # Step 1

    def check_sums(self, tick):
        p = self.p
        places, widest = sum(t.places for t in tick.tables), max(t.R for t in tick.tables)
        sum_price, copy_price = LAST_PRICES if tick.last else PRICES
        sum_price *= places * widest / sum(t.planes.size for t in tick.tables)  # Y is as wide as the widest table
        sides = tick.sides = 1 if tick.last else min(self.settings.sides, self.cards, 2)
        places = self.number_places(tick)
        pick = partial(matrices.pick, rungs=[x for x in matrices.ladder() if x.g <= self.settings.group])
        if self.settings.reuse:
            pick = partial(pick, reuse=True)
        x = tick.matrix = self.index.pick(pick, places, widest, p.toy, round(sum_price, 1), copy_price)
        if not x.certified:
            p.header["uncertified"] = True
        x = x.widened()
        with p.tag("sums"):
            if self.index.rested(x) or x not in self.matrices:
                self.matrices[x] = [self.index.matrix(p, x, side) for side in range(x.sides)]
            tick.stack, tick.wide = self.matrices.pop(x), x
            self.matrices = dict([*self.matrices.items(), (x, tick.stack)][-self.settings.matrices :])
            tick.K = tick.stack[:sides]

            # A place of Y holds one check sum of several rows, as many as fit without widening the next tick.
            step = 4 // math.gcd(4, x.width)
            most = max(
                step, min(widest, self.settings.widest_sums, self.settings.widest_rider) // x.width // step * step
            )
            J2 = ceil_div(
                widest, min(range(most, most // 2, -step), key=lambda n: ceil_div(round_up(widest, n), 32))
            )  # The prover adds 32 rows at a time.
            slots = round_up(ceil_div(widest, J2), step)
            tick.rows, width = J2 * slots, x.width
            if widest <= min(self.settings.widest_sums, self.settings.widest_rider) and not tick.last:
                tick.rows, J2, slots, width = (
                    widest,
                    x.width,
                    widest,
                    1,
                )  # Places are then full, and may end inside a number.
            hashed = x.m * x.hashed // 16 // sides
            Y = tick.Y = Table(
                p, "check sums", (1, round_up(hashed, self.cards // math.gcd(self.cards, J2)), J2), slots, width
            )
            if spare := Y.places - hashed * J2:
                p.copy(Y.planes.slice("place", hashed * J2, spare), p.zero(p.planes("zeros", spare, Y.R)))
            n = max(n for n in range(step, 384 // x.width + 1, step) if tick.rows % n == 0)
            tick.held = SimpleNamespace(shape=(1, x.m // sides - hashed, tick.rows // n), slots=n)
            tick.held.planes = p.planes("held sums", math.prod(tick.held.shape), n * x.width)
            tick.grams = Pile(p, "G")
            tick.listed = self.listed(tick)
            p.sums(
                Y.planes,
                tick.K,
                [(t.planes, t.G, t.shape[0]) for t in tick.listed],
                tick.rows,
                hashed=x.hashed,
                held=tick.held.planes,
            )
            self.numbered_line(tick)
            tick.powers = [2**b for b in range(x.width)]
            if tick.last:
                Y.words = self.commit_plain(Y.planes, Y.shape[1], slots, x.width)

    def listed(self, tick):
        """The tables as the prover's instructions list them."""
        for t in tick.tables:
            t.G = tick.grams.add(row=t.R, col=t.R)
        return tick.tables

    def kinds(self, tick):
        """Those with a G."""
        return tick.tables

    def table_made(self, t):
        pass

    # Step 2

    def folds_to_u(self, copy, on_run, wa):
        """Joins that a copy folds to u at the drawn places. Returns the weights on them."""
        on_place, before = self.p.sum("j1 a", on_run, wa).reshape(place=copy.places), self.before
        coin = copy.coin = self.minus_u(copy.draws, on_place, on_run, wa)
        taken = self.claim(copy, [coin, before.eq_card, on_run, self.source_rows(copy, before.lam)], wa, before.eq_lane)
        self.p.note("folds_to_u", copy, taken=taken)
        return on_place

    def source_rows(self, copy, on_row):
        """Weights on a table's rows, moved to the same rows of its copy."""
        out = self.p.zero(self.p.field("weights", row=copy.R))
        self.copy_rows(copy, out, max((d.table for d in copy.draws), key=lambda t: t.R), on_row)
        return out

    def copy_rows(self, copy, out, source, rows):
        """Moves an array on the rows of a source to the same rows of its copy."""
        if copy.source and copy.width > source.width:
            self.p.copy(copy.by_slot(out).slice("plane", 0, source.width), source.by_slot(rows))
        else:
            n = min(source.R, copy.R)  # A copy in pieces may lack the source's rows of zeros.
            self.p.copy(out.slice("row", 0, n), rows.slice("row", 0, n))

    def minus_u(self, draws, on_place, *factors):
        """Half of the rule that a copy folds to u: takes -coin x on_place x (u at the drawn places). Returns the coin."""
        coin = self.p.note("minus_u", self.coins(side=self.before.sides))
        draws[0].toss.minus_u(draws, coin, factors or [on_place])
        return self.own_side(coin)

    def at_side(self, array):
        """Gives each card its side's part of a shared array."""
        if array.axes["side"] == 1:
            return array.at(side=0)
        return array.take(
            "side",
            self.p.const([2 * k // self.cards for k in range(self.cards)], "list", card=self.cards).by_card("card"),
        )

    def own_side(self, array):
        return self.p.copy(own.axes, own) if (own := self.at_side(array)).picks else own

    # Steps 4 and 5

    def start_reading(self, tick):
        """The subsets are drawn at once, so that the prover can read a table while steps 2 and 3 leave it idle."""
        self.draw_subsets(tick)

    def read_claims(self, tick):
        """Nothing needs the subset sums or the row values before root C."""
        p, tick.readings = self.p, Sheet(self.p, "G and z")
        p.join(GRAM_TRACK)
        with p.aside(GRAM_TRACK):
            for t in tick.tables:
                self.read_table(tick, t)

    def read_table(self, tick, t):
        t.z = tick.readings.add(
            claim=1 + len(t.claims) + t.late_claims + len(t.dense_claims), **t.chunks, row=t.R
        )  # number 0 is for the subset sums
        self.read_subsets(tick, t, [(c.wa, c.wl, t.z.at(claim=i)) for i, c in numbered(t)])

    def read_tables(self, tick):
        p = self.p
        p.join(GRAM_TRACK)
        self.test_planes(tick)
        for t in tick.tables:
            for i, c in numbered(t):
                c.z = t.z.at(claim=i)
                self.term(c.z, c.theta)
            for i, c in enumerate(t.dense_claims, 1 + len(t.claims)):
                self.term(p.copy(t.z.at(claim=i), c.values), c.theta)
            self.entry_rules(t)

    def entry_rules(self, t):
        """Joins each entry rule, summed over all entries, and that unused rows are 0."""
        p, used, R = self.p, t.slots * t.width, t.G.axes["row"]
        if used < R:
            self.term(diagonal(t.G).slice("row", used, R - used), coins := self.coins(row=R - used))
            p.note("unused_rows", t, coins=coins)
        if not t.rules:
            return

        count = 32 * self.cards * t.places * t.slots
        for rule in t.rules:
            assert (
                count
                * sum(sum(map(abs, f.values())) * sum(map(abs, g.values())) for f, g in zip(rule[::2], rule[1::2]))
                < PRIME
            ), "an entry rule could wrap"
        *columns, weights = gram_cells(
            tuple(
                (i, tuple(f.items()), tuple(g.items()))
                for i, rule in enumerate(t.rules)
                for f, g in zip(rule[::2], rule[1::2])
            ),
            R,
        )
        rules, where = (p.const(column, "list") for column in columns)
        coins = self.coins(rule=len(t.rules))
        p.note("entry_rules", t, coins=coins)
        by_slot = t.G.reshape(cell=t.G.size).substitute("cell", slot=(t.slots, t.width * (R + 1)), cell=(t.G.size, 1))
        self.term(by_slot.take("cell", where), coins.take("rule", rules), p.const(weights))
        constants = [sum(f.get(None, 0) * g.get(None, 0) for f, g in zip(rule[::2], rule[1::2])) for rule in t.rules]
        factors, places = self.count_places(t)
        self.constant(
            coins, p.const(constants, rule=len(constants)), *factors, scale=64 * self.cards * places * t.slots
        )

    def count_places(self, t):
        """As factors and a number."""
        return [], t.places

    # Step 6

    def bind_lanes(self, tick, sheet, beside):
        r, *left = self.fold_lanes(tick, tick.u, beside)
        self.commit_sheet(sheet)
        self.p.note("root_E", tick)
        self.lane_weights(tick, r)
        self.check_u(tick)
        self.terms_left(tick, *left)

    def share_out(self, tick, u):
        for t in tick.tables:
            t.u = self.part_of_u(t, u)

    def for_lanes(self, tick, t):
        return (
            t.planes,
            t.shape,
            t.k,
            t.omega,
            *self.dense_weights_of(t, tick.on_subsets),
            [(c.wa, c.wl) for c in t.claims.values()],
        )

    def fold_lanes(self, tick, u, beside):
        p, cards, work, error = self.p, self.cards, self.settings.lanes_work, fold_error(tick)
        lam, on_card = self.row_weights(tick)
        tick.lam, sides, held = lam, tick.sides, tick.held
        self.share_out(tick, u)
        masks, weights = self.masks(i=12 + 2 * log2(cards // sides))
        given = [self.for_lanes(tick, t) for t in tick.listed]
        beside()
        if p.waiting:
            p.waiting.join()  # The fold needs the memory.
        r, coef = p.lanes(work, given, lam, on_card, u, masks, weights, self.phi, sides, held.along)
        self.numbered_line(tick)
        for chance, elements in [(1 / PRIME, 1)] + [(error, 2 + held.at.axes["sample"])] * r.size:
            self.count_round(work, elements)
            self.risk("lanes", chance)
        tick.r = r
        p.note("lanes", tick, masks=masks, work=work)
        return r, coef, on_card

    def lane_weights(self, tick, r):
        p, cards, sides, point = self.p, self.cards, tick.sides, Point(self.p, r)
        eq_card = tick.in_side = point.eq(5, card=cards // sides)
        tick.eq_card = p.copy("side card", eq_card.repeat(side=sides)).reshape(card=cards).by_card("card")
        tick.eq_lane = p.copy("high low", point.eq(0, low=8, high=4)).reshape(lane=32)

    def check_u(self, tick):
        """Joins that u K + (the sum of the row weights) d is the fold of Y. Returns the coins."""
        p, sides, u, lam = self.p, tick.sides, tick.u, tick.lam
        self.work(self.settings.query_work)
        zeta, Y = self.index.zeta(tick, tick.Y.shape[1]), tick.Y
        on_side = self.coins(side=sides)
        on_sum, first = p.field("weights", place=tick.matrix.m), 0
        v, on_held = tick.matrix.hashed, self.join_samples(tick.held, tick.r)
        for n in tick.matrix.sums:  # each side holds half of a dealing's check sums
            out, blocks = (
                on_sum.slice("place", first, n).reshape(side=sides, block=n // 16 // sides, l=16),
                first // 16 // sides,
            )
            for start, count, factors in (0, v, [zeta, on_side]), (v, 16 - v, [on_held]):
                own = (
                    factors[0]
                    .slice("place", blocks * count, out.axes["block"] * count)
                    .split("place", block=out.axes["block"], l=count)
                )
                p.sum(out.slice("l", start, count), own, *factors[1:])
            first += n
        self.index.join(tick, on_side, on_sum)
        minus = p.sum("row", self.own_side(on_side), lam, scale=-1)
        if tick.last:
            p.copy(taken := self.word_term(Y.words, tick.eq_card, self.on_plain(minus, tick.eq_lane)), zeta)
            Y.words.done = True
        else:
            on_bit = p.sum("row i", minus, p.const(tick.powers))
            taken = self.claim(Y, [tick.eq_card, on_bit.reshape(j2=Y.shape[2], row=Y.R)], zeta, tick.eq_lane)
        self.rule_absent(tick)
        p.note("check_sums", tick, zeta=zeta, on_side=on_side, taken=taken)
        return zeta, on_side

    def terms_left(self, tick, coef, on_card):
        """By the instruction "lanes"."""
        p, tables, sides, eq_card = self.p, tick.tables, tick.sides, tick.in_side
        on_cards = tick.on_side = p.sum("side", coef, on_card.reshape(side=sides, **eq_card.axes), eq_card)
        bound = cache(lambda v: p.sum("a", v, tick.eq_lane))
        on_subsets = bound(tick.on_subsets)
        for t in tables:
            on_chunk = p.sum("side j1 j2", on_cards, t.omega)
            padded = self.subsets_left(tick, t, on_subsets, on_chunk)  # v, with its lanes bound
            wa = padded.slice("a", 0, t.shape[1])
            for i, c in numbered(t):
                p.sum(wa, p.sum("", t.on_claim.at(claim=i), c.wl, tick.eq_lane), c.wa, add=True)
            early = self.advice and self.advice.hurries(t) and p.zero(p.field("weights", **wa.axes))
            for i, c in enumerate(t.dense_claims, 1 + len(t.claims)):
                p.sum(early or wa, t.on_claim.at(claim=i), bound(c.v), add=True)
            if early:
                self.advice.ride_u(t, p.sum("side j1 j2", on_cards, t.omega), early)
            self.weigh_kind(tick, t, coef, on_cards)
            self.term_by_place(t, on_chunk, padded)

    def weigh_kind(self, tick, t, coef, on_cards):
        self.p.copy(self.weight(t.u, 2), self.p.sum("", coef, t.k.at(i=0)))  # Its squares have no other term.
        self.term(t.u, coef, t.k.at(i=1))

    def dense_weights_of(self, t, v):
        """A table's v and mix for "lanes", which knows of one dense weight."""
        if not t.dense_claims:
            return v, t.on_claim
        p, mix = self.p, self.p.copy("claim", t.on_claim)
        v = p.sum("a lane", t.on_claim.at(claim=0), v.slice("a", 0, t.shape[1]))
        for i, c in enumerate(t.dense_claims, 1 + len(t.claims)):
            p.sum(v, t.on_claim.at(claim=i), c.v, add=True)
        p.sum(mix.at(claim=0))
        return v, mix

    def term_by_place(self, t, on_chunk, wa):
        self.term(t.u, on_chunk, self.on_blocks(wa))

    def on_plain(self, on_row, on_lane):
        return self.p.sum("row lane", on_row, on_lane).reshape(word=on_row.size * 32)

    # Step 7

    def draw_copies(self, tick):
        self.common_toss(self.settings.query_work)
        g = min(tick.matrix.g, self.settings.densest)
        self.risk("draws", (1 - 1 / g) ** (matrices.errors(tick.matrix.g) + 1))
        p, tick.copies = self.p, []
        self.tosses.append(Toss(self, tick, g))
        for t in (t for t in tick.tables if not t.words):
            tick.copies.append(self.copy_of(t, *self.draw([t], g)))
        kinds = {}
        for t in (t for t in tick.tables if t.coded):
            kinds.setdefault(repr((t.R, t.rules, t.coded.coefs)), []).append(t)
        for coded in kinds.values():
            t, (shape, draws), (pieces, zeros) = coded[0], self.draw(coded, g), self.cut(coded[0])
            copy = self.new_copy("coded tables", shape, 1 if zeros else pieces, t.slots, t.width, t.rules, t.align)
            copy.source, copy.draws = None, draws
            self.gather(copy)
            tick.copies.append(copy)
        for kind in dict.fromkeys(type(t.words) for t in tick.tables if t.words and not t.coded):
            hashed = [t for t in tick.tables if type(t.words) is kind and not t.coded]
            shape, draws = self.draw(hashed, g)
            R = max(t.R for t in hashed)
            pieces = (
                1
                if tick.last or R <= self.settings.widest_rider
                else ceil_div(R, self.settings.widest_rider // kind.grain * kind.grain)
            )
            width = round_up(ceil_div(R, pieces), kind.grain) if pieces > 1 else R  # a piece holds whole words
            copy = self.new_copy("hashed tables", shape, pieces, pieces, width)
            copy.source, copy.draws = None, draws
            self.gather(copy)
            if tick.last:
                self.last_copy(copy)
            else:
                tick.copies.append(copy)
        p.note("all_drawn", tick, g=g)

    def copy_of(self, t, shape, draws):
        pieces, zeros = self.cut(t)
        rules = t.rules + [({t.width + i: 1}, {None: 1}) for i in range(zeros)]
        copy = self.new_copy(t.name, shape, pieces, t.slots, t.width + zeros, rules, t.align)
        copy.source, copy.draws, copy.drawn = t, draws, draws[0].places
        self.gather(copy)
        return copy

    def cut(self, t):
        """The fewest pieces that make a table's copy narrow enough, and the planes of zeros that a slot then needs."""
        for pieces in (k for k in range(1, t.slots + 1) if t.slots % k == 0):
            slots = t.slots // pieces
            zeros = -t.width % (4 // math.gcd(4, slots)) if pieces > 1 else 0
            if slots * (t.width + zeros) <= self.settings.widest_rider:
                break
        return pieces, zeros

    def new_copy(self, name, shape, pieces, slots, width, rules=(), align=4):
        """Check sums are as wide as a tick's widest table, so a wide copy has each place cut into pieces."""
        cut = Table(
            self.p,
            f"copy of {name}",
            (*shape[:2], pieces),
            slots // pieces,
            width,
            rules,
            align=4 if pieces > 1 else align,
        )
        copy = Table(self.p, cut.name, shape, slots, width, rules, planes=cut.planes) if pieces > 1 else cut
        copy.pieces, cut.whole = cut, copy
        return copy

    def draw(self, tables, g):
        """Draws one place from each group of at most g. Returns the copy's shape, and a draw for each table."""
        return self.tosses[-1].draw(tables)

    def gather(self, copy):
        if any(d.table.R < copy.R for d in copy.draws) or copy.source and copy.width > copy.source.width:
            self.p.zero(copy.planes)
        for d in copy.draws:
            self.copy_rows(
                copy,
                copy.planes.slice("place", d.first, d.places.size),
                d.table,
                d.table.planes.take("place", d.places),
            )

    def last_copy(self, copy):
        """No tick follows, so this copy is committed one bit to a word, and its rules speak of the words."""
        p, tick = self.p, self.before
        words = self.commit_plain(copy.planes, copy.places, copy.R, 1)
        on_place = self.eq_coins(1, place=copy.places)

        fold = self.on_plain(tick.lam.slice("row", 0, copy.R), tick.eq_lane)
        p.sum(self.word_term(words, tick.eq_card, fold), self.minus_u(copy.draws, on_place), on_place)

        on_card = self.tie_last(copy, words)

        # x^2 - x = 0 for every word, padding included.
        w_row, w_place, w_word = (
            (self.coins if axis == "row" else self.eq_coins)(**{axis: n}) for axis, n in words.array.axes.items()
        )
        s = Summand([on_card, w_row, w_place, w_word], [words.array] * 2)
        p.note(
            "last_copy",
            copy,
            words=words,
            on_place=on_place,
            on_card=on_card,
            weights=[w_row, w_place, w_word],
            summand=s,
        )
        self.sumcheck([s])
        words.terms.append((p.sum("row place", w_row, w_place, scale=-1), on_card, w_word))
        words.terms.append((p.sum("row place", s.coefs[0], s.eq("row"), s.eq("place")), s.eq_card, s.eq("word")))
        words.done = True


def fold_error(tick):
    return (matrices.errors(tick.matrix.g) + 3) / PRIME


def numbered(table):
    return enumerate(table.claims.values(), 1)


def diagonal(G):
    return G.substitute("col", row=(G.axes["row"], 1))


@cache
def gram_cells(products, R):
    """Three lists: a rule, a cell of G and its weight. Step 6 tests only G's symmetric part, so a rule reads G[i, j] and G[j, i]."""
    cells = Counter()
    for rule, f, g in products:
        for i, c in f:
            for j, d in g:
                if planes := [plane for plane in (i, j) if plane is not None]:
                    cells[rule, planes[0] * R + planes[-1]] += c * d
                    cells[rule, planes[-1] * R + planes[0]] += c * d
    return *zip(*cells), list(cells.values())
