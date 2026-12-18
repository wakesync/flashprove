# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a tick spells, as a hashed table of the next (spec/PROTOCOL.md, section 9)."""

from functools import partial

from plan.engine import Table
from plan.equation import Pile, Point, Summand
from plan.program import PRIME, ceil_div, log2, round_up
from plan.waiting import Waiting

BITS, SECOND, ROWS = 126, 128, 256  # of a residue; where its second form begins
SIGNED = 2**120 // 255 * 128
GRAIN = 1024  # A long array begins at a multiple of this.
LONGEST = 3  # ticks from a page's root A to its own
SMALL = 2**21  # entries on a card
COEFS, MORE_WORK = 29, 4


class Section:
    """Each card's share of some arrays whose digits have the weights w."""

    def __init__(self, p, w, signed):
        self.p, self.w, self.signed, self.offset = p, w, signed, SIGNED * signed
        self.piles = self.numbers, self.known, self.weights = [
            Pile(p, name) for name in ("advised", "known", "weights")
        ]
        self.slots = []  # where each array lies
        for pile in self.piles:
            p.zero(pile.all)

    def grow(self, n, grain):
        first = round_up(self.numbers.size, grain)
        for pile in self.piles:
            pile.buffer.n = first + n
        return self.numbers.all.slice("i", first, n)

    def add(self, array, known=None):
        """Returns a step that takes weights on it. The verifier may have it as known."""

        def own(x):
            if dealt and x.size % p.cards:
                x, given = p.zero(p.field("padded", i=n * p.cards)), x
                p.copy(x.split("i", **given.axes), given)
            return x.reshape(row=1, col=n, card=p.cards).by_card("card") if dealt else x.reshape(row=rows, col=n)

        p, dealt = self.p, not array.per_card
        n = ceil_div(array.size, p.cards) if dealt else [1, *array.axes.values()][-1]
        rows = 1 if dealt else array.size // n
        pitch = 2 ** log2(n) if rows > 1 else n
        slot = (
            self.grow(rows * pitch, min(2 ** log2(rows * pitch), GRAIN)).reshape(row=rows, col=pitch).slice("col", 0, n)
        )
        self.slots.append((array, slot.offset, rows, pitch, n, dealt))
        p.copy(slot, own(array))
        p.copy(slot.but(buffer=self.known.buffer), own(known or array))
        return lambda weights: p.sum(slot.but(buffer=self.weights.buffer), own(weights), add=True)

    def spelled(self):
        return self.p.spell(self.numbers.all, self.w, self.signed)


def on_planes(p, w):
    """The form of a residue's digits under w."""
    out, width = p.zero(p.field("weights", row=ROWS)), SECOND // w.size
    powers = p.const([(i < BITS) << i % width for i in range(SECOND)], digit=SECOND // width, bit=width)
    p.sum(out.split("row", **powers.axes), powers, w.reshape(digit=w.size))
    return out


class Page:
    """One tick's advice."""

    def __init__(self, engine):
        self.e, self.p, self.A = engine, engine.p, 64 if engine.p.toy else 1024
        self.sections, self.made = {}, {}
        self.late = None  # the equation whose residues these are
        self.rules, self.weighed = [], []  # steps that join more, once all weights have come; the tables that it weighs
        self.awaits = []  # tests, each true while a term may come after the next reduce

    def section(self, w, signed=False):
        key = w.buffer, w.offset, w.size, signed
        if key not in self.sections:
            self.sections[key] = Section(self.p, w, signed)
        return self.sections[key]

    def spell(self, array, w, signed=False, **verifiers):
        key = (section := self.section(w, signed)), array.buffer, array.offset, array.card, array.size
        if key not in self.made:
            take = section.add(array, **verifiers)
            self.made[key] = self.p.waiting.source(self.p.spell(array, w, signed), take)
        return self.made[key].reshape(**array.axes)

    # The table and its test

    def lay(self):
        p, A, chunks = self.p, self.A, 0
        self.residues = [*self.sections.values()]
        for s in self.sections.values():
            s.grow(0, 32 * A)
            s.chunks = "j1", chunks, s.numbers.size // (32 * A)
            s.axes, chunks = dict(j1=s.chunks[2], a=A, lane=32), chunks + s.chunks[2]
        t = self.table = Table(
            p,
            "late advice",
            *((chunks, A, 2), 1, SECOND) if self.e.settings.halved else ((chunks, A, 1), 1, SECOND + BITS),
        )
        t.aside, q = True, self.late.q
        parts = [{"in": s.numbers.buffer.name, "signed": s.signed} for s in self.sections.values()]
        p.emit(
            "advice",
            {"out": t.planes.buffer.name, "q": q.spot(), "sections": parts},
            [q, *(s.numbers.all for s in self.sections.values())],
            [t.planes],
            can="p",
        )
        return t

    def point(self, equation):
        """Fresh coins, and their eq on (card, chunk), on a and on the lanes."""
        p, low, chunks = self.p, log2(32 * self.p.cards), self.table.shape[0]
        point = Point(p, p.note("singles", equation.coins(apart=True, round=low + log2(self.A) + log2(chunks))))
        equation.risk("advice", point.r.size / PRIME)
        on_card, on_chunk = point.eq(0, card=p.cards), point.eq(low + log2(self.A), j1=chunks)
        return (
            point,
            p.sum("card j1", on_card, on_chunk) if p.cards > 1 else on_chunk.reshape(card=1, j1=chunks),
            point.eq(low, a=self.A),
            point.eq(low - 5, lane=32),
        )

    def on_residues(self, on_chunk):
        chunks = self.table.shape[0]
        return self.p.sum("j1", on_chunk.by_card("card"), self.p.const([True] * chunks, j1=chunks))

    def test(self):
        e, p, late, A = self.e, self.p, self.late, self.A
        with p.late():
            point, *weights = self.point(p.note("resume_late", late))
            p.note("pause_late", late)
        on_chunk, wa, wl = weights
        sums = p.zero(p.field("digit sums", True, j1=self.table.shape[0], j=COEFS - 7))
        for s in self.residues:
            spots = {"out": sums.slice(*s.chunks), "in": s.numbers.all, "wa": wa, "wl": wl}
            p.emit(
                "digitsum",
                {key: x.spot() for key, x in spots.items()} | {"chunks": s.chunks[2], "A": A, "signed": s.signed},
                [s.numbers.all, wa, wl],
                [sums],
                can="p",
            )
        bits = p.binary(p.field("bits", True, j1=self.table.shape[0], digit=8, bit=16), on_chunk.by_card("card"), 0)
        by_digit = p.sum("digit j", sums, p.sum("j1 digit", bits, p.const([2**b for b in range(16)], bit=16)))
        places = p.const([i == COEFS for i in range(2 * COEFS)]).substitute(
            "i", COEFS, coef=(COEFS, 1), digit=(8, -1), j=(COEFS - 7, -1)
        )
        S = p.send(p.sum(p.field("advice test", coef=COEFS), by_digit, places))
        p.note("advice_test", self, r=point.r)
        e.bytes["rounds"] += 16 * COEFS

        with p.late():
            left = p.sum("", late.reduced(S), p.const([-(1 << 16 * j) for j in range(COEFS)], coef=COEFS))
            halves = point.eq(log2(256 * p.cards), run=32 * A // 256), point.eq(
                log2(p.cards), i=256
            )  # These part no short row of an array.
            for s in self.residues:
                p.sum(
                    left,
                    s.known.all.reshape(j1=s.chunks[2], **halves[0].axes, i=256),
                    on_chunk.slice(*s.chunks).by_card("card"),
                    *halves,
                    add=True,
                )
                p.sum(left, on_chunk.slice(*s.chunks), scale=s.offset, add=True)
            e.advice.check(left)

        e.work(e.settings.work + MORE_WORK)
        powers = p.powers(
            p.field("powers", coef=COEFS), p.const([1]), x=(Y := e.coins(apart=True, i=2).slice("i", 0, 1))
        )
        p.note("advice_point", self, Y=Y)
        e.risk("advice", COEFS / PRIME)
        with p.clear_lines():
            spelled = self.spelled = [p.spell(x, powers.split("coef", digit=8)) for x in weights]
        self.rules += [partial(self.join_sum, S, powers, *spelled), self.join_range]

    # Joins, and claims on the table

    def claim(self, *weights):
        *theta, on_rows, wa, wl = weights
        return self.e.claim(
            t := self.table, [*theta, on_rows.split("row", j2=2, row=t.R) if t.shape[2] > 1 else on_rows], wa, wl
        )

    def join_sum(self, S, powers, on_chunk, wa, wl):
        p, coin = self.p, self.e.coins()
        self.e.constant(coin, S, powers, scale=-1)
        return coin, self.claim(coin, self.on_residues(on_chunk), on_planes(p, powers.split("coef", digit=8)), wa, wl)

    def join_range(self):
        e, p, powers = self.e, self.p, [2**b for b in range(BITS)]
        (self.of_range, on_chunk, wa, wl), coin = self.point(e), e.coins()
        form = p.copy("row", p.const([*powers, 0, 0, *(-x for x in powers[:-1]), powers[-1], 0, 0], row=ROWS))
        with p.clear_lines():
            q = self.q = p.spell(self.late.q, p.const([1, 2**64]))
        p.sum(form.at(row=SECOND + BITS - 1), q, scale=-1, add=True)
        for s in (s for s in self.residues if s.signed):
            e.constant(coin, on_chunk.slice(*s.chunks), scale=-SIGNED)
        return coin, self.claim(coin, self.on_residues(on_chunk), form, wa, wl)

    def gather(self):
        """Yields its summands, and then claims what they leave."""
        e, p, t, sections = self.e, self.p, self.table, self.sections.values()
        joined = [join() for join in self.rules]
        p.waiting.join()
        p.frozen.update(s.weights.buffer for s in sections)
        summands = [
            Summand(*([x.reshape(j1=s.chunks[2], i=32 * self.A)] for x in (s.weights.all, s.spelled())))
            for s in sections
        ]
        p.note("advice_joins", self, joined=joined, summands=summands)
        yield summands
        theta = p.field("theta", True, j1=t.shape[0], row=ROWS)
        for s, summand in zip(sections, summands):
            on_chunk, form = p.sum("j1", summand.coefs[0], summand.eq("j1")), on_planes(p, s.w)
            p.sum(theta.slice(*s.chunks), summand.eq_card, on_chunk, form)
            if s.signed:
                e.constant(p.sum("", on_chunk), s.w.reshape(i=16).slice("i", 0, 15), scale=-128)
        p.note(
            "advice_gathered",
            self,
            taken=self.claim(theta, summand.point.eq(5, a=self.A), summand.point.eq(0, lane=32)),
        )


class Advice:
    """The engine's pages: the newest, those that wait, and those that this tick gathers."""

    def __init__(self, engine):
        self.e, self.p, self.page, self.hashed, self.due = engine, engine.p, Page(engine), [], []
        self.riders = []  # steps that yield summands for the next reduce
        self.lasting = set()  # the names of tables and commitments that stay open to the end
        self.p.waiting = Waiting(self.p)

    @property
    def pending(self):
        return self.page.sections or self.hashed

    # Claims whose weights are spelled, as the engine takes them

    def check(self, left):
        self.p.check(left)

    def riding(self, key, public, secret):
        self.p.note("ride", key, s=(s := Summand(public, [secret])))
        return s

    def dense_claim(self, t, theta, v, values):
        def ride():
            bits = self.p.values(
                self.p.ints("bits", 1, **dict(zip(("j1", "a", "j2"), t.shape)), row=t.R, lane=32), t.planes, t.R, [1]
            )
            yield [s := self.riding(theta, [theta, v], bits)]
            self.p.note(
                "rode",
                theta,
                taken=self.e.claim(t, [s.coefs[0], s.eq_card, *map(s.eq, theta.axes)], s.eq("a"), s.eq("lane")),
            )

        if t.name in self.lasting and t.state == "open" and 32 * t.planes.size <= SMALL:
            return self.riders.append(ride()) or theta
        self.page.weighed.append(t.pieces)
        return self.e.dense_claim(t, theta, v, values)

    def claim_rows(self, c, part, matrix, a, b, by_column=None, on_limb=None):
        def ride():
            p = self.p
            x = (
                p.limbsums(matrix.reshape(row=matrix.size, col=1), on_limb).reshape(**matrix.axes)
                if on_limb
                else matrix
            )
            yield [s := self.riding(a, [a, b], x)]
            p.note("rode", a)
            self.e.claim_rows(c, part, p.sum("row", s.coefs[0], s.eq_card, s.eq("row")), s.eq("col"), None, on_limb)

        if c.keep in self.lasting and matrix.size <= SMALL:
            return self.riders.append(ride()) or a
        self.page.awaits.append(lambda: c.claims)
        self.e.claim_rows(c, part, a, b, by_column, on_limb)

    def claim_words(self, words, weights, parts):
        """The words are those of some arrays in sheets, one after the other."""

        def ride():
            yield [s := self.riding(words, [weights], words)]
            for i, part in enumerate(parts):
                self.e.term(
                    part.reshape(i=part.size), s.coefs[0], s.eq_card, s.eq("i").slice("i", i * part.size, part.size)
                )

        self.riders.append(ride())

    def hurries(self, t):
        """An old page doesn't wait for the sheet of u: the prover would hold all of its root A for another tick."""
        return any(t in page.weighed and page.last <= self.e.ticks_begun for page in self.ripe)

    def ride_u(self, t, on_chunk, wa):
        e, p = self.e, self.p
        with p.tag("advice"):
            s = Summand([e.on_blocks(wa)], [p.sum("block i", on_chunk, t.u)])
            p.note("ride_u", t, s=s)
            e.sumcheck([s])
            e.term(t.u, s.coefs[0], s.eq_card, on_chunk, s.eq("block"), s.eq("i"))
        self.gather(folded=[t])

    # In a tick

    def before_root_A(self):
        """Returns more tables to tick, and to hash."""
        self.p.waiting.join()
        with self.p.tag("advice"):
            laid = [self.page.lay()] if self.page.sections else []
        self.hashed += [self.page] * len(laid)
        self.page.last = self.e.ticks_begun + LONGEST
        gathered, self.due, self.ripe = (
            self.due,
            [],
            [page for page in self.hashed if not any(test() for test in page.awaits)],
        )
        return [page.table for page in gathered], laid

    def after_root_A(self):
        page, self.page = self.page, Page(self.e)
        if page.late:
            with self.p.tag("advice"):
                page.late.work(page.late.settings.work + MORE_WORK)
                page.test()

    def reduce(self, sheet):
        riders, self.riders = self.riders, []
        self.e.reduce(sheet, False, [s for step in riders for s in next(step)])
        self.gather(riders)

    def gather(self, riders=[], folded=()):
        """A table's last weights come in the next tick, unless its term on u has had a sum-check: then it is folded."""
        pages = [
            page
            for page in self.ripe
            if page in self.hashed
            and all(t in folded or t.state == "closed" and t not in self.e.kinds(self.e.tick) for t in page.weighed)
        ]
        self.hashed, self.due = [page for page in self.hashed if page not in pages], self.due + pages
        with self.p.tag("advice"):
            if gathers := [self.p.note("gather", page).gather() for page in pages]:
                self.e.sumcheck([s for step in gathers for s in next(step)])
            for step in riders + gathers:
                next(step, None)
