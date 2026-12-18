# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A tick's late equation, and the rule of the first equation that closes it (spec/PROTOCOL.md, section 8)."""

from contextlib import contextmanager, nullcontext
from dataclasses import replace
from fractions import Fraction
from functools import partial
from itertools import product
from types import SimpleNamespace

from plan.commitments import Sheet
from plan.draws import Waiting
from plan.engine import Table
from plan.equation import POINT_WORK, Equation, Pile
from plan.program import round_up
from plan.early_rows import GRAM_TRACK
from plan.rationals import LATE_BITS, PRIME

PRIMES = 2**117.8  # at least so many can be drawn
NOT_PRIME = 2**-193  # bounds the chance of a composite, or of the fallback
MASK_BITS, MASK_SLOTS = 352, 4
UNIT, WEIGHT_LIMB = Fraction(1, 2**133), 2**71  # of a bf16 number; the most that its one limb can be
WORDS, WORD_BYTES = 8, 9  # of a committed number
DEGREE = 80  # of the identity, at most
BITS = [2**b for b in range(32)]


def mask_table(engine):
    p = engine.p
    places = round_up(engine.settings.late_masks // MASK_SLOTS // p.cards, p.cards)
    planes = p.random(True, kind="planes", place=places, row=MASK_SLOTS * MASK_BITS // 32)
    return Table(p, "late masks", (places, 1, 1), MASK_SLOTS, MASK_BITS // 32, planes=planes)


class LateWaiting(Waiting):
    def add(self, step):
        def aged(age=self.e.age):
            self.p.note("waited", self.e, age=age)
            return [
                use._replace(table=self.p.sum(use.table.axes, use.table, self.e.since.at(age=age))) for use in step()
            ]

        super().add(aged)


class Late(Equation):
    """It takes terms as the engine does, from begin() to end(), in late lines. closing() then hands them to the engine.

    A sum-check multiplies all other terms by a number. A term's age is the count of sum-checks before it,
    and since[age] the product of the later ones' numbers."""

    gathered = 16

    def is_paged(self, table):
        return False

    def __init__(self, engine, masks, bits):
        """Draws the prime. The numerator of a rule's entry has at most so many bits."""
        self.e, self.p, self.cards, self.mask_table = engine, engine.p, engine.cards, masks
        self.settings = replace(engine.settings, work=engine.settings.work + 2)  # Its field is smaller.
        self.rounds, self.fresh, self.shares = engine.rounds, {}, {}
        self.on_tables, self.on_weights, self.on_numbers, self.carried, self.returned = {}, [], [], [], []
        self.sheet, engine.gathered = Sheet(self.p, "late numbers"), self.gathered
        self.on_draws, self.largest = LateWaiting(self), engine.largest
        assert bits <= 10_000, "an exact rule is longer than the audit counts"
        engine.work(engine.settings.draw_work)
        engine.risk("primes", bits // LATE_BITS / PRIMES + NOT_PRIME)
        engine.distance += NOT_PRIME + self.cards * masks.places * masks.slots * 2.0 ** (LATE_BITS + 1 - MASK_BITS)
        self.q = self.p.draw_prime()
        self.p.work(self.settings.work)  # Lean's rule for late coins wants the prime fixed.
        self.count_round(self.settings.work)

    def begin(self):
        p, t = self.p, self.mask_table
        self.total, self.since, self.used = p.zero(p.field("phi")), p.const([1], age=1), 0
        bits = p.values(p.ints("bits", 1, i=t.places * t.slots, bit=MASK_BITS), t.planes, t.R, [1])
        own = p.sum("i", bits, p.const([2**b for b in range(MASK_BITS)], bit=MASK_BITS))
        self.pool, self.on_masks = p.field("late masks", i=own.size * self.cards), p.zero(
            p.field("weights", i=own.size * self.cards)
        )
        p.copy(self.pool.share("i", self.cards), own)

    def count_round(self, bits, elements=0):
        self.fresh = {}
        self.e.count_round(bits, elements)

    def risk(self, kind, chance):
        self.e.risk(f"late {kind}", chance * PRIME / 2**LATE_BITS)

    def masks(self, i):
        self.used += i
        assert self.used <= self.pool.size, "the setting late_masks is too small"
        return [array.slice("i", self.used - i, i) for array in (self.pool, self.on_masks)]

    @property
    def age(self):
        return self.since.size - 1

    def factor(self, age):
        """What a term of this age still lacks."""
        return [self.since.at(age=age)]

    def sumcheck(self, summands):
        p, older, since = self.p, self.on_masks.slice("i", 0, self.used), self.since
        self.on_masks, self.since = p.zero(p.field("weights", **self.pool.axes)), p.sum(
            p.field("since", age=since.size + 1)
        )
        super().sumcheck(summands)
        last = summands[-1].coefs[-1]
        scale = last.but(offset=last.offset + 1)
        p.sum(self.since.slice("age", 0, since.size), since, scale)
        if older.size:
            p.sum(self.on_masks.slice("i", 0, older.size), older, scale)

    # Claims

    def claim(self, table, theta, wa, wl):
        point = SimpleNamespace(wa=wa, wl=wl, thetas={})
        point = self.on_tables.setdefault((wa.buffer, wa.offset, wa.size, wl.buffer, wl.offset), point)
        point.thetas.setdefault(table, []).append((self.age, theta))
        return point

    def claim_weights(self, weight, most, matrix, a, b):
        """The matrix is the weight's array on (row, col). Its entries are bf16 numbers, or integers of at most this size."""
        self.on_weights.append(SimpleNamespace(age=self.age, weight=weight, most=most, matrix=matrix, a=a, b=b))
        return self.on_weights[-1]

    def claim_number(self, words, *factors):
        """Takes the factors times a committed number of bf16 units."""
        self.on_numbers.append(SimpleNamespace(age=self.age, words=words, factors=factors))

    def take_back(self, words, sheet, *coins):
        """Takes -coin x a number that an earlier tick carried. Both closings lean on its range, so its bits follow this one."""
        self.claim_number(words, *coins, self.p.const(-1))
        self.returned.append((sheet, words))

    def carry(self, matrix, a, b, *on_card):
        """Takes a x b x a matrix of bf16 numbers. Returns the words that will hold this sum, as a later rule must show.
        Each card has a sum of its own, whose factors are on_card."""
        self.claim_number(words := self.sheet.add(word=WORDS) if on_card else self.new_number(), *on_card)
        self.carried.append((self.p.field("coefficients", True, j=DEGREE), matrix, a, b))
        return words

    def new_number(self):
        return self.sheet.add(word=WORDS // self.cards)

    def reduced(self, array):
        """The residues of an earlier prime, as those of this one."""
        return self.p.spell(array, self.p.const([1, 2**64]))

    def fix_points(self):
        """Makes all that the reads of the tables need."""
        p, t = self.p, self.mask_table
        on_masks = self.on_masks.share("i", self.cards).reshape(j1=t.places, slot=t.slots)
        self.masks_point = self.claim(
            t,
            [on_masks, p.const([1 << 32 * i for i in range(t.width)], plane=t.width)],
            p.const([1], a=1),
            p.const(BITS, lane=32),
        )
        self.on_rows = Pile(p, "theta")  # The rows of all claims on tables lie side by side.
        for point in self.on_tables.values():
            point.b, point.a = p.sum("a lane", point.wa, point.wl), {
                t: self.on_rows.add(**t.chunks, row=t.R) for t in point.thetas
            }

    def end(self):
        """Leaves each claim one or two public factors."""
        p = self.p
        p.zero(self.on_rows.all)
        for point in self.on_tables.values():
            for t, terms in point.thetas.items():
                self.theta(point.a[t], t, terms)
        for coefs, *claim in (c for c in self.carried if c[1:]):  # The others are filled by their own function.
            p.digitfold(p.zero(coefs).split("j", j=64), *claim, carried=True)
        for c in self.on_weights:
            c.b = p.sum("col", c.b, *self.factor(c.age), scale=UNIT if c.matrix.buffer.exact else 1)
        on_word = p.const([UNIT * 256 ** (WORD_BYTES * i) for i in range(WORDS)], word=WORDS)
        on_word = on_word if self.e.advice else on_word.share("word", self.cards)
        self.on_words, self.total = Pile(p, "weights"), self.phi
        for c in self.on_numbers:
            c.a = p.sum(self.on_words.add(**on_word.axes), on_word, *c.factors, *self.factor(c.age))

    def theta(self, out, t, terms):
        p = self.p
        on_slots, on_planes = p.field("weights", True, term=len(terms), **t.chunks, slot=t.slots), p.field(
            "weights", term=len(terms), plane=t.width
        )
        for i, (age, (on_slot, on_plane)) in enumerate(terms):
            p.sum(on_slots.at(term=i), on_slot, *self.factor(age))
            p.copy(on_planes.at(term=i), on_plane)
        p.sum(t.by_slot(out), on_slots, on_planes)
        return out

    # Closing. A residue is spelled in four words of 32 bits, but beside bf16 weights in signed bytes.

    @contextmanager
    def closing(self):
        """Steps 4 and 5. A test of whole numbers that comes in between shares root B."""
        e = self.e
        with self.p.tag("closing"):
            e.sheet_C = self.lay()
        yield
        with self.p.tag("closing"):
            if e.sheet_C:
                if not e.pool:
                    e.add_pool(self.sheet)
                e.commit_sheet(self.sheet, shrink=2)
            e.sheet_C = None
            self.join()

    def lay(self):
        """Fills the sheet of root B."""
        p, count = self.p, len(self.carried)
        if count:
            coefs = p.field("coefficients", True, number=count, j=DEGREE)
            for i, (own, *_) in enumerate(self.carried):
                p.copy(coefs.at(number=i), own)
            if self.e.advice:
                coefs, own = p.field("coefficients", number=self.cards * count, j=DEGREE), coefs
                p.copy(coefs.share("number", self.cards), own)
                self.divide(self.sheet.all, coefs, p.const(1), "number")
            else:
                self.divide(self.sheet.all, p.sum("number j", coefs, each=False), p.const(1))
        self.k, (left, most) = self.new_number(), self.spelled_claims()
        k, phi = _, self.remainder = self.divide(self.k, left.repeat(number=1), self.q)
        p.sum(left, self.digits(self.q), k, self.places(digit=(4, 4), word=(WORDS, WORD_BYTES)), scale=-1, add=True)
        p.sum(left, self.digits(phi), self.places(digit=(4, 4)), scale=-1, add=True)

        # What is left is 256 - X times the carries.
        self.carries, self.width = self.sheet.add(carry=DEGREE // self.cards), (most // 255).bit_length() + 1
        assert most + 257 * 2 ** (self.width - 1) < 2**127, "a coefficient of the late equation could wrap"
        shifts = p.const([0] * DEGREE + [Fraction(1, 256 << 8 * i) for i in range(DEGREE)]).substitute(
            "i", DEGREE, carry=(DEGREE, 1), j=(DEGREE, -1)
        )
        p.sum(self.carries, shifts.share("carry", self.cards), left)
        return self.sheet

    def places(self, /, **axes):
        """1 where j is the sum of index x step, for axis=(size, step)."""
        sums = list(map(sum, product(*(range(0, n * step, step) for n, step in axes.values()))))
        return self.p.const(
            [j == s for j in range(DEGREE) for s in sums], j=DEGREE, **{axis: n for axis, (n, _) in axes.items()}
        )

    def digits(self, residues):
        bits = self.p.binary(self.p.field("bits", residues.per_card, **residues.axes, digit=4, bit=32), residues, 0)
        return self.p.sum((*residues.axes, "digit"), bits, self.p.const(BITS, bit=32))

    def divide(self, out, polynomials, by, shared="word"):
        """Divides their values at 256. Returns the quotients' words, of which each card's share goes to out, and the remainders."""
        p, width = self.p, 8 * WORD_BYTES
        (bits, rest), (*low, top) = p.divide(polynomials, by, WORDS * width), [2**b for b in range(width)] * WORDS
        words = p.sum("number word", bits.split("bit", word=WORDS, i=width), p.const([*low, -top], word=WORDS, i=width))
        p.copy(out.reshape(**(own := words.share(shared, self.cards)).axes), own)
        return words, rest

    def read_tables(self):
        """Makes L. The large tables are read aside, beneath the closing's many small lines."""

        def read(large):
            for t, a, psi in reads:
                if large == (20 * t.planes.size > largest):
                    p.row_subsets(t.pieces.planes, t.pieces.shape, psi, self.L.slice("i", a.offset, a.size))

        p, points = self.p, self.on_tables.values()
        self.L = p.ints("L", (max(point.b.size for point in points).bit_length() + 9) // 8, i=self.on_rows.size, k=128)
        reads = [(t, a, psi) for point in points for psi in [p.tobits(point.b)] for t, a in point.a.items()]
        largest = max(t.planes.size for t, *_ in reads)
        p.join(GRAM_TRACK)
        with p.aside(GRAM_TRACK):
            read(True)
        read(False)

    def spelled_claims(self):
        """Returns their sum's coefficients, and the most that one of the identity's can be, but for its carries. All four limbs count."""
        p, integers, limbs = self.p, sum(32 * t.planes.size for point in self.on_tables.values() for t in point.a), 0
        out, Z = p.zero(p.field("coefficients", True, j=DEGREE)), p.zero(p.field("by bits", True, left=128, k=128))
        on_rows = p.tobits(self.on_rows.all)
        for c in self.on_weights:
            with p.tag("weights"):
                if c.matrix.buffer.exact:
                    c.sums = p.digitfold(out.split("j", j=64), c.matrix, c.a, c.b)
                    limbs += WEIGHT_LIMB * c.matrix.size
                else:
                    p.subsets(Z, c.matrix, p.tobits(c.a), p.tobits(c.b))
                    integers += c.most * c.matrix.size
        if self.on_numbers:
            words = self.words = p.field("numbers", True, i=self.on_words.size)
            for c in self.on_numbers:
                p.copy(within(words, c.a), c.words)
            p.sum(by_digit(out), self.digits(self.on_words.all), words, add=True)
        p.join(GRAM_TRACK)
        p.bitsum(Z, self.L, on_rows)
        by_words = p.sum("a b", Z.reshape(a=4, i=32, b=4, k=32), p.const(BITS), p.const(BITS, k=32))
        p.sum(out, by_words, self.places(a=(4, 4), b=(4, 4)), add=True)
        numbers = (self.cards * self.on_words.size + 2 * WORDS) * 256**WORD_BYTES
        return p.sum("j", out, each=False), self.cards * (4 * 2**64 * integers + 32 * 128**2 * limbs) + 2**32 * numbers

    def spell(self, array, w, signed=False, **verifiers):
        return (
            self.e.advice.page.spell(array, w, signed, **verifiers) if self.e.advice else self.p.spell(array, w, signed)
        )

    def claim_tables(self, point, values, on_a, on_b):
        b = self.spell(point.b, on_b)
        point.taken = {
            t: (self.e.advice or self.e).dense_claim(t, self.spell(a, on_a), b, within(values, a))
            for t, a in point.a.items()
        }

    def join(self):
        """Joins the identity at a point, once root B is committed."""
        e, p = self.e, self.p
        for sheet, words in *self.returned, (self.sheet, self.k), (self.sheet, self.carries):
            width = self.width if words is self.carries else 8 * WORD_BYTES + 1
            e.unbounded += (SimpleNamespace(sheet=sheet, words=words.reshape(left=words.size, k=1), width=width),)
        e.work(e.settings.work + POINT_WORK, past=None)
        X = e.coins(apart=True, i=2).slice("i", 1, 1)  # Lean's rule takes a point (y, x).
        e.risk("late identities", DEGREE / PRIME)
        p.work(e.settings.work)
        e.count_round(e.settings.work)
        coin = e.coins(apart=True, i=1)
        on_a, on_b = (
            p.powers(p.field("powers", j=DEGREE), w, x=X) for w in (coin, p.const([1]))
        )  # The coin goes with each term's first factor.
        a_words, b_words = (p.copy("digit", by_digit(powers)) for powers in (on_a, on_b))
        a_bytes, b_bytes = (powers.split("j", digit=16) for powers in (on_a, on_b))
        b_bits, on_limb = p.sum("digit i", b_words, p.const(BITS)).reshape(k=128), p.copy(
            "limb", on_b.substitute("j", limb=(4, 8))
        )

        values, advice, spell = p.sum("i", self.L, b_bits), e.advice, self.spell
        for point in (point for point in self.on_tables.values() if point.a or not advice):
            self.claim_tables(point, values, a_words, b_words)
        for c in self.on_weights:
            claim = partial(
                (advice or e).claim_rows, c.weight.commitment.handle, c.weight.part, *[c.matrix] * bool(advice)
            )
            if c.matrix.buffer.exact:
                c.rides = claim(
                    spell(c.a, a_bytes, True), spell(c.b, b_bytes, True), p.sum("limb col", c.sums, a_bytes), on_limb
                )
            else:
                c.rides = claim(spell(c.a, a_words), spell(c.b, b_words))
        if advice:
            advice.page.late = self
            if self.on_numbers:
                advice.claim_words(self.words, spell(self.on_words.all, a_words), [c.words for c in self.on_numbers])
            p.waiting.take([(spell(self.remainder, a_words, known=self.total), [p.const(-1)])])
        else:
            for c in self.on_numbers:
                e.term(c.words, p.spell(c.a, a_words))
            e.constant(p.spell(self.total, a_words), scale=-1)
        with p.clear_lines() if advice else nullcontext():
            q = self.spelled_q = p.spell(self.q, a_words)
        e.term(self.k, q, on_b.substitute("j", word=(WORDS, WORD_BYTES)).share("word", self.cards), scale=-1)
        e.term(
            self.carries, on_a.rename(j="carry").share("carry", self.cards), p.sum(p.sum("", X), scale=-256, add=True)
        )
        p.note(
            "closing",
            self,
            X=X,
            coin=coin,
            unbounded=e.unbounded[-2 - len(self.returned) :],
            page=advice and advice.page,
            ws=(a_words, b_words, a_bytes, b_bytes),
        )
        return on_a, on_b


def within(array, part):
    """The entries that lie where this part of a pile does."""
    return part.but(buffer=array.buffer)


def by_digit(coefs):
    return coefs.substitute("j", digit=(4, 4))
