# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Binary roots and their equation (spec/PROTOCOL.md, section 5)."""

import math
from contextlib import nullcontext
from functools import cache
from itertools import accumulate, takewhile
from types import SimpleNamespace
from typing import NamedTuple

from plan import onefold
from plan.codes import SLACK
from plan.commitments import Sheet
from plan.equation import POINT_WORK, Pile
from plan.program import PRIME, ceil_div, lay_islands, lay_slices, log2, round_up
from plan.rooms import alive
from plan.short import Short
from plan.size import cell_moment
from plan.early_rows import GRAM_TRACK

COINS, TOSSES, MASKS = 2**127, (0, 0, 0, 1, 1, 1), 54
END_BLOCKS = 5  # of three variables, for the last folded row and the cards
FOLD_BITS, CHAIN_BITS, FOLD_WORK, ROUND_BITS = 113.6, 117, 18, 128
# Prices for a byte of code word; for a byte of message and 2^24 positions; for a byte of message and 512 cells.
CODE_PRICE, RUN_PRICE, OPEN_PRICE = 2.45, 0.3, 0.8


class Code(NamedTuple):
    n: int
    t: int
    cell: int
    tails: int
    rate: float
    bits: int
    least: int = 3  # outside points
    works: tuple = (0, 0)  # ahead of positions and folds

    @property
    def tested(self):
        k = round(self.rate * self.n)
        return onefold.tested(self.n, k, self.t, self.bits, self.works, TOSSES, COINS, self.points * math.log2(COINS / k))

    def errors(self, points, bits=0):
        return onefold.errors(
            self.n,
            k := round(self.rate * self.n),
            2 ** (-(bits or self.tested) / self.t),
            TOSSES,
            COINS,
            points * math.log2(COINS / k),
        )

    @property
    def fold_errors(self):
        """The kernel rounds otherwise, and the worse count holds."""
        from plan.moves.roots import counted

        return list(
            map(
                max,
                self.errors(self.points)[1],
                counted(self.n, round(self.rate * self.n), self.t, self.tested, self.points),
            )
        )

    @property
    def read_error(self):
        """The worst toss, as the audit counts it. It reads the bits off t, so spare ones cost slack."""
        from plan.moves.roots import counted

        k, bits = round(self.rate * self.n), int(self.t / 2 * math.log2(1 / self.rate)) - 3
        tested = onefold.tested(self.n, k, self.t, bits, self.works, TOSSES, COINS, self.points * math.log2(COINS / k))
        return max(*self.errors(self.points, tested)[1], *counted(self.n, k, self.t, tested, self.points))

    @property
    def points(self):
        k = round(self.rate * self.n)
        return (
            max(4, self.least)
            if self.bits < 64
            else next(
                m
                for m in range(self.least, 9)
                if onefold.chain_bits(self.n, k, 2 ** (-self.bits / self.t), TOSSES, m * math.log2(COINS / k))
                >= CHAIN_BITS
            )
        )

    @property
    def lossy(self):
        """Whether the positions leave too little slack for the folds."""
        return self.bits >= 64 and sum(self.errors(9, self.bits)[1]) > 2**-FOLD_BITS

    @property
    def agreement(self):
        return (1 + SLACK) * math.sqrt(self.rate)

    @property
    def members(self):
        return (self.agreement - self.rate) / (self.agreement**2 - self.rate)


def code(n, columns, cards, bits):
    """A code of at least n positions for so many columns on each card, or None if that is too short."""
    t = 1
    while 4 * t <= n:
        cell, tails = 2 ** ((n // t).bit_length() - 1), round_up(ceil_div(t + 17, cards), 64)
        c = Code(n, t, cell, tails, cards * (columns + tails) / n, bits)
        if c.agreement > 0.95:
            return None
        if c.agreement**t <= 2.0**-bits and not c.lossy:
            return code(whole, columns, cards, bits) if (whole := round_up(n, max(cell, 256))) > n else c
        t = max(t + 1, math.ceil(bits / -math.log2(c.agreement)))


@cache
def cheapest(columns, cards, bits, byte_price):
    def cost(c):
        time = 512 * (CODE_PRICE * c.n / cards + OPEN_PRICE * columns * ceil_div(c.n, 512 * c.cell))
        time += 512 * RUN_PRICE * max(columns, 2**24 // cards) * ceil_div(c.n, 2**24)
        return time + byte_price * c.t * (544 + 32 * math.log2(c.n / c.t))

    step, best, least = 2**16 * cards, None, math.inf
    for n in takewhile(lambda n: 512 * CODE_PRICE * n / cards < 1.001 * least, range(step, 2**29 + 1, step)):
        if (c := code(n, columns, cards, bits)) and cost(c) < least:
            best, least = c, cost(c)
    return best


def reduction(y, x):
    """Steps that take a polynomial in y and x down to 2 x 64 coefficients. Each has the sizes afterwards, and parts that are added up:
    (where they begin before, where afterwards, their sizes)."""
    while y > 2:
        y, x = y - 1, x + 61
        yield (y, x), [
            ((0, 0), (0, 0), (y, x - 61)),
            ((y, 0), (y - 1, 0), (1, x - 61)),
            ((y, 0), (y - 2, 61), (1, x - 61)),
        ]
    while x > 64:
        k = 2 ** ((x - 1).bit_length() - 7)
        x, rest = (cut := max(64 * k, x - 60 * k)), x - cut
        yield (y, x), [((0, 0), (0, 0), (y, x)), *(((0, x), (0, x - 64 * k + e * k), (y, rest)) for e in (4, 3, 1, 0))]


def growth(y, x):
    return math.prod(len(parts) for _, parts in reduction(y, x))


def corner(a, first, sizes):
    return a.slice("y", first[0], sizes[0]).slice("x", first[1], sizes[1])


def reduced(p, N):
    """128 sums of each polynomial's coefficients, whose parities are its bits in E."""
    others = N.at(y=0, x=0).axes
    for (y, x), parts in reduction(N.axes["y"], N.axes["x"]):
        N, before = p.zero(p.field("reduced", **others, y=y, x=x)), N
        for old, new, sizes in parts:
            p.sum(corner(N, new, sizes), corner(before, old, sizes), add=True)
    return N.reshape(**others, bit=128)


def on_coefficients(p, on_bit, N):
    """Moves weights on those sums to the coefficients."""
    steps, out = list(reduction(*N.axes.values())), on_bit.reshape(y=2, x=64)
    for (y, x), (_, parts) in [*zip([N.axes.values(), *(sizes for sizes, _ in steps)], steps)][::-1]:
        out, after = p.zero(p.field("weights", y=y, x=x)), out
        for old, new, sizes in parts:
            p.sum(corner(out, old, sizes), corner(after, new, sizes), add=True)
    return out


def products(p, pairs):
    """The sum over the cards of a[i] b[i] as polynomials over the integers, for some pairs of arrays on (i, bit)."""
    both, N = p.field("products", True, bit=128, other=128), p.zero(p.field("N", True, y=3, x=128))
    for k, (a, b) in enumerate(pairs):
        p.sum(both, a, b.rename(bit="other"), add=k > 0)
    p.sum(
        N.substitute("y", g=(2, 1), h=(2, 1)).substitute("x", j=(64, 1), k=(64, 1)),
        both.reshape(g=2, j=64, h=2, k=64),
        add=True,
    )
    return p.sum("y x", N, each=False)


class BinaryWords:
    """A table under a binary root."""

    grain = 4

    def __init__(self, root, planes):
        self.root, self.planes, self.done = root, planes, False


def is_binary(table):
    return isinstance(table.words, BinaryWords)


def forms_of(table):
    """The bits that are committed for an entry, if the table or its sources are coded."""
    coded = (table.draws[0].table if table.pieces.whole else table).coded
    return coded and coded.coefs


class Binary(Short):
    """Ticks that hash their tables under binary roots."""

    def __init__(self, program, **settings):
        super().__init__(program, **settings)
        assert not program.once, "binary roots have no salts"
        self.binary_phi = program.zero(program.new("ext", "binary phi"))
        self.roots = {}  # those that aren't folded yet, with their tables' words
        self.spelled = []  # elements of E whose bits lie in a sheet, with their weights in the binary equation
        self.laid, self.unused = [], []  # those whose sheet isn't committed yet; masks among them
        self.fingerprints, self.all_roots = [], []
        self.last_ticks = False

    # Roots

    def hash(self, tables, riders=False):
        assert not any(t.words or t.claims or t.state != "open" for t in tables), "a table is hashed too late"
        assert not any(t.whole for t in tables) or riders and self.tick, "a copy must lie under its own tick's root A"
        assert all(alive(t.planes.size) == alive(t.planes.buffer.n) for t in tables)
        pieces = [self.code_planes(t, t.coded.planes) if t.coded else t.planes for t in tables]
        root = self.commit_root(
            [(planes.buffer, *t.shape[1:], planes.axes["row"]) for t, planes in zip(tables, pieces)],
            self.fold_roots() if riders else [],
        )
        for t, planes in zip(tables, pieces):
            t.words = BinaryWords(root, planes)
            self.roots[root].append(t.words)
        self.waiting.update(tables)

    def code_planes(self, t, out=None):
        rows = [
            [slot * t.width + i for i, c in enumerate(form) if c % 2] for slot in range(t.slots) for form in forms_of(t)
        ]
        if out and hasattr(t.coded, "make"):  # A call makes them, and says so to the audit.
            t.coded.make(parities={"of": t.planes.buffer.name.rpartition("."), "rows": rows + [[]] * (-len(rows) % 4)})
            return out
        return self.p.parities(t.planes, rows, out)

    def root_code(self, columns):
        bits = self.settings.position_bits
        chosen = (
            code(2 * self.cards * columns + 2048, columns, self.cards, bits)
            if self.p.toy
            else cheapest(columns, self.cards, bits, self.dithered().byte_price)
        )
        chosen = chosen._replace(least=self.settings.root_points)
        chosen = chosen._replace(works=(self.settings.query_work, self.work_to_fold([SimpleNamespace(code=chosen)])))
        while (
            chosen.bits >= 64
            and chosen.points < 8
            and chosen.read_error > 2.0 ** (self.work_to_fold([SimpleNamespace(code=chosen)]) - ROUND_BITS)
        ):
            chosen = chosen._replace(least=chosen.points + 1)
        return chosen

    def commit_root(self, pieces, folded):
        block = round_up(self.settings.binary_block * self.cards, 2**24)
        bits, more, narrow = min(3 if self.p.toy else 12, log2(self.settings.run)), 0, self.settings.narrow
        grain = self.largest(lay_slices(0, pieces, bits, narrow)[2])
        columns = self.largest(lay_slices(0, pieces, bits, narrow)[1])
        while (
            length := lay_islands(
                tails := (chosen := self.root_code(more or columns)).tails,
                end := round_up(tails, grain) + columns,
                grain,
                folded,
            )[1]
        ) > more + tails:
            more = length - tails
        with self.p.tag("hash"):
            root = self.p.bitcommit(pieces, chosen, block, (folded, bits, narrow, end, grain))
        self.all_roots.append(root)
        self.count_round(0, (32 + 64 * 16 * chosen.points - 8) / 16)
        self.risk("outside points and folds", chosen.errors(chosen.points)[0] if not self.p.toy else 2.0**-128)
        self.roots[self.p.note("bitcommit", root, folded=folded)] = []
        for other in self.open_roots(folded):
            root.weigh_fold(other)
        return root

    def fold_roots(self):
        """Folds and returns the roots that have all their terms."""
        if ready := [
            root for root, tables in self.roots.items() if not self.largest(sum(not words.done for words in tables))
        ]:
            errors = [
                sum(root.code.fold_errors[a] if not self.p.toy else 2.0**-128 for root in ready) for a in range(2)
            ]
            work, masks = self.work_to_fold(ready), self.binary_masks()
            with self.p.tag("open"):
                self.p.bitfold(work, ready, *masks, self.binary_phi)
                self.p.note("bitfold", ready, masks=masks[0], work=work)
            for error, sent in zip([1 / COINS, *errors], [16] + [26 * 16] * 2):
                self.count_round(work, sent / 16)
                self.risk("binary folds", error)
            self.roots = {root: tables for root, tables in self.roots.items() if root not in ready}
        return ready

    def work_to_fold(self, roots):
        return min(FOLD_WORK, self.settings.draw_work)

    def open_roots(self, folded):
        """Their folded rows must be committed by now."""
        for root in folded:
            with self.p.tag("open"):
                self.work(self.settings.query_work)
                self.p.bitopen(root, self.binary_phi, self.settings.work)
                self.p.note("bitopen", root)
            n, t, cell, *_ = root.code
            self.risk("positions", 2.0**-root.code.tested)
            self.count_round(self.settings.work)
            self.risk("binary folds", 1 / COINS)
            self.bytes["binary roots"] += 512 * t + round(32e6 * cell_moment(n, cell, t, 1e-6))
        return folded

    # Elements of E in sheets

    def lay_spelled(self, sheet, pairs):
        """Lays the bits of some (elements, their weights) in a sheet, which then stays open to the end."""
        for elements, weights in pairs:
            bits = self.p.unpack(elements, sheet.add(i=elements.size, bit=128))
            self.laid.append(SimpleNamespace(sheet=sheet, elements=elements, bits=bits, weights=weights))

    def spell(self, name, pairs):
        self.lay_spelled(sheet := Sheet(self.p, name), pairs)
        self.commit_sheet(sheet)

    def lay_masks(self, sheet, count):
        """Those of so many closings."""
        p, n = self.p, round_up(MASKS * count, self.cards)
        assert count == 1 or n == MASKS * count
        with p.tag("masks"):
            pool = p.random(kind="ext", i=n), p.zero(p.new("ext", "weights", i=n))
            self.lay_spelled(sheet, [[a.share("i", self.cards) for a in pool]])
        self.unused += [[a.slice("i", MASKS * k, MASKS) for a in pool] for k in range(count)]

    closings = 1  # Masks for so many are kept ready.

    def binary_masks(self):
        """Those of one sum-check, and their weights."""
        if not self.unused:
            self.lay_masks(sheet := Sheet(self.p, "masks"), 4)
            self.commit_sheet(sheet)
        return self.unused.pop(0)

    def awaits_terms(self, sheet):
        return super().awaits_terms(sheet) or any(x.sheet is sheet for x in self.spelled + self.fingerprints)

    # A tick's fingerprint

    def start_reading(self, tick):
        """Step 1. A copy is held to its sources' words, and any other table to its own."""
        super().start_reading(tick)
        p, tables = self.p, [
            t.whole or t for t in self.with_words(tick) if is_binary(t.whole.draws[0].table if t.whole else t)
        ]
        common = not self.largest(not tables)
        f = tick.fingerprint = tables and SimpleNamespace(
            tables=tables, sheet=None, common=common and self.largest(self.p.label())
        )
        if not f:
            return
        with p.tag("fingerprint"):
            self.draw_polynomials(f)
            with p.aside(GRAM_TRACK):
                self.multiply_bits(f)
        for t in tables:
            t.pieces.late_claims = 1

    def with_words(self, tick):
        return tick.tables

    def draw_polynomials(self, f):
        p = self.p
        self.work()
        A, run = int(max(t.shape[1] for t in f.tables)), self.settings.run
        self.risk("fingerprints", self.factors * 2.0**-128)
        sizes = [dict(a=run), dict(run=ceil_div(A, run))]
        *f.b, f.d = (self.polynomials(f, **size) for size in (*sizes, dict(pair=max(t.R for t in f.tables) // 2)))
        firsts = [0, *accumulate(int(math.prod(t.chunks.values())) for t in f.tables)]
        f.pool, f.c1 = self.polynomials(f, i=firsts[-1]), self.polynomials(f, card=self.cards)
        f.c = [
            f.pool.slice("i", start, end - start).split("i", **t.chunks)
            for t, start, end in zip(f.tables, firsts, firsts[1:])
        ]

    factors = 5  # the polynomials that weigh a word

    def on_chunks(self, f, on_coin):
        """Each table's c at the point."""
        pool, on_card = self.at_point(f.pool, on_coin, f), self.at_point(f.c1, on_coin, f).by_card("card")
        return [self.p.sum("j1 j2", on_card, pool.slice("i", c.offset, c.size).split("i", **c.axes)) for c in f.c]

    def polynomials(self, f, **size):
        """All branches get the same, if all have a fingerprint."""
        if not getattr(f, "common", False):
            return self.p.coinbits(**size)
        with self.p.clear_lines():
            return self.p.coinbits(
                label=self.largest(self.p.label()), **{axis: self.largest(n) for axis, n in size.items()}
            )

    def on_a(self, f, on_coin):
        """b at the point."""
        wa, *by_run = (self.at_point(b, on_coin, f) for b in f.b)
        f.by_run = by_run and by_run[0]
        return self.p.sum("run a", *by_run, wa).reshape(a=wa.size * by_run[0].size) if by_run else wa

    def at_point(self, bits, on_coin, f=None):
        with self.p.clear_lines() if getattr(f, "common", False) else nullcontext():
            return self.p.note("lifted", self.p.bitweights(bits, on_coin), of=bits.buffer)

    def multiply_bits(self, f):
        f.N, f.L = self.p.bitproduct(
            [(t.planes, t.shape, c, *[t.slots, forms_of(t)] * bool(forms_of(t))) for t, c in zip(f.tables, f.c)],
            f.b,
            f.d,
            f.c1,
        )

    def link(self, t, copy):
        if copy:
            on_chunk, wa = self.coins(**t.chunks), self.eq_coins(1, a=t.shape[1])
            self.p.note("no_link", t, on_chunk=on_chunk, wa=wa)
            self.folds_to_u(copy, on_chunk.at(j2=0), wa)

    def fill_sheet_C(self, tick):
        super().fill_sheet_C(tick)
        self.lay_fingerprint(tick.fingerprint, self.sheet_C)
        if tick.last or len(self.unused) < self.closings:  # for the next closing, or for those at the end
            self.lay_masks(self.sheet_C, 8 if tick.last else 1)
        if self.ticks_begun == 1:
            usual = self.pool
            self.add_pool(self.sheet_C, self.told + self.settings.pool)
            self.pool, self.spare = usual, self.pool

    def lay_fingerprint(self, f, sheet):
        if f:
            f.sheet, f.N = sheet, self.add_shared(sheet, self.p.sum("y x", f.N, each=False))
            self.fingerprints.append(f)
            self.lay_parities(f, sheet)

    def lay_parities(self, f, sheet):
        """Those of N's reduction, and its halves, whose bits follow like those of Z's words."""
        p, width = (
            self.p,
            (
                growth(**f.N.axes) * 128**self.factors * 32 * self.cards * sum(t.planes.size for t in f.tables)
            ).bit_length(),
        )
        digits = self.lay_digits(Pile(p, "digits"), f.N, width)
        f.digits = p.copy(sheet.add(i=128 // self.cards, bit=1), digits.slice("bit", 0, 1))
        f.halves = p.sum(
            sheet.add(i=128 // self.cards),
            digits.slice("bit", 1, width - 1),
            p.const([2**b for b in range(width - 1)], bit=width - 1),
        )
        f.unbounded = SimpleNamespace(sheet=sheet, words=f.halves.reshape(left=f.halves.size, k=1), width=width)
        self.unbounded += (f.unbounded,)

    def lay_digits(self, sheet, N, width):
        """Those of each number in the polynomial's reduction. The lowest are its bits in E."""
        return self.p.binary(sheet.add(i=128 // self.cards, bit=width), reduced(self.p, N).share("bit", self.cards), 0)

    def spell_reduction(self, digits, N, on_number):
        self.term(N, on_coefficients(self.p, on_number.rename(i="bit"), N), scale=-1)
        self.term(
            digits,
            on_number.share("i", self.cards),
            self.p.const([2**b for b in range(digits.axes["bit"])], bit=digits.axes["bit"]),
        )

    def are_bits(self, bits):
        coins = self.coins(each=True, i=bits.axes["i"]), self.coins(bit=bits.axes["bit"])
        self.term(bits, *coins, power=2)
        self.term(bits, *coins, scale=-1)
        self.p.note("squares", bits, coins=coins)

    def join_parities(self, f):
        f.on_number = self.coins(apart=True, i=128)
        self.spell_reduction(f.digits, f.N, f.on_number)
        self.term(f.halves, f.on_number.share("i", self.cards), scale=2)

    def commit_sheet(self, sheet, shrink=8):
        super().commit_sheet(sheet, shrink)
        for x in (x for x in self.laid if x.sheet is sheet):
            self.spelled.append(x)
            self.p.note("spelled", x.elements, bits=x.bits)
        self.laid = [x for x in self.laid if x.sheet is not sheet]
        for f in (f for f in self.fingerprints[-1:] if f.sheet is sheet):
            with self.p.tag("fingerprint"):
                f.point, f.scale = self.draw_point(f.N), self.p.coins(kind="ext")
                if getattr(f, "common", False):
                    self.p.lines[-2].fields["first"] = self.p.first(f.common)
                self.risk("fingerprints", 1 / COINS)
                self.toss()

    def draw_point(self, N):
        self.work(self.settings.work + POINT_WORK)
        self.risk("fingerprints", sum(N.axes.values()) / PRIME)
        return self.p.coins(i=2)

    def toss(self):
        self.p.work(self.settings.work)
        self.count_round(self.settings.work)

    def add_shared(self, sheet, array):
        flat = array.reshape(i=array.size)
        sheet.dealt.append((self.p.copy(sheet.add(i=flat.size // self.cards), flat.share("i", self.cards)), flat))
        return array

    def fix_readings(self, sheet, grams):
        super().fix_readings(sheet, grams)
        if f := self.tick.fingerprint:
            with self.p.tag("fingerprint"):
                self.claim_fingerprint(f)
                self.read_fingerprint(f)
                self.join_parities(f)
                self.weigh_words(self.p.note("fingerprint", f, coin=f.coin))

    def tie_last(self, copy, words):
        """A fingerprint whose claim at the point is a term on the copy's plain words."""
        p, f, sheet = self.p, SimpleNamespace(tables=[copy], sheet=None), Sheet(self.p, "fingerprint")
        with p.tag("fingerprint"):
            self.draw_polynomials(f)
            self.multiply_bits(f)
            self.lay_fingerprint(f, sheet)
            self.commit_sheet(sheet, shrink=2)
            coin, monomials = self.minus_polynomial(f.N, f.point)
            copy.fingerprint, f.coin = f, coin
            on_coin = p.copy("y x", monomials.slice("y", 0, 2).slice("x", 0, 64)).reshape(k=128)
            of_pair = monomials.at(y=0).split("x", half=2, lane=32)
            on_row = p.sum("pair half", self.at_point(f.d, on_coin, f), of_pair.at(lane=0)).reshape(row=copy.R)
            taken = self.word_term(words, p.const(1), self.on_plain(on_row, of_pair.at(half=0)), each=True)
            p.sum(
                taken.split("place", j1=copy.shape[0], a=copy.shape[1], j2=1),
                coin,
                *self.on_chunks(f, on_coin),
                self.on_a(f, on_coin).slice("a", 0, copy.shape[1]),
            )
            self.join_parities(f)
            self.weigh_words(f)
        return self.coins(each=True)  # N leans on the words' being bits, so that rule takes later coins.

    def claim_fingerprint(self, f):
        """Step 3. These claims come after the tables were read, and take their row values from L."""
        p, (coin, monomials) = self.p, self.minus_polynomial(f.N, f.point)
        sizes = (2, 64), (len(f.b) + 1, 64 * len(f.b) + 32)
        on_coin, on_L = (p.copy("y x", monomials.slice("y", 0, m).slice("x", 0, n)).reshape(k=m * n) for m, n in sizes)
        of_pair = monomials.at(y=0).split("x", half=2, lane=32)
        wa, on_row = self.on_a(f, on_coin), p.sum("pair half", coin, self.at_point(f.d, on_coin, f), of_pair.at(lane=0))
        for whole, on_chunk in zip(f.tables, self.on_chunks(f, on_coin)):
            t, theta = whole.pieces, p.sum(
                "j1 j2 row", on_chunk, self.on_planes(whole, on_row.reshape(row=on_row.size))
            )
            t.claims["fingerprint"] = SimpleNamespace(
                theta=theta.reshape(**t.chunks, row=t.R),
                wa=wa.slice("a", 0, t.shape[1]),
                wl=of_pair.at(half=0),
                on_chunk=on_chunk,
            )
        f.coin, f.on_L = coin, {on_L.size: on_L}
        if f.b[1:]:  # A table of one run leaves b2 out of its L.
            f.on_L[192] = p.sum("y x", monomials.slice("y", 0, 2).slice("x", 0, 96), f.by_run.at(run=0)).reshape(k=192)

    def read_fingerprint(self, f):
        for t, L in zip((whole.pieces for whole in f.tables if whole.pieces in self.with_words(self.tick)), f.L):
            self.p.sum(t.z.at(claim=len(t.claims)), L.reshape(**t.chunks, row=t.R, k=L.axes["k"]), f.on_L[L.axes["k"]])

    def on_planes(self, t, on_row):
        """Moves weights on a table's committed rows to its own."""
        if not (forms := forms_of(t)):
            return on_row.slice("row", 0, t.R)
        p, out = self.p, self.p.zero(self.p.field("weights", row=t.R))
        p.sum(
            t.by_slot(out),
            on_row.split("row", slot=t.slots, form=len(forms)),
            p.const(sum(forms, []), form=len(forms), plane=t.width),
        )
        return out

    def minus_polynomial(self, N, point):
        """Takes -coin x N at the point (y, x) of an earlier toss. Returns the coin, and the monomials there."""
        p, coin = self.p, self.coins()
        powers = [
            p.powers(p.field("powers", **{axis: N.axes[axis]}), p.const([1]), x=point.slice("i", i, 1))
            for i, axis in enumerate("yx")
        ]
        monomials = p.sum("y x", *powers)
        self.term(N, coin, monomials, scale=-1)
        return coin, monomials

    def weigh_words(self, f):
        """Step 4. The term on pi waits for the end."""
        for t, c in zip(f.tables, f.c):
            weights = f.scale, f.b, c, f.d, t.shape
            if not t.pieces.whole:
                t.words.root.weigh_table(t.words.planes, *weights, c1=f.c1)
            for d in t.draws if t.pieces.whole else ():
                d.table.words.root.weigh_table(
                    d.table.words.planes,
                    *weights,
                    d.first,
                    d.places,
                    (d.part(d.toss.bytes), d.toss.g) if hasattr(d, "toss") else None,
                    c1=f.c1,
                )
                d.table.words.done = True

    # The end

    def finish(self):
        """A tick of riders alone goes first. It makes the last tick's plain words fewer."""
        self.last_ticks = True
        if self.before:
            with self.p.tag("last"):
                copies = self.begin_tick([])
                assert not copies, "copies still need their rules"
                self.end_tick()
        super().finish()

    def open_all(self):
        if self.roots:
            with self.p.tag("binary"):
                self.close_roots()
                self.end_equation()
        super().open_all()

    def close_roots(self):
        folded = self.fold_roots()
        assert not self.roots, "a binary root is never opened"
        p = self.p
        while len(folded) > 1 or self.cards * self.largest(sum(root.length for root in folded)) > (
            2**12 if p.toy else 2**13
        ):
            self.commit_root([], folded)
            folded = self.fold_roots()
        masks = [p.random(kind="ext", i=136), p.zero(p.new("ext", "weights", i=136))]
        self.spell(
            "folds", [(root.folded, root.weights) for root in folded] + [[a.share("i", self.cards) for a in masks]]
        )
        self.open_roots(folded)
        p.bitend(
            self.settings.work,
            *folded,
            self.all_roots,
            *(a.slice("i", 0, 27 * END_BLOCKS) for a in masks),
            self.binary_phi,
        )
        p.note("bitend", *folded, masks=masks[0].slice("i", 0, 27 * END_BLOCKS), work=self.settings.work)
        for degree, sent in [(1, 1)] + [(6, 26)] * END_BLOCKS:
            self.count_round(self.settings.work, sent)
            self.risk("binary folds", degree / COINS)

    def end_equation(self):
        """All its terms are now on small integers in sheets, so the prime's equation can take it over."""
        p, count, sheet, self.spare = self.p, len(self.fingerprints), Sheet(self.p, "values"), None
        Ns = p.zero(p.field("parities", True, i=count, bit=128))
        scales = p.zero(p.field("bits", i=count, bit=128))
        for i, f in enumerate(self.fingerprints):
            p.copy(Ns.at(i=i).share("bit", self.cards), f.digits.at(bit=0).rename(i="bit"))
            p.unpack(f.scale, scales.at(i=i))
        pairs = [(x.bits, p.unpack(x.weights)) for x in self.spelled]
        T = self.add_shared(sheet, products(p, [*pairs, (Ns, scales)]))
        width = (
            growth(**T.axes) * 128**2 * (count + self.cards * sum(x.bits.axes["i"] for x in self.spelled))
        ).bit_length()
        digits = self.lay_digits(sheet, T, width)
        self.commit_sheet(sheet)

        # T is the sum of the terms.
        point = self.draw_point(T)
        self.toss()
        coin, monomials = self.minus_polynomial(T, point)
        on_bit = p.copy("y x", monomials.slice("y", 0, 2).slice("x", 0, 64)).reshape(bit=128)
        with p.clear_lines():
            lifted, scales = [p.lift(x.weights, on_bit) for x in self.spelled], p.field(
                "lifted", i=len(self.fingerprints)
            )
            for i, f in enumerate(self.fingerprints):
                p.lift(f.scale, on_bit, scales.at(i=i))
        for (bits, _), weights in zip(pairs, lifted):
            self.term(bits, p.sum("i", coin, weights), on_bit)
        for i, f in enumerate(self.fingerprints):
            self.term(
                f.digits.at(bit=0), p.sum("", coin, scales.at(i=i)), on_bit.rename(bit="i").share("i", self.cards)
            )

        # The digits spell T's reduction, and the lowest are phi's.
        on_number, on_lowest = self.coins(apart=True, i=128), self.common_coins(i=128)
        self.spell_reduction(digits, T, on_number)
        self.term(digits.at(bit=0), on_lowest.share("i", self.cards))
        with p.clear_lines():
            lowest = p.lift(self.binary_phi, on_lowest)
        self.constant(lowest, scale=-1)
        p.note(
            "binary_end",
            T,
            point=point,
            coin=coin,
            digits=digits,
            on_number=on_number,
            on_lowest=on_lowest,
            lifts=[scales, lowest, *lifted],
        )

        for bits in (
            digits,
            *(x.bits for x in self.spelled),
            *(f.digits for f in self.fingerprints),
        ):  # The end leans on these, so they join only now.
            self.are_bits(bits)
        self.spelled, self.fingerprints = [], []
