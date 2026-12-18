# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Commitments and their openings (spec/PROTOCOL.md, section 4), and whole numbers (section 6).

An opening has three steps, with a sheet committed after each of the first two. reduce() brings all terms on a
commitment to its rows' values under one weight b on the columns. add_folds() folds the rows once or twice, under random
weights. open_folded() tests the folds at random positions, at the outside points and under b.
"""

from dataclasses import replace
from functools import partial
from itertools import accumulate
from math import ceil, gcd, inf, isqrt, lcm, log, prod
from types import SimpleNamespace

from plan import codes, running
from plan.clear import Clear
from plan.equation import Equation, Pile, Summand
from plan.limbs import LimbedFold
from plan.program import Array, ceil_div, log2, named_label, round_up
from plan.tiles import TiledFold


def factors(x):
    return [x] if isinstance(x, Array) else list(x)


class Commitment:
    """Rows under one root. A part is an array on (row, col)."""

    def __init__(self, kind, parts, code):
        self.kind, self.parts, self.code, self.keep = kind, parts, code, None
        self.rows = sum(part.axes["row"] for part in parts)
        self.all_rows = self.rows  # A program's branches fill up with empty ones.
        self.length = code.tails + max((part.axes["col"] for part in parts), default=0)
        self.woven = code.ways > 1  # Then a row's value under b is its cards' values under the weights on_card.
        self.claims = []  # of the weights: (part, weights on row, weights on col)
        self.flat = []  # claims on rows of tiles (tiles.py)
        self.by_column, self.on_limb = {}, {}  # by a claim's number; see claim_rows
        self.long_rows = None  # with these, claims speak of their tensors and not of the parts
        self.stack = (
            None  # of weights: "weights" in the running fold, the second stack's name, "index", or else their own
        )
        self.opened = None  # the positions and columns
        self.pair_tail = None  # the folded tails
        self.rest = None  # before one fold: what the answers leave out
        self.values = self.mix = self.coins = (
            None  # of an opening under way: the rows' values under b, and the random row weights
        )


class Words:
    """Committed words on (row, place, word), too many for dense weights. A term on them is
    (any weights on the places) x (weights on the cards) x (weights on the words of a place)."""

    def __init__(self, places, width):
        self.places, self.width = places, width
        self.terms = []
        self.done = False  # whether it has all its terms

    def lay_out(self, rows, first=0):
        """Each row takes a run of places, from column 'first' on. Places past the last are 0."""
        self.rows, self.run, self.first = rows, ceil_div(self.places, rows), first


class PlainWords(Words):
    """The integers in self.array."""

    def by_place(self, p, on_word):
        return p.sum("term row place", on_word, self.array)


class Sheet(Pile):
    """Field arrays under one root, with dense weights on them and on their squares."""

    def __init__(self, program, name, grain=1):
        super().__init__(program, name)
        self.name, self.aligned, self.gaps = name, bool(program.block), []
        self.grain = grain  # The rows' length is a multiple of this.
        self.dealt = []  # (area, array): the cards' areas, one after the other, hold the array

    def unit(self, n, most):
        """A power of two, of which n entries hold at most so many."""
        return 2 ** log2(ceil_div(n or 1, most)) if self.aligned else 1

    def add(self, /, **axes):
        """An array starts where the low digits of its index are those of the sheet's, so its weights meet a point digit by digit."""
        n = prod(axes.values())
        if gap := -self.size % lcm(self.unit(n, 512), gcd(n, self.grain)):
            self.gaps.append(super().add(i=gap))
        return super().add(**axes)


class LongRows:
    """Tensors of weights, on (row, col), laid end to end in a few long rows. These have about 'shape' columns for each
    row on a card. A large tensor keeps its buffer, and the small ones share one for each form of entries."""

    def __init__(self, program, tensors, shape, settings=None, across=False, least=0, grows=False, step=1):
        """With 'grows', a large tensor's buffer ends in zeros, which fill its last row. Else its rows are multiples of 'step', if they can be."""
        self.p, self.tensors, self.parts, self.shared = program, tensors, [], []
        self.least = least  # Shorter rows of a tensor count as so long.
        self.where = {}  # tensor -> its part, and its first entry there
        columns = {max(t.axes["col"], least) for t in tensors}
        self.width = min(columns) if min(columns) == max(columns) < 2**13 else gcd(2**13, *columns)  # of a place
        longest = max(self.width, isqrt(shape * sum(t.axes["row"] * max(t.axes["col"], least) for t in tensors)))
        run = settings.weight_running // program.cards if settings and settings.across else 0
        self.across = run if across else 0  # if not 0, the parts' rows are only this card's runs
        if self.across:
            longest, self.width = run // settings.limbs, settings.running_width or self.width
        exact = [t.buffer.exact for t in tensors]
        assert (
            not any(exact) or all(exact) and self.across and settings.limbs > 1
        ), "bf16 weights need a commitment of their own, across and limbs"
        for t in (t for t in tensors if t.size >= min(4 * longest, 2**29) and self.pitch(t) == t.axes["col"]):
            unit = lcm(self.width, step if t.size % step == 0 else 1)
            ways = range(ceil_div(t.size, longest), int(t.size) // unit + 1)
            if not (rows := next((k for k in ways if t.size % (k * unit) == 0), 0)) and not grows:
                raise ValueError(f"{t} doesn't fit rows of {longest}")
            self.where[t] = len(self.parts), 0
            self.parts.append(
                Array(t.buffer, {"row": ceil_div(t.size, longest), "col": longest})
                if grows
                else t.reshape(row=rows, col=t.size // rows)
            )
            t.buffer.n = max(t.buffer.n, self.parts[-1].size)
        longest = longest if self.across else max((part.axes["col"] for part in self.parts), default=longest)
        forms = {t: t.buffer.digits for t in tensors if t not in self.where}
        for form in sorted(set(forms.values())):
            size = 0
            for t in (t for t in forms if forms[t] == form):
                self.where[t], size = (len(self.parts), size), size + t.axes["row"] * self.pitch(t)
            size = size or 1  # A model may have none of these tensors.
            rows, step = ceil_div(size, longest), lcm(self.width, 1 if program.toy else 2**15)
            self.shared.append(len(self.parts))
            self.parts.append(
                program.ints("long rows", t.buffer.digits, row=rows, col=round_up(ceil_div(size, rows), step))
            )
            self.parts[-1].buffer.bf16 = t.buffer.bf16

    def pitch(self, t):
        """A tensor's rows are padded to whole places. No claim weighs the padding."""
        return round_up(max(t.axes["col"], self.least), self.width)

    def dealt(self):
        """Room for this card's share of the whole rows."""
        rows, cards = sum(part.axes["row"] for part in self.parts), self.p.cards
        out = self.p.ints(
            "dealt rows",
            max(part.buffer.digits for part in self.parts),
            row=ceil_div(rows, cards),
            col=cards * self.across,
        )
        out.buffer.bf16 = self.parts[0].buffer.bf16
        return out

    def fill(self):
        """Copies the small tensors. Returns the parts."""
        for i in self.shared:
            self.p.zero(self.parts[i])
        for t, (i, first) in self.where.items():
            if i in self.shared:
                out = Array(self.parts[i].buffer, t.axes, {"row": self.pitch(t), "col": 1}, first)
                self.p.copy(*(a.reshape(i=t.size) if out.is_run else a for a in (out, t)))
        return self.parts


def weight_tail(program, name, rows, tails):
    if not tails:
        return None
    key = "master" if name.startswith("master/") else "weights"
    return program.random(
        each=True, key=key + "2" * ("safeguard" in name), label=named_label(name), row=rows, col=tails
    )


def padded(parts, tail, rows):
    """Adds empty rows, and lets the random tail grow to cover them."""
    if not tail:
        assert rows == sum(part.axes["row"] for part in parts)
        return parts, None
    empty = Array(tail.buffer, {"row": rows - sum(part.axes["row"] for part in parts), "col": 0})
    tail.buffer.n = rows * tail.axes["col"]
    return [part for part in (*parts, empty) if part.axes["row"]], Array(tail.buffer, tail.axes | {"row": rows})


def last_shrink(length):
    """Equal steps down to the last commitments."""
    if length == inf:
        return 16
    length = max(length, 1024)  # The step that lays the last masks may find less.
    return max(8, ceil((ratio := length / 500) ** (1 / ceil(log(ratio, 56)))))


class Commitments(Clear, Equation):
    index, tosses, second_bits = None, (), 0
    whole_factor = 2  # So many times the range that a test of whole numbers proves must stay under the prime.

    def __init__(self, program, **settings):
        super().__init__(program, **settings)
        self.sheets = []  # committed, not yet folded
        self.packed = []  # the same for commitments of Words
        self.given = {}  # the weights' commitments, by name
        self.closing = []  # those of them that wait for the first step of an opening
        self.valued, self.folded = [], []  # commitments that wait for the second, and for the third
        self.dense = {}  # committed buffer -> (whether each card has its own weights, {power: the weights})
        self.running, self.tie = (
            LimbedFold if self.settings.limbs > 1 else TiledFold if self.settings.tiled else running.Running
        )(self), None
        if program.once:  # One-time proofs fold twice.
            self.settings = replace(self.settings, folds=2)
        self.folds = self.settings.folds
        program.header |= {"folds": 1} if self.folds == 1 else {}
        self.second_settings = replace(
            self.settings,
            weight_running=self.settings.second_running,
            across=True,
            limbs=1,
            weight_cosets=1,
            weight_rate_bits=self.settings.second_rate_bits,
            running_width=32 if program.toy else 512,
        )
        self.index_settings = replace(
            self.second_settings,
            weight_running=self.settings.index_running,
            weight_rate_bits=self.settings.index_rate_bits,
            weight_tails=0,
        )
        if not program.once:  # So the safeguard's positions add little to a batch's errors.
            self.second_settings = replace(
                self.second_settings, position_bits=self.settings.position_bits + self.second_bits
            )
        self.second, self.third = (running.Running(self, x) for x in (self.second_settings, self.index_settings))
        self.public_files = ()  # the files in the index, beside the tape
        self.pool, self.lasting = None, set()  # the latter are sheets whose masks are still to be used
        self.whole_range = None
        self.hiding = {}  # see clear.py

    # Terms on sheets

    def weight(self, array, power=1):
        """The equation's weights on an array in a sheet, or on its squares."""
        assert array.buffer in self.dense, f"{array} is in no open sheet"
        each, weights = self.dense[array.buffer]
        if power not in weights:
            new = self.p.field("weights", each, i=array.buffer.n * (power == 1))
            if array.buffer in self.hiding and (power == 1 or self.hiding[array.buffer].squares):
                self.p.twins[new.buffer] = self.p.field("hidden", each, **new.axes).buffer
            weights[power] = self.p.zero(new).buffer
        if power == 2:  # Squares lie at a sheet's start, and their weights go no further than they do.
            weights[2].n = max(
                weights[2].n, array.offset + sum((n - 1) * array.strides[axis] for axis, n in array.axes.items()) + 1
            )
            self.p.twins.get(weights[2], weights[2]).n = weights[2].n
        return array.but(buffer=weights[power])

    def term(self, array, *weights, scale=1, power=1):
        """Takes the term scale x weights x array^power."""
        self.p.sum(self.weight(array, power), *weights, scale=scale, add=True)

    def close(self, array):
        self.p.frozen.update(self.dense.pop(array.buffer)[1].values())

    # Masks

    def add_pool(self, sheet, size=None):
        """Later masks come from this sheet, which stays open as long as they do."""
        masks = self.p.random(i=ceil_div(size or self.settings.pool, self.cards) * self.cards)
        line = self.p.lines[-1]
        area = self.p.copy(sheet.add(i=masks.size // self.cards), masks.share("i", self.cards))
        sheet.dealt.append((area, masks))
        self.pool = SimpleNamespace(sheet=sheet, masks=masks, line=line, used=0)

    spare, told = None, 0  # masks for what the pool can't hold; how many the clients take

    def sealed_masks(self, sealed, /, **axes):
        """Like masks(), for those that the batch began with, which depend on the card. They take the place of some of the pool's."""
        masks, weights = self.masks(each=True, **axes)
        with self.p.beside(self.taken.line, after=True):
            self.p.copy(masks.reshape(**sealed.axes), sealed)
        masks.sealed = sealed
        return masks, weights

    def masks(self, /, each=False, **axes):
        if each:
            return [a.by_card("card") for a in self.masks(card=self.cards, **axes)]
        n = prod(axes.values())
        if not (free := [x for x in (self.pool, self.spare) if x and x.used + n <= x.masks.size]):
            sheet = Sheet(self.p, "masks")
            self.add_pool(sheet, n + self.settings.pool)
            self.commit_sheet(sheet)
        pool = self.taken = free[0] if free else self.pool
        masks = pool.masks.slice("i", pool.used, n).reshape(**axes)
        pool.used += n
        return masks, self.weight(masks)

    # Committing

    def largest(self, n):
        """Over the program's branches, if it has several."""
        return n

    def united(self, things):
        return things

    def cut_rows(self, kind, arrays, least_rows=1):
        return codes.cut((arrays,), self.cards, self.dithered(), least_rows, self.p.once)

    def dithered(self):
        """The price of a byte varies from tick to tick. Otherwise all layers change their codes at one price, and the proof's size jumps."""
        return replace(self.settings, byte_price=self.settings.byte_price * (43 + 4 * self.ticks_begun % 15) // 50)

    def commit(self, kind, parts, code, all_rows=0):
        c = Commitment(kind, parts, code)
        c.tail, c.all_rows = self.p.random(each=True, row=c.rows, col=code.tails), all_rows or c.all_rows
        c.tree, c.z, answers = self.p.commit(
            *self.all_parts(c),
            code.n,
            drop=codes.drops(code, c.all_rows, self.settings),
            used=code.used,
            woven=code.ways > 1,
            points=code.points,
            skip=code.skip,
        )
        c.answers = answers.slice("row", 0, c.rows)
        return self.p.note("commit", c)

    def lay_out(self, sheet, rows, length):
        for gap in *sheet.gaps, Pile.add(sheet, i=rows * length - sheet.size):
            self.p.clear(gap)
        self.dense[sheet.buffer] = True, {}
        self.dense.update({array.buffer: (False, {}) for _, array in sheet.dealt})
        return sheet.all.reshape(row=rows, col=length)

    def commit_sheet(self, sheet, shrink=8):
        """All cards together get at least 'shrink' rows, so that the folded rows are smaller than the sheet."""
        grain = lcm(sheet.grain, sheet.unit(sheet.size, 1024))
        code, *shape = self.cut_rows(sheet.name, ((ceil_div(sheet.size, grain), grain),), shrink)
        sheet.commitment = self.commit(f"sheets of {sheet.name}", [self.lay_out(sheet, *shape)], code)
        self.sheets.append(self.p.note("sheet", sheet))

    def cut_words(self, all_words):
        """Lays Words side by side. Returns the code."""
        code, rows, _ = self.cut_rows("words", tuple((w.places, w.width) for w in all_words))
        first = 0
        for words in all_words:
            words.lay_out(rows, first)
            first += words.run * words.width
        return code

    def commit_plain(self, planes, places, slots, width):
        """Commits the numbers in a table, one to a word."""
        p, words = self.p, PlainWords(places, planes.size * 32 // (places * width))
        code = self.cut_words([words])
        part = p.zero(p.ints("words", (width + 9) // 8, row=words.rows, col=words.run * words.width))
        p.values(
            part.reshape(i=part.size).slice("i", 0, places * words.width), planes, slots, [2**b for b in range(width)]
        )
        words.array = part.split("col", place=words.run, word=words.width)
        self.packed.append(self.commit("last tick", [part], code))
        self.packed[-1].words = [words]
        p.note("words", self.packed[-1])
        return words

    def word_term(self, words, on_card, on_word, each=False):
        """Starts a term on Words. Returns its weights on the places, all 0, for the caller to add to."""
        assert not words.done
        on_place = self.p.zero(self.p.field("weights", each, place=words.rows * words.run))
        words.terms.append((on_place, on_card, on_word))
        return on_place.slice("place", 0, words.places)

    # The model's weights

    def weights(self, name, parts):
        """A commitment made at setup. Call this before anything that depends on it is fixed. A part is an
        int array on (row, col) that depends on the card. It is read only from open_weights on."""
        assert name not in self.given
        code = codes.for_weights(max(part.axes["col"] for part in parts), self.settings_for(name))
        return self.give(name, Commitment("weights", parts, code))

    def whole_places(self, line):
        """The second stack's places divide lines of this length. It has no commitment yet."""
        width = gcd(self.second_settings.running_width, line)
        self.second.own = self.second_settings = replace(self.second_settings, running_width=width)

    def settings_for(self, name):
        if name.startswith("index/"):
            return self.index_settings
        return self.second_settings if name.split("/")[0] == self.settings.second_stack else self.settings

    def give(self, name, c):
        """One-time programs read the master. The index has none."""
        folder = "master/" * self.p.once
        c.keep, c.stack = folder + name, folder + (
            second
            if name.split("/")[0] == (second := self.settings.second_stack)
            else "weights" if codes.runs(c.code.length, self.settings) else name
        )
        if name.startswith("index/"):
            c.keep, c.stack = name, "index"
        c.tree, c.z, answers = self.p.given(c.keep, c.stack, c.all_rows, c.code, 2)
        c.answers, self.given[name] = answers.slice("row", 0, c.rows), c
        return c

    def runs(self, c):
        return c.stack in ("weights", "master/weights") or self.fold_of(c) is not self.running

    @property
    def all_folds(self):
        return self.running, self.second, self.third

    def fold_of(self, c):
        if c.stack == "index":
            return self.third
        return self.second if (c.stack or "").endswith(self.settings.second_stack) else self.running

    def weight_tail(self, c):
        return weight_tail(self.p, c.keep, c.rows, c.code.tails)

    def all_parts(self, c):
        return (c.parts, c.tail) if self.across(c) else padded(c.parts, c.tail, c.all_rows)

    def across(self, c):
        return c.long_rows.across if self.runs(c) and c.long_rows else 0

    def rank(self, c):
        return 0

    def claim_rows(self, c, part, a, b, by_column=None, on_limb=None):
        """Takes the term a x b x (part number 'part'), with a on row and the card, and b on col. In long rows, a claim may
        cut a tensor's rows into shorter ones, of whole places.
        by_column is each card's sum of its rows under a, if the caller has it at hand. A bf16 buffer has the axis limb too.
        """
        assert c not in (
            *self.closing,
            *self.valued,
            *self.folded,
            *(x for fold in self.all_folds for x in (*fold.valued, *fold.folded)),
        ), "a term reaches a commitment after its fold"
        assert not b.per_card
        if by_column:
            c.by_column[len(c.claims)] = by_column
        assert bool(on_limb) == any(
            part.buffer.exact for part in c.parts[:1]
        ), "a claim on bf16 weights is on their limbs"
        if on_limb:
            c.on_limb[len(c.claims)] = on_limb
        c.claims.append((part, a, b))

    def claim_tiles(self, c, claim):
        assert c not in (
            *self.closing,
            *self.running.valued,
            *self.running.folded,
        ), "a term reaches a commitment after its fold"
        c.claims.append(claim)

    def open_weights(self, c):
        """Takes no more claims. The next end_tick or flush opens the commitment."""
        assert c not in self.closing
        self.closing.append(c)

    def all_makers(self, makers):
        """A branch adds the choice and the other branches' commitments."""
        return makers

    def open_due_weights(self):
        """Only branches wait for one another."""

    # Opening

    def awaits_terms(self, sheet):
        return any(x and sheet is x.sheet for x in (self.pool, self.spare, self.index)) or sheet in self.lasting

    def dense_weights(self, sheet):
        """Ends a sheet's terms. Returns {power: the weights on the rows that have any}."""
        for area, array in sheet.dealt:
            self.p.copy(self.weight(area), self.weight(array).share("i", self.cards))
            self.close(array)
        part, squares = sheet.commitment.parts[0], self.dense[sheet.buffer][1].get(2)
        weights = {1: self.weight(part)}
        if squares:  # Their masks need the last round, which on one card is a row's.
            rows = ceil_div(squares.n, part.axes["col"])
            if squares in self.p.twins:  # Then both weights have one eq on the rows.
                rows = max(rows, 2 ** log2(part.axes["row"]) // 2 + 1)
            weights[2] = self.weight(part.slice("row", 0, min(rows, part.axes["row"])) if self.cards > 1 else part, 2)
        self.close(sheet.all)
        return weights

    def linear_weights(self, sheet):
        [weights] = self.dense_weights(sheet).values()
        return weights

    def reduce(self, sheet, words_only=False, beside=()):
        """Starts to open all sheets and Words that have all their terms, and all weights that are closing.
        Their rows' values go into this sheet. Other summands may go beside theirs.

        Each of the two methods below yields its summands, so that one sum-check serves all. Then it writes
        c.values, and leaves the terms on them in c.terms and the pieces of b in c.b, as (first column, factors)."""
        sheets = [s for s in self.sheets if not (words_only or self.awaits_terms(s))]
        packed = [c for c in self.packed if all(w.done for w in c.words)]
        runners, self.closing = self.closing, []
        steps = [*map(self.reduce_sheet, sheets), *map(self.reduce_words, packed)]
        for c in (*(s.commitment for s in sheets), *packed, *self.closing):
            c.values, c.scale = sheet.add(row=c.rows), self.p.const(1)
            if self.folds == 1:
                self.lay_rest(c, sheet)
            self.valued.append(c)
        self.sheets = [s for s in self.sheets if s not in sheets]
        self.packed = [c for c in self.packed if c not in packed]
        self.closing = []
        for fold in dict.fromkeys(map(self.fold_of, runners)):
            steps.append(fold.reduce([c for c in runners if self.fold_of(c) is fold], sheet))

        if summands := [s for step in steps for s in next(step)] + [*beside]:
            before, self.in_line = self.in_line, self.in_line or any(
                s.buffer in self.hiding for s in sheets
            )  # Clear lines read this point.
            self.sumcheck(summands)
            self.in_line = before
        for step in steps:
            next(step, None)

    def lay_rest(self, c, sheet):
        """One fold needs the whole rows' values at the outside points. The cards share the rows."""
        p, (*_, points, skip), rows = self.p, c.code, ceil_div(c.rows, self.cards)
        powers = p.field("powers ahead", True, point=points, col=skip)
        for i in range(points):
            p.powers(powers.at(point=i), p.const([1]), x=c.z.slice("point", i, 1), woven=c.woven)
        rest = p.zero(p.field("rest", row=rows * self.cards, point=points))
        p.sum(rest.slice("row", 0, c.rows), c.tail.slice("col", 0, skip), powers)
        c.rest = p.copy(sheet.add(row=rows, point=points), rest.share("row", self.cards))

    def reduce_sheet(self, sheet):
        c = sheet.commitment
        summands = [
            self.squared(w, w.but(buffer=sheet.buffer)) if power > 1 else self.linear(w, w.but(buffer=sheet.buffer))
            for power, w in self.dense_weights(sheet).items()
        ]
        for s in summands:
            s.at = summands[0].at  # one point for both
        self.p.note("reduce_sheet", sheet, summands=summands, values=c.values)
        yield summands
        self.reduced(*summands)
        self.p.sum(c.values, s.eq("col"), c.parts[0])
        c.terms = [(c.values.slice("row", 0, s.sizes["row"]), s.coefs[0], s.eq_card, s.eq("row")) for s in summands]
        c.b, c.on_card = [(0, s.eq("col"))], s.eq_card

    def reduce_words(self, c):
        p, summands = self.p, {}
        at = {"place": 0, "row": max(log2(w.run) for w in c.words)}  # all terms end with the same row weights
        with p.tag("words"):
            for words in c.words:
                words.on_word = p.field("weights", term=len(words.terms), word=words.width)
                for i, (_, _, on_word) in enumerate(words.terms):
                    p.copy(words.on_word.at(term=i), on_word)
                by_place = words.by_place(p, words.on_word)
                operands = [
                    (on_place.reshape(row=c.rows, place=words.run), on_card, by_place.at(term=i))
                    for i, (on_place, on_card, _) in enumerate(words.terms)
                ]
                summands[words] = [Summand([w, on_card], [x], at) for w, on_card, x in operands]
        for s in sum(summands.values(), []):
            s.at = at  # On one card a product of secrets moves them all.
        p.note("reduce_words", c, summands=summands, values=c.values)
        yield sum(summands.values(), [])
        p.clear(c.values)
        c.b = []
        for words in c.words:
            on_word = p.field("weights", word=words.width)
            for i, s in enumerate(summands[words]):
                p.sum(on_word, s.coefs[0], words.on_word.at(term=i), add=i > 0)
                p.sum(c.values, s.coefs[0], p.sum("row", s.eq("place"), s.secret[0]), add=True)
            c.b.append((words.first, s.eq("place"), on_word))
        c.terms, c.on_card = [(c.values, s.eq_card, s.eq("row"))], s.eq_card

    def claims_on(self, c):
        c.claims = c.claims or [
            (0, *(self.p.zero(self.p.field("weights", **{axis: n})) for axis, n in c.long_rows.tensors[0].axes.items()))
        ]
        return c.claims

    def column_summands(self, c):
        def whole_places(x):
            if x.size == c.long_rows.pitch(x):
                return x
            out = self.p.zero(self.p.field("padded", x.per_card, col=c.long_rows.pitch(x)))
            self.p.copy(out.slice("col", 0, x.size), x)
            return out

        return [
            Summand(
                [whole_places(b)],
                [
                    whole_places(
                        c.by_column.get(k)
                        or self.p.sum("col", a, c.long_rows.tensors[i].reshape(row=a.size, col=b.size))
                    )
                ],
            )
            for k, (i, a, b) in enumerate(self.claims_on(c))
        ]

    def place_summand(self, c, summands, on_word, run):
        """The terms that the sum-check over the columns left, as one over the rows and their places."""
        p, long, width = self.p, c.long_rows, on_word.axes["word"]
        assert long.width % width == 0, f"the places of {c.keep} have width {long.width}"
        rows, firsts = c.rows * (self.cards if long.across else 1), [
            0,
            *accumulate(part.axes["row"] for part in long.parts),
        ]
        weights, by_place = (p.zero(p.field(name, True, row=rows, place=run)) for name in ("weights", "by place"))
        rooms, outs = (
            [
                a.slice("row", first, part.axes["row"]).slice("place", 0, part.axes["col"] // width)
                for first, part in zip(firsts, long.parts)
            ]
            for a in (weights, by_place)
        )
        on_places = [
            room.reshape(place=room.size) if room.is_run else p.zero(p.field("weights", True, place=room.size))
            for room in rooms
        ]
        for (i, a, b), s in zip(c.claims, summands):
            part, first = long.where[long.tensors[i]]
            on_high = s.point.eq(log2(width), high=long.pitch(b) // width)
            out = on_places[part].slice("place", first // width, a.size * on_high.size)
            p.sum(out.reshape(row=a.size, high=on_high.size), s.coefs[0], s.eq_card, a, on_high, add=True)

        for part, room, on_place, out in zip(long.fill(), rooms, on_places, outs):
            rows, n = out.axes.values()
            if not room.is_run:
                p.copy(room, on_place.reshape(row=rows, place=n))
            if part.buffer.exact:
                p.copy(out, p.limbsums(part.reshape(row=rows * n, col=width), on_word).reshape(**out.axes))
            else:
                p.sum(out, on_word.substitute("limb"), part.split("col", place=n, word=width))
        c.claims, c.by_column = [], {}
        return Summand([weights], [by_place])

    def mix(self, c, coins, among=1):
        """Two weights for each row, or one, drawn in the order of the rows in a leaf. So many commitments share the toss."""
        c.folds = 2 if c.keep else self.folds
        if c.folds == 1:
            self.work(min(self.settings.fold_work, self.settings.draw_work) + max(log2(among) - 2, 0), past="coins")
            self.risk(
                "one fold",
                (
                    codes.fold_error(
                        c.code,
                        (
                            c.code.tails + self.fold_of(c).settings.weight_running
                            if self.runs(c)
                            else c.code.ways * c.length
                        ),
                        self.tested(c),
                        c.z.size,
                        *self.fold_of(c).place_of(c),
                    )
                    if not self.p.toy
                    else 2.0**-128
                ),
            )
        if c.woven:
            c.coins = coins(fold=c.folds, row=c.rows)
            return c.coins
        c.coins = coins(fold=c.folds, row=c.rows, card=self.cards).by_card("card")
        return self.p.copy("fold row", c.coins)

    def tested(self, c):
        bits, works = self.settings.position_bits, (self.settings.query_work, self.settings.fold_work)
        return bits if c.keep else codes.tested(c.code, c.code.ways * c.length, bits, works)

    def add_folds(self, sheet):
        """Moves the terms to the rows' values, which must be committed by now, and folds the rows with their tails."""
        p = self.p
        for c in self.valued:
            for term in c.terms if c.values else ():
                self.term(*term)
            c.mix = c.mix or self.mix(c, partial(self.coins, apart=True), len(self.valued))
            [part] = c.parts
            with p.tag("fold"):
                c.pair = p.sum(sheet.add(fold=c.folds, col=part.axes["col"]), c.mix, part)
                c.pair_tail = p.sum(sheet.add(fold=c.folds, col=c.code.tails), c.mix, c.tail)
            p.note("fold", c, mix=c.coins, pair=c.pair)
        self.valued, self.folded = [], self.folded + self.valued
        for fold in self.all_folds:
            fold.add(sheet)

    def columns(self, c):
        self.work(self.settings.query_work)
        self.risk(
            "positions",
            codes.miss(c.code.used, c.code.t, c.code.ways * c.length) if c.z.size == 2 else 2.0 ** -self.tested(c),
        )
        return self.open_tree(c)

    def open_columns(self, commitments):
        """Their positions come from one work, and later coins from another."""
        if due := sorted((c for c in commitments if not c.opened), key=self.rank):
            for c in due:
                with self.p.tag("weights" if c.keep else "test"):
                    c.opened = self.columns(c)
            self.p.note("columns", due)

    def open_tree(self, c, label=None):
        label = running.LABEL if self.runs(c) else label
        pos, columns = self.p.open(
            c.tree, c.all_rows, c.code.n, c.code.t, c.keep, *self.all_parts(c), across=self.across(c), label=label
        )
        self.p.note("open", c, positions=pos, columns=columns)
        return pos, columns.slice("row", 0, c.rows)

    def positions(self, c, powers=None):
        """Under coins on the t opened columns and on the outside points, returns the weights on a
        row's coefficients, which hold past its tail, and what each committed row gives."""
        p, n, t = self.p, c.code.n, c.code.t
        self.bytes[c.kind] += codes.proof_bytes(c.code, c.rows, self.cards, c.z.size)
        (pos, columns), c.opened = c.opened or self.columns(c), None
        self.risk("outside points and folds", 2.0 ** (self.settings.query_work - 154))  # without credit for this work
        inside, outside = c.on_points = self.coins(point=t), self.coins(point=c.z.size)
        powers = p.powers(powers or p.field("powers", col=c.length), inside, pos=pos, n=n, woven=c.woven)
        p.powers(powers, outside, x=c.z, add=True, woven=c.woven)
        c.pos = pos
        return powers, p.sum(p.sum("row", columns, inside), c.answers, outside, add=True)

    def test_tail(self, tail, rho, c, inside, outside, ways):
        """The terms on a fold of tails, which so many cards share. The positions weigh all of it, the outside points its pad."""
        p, (n, _, tails, *_, skip) = self.p, c.code
        powers = p.powers(p.field("powers", c.woven, col=tails), inside, pos=c.pos, n=n, woven=c.woven)
        sample = p.powers(
            p.field("sample", c.woven, col=tails) if skip else powers, outside, x=c.z, add=not skip, woven=c.woven
        )
        self.term(tail, rho, powers.share("col", ways) if ways > 1 else powers)
        if skip:
            pad, last = tails - skip, p.const([0] * ways + [1]).slice("i", 1, ways).by_card("i")
            self.term(
                tail.slice("col", tails // ways - pad, pad), rho, *[last] * (ways > 1), sample.slice("col", skip, pad)
            )

    def test_rest(self, c, rho, early):
        """The folded tail gives the fold of the rest."""
        p, (rows, _), skip = self.p, c.rest.axes.values(), c.code.skip
        ahead = p.powers(p.field("ahead", c.woven, col=skip), early, x=c.z, woven=c.woven)
        self.term(c.pair_tail.slice("col", 0, skip), rho, ahead)
        mix = p.zero(p.field("mix of rests", fold=1, row=rows * self.cards))
        p.copy(mix.slice("row", 0, c.rows), c.coins)
        self.term(c.rest, rho, mix.share("row", self.cards), early, scale=-1)

    def open_folded(self):
        """Joins that the folded rows, which must be committed by now, give the folds of what the rows give."""
        p = self.p
        self.open_columns(self.folded)
        for fold in self.all_folds:
            fold.open()
        for c in self.folded:
            with p.tag("weights" if c.keep else "test"):
                if c.woven:
                    own, shown = self.positions(c, p.field("powers", True, col=c.length))
                    powers, on_card = own, [c.on_card]
                else:
                    own, shown = self.positions(c)
                    powers, on_card = own, []
                rho, early = self.coins(fold=c.folds), c.rest and self.coins(point=c.code.points)
                p.note("test", c, inside=c.on_points[0], outside=c.on_points[1], rho=rho, early=early)
                self.constant(rho, c.mix, shown, scale=-1)
                if c.values:  # b is like one more outside point, with committed answers
                    self.term(c.values, rho, c.mix, c.scale, *on_card, scale=-1)
                    for first, *b in c.b:
                        axes = {axis: n for factor in b for axis, n in factor.axes.items()}
                        p.sum(
                            powers.slice("col", c.code.tails + first, prod(axes.values())).reshape(**axes),
                            *b,
                            *on_card,
                            add=True,
                        )
                if c.pair_tail:
                    self.test_tail(c.pair_tail, rho, c, *c.on_points, 1)
                    if early:
                        self.test_rest(c, rho, early)
                    own = own.slice("col", c.code.tails, c.length - c.code.tails)
                self.term(c.pair, rho, own)
            c.values = c.mix = None
        self.folded = []

    def flush(self, shrink=8, words_only=False, then=None, masks=0, last=False):
        """All three steps at once, with two sheets of their own. Returns the first, which may hold masks and be a last one."""
        values, folds = Sheet(self.p, "values"), Sheet(self.p, "folds")
        self.reduce(values, words_only)
        if then:
            then()
            self.reduce(values, True)
        if masks:
            self.add_pool(values, masks)
        if last:
            self.commit_last(values)
        elif values.size:
            self.commit_sheet(values, 8 if self.folds == 2 and not masks else 2)
        self.add_folds(folds)
        if folds.size:
            self.commit_sheet(folds, shrink)
        self.open_folded()
        return values

    # The last commitments

    def commit_last(self, sheet):
        """One row a card, two uniform rows beside it, and without salts some empty ones that are never shown."""
        row = self.lay_out(sheet, 1, self.largest(sheet.size))
        bits = self.settings.position_bits
        code = codes.code(
            2 ** (log2(sheet.size + bits) + (14 - 2 * self.folds if self.settings.few_roots else 4)), sheet.size, bits
        )
        empty = Array(row.buffer, {"row": 0 if self.p.once else ceil_div(codes.HIDDEN, self.cards), "col": 0})
        sheet.commitment = self.commit(
            "last commitments", [row, self.p.random(each=True, row=2, col=sheet.size), empty], code
        )
        return self.p.note("sheet", sheet)

    def open_length(self):
        return (
            inf
            if self.packed or self.closing or any(fold.folded for fold in self.all_folds)
            else sum(s.commitment.code.ways * s.commitment.length for s in self.sheets)
        )

    model_words = None

    def last_rules(self):
        """Before a hand-over: what closes last into the weights' fold."""

    def close_waiting(self):
        """Ends the terms that hidden weights have left. All sheets of u must be reduced."""
        if self.tosses:
            self.on_draws.close(self.tosses)
            self.tosses = ()
        if self.index and self.index.terms:
            self.index.close()

    def open_all(self):
        """Folds what is open until it is small, then shows it under masks."""
        p = self.p
        assert all(w.done or self.tie and w is self.tie.words for c in self.packed for w in c.words)
        if self.index:
            self.index.end_rehearsal()
        if self.settings.tape:
            from plan.tape import OwnTape, Tape

            (OwnTape if p.once else Tape)(self, room=self.settings.common.get("room")).prove()
        if self.settings.common and not self.settings.tape:
            p.header["config"] = p.header["config"] | {"own room": self.settings.common["room"]}
        for fold in self.all_folds:
            fold.ending = True
        if self.tosses or self.index and (self.index.terms or self.index.owed):
            with p.tag("index"):
                self.flush(64, then=self.close_waiting)
        last = []
        if not self.pool:  # The first masks serve to open all that is committed so far.
            self.add_pool(pool := Sheet(p, "masks"), 512)
            last.append(self.commit_last(pool))
        while (length := self.largest(self.open_length())) > (
            1024 // self.folds if self.settings.few_roots else 2048
        ) or not last:
            shrink = last_shrink(length) if self.folds == 1 else 64 if length > 2048 else 24
            values = self.flush(shrink, masks=0 if last else 512, last=not last)
            last = last or [values]
        if self.sheets:
            values, folds = Sheet(p, "values"), Sheet(p, "folds")
            self.reduce(values)
            last.append(self.commit_last(values))
            self.add_folds(folds)
            last.append(self.commit_last(folds))
            self.open_folded()
        assert not (self.sheets or self.packed), "something is committed and never opened"
        assert not any(c.claims for c in self.given.values()), "weights are claimed and never opened"
        self.conclude(last)

    def conclude(self, last):
        """The equation now reads <W, M> = phi, over these commitments and all cards."""
        masked = self.p.send(self.masked_totals(self.p.note("conclude", last)))
        self.p.check(self.p.sum(self.show(last), masked, scale=-1, add=True))

    def masked_totals(self, last):
        """<W, g'> and <W, g''>."""
        masked = self.p.zero(self.p.field("masked", row=2))
        for sheet in last:
            sheet.W = self.linear_weights(sheet).at(row=0)
            self.p.sum(masked, sheet.W, sheet.commitment.parts[1], add=True)
        return masked

    def show(self, last):
        """Sends v = g + e M and checks it against the commitments. Returns <W, v> - e phi."""
        p, e = self.p, self.coins(row=2)
        totals = p.sum("row", e, self.phi, scale=-1)
        for sheet in last:
            c = sheet.commitment
            (M, g, _), tails = c.parts, c.code.tails
            c.shown = p.field("shown", True, row=2, col=c.length)
            head, body = c.shown.slice("col", 0, tails), c.shown.slice("col", tails, c.length - tails)
            p.sum(p.copy(head, c.tail.slice("row", 1, 2)), e, c.tail.at(row=0), add=True)
            p.sum(p.copy(body, g), e, M.at(row=0), add=True)
            p.note("shown_rows", p.send(c.shown))
            self.bytes[c.kind] += 16 * c.shown.size * self.cards
            p.sum(totals, sheet.W, body, add=True)
        p.note("show", last, e=e)
        self.open_columns([sheet.commitment for sheet in last])
        p.note("shown", last)
        for sheet in last:
            (powers, values), (n, _, tails, *_, skip) = self.positions(c := sheet.commitment), c.code
            (inside, outside), entries = c.on_points, ("col", tails, c.length - tails)
            gap = p.sum("row", c.shown.slice(*entries), powers.slice(*entries), scale=-1)
            on_tail = p.powers(p.field("powers", col=tails), inside, pos=c.pos, n=n)
            p.sum(gap, c.shown.slice("col", 0, tails), on_tail, scale=-1, add=True)
            sample = p.powers(p.field("sample", col=tails), outside, x=c.z)
            p.sum(gap, *(x.slice("col", skip, tails - skip) for x in (c.shown, sample)), scale=-1, add=True)
            p.sum(gap, values.slice("row", 1, 2), add=True)
            p.check(p.sum(gap, e, values.at(row=0), add=True))
        return totals

    # Whole numbers

    def lay_bits(self, sheet, numbers, width):
        return self.p.binary(sheet.add(**numbers.axes, bit=width), numbers, 2 ** (width - 1))

    def minus_numbers(self, bits):
        """Joins that these are bits. Draws g and g', and takes -g g' x the numbers that they spell."""
        p, width = self.p, bits.axes["bit"]
        g, g2, coin = (
            self.coins(left=bits.axes["left"] * self.cards),
            self.coins(k=bits.axes["k"]),
            self.coins(bit=width),
        )
        p.note("numbers", bits, g=g, g2=g2, coin=coin)
        on_entry = p.sum("left k", g.share("left", self.cards), g2)
        self.term(bits, on_entry, coin, power=2)  # with -coin below: x^2 - x = 0
        on_bit = p.sum(p.sum("bit", coin), p.const([2**b for b in range(width)], bit=width), add=True)
        self.term(bits, on_entry, on_bit, scale=-1)
        self.constant(g, g2, scale=2 ** (width - 1))
        return g, g2
